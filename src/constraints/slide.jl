function _window_parameter_arity(template_xml)
    matches = collect(eachmatch(r"%([0-9]+)", template_xml))
    isempty(matches) && throw(ArgumentError("a window template requires positional parameters"))
    indices = [_parse_integer_literal(match.captures[1]::AbstractString) for match in matches]
    # Validate the highest index before allocating parameter names for the template.
    arity = maximum(indices) + 1
    arity <= length(indices) && length(Set(indices)) == arity ||
        throw(ArgumentError("window parameters must be contiguous from %0"))
    return Int(arity)
end

function _window_parameter_names(template_xml, arity)
    prefix = "xcspSlideParameter"
    while occursin(prefix, template_xml)
        prefix *= "_"
    end
    return [prefix * string(i) for i in 0:arity-1]
end

_contains_window_constraint(node::EzXML.Node) =
    EzXML.nodename(node) in ("slide", "seqbin") || any(_contains_window_constraint, EzXML.eachelement(node))

function _compile_window_template(xml, parameters, arrays, marker)
    occursin("%...", xml) && throw(ArgumentError("a window template requires numbered parameters"))
    concrete = replace(xml, r"%[0-9]+" => match -> parameters[parse(Int, match[2:end]) + 1])
    occursin('%', concrete) && throw(ArgumentError("invalid window template parameter"))
    document = _parse_xml(_restore_template_columns(concrete, marker); huge = true)
    root = EzXML.root(document)::EzXML.Node
    _contains_window_constraint(root) &&
        throw(ArgumentError("slide and seqbin cannot be nested in a window template"))
    return _parse_core_constraint(root, arrays)
end

function _parse_slide_arguments(node, arrays, attributes)
    untyped() = (element = _core_element(node),)
    all(name -> name in ("id", "class", "circular"), keys(attributes)) || return untyped()
    children = EzXML.elements(node)
    length(children) >= 2 && isempty(_direct_text(node)) || return untyped()
    scopes, template = children[1:end-1], last(children)
    all((child::EzXML.Node) -> EzXML.nodename(child) == "list" && !EzXML.haselement(child) &&
                 all(name -> name in ("collect", "offset"), keys(_attributes(child))), scopes) ||
        return untyped()
    template_tag = EzXML.nodename(template)
    template_tag in ("group", "slide", "seqbin") &&
        throw(ArgumentError("slide requires a constraint template without nested sliding or grouping"))
    semantic = get(CORE_TAG_TO_SEMANTIC, template_tag, nothing)
    isnothing(semantic) && return untyped()

    lists = Vector{String}[]
    offsets = Int[]
    collects = Int[]
    for scope in scopes
        list = _parsed_scalar_list(EzXML.nodecontent(scope), arrays)
        isnothing(list) && return untyped()
        push!(lists, list)
        push!(offsets, parse(Int, get(_attributes(scope), "offset", "1")))
        push!(collects, parse(Int, get(_attributes(scope), "collect", "1")))
    end
    all(>(0), offsets) && all(>(0), collects) ||
        throw(ArgumentError("slide offsets and collect sizes must be positive"))

    xml, marker = _mask_template_columns(template)
    single = length(scopes) == 1
    arity = _window_parameter_arity(xml)
    single && (collects[1] = arity)
    arity == sum(big, collects) ||
        throw(DimensionMismatch("slide collect sizes must match template arity"))
    parameters = _window_parameter_names(xml, arity)
    if single && haskey(only(scopes), "collect")
        parse(Int, only(scopes)["collect"]) == only(collects) ||
            throw(DimensionMismatch("single-list collect must match template arity"))
    end
    compiled = _compile_window_template(xml, parameters, arrays, marker)
    circular = parse(Bool, pop!(attributes, "circular", "false"))
    return (; lists, offsets, collects, circular, parameters,
            template = _core_element(template), compiled)
end

function _slide_window_count(arguments)
    length_first = length(first(arguments.lists))
    last_start = arguments.circular ? length_first - 1 : length_first - first(arguments.collects)
    return last_start < 0 ? 0 : div(last_start, first(arguments.offsets)) + 1
end

function _validate_slide_arguments(arguments)
    lists, offsets, collects = arguments.lists, arguments.offsets, arguments.collects
    n = length(lists)
    n > 0 && length(offsets) == length(collects) == n ||
        throw(DimensionMismatch("slide list, offset and collect counts differ"))
    all(list -> !isempty(list) && all(_is_scalar_reference, list), lists) ||
        throw(ArgumentError("slide requires nonempty lists of scalar variables"))
    n > 1 || length(first(lists)) >= 2 ||
        throw(ArgumentError("single-list slide requires two or more variables"))
    all(value -> value isa Int && value > 0, offsets) &&
        all(value -> value isa Int && value > 0, collects) ||
        throw(ArgumentError("slide offsets and collect sizes must be positive integers"))
    sum(big, collects) == length(arguments.parameters) ||
        throw(DimensionMismatch("slide template arity differs from its collect sizes"))
    arguments.circular isa Bool || throw(ArgumentError("slide circular must be Boolean"))
    windows = _slide_window_count(arguments)
    if !arguments.circular && windows > 0
        all(big(windows - 1) * offset + count <= length(list)
            for (list, offset, count) in zip(lists, offsets, collects)) ||
            throw(DimensionMismatch("a secondary list is too short for a linear slide"))
    end
    return nothing
end

function _write_slide!(io, arguments)
    multiple = length(arguments.lists) > 1
    for (list, offset, count) in zip(arguments.lists, arguments.offsets, arguments.collects)
        step = offset == 1 ? "" : " offset=\"$offset\""
        width = !multiple || count == 1 ? "" : " collect=\"$count\""
        println(io, "    <list$step$width>$(_token_list(list))</list>")
    end
    println(io, "    ", _element_xml(arguments.template))
    return nothing
end

# Small single-list windows can resolve a parameter by its position, without
# building a substitution dictionary or materializing every window.
struct _SlideNames{P,L}
    parameters::P
    list::L
    start::Int
end

function Base.get(names::_SlideNames, name, default)
    for (i, parameter) in enumerate(names.parameters)
        if parameter == name
            return names.list[mod1(names.start + i, length(names.list))]
        end
    end
    return default
end

struct _SlideLookup{T,N}
    source::T
    names::N
end

Base.getindex(lookup::_SlideLookup, name) = lookup.source[get(lookup.names, name, name)]
Base.get(lookup::_SlideLookup, name, default) = get(lookup.source, get(lookup.names, name, name), default)
Base.haskey(lookup::_SlideLookup, name) = haskey(lookup.source, get(lookup.names, name, name))

function _slide_windows(visit, arguments)
    names = Dict{String,String}()
    for step in 0:_slide_window_count(arguments)-1
        parameter = 1
        for (list, offset, count) in zip(arguments.lists, arguments.offsets, arguments.collects)
            start = big(step) * offset
            for column in 0:count-1
                position = arguments.circular ? Int(mod(start + column, length(list))) + 1 :
                           Int(start + column) + 1
                names[arguments.parameters[parameter]] = list[position]
                parameter += 1
            end
        end
        visit(names)
    end
    return nothing
end

function _compiled_windows(visit, arguments, windows, templates)
    index = 0
    prepared = get(arguments, :prepared_windows, nothing)
    windows(arguments) do names
        index += 1
        children = isnothing(prepared) ? templates : prepared[index]
        visit(names, children...)
    end
    return nothing
end

_compiled_slide_windows(visit, arguments) =
    _compiled_windows(visit, arguments, _slide_windows, (arguments.compiled,))

function _constraint_needs_domains(constraint::CoreConstraint)
    arguments = constraint.arguments
    hasproperty(arguments, :element) && return false
    constraint.semantic === :precedence && return isnothing(arguments.values)
    constraint.semantic === :slide && return _constraint_needs_domains(arguments.compiled)
    constraint.semantic === :seqbin && return !_is_xcsp_integer(arguments.number) ||
        _constraint_needs_domains(arguments.hard.compiled) || _constraint_needs_domains(arguments.soft.compiled)
    constraint.semantic === :clause && return true
    constraint.semantic === :sum_costs && return true
    constraint.semantic in _LOGICAL_CONSTRAINTS && return any(_constraint_needs_domains, arguments.children)
    return false
end
_constraint_needs_domains(::AbstractConstraint) = false

"""
    satisfies_slide(constraint, assignment; domains=nothing)

Apply a compiled slide template to every window. Multiple lists advance
together according to their offsets. Circular lists wrap independently at
their own bounds. Pass domains for templates that depend on declared domains.
"""
function satisfies_slide(constraint::CoreConstraint, assignment; domains = nothing)
    arguments = constraint.arguments
    constraint.semantic === :slide && !hasproperty(arguments, :element) &&
        all(name -> name in ("id", "class"), keys(constraint.attributes)) ||
        throw(ArgumentError("expected a typed XCSP3 slide constraint"))
    _validate_slide_arguments(arguments)
    prepared = _prepare_verifiable_constraint(constraint)
    _validate_constraint_domains(prepared, domains)
    return _satisfies_slide(prepared.arguments, assignment, domains)
end

function _satisfies_slide(arguments, assignment, domains)
    valid = true
    if length(arguments.lists) == 1 && length(arguments.parameters) <= 8 &&
            !hasproperty(arguments, :prepared_windows)
        list = only(arguments.lists)
        for step in 0:_slide_window_count(arguments)-1
            # The first list determines the window count, so start fits Int.
            names = _SlideNames(arguments.parameters, list, step * only(arguments.offsets))
            local_domains = isnothing(domains) ? nothing : _SlideLookup(domains, names)
            valid &= _verify_core_constraint(arguments.compiled, _SlideLookup(assignment, names), local_domains)
        end
        return valid
    end
    return _satisfies_general_slide(arguments, assignment, domains)
end

function _satisfies_general_slide(arguments, assignment, domains)
    valid = true
    _compiled_slide_windows(arguments) do names, template
        local_domains = isnothing(domains) ? nothing : _SlideLookup(domains, names)
        valid &= _verify_core_constraint(template, _SlideLookup(assignment, names), local_domains)
    end
    return valid
end

@testitem "XCSP3 slide windows and templates" tags=[:constraints, :slide, :core] begin
    using XCSP3

    decode(body) = only(parse_core_constraints("<constraints>$body</constraints>"))
    linear = decode("""
    <slide><list offset="2">a b c d e</list><intension>lt(%0,%1)</intension></slide>
    """)
    circular = decode("""
    <slide circular="true"><list offset="2">a b c d e</list><intension>lt(%0,%1)</intension></slide>
    """)
    table = decode("""
    <slide circular="true"><list>a b c d</list>
      <extension><list>%0 %1</list><supports>(0,1)(1,0)</supports></extension>
    </slide>
    """)
    multi = decode("""
    <slide><list offset="2" collect="2">a b c d</list><list>j k</list>
      <intension>eq(add(%0,%1),%2)</intension>
    </slide>
    """)
    reused_name = decode("""
    <slide><list>a b c</list><intension>eq(add(%0,%1),xcspSlideParameter0)</intension></slide>
    """)
    multiple_circular = decode("""
    <slide circular="true"><list>a b c</list><list>j k</list>
      <intension>eq(%0,%1)</intension>
    </slide>
    """)
    for slide in (linear, circular, table, multi, reused_name, multiple_circular)
        @test validate_core_constraint(slide)
        xml = write_core_constraints([slide])
        @test write_core_constraints(parse_core_constraints(xml)) == xml
    end
    values = Dict("a"=>0,"b"=>1,"c"=>0,"d"=>1)
    for candidate in (linear, circular, table)
        args = XCSP3._prepare_verifiable_constraint(candidate).arguments
        for word in Iterators.product(ntuple(_ -> -1:1, 5)...)
            assignment = Dict(zip(["a","b","c","d","e"], word))
            @test XCSP3._satisfies_slide(args, assignment, nothing) ==
                XCSP3._satisfies_general_slide(args, assignment, nothing)
        end
    end
    @test satisfies_slide(linear, values)
    @test satisfies_slide(circular, merge(values, Dict("e"=>-1)))
    @test !satisfies_slide(circular, merge(values, Dict("e"=>0)))
    @test_throws KeyError satisfies_slide(circular, values)
    for bits in Iterators.product(ntuple(_ -> 0:1, 4)...)
        observed = Dict(zip(["a","b","c","d"], bits))
        @test satisfies_slide(table, observed) == all(bits[i] != bits[mod1(i+1,4)] for i in 1:4)
    end
    @test satisfies_slide(multi, merge(values, Dict("j"=>1,"k"=>1)))
    @test !satisfies_slide(multi, merge(values, Dict("j"=>1,"k"=>2)))
    @test satisfies_slide(reused_name, merge(values, Dict("xcspSlideParameter0"=>1)))
    @test satisfies_slide(multiple_circular, merge(values, Dict("j"=>0,"k"=>1)))
    @test !satisfies_slide(multiple_circular, merge(values, Dict("j"=>1,"k"=>1)))

    @test_throws ArgumentError decode("<slide><list>a b</list><intension>eq(%0,%2)</intension></slide>")
    @test_throws ArgumentError decode("<slide><list offset=\"0\">a b</list><intension>eq(%0,%1)</intension></slide>")
    @test_throws DimensionMismatch decode("<slide><list>a b</list><list>c</list><intension>eq(%0,%1)</intension></slide>")
    @test_throws DimensionMismatch decode("<slide><list collect=\"2\">a b</list><list>c d</list><intension>eq(%0,%1)</intension></slide>")
    @test_throws ArgumentError decode("<slide><list>a b</list><slide><list>%0 %1</list></slide></slide>")

    no_windows = decode("<slide><list>a b</list><intension>eq(%0,%1,%2)</intension></slide>")
    @test satisfies_slide(no_windows, Dict{String,Int}())

    model = parse_instance("""
    <instance format="XCSP3" type="COP">
      <variables><array id="x" size="[3]">0..2</array></variables>
      <constraints><slide><list>x[]</list><intension>lt(%0,%1)</intension></slide></constraints>
      <objectives><minimize type="sum">x[]</minimize></objectives>
    </instance>
    """)
    names = ["x[0]","x[1]","x[2]"]
    goal = IntegerSolution(:optimum, names, [0,1,2]; cost=3)
    @test verify_solution(model, goal; optimality_budget=27, time_limit_sec = 60.0).optimality === :proven
    @test !verify_solution(model, IntegerSolution(:solution, names, [0,0,2]; cost=2)).feasible

    predecessor = parse_instance("""
    <instance format="XCSP3" type="CSP">
      <variables><array id="x" size="[3]">0..2</array></variables>
      <constraints><slide><list>x[]</list><precedence><list>%0 %1</list></precedence></slide></constraints>
    </instance>
    """)
    @test verify_solution(predecessor, IntegerSolution(:solution,names,[0,0,1])).feasible
    @test !verify_solution(predecessor, IntegerSolution(:solution,names,[0,1,2])).feasible
end
