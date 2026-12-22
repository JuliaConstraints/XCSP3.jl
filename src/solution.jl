const _InstantiationValue = Union{Nothing,Int,BigInt}

function _validate_instantiation_shape(list, values)
    length(list) == length(values) ||
        throw(DimensionMismatch("instantiation requires one value per variable"))
    !isempty(list) && all(_is_scalar_reference, list) ||
        throw(ArgumentError("instantiation requires at least one scalar variable reference"))
    allunique(list) || throw(ArgumentError("instantiation contains duplicate variables"))
    return nothing
end

function _validate_instantiation(list, values; wildcards)
    _validate_instantiation_shape(list, values)
    all(value -> _is_xcsp_integer(value) || (wildcards && isnothing(value)), values) ||
        throw(ArgumentError("instantiation values must be integers or allowed wildcards"))
    return nothing
end

function _instantiation_xml_children(node)
    children = EzXML.elements(node)
    EzXML.nodename.(children) == ["list", "values"] &&
        all(child -> !EzXML.haselement(child) && iszero(EzXML.countattributes(child)), children) &&
        isempty(_direct_text(node)) || return nothing
    return children
end

_read_instantiation_values(text, scope_length) =
    _read_instantiation_values(_parse_integer_literal, _InstantiationValue, text, scope_length)

function _read_instantiation_values(parse_value, ::Type{T}, text, scope_length) where {T}
    values = T[]
    sizehint!(values, scope_length)
    for token in split(text)
        repeated = match(r"\A([+-]?[0-9]+(?:[./][0-9]+)?)x([0-9]+)\z", token)
        if isnothing(repeated)
            length(values) < scope_length ||
                throw(DimensionMismatch("instantiation contains too many values"))
            push!(values, token == "*" ? nothing : parse_value(token))
        else
            count = tryparse(Int, repeated.captures[2]::AbstractString)
            !isnothing(count) && 0 < count <= scope_length - length(values) ||
                throw(DimensionMismatch("invalid instantiation repetition count"))
            value = parse_value(repeated.captures[1]::AbstractString)
            append!(values, Iterators.repeated(value, count::Int))
        end
    end
    return values
end

function _parse_instantiation_constraint(node, arrays, attributes)
    untyped() = (element = _core_element(node),)
    all(name -> name in ("id", "class", "type", "cost"), keys(attributes)) || return untyped()
    children = _instantiation_xml_children(node)
    isnothing(children) && return untyped()
    list = _parsed_scalar_list(EzXML.nodecontent(children[1]), arrays)
    isnothing(list) && return untyped()
    text = EzXML.nodecontent(children[2])
    # Symbolic and other non-integer instantiations remain available as XML trees.
    occursin(r"(?:^|\s)[A-Za-z][A-Za-z_0-9]*(?:\s|$)|[{}\[\]]", text) && return untyped()
    occursin(r"[0-9][./][0-9]", text) && return untyped()
    values = _read_instantiation_values(text, length(list))
    return (; list, values)
end

function _write_instantiation!(io, list, values)
    _write_child!(io, "list", _token_list(list))
    _write_child!(io, "values", join((isnothing(value) ? "*" : string(value) for value in values), ' '))
    return nothing
end

"""
    IntegerSolution(kind, list, values; cost=nothing)

An XCSP3 integer result with ordered variable names, exact values, and an optional
integer objective cost. Use `:solution` or `:optimum` for `kind` and `nothing` for
a wildcard on a useless variable. An optimum requires a reported cost.
"""
struct IntegerSolution
    kind::Symbol
    list::Vector{String}
    values::Vector{_InstantiationValue}
    cost::Union{Nothing,Int,BigInt}

    function IntegerSolution(kind::Symbol, list, values; cost = nothing)
        _validate_instantiation(list, values; wildcards = true)
        isnothing(cost) || _is_xcsp_integer(cost) ||
            throw(ArgumentError("XCSP3 solution cost must be an integer"))
        kind in (:solution, :optimum) || throw(ArgumentError("unknown XCSP3 solution type"))
        kind === :optimum && isnothing(cost) &&
            throw(ArgumentError("an XCSP3 optimum requires a cost"))
        exact(value) = isnothing(value) || value isa Int ? value : BigInt(value)
        return new(kind, String[name for name in list],
            _InstantiationValue[exact(value) for value in values], exact(cost))
    end
end

Base.:(==)(left::IntegerSolution, right::IntegerSolution) =
    left.kind === right.kind && left.list == right.list &&
    left.values == right.values && left.cost == right.cost

function _solution_array_layouts(instance)
    layouts = Dict{String,NamedTuple{(:dimensions,:starts),Tuple{Vector{Int},Vector{Int}}}}()
    isnothing(instance) && return layouts
    for variable in instance.variables
        if variable isa VariableArray
            layouts[variable.id] = (dimensions = variable.size, starts = zeros(Int, length(variable.size)))
        elseif variable isa GenericVariable && variable.element.tag == "array" &&
                haskey(variable.element.attributes, "size")
            attributes = variable.element.attributes
            dimensions = _parse_array_size(attributes["size"])
            start = parse(Int, get(attributes, "startIndex", "0"))
            layouts[variable.id] = (dimensions = dimensions, starts = fill(start, length(dimensions)))
        end
    end
    if !isnothing(instance.annotations)
        source = get(instance.annotations, "source", nothing)
        if source isa CoreElement
            for container in source.children
                container.tag == "variables" || continue
                for declaration in container.children
                    declaration.tag == "array" || continue
                    id = declaration.attributes["id"]
                    haskey(layouts, id) || continue
                    start = parse(Int, get(declaration.attributes, "startIndex", "0"))
                    fill!(layouts[id].starts, start)
                end
            end
        end
    end
    return layouts
end

function _solution_selector_ranges(selector, array_id, layout)
    reference = match(r"\A([^\[]+)((?:\[[^\]]*\])+)\z", selector)
    isnothing(reference) && throw(ArgumentError("invalid domain selector $selector for array $array_id"))
    reference.captures[1] == array_id ||
        throw(ArgumentError("invalid domain selector $selector for array $array_id"))
    dimensions = collect(eachmatch(r"\[([^\]]*)\]", reference.captures[2]::AbstractString))
    length(dimensions) == length(layout.dimensions) ||
        throw(ArgumentError("wrong rank in domain selector $selector"))
    ranges = UnitRange{Int}[]
    for (part, size, start) in zip(dimensions, layout.dimensions, layout.starts)
        range = _selector_range(part.captures[1]::AbstractString, size, start)
        isnothing(range) && throw(ArgumentError("domain selector $selector lies outside array $array_id"))
        push!(ranges, range::UnitRange{Int})
    end
    return ranges
end

struct _SolutionArrayDomains{D}
    rules::Vector{Tuple{Vector{UnitRange{Int}},D}}
    default::Union{D,Nothing}
end

_solution_array_domains(array::VariableArray, layout) =
    _solution_array_domains(array.id, array.domains, array.default_domain, layout)

function _solution_array_domains(id, domains::AbstractDict{String,D}, default, layout) where {D}
    rules = Tuple{Vector{UnitRange{Int}},D}[]
    for (selectors, domain) in domains
        if strip(selectors) == "others"
            default = domain
            continue
        end
        for selector in split(selectors)
            push!(rules, (_solution_selector_ranges(selector, id, layout), domain))
        end
    end
    return _SolutionArrayDomains(rules, default)
end

function _solution_cell_domain(domains::_SolutionArrayDomains, indices, array_id)
    matched = nothing
    for (ranges, domain) in domains.rules
        all(index in range for (index, range) in zip(indices, ranges)) || continue
        isnothing(matched) || throw(ArgumentError("overlapping domain selectors in array $array_id"))
        matched = domain
    end
    return isnothing(matched) ? domains.default : matched
end

_solution_domain_contains(domain, value) =
    any(entry -> _matches_table_entry(entry, value), domain)

const _IntegerEndpoint = Union{Nothing,DomainInteger}

struct _UnboundedSolutionDomain
    intervals::Vector{Tuple{_IntegerEndpoint,_IntegerEndpoint}}
end

const _IntegerWitnessDomain = Union{Domain,_UnboundedSolutionDomain}

_solution_domain_contains(domain::_UnboundedSolutionDomain, value) =
    any(interval -> _in_open_integer_interval(value, interval), domain.intervals)

function _solution_integer_domain(element)
    isempty(element.children) || throw(ArgumentError("invalid XCSP3 integer domain contents"))
    text = element.text
    if !occursin("infinity", text)
        domain = _parse_domain(text)
        _validate_search_domain(domain; allow_empty = true)
        return domain
    end
    intervals = Tuple{_IntegerEndpoint,_IntegerEndpoint}[]
    for token in split(text)
        interval = _open_integer_interval(token)
        if isnothing(interval)
            value = _parse_integer_literal(token)
            interval = (value, value)
        end
        lower, upper = interval
        _valid_open_integer_interval(interval) ||
            throw(ArgumentError("decreasing XCSP3 integer interval $token"))
        if !isempty(intervals)
            previous_upper = last(intervals)[2]
            !isnothing(previous_upper) && !isnothing(lower) && previous_upper < lower ||
                throw(ArgumentError("XCSP3 integer domain entries must increase without overlap"))
        end
        push!(intervals, (lower, upper))
    end
    return _UnboundedSolutionDomain(intervals)
end

function _solution_array_domains(variable::GenericVariable, layout)
    parse_domain(element, _) = _solution_integer_domain(element)
    domain_size(domain::Domain) = length(domain)
    domain_size(domain::_UnboundedSolutionDomain) = length(domain.intervals)
    return _bounded_array_domains(parse_domain, domain_size, _IntegerWitnessDomain,
        variable.element, variable.id, layout, typemax(Int))
end

_is_integer_alias(variable) = variable isa GenericVariable && variable.kind === :integer &&
    haskey(variable.element.attributes, "as")

_is_concrete_generic_integer(variable, tag) = variable isa GenericVariable &&
    variable.kind === :integer && variable.element.tag == tag && !_is_integer_alias(variable)

function _alias_source_declarations(instance)
    any(_is_integer_alias, instance.variables) || return Dict{String,CoreElement}()
    source = _instance_metadata(instance, "source")
    return _source_variable_declarations(_instance_section(source, "variables"))
end

function _solution_domain_source(variable, variables, position, declarations)
    _is_integer_alias(variable) || return variable
    element = variable.element
    get(element.attributes, "id", nothing) == variable.id ||
        throw(ArgumentError("domain alias id disagrees with its declaration"))
    alias = element.attributes["as"]
    isempty(element.text) && isempty(element.children) ||
        throw(ArgumentError("domain alias $(variable.id) cannot declare its own content"))
    declaration_entry = get(variables, alias, nothing)
    isnothing(declaration_entry) &&
        throw(ArgumentError("domain alias $(variable.id) requires an earlier matching integer declaration"))
    target, target_position = declaration_entry
    same_kind = element.tag == "var" ? target isa IntegerVariable :
                element.tag == "array" && target isa VariableArray
    same_kind |= _is_concrete_generic_integer(target, element.tag)
    same_kind && target_position < position ||
        throw(ArgumentError("domain alias $(variable.id) requires an earlier matching integer declaration"))
    declaration = get(declarations, target.id, nothing)
    if !isnothing(declaration) && _has_nested_declaration_id(declaration)
        throw(ArgumentError("domain alias $(variable.id) targets a declaration containing an id"))
    end
    return target
end

function _validate_solution_scope(solution, instance, layouts, assessed_domains)
    variables = Dict(variable.id => (variable, position) for (position, variable) in enumerate(instance.variables))
    declarations = _alias_source_declarations(instance)
    array_domains = Dict{String,_SolutionArrayDomains}()
    for (reference, value) in zip(solution.list, solution.values)
        variable, domain = _solution_reference_domain(reference, variables, layouts, declarations, array_domains)
        if variable isa GenericVariable && variable.kind !== :integer && !isnothing(value)
            throw(ArgumentError("solution variable $reference is outside the integer profile"))
        end
        isnothing(value) && continue
        isnothing(domain) && throw(ArgumentError("no supported integer domain for $reference"))
        _solution_domain_contains(domain, value) ||
            throw(ArgumentError("solution value $value lies outside the domain of $reference"))
        isnothing(assessed_domains) || (assessed_domains[reference] = domain)
    end
    return nothing
end

function _solution_reference_domain(reference::AbstractString, variables, layouts, declarations, array_domains)
    id = first(split(reference, '['; limit = 2))
    variable, position = get(variables, id, (nothing, 0))
    isnothing(variable) && throw(ArgumentError("unknown solution variable $reference"))
    declaration = _solution_domain_source(variable, variables, position, declarations)
    domain = nothing
    if haskey(layouts, id)
        layout = layouts[id]
        indices = [_parse_integer_literal(matched.match) for matched in eachmatch(r"(?<=\[)[0-9]+(?=\])", reference)]
        length(indices) == length(layout.dimensions) &&
            all((big(start) <= i < big(start) + dimension for
                 (i, start, dimension) in zip(indices, layout.starts, layout.dimensions))) ||
            throw(ArgumentError("solution index outside declared array $reference"))
        if declaration isa VariableArray || _is_concrete_generic_integer(declaration, "array")
            source_layout = layouts[declaration.id]
            layout.dimensions == source_layout.dimensions ||
                throw(ArgumentError("domain alias $id has a different shape from $(declaration.id)"))
            source_indices = declaration === variable ? indices :
                indices .- layout.starts .+ source_layout.starts
            domains = get!(array_domains, declaration.id) do
                _solution_array_domains(declaration, source_layout)
            end
            domain = _solution_cell_domain(domains, source_indices, declaration.id)
        end
    else
        reference == id || throw(ArgumentError("solution variable $id is scalar"))
        (declaration isa VariableArray || _is_concrete_generic_integer(declaration, "array")) &&
            throw(ArgumentError("domain alias $id requires a declared array shape"))
        if declaration isa IntegerVariable
            domain = declaration.domain
        elseif _is_concrete_generic_integer(declaration, "var")
            domain = _solution_integer_domain(declaration.element)
        end
    end
    return variable, domain
end

"""
    validate_solution(solution; instance=nothing)

Check result structure and, when given an instance, its CSP/COP/WCSP result kind,
cost presence, variable references and membership in the declared integer domains.
"""
function validate_solution(solution::IntegerSolution; instance::Union{Nothing,Instance} = nothing)
    return _validate_solution(solution, instance, _solution_array_layouts(instance))
end

function _validate_solution(solution, instance, layouts; assessed_domains = nothing)
    _validate_instantiation(solution.list, solution.values; wildcards = true)
    if !isnothing(instance)
        _validate_solution_kind(solution, instance)
        _validate_solution_scope(solution, instance, layouts, assessed_domains)
    end
    return true
end

function _validate_solution_kind(solution, instance)
    if instance.type == "CSP"
        solution.kind === :solution && isnothing(solution.cost) ||
            throw(ArgumentError("CSP requires a solution result without cost"))
    elseif instance.type in ("COP", "WCSP")
        !isnothing(solution.cost) || throw(ArgumentError("$(instance.type) requires a reported cost"))
    end
    return nothing
end

"""
    parse_solution(xml; instance=nothing, huge=false)

Read an XCSP3 `<instantiation>` result. Supply the instance to resolve symbolic,
set, fuzzy and real types or expand compact array references such as `x[]`. Integer
repetitions such as `2x3` are bounded by the expected number of variables.
"""
function parse_solution(xml::AbstractString; instance::Union{Nothing,Instance} = nothing, huge::Bool = false)
    node = EzXML.root(_parse_xml(xml; huge))::EzXML.Node
    EzXML.nodename(node) == "instantiation" ||
        throw(ArgumentError("XCSP3 result must be an <instantiation>"))
    attributes = _attributes(node)
    haskey(attributes, "type") && all(key -> key in ("type", "cost"), keys(attributes)) ||
        throw(ArgumentError("XCSP3 result requires a type and accepts an optional cost"))
    children = _instantiation_xml_children(node)
    isnothing(children) && throw(ArgumentError("XCSP3 result requires <list> followed by <values>"))
    layouts = _solution_array_layouts(instance)
    list = _parsed_scalar_list(EzXML.nodecontent(children[1]), layouts)
    isnothing(list) && throw(ArgumentError("invalid or unresolved solution variable reference"))
    kind = Symbol(attributes["type"])
    text = EzXML.nodecontent(children[2])
    if !isnothing(instance) && instance.type == "FCSP"
        haskey(attributes, "cost") || throw(ArgumentError("FCSP requires a reported degree"))
        solution = FuzzySolution(kind, list, _read_instantiation_values(text, length(list));
            degree = _parse_fuzzy_degree(attributes["cost"]))
        _validate_solution(solution, instance, layouts)
        return solution
    end
    if !isnothing(instance) && _has_real_variables(instance)
        cost = haskey(attributes, "cost") ? _exact_real(attributes["cost"]) : nothing
        return _read_real_solution(kind, list, text, cost, instance)
    end
    cost = haskey(attributes, "cost") ? _parse_integer_literal(attributes["cost"]) : nothing
    if !isnothing(instance) && any(variable -> _is_symbolic_variable(variable) || _is_set_variable(variable),
            instance.variables)
        return _read_discrete_solution(kind, list, text, cost, instance)
    end
    values = _read_instantiation_values(text, length(list))
    solution = IntegerSolution(kind, list, values; cost)
    _validate_solution(solution, instance, layouts)
    return solution
end

"""Write an integer XCSP3 result using explicit variable names and values."""
function write_solution(solution::IntegerSolution)
    validate_solution(solution)
    return _write_integer_solution(solution, solution.cost)
end

function _write_integer_solution(solution, cost)
    io = IOBuffer()
    print(io, "<instantiation type=\"", solution.kind, "\"")
    isnothing(cost) || print(io, " cost=\"", cost, "\"")
    println(io, '>')
    _write_instantiation!(io, solution.list, solution.values)
    println(io, "</instantiation>")
    return String(take!(io))
end

"""Return the assigned integers by name, omitting wildcard entries."""
function solution_assignment(solution::IntegerSolution)
    validate_solution(solution)
    return _integer_solution_assignment(solution)
end

function _integer_solution_assignment(solution)
    return Dict{String,Union{Int,BigInt}}(
        name => value for (name, value) in zip(solution.list, solution.values) if !isnothing(value))
end

"""
    solution_output(instance::Instance, assignment::AbstractDict; max_variables=10000, max_domain_values=100000)

Return ordered `(name, value)` records for the XCSP3 `<output>` annotation,
or `nothing` when that annotation is absent. Expand compact array references
and check selected integer, symbolic, set or graph values against their source
domains. Set and graph records contain independent copies of their values.
"""
function solution_output(instance::Instance, assignment::AbstractDict;
    max_variables::Integer = 10000, max_domain_values::Integer = 100000)
    _instance_metadata(instance, "element") isa CoreElement || return nothing
    element = _variable_annotation(_variable_annotation_elements(instance), "output")
    isnothing(element) && return nothing
    layouts = _solution_array_layouts(instance)
    names = _variable_annotation_scope(element, layouts, "output")
    declarations = _alias_source_declarations(instance)
    variables = Dict(variable.id => (variable, position) for (position, variable) in enumerate(instance.variables))
    array_domains = Dict{String,_SolutionArrayDomains}()
    references = [_solution_reference_domain(name, variables, layouts, declarations, array_domains) for name in names]
    scoped = first.(references)
    symbols = any(_is_symbolic_variable, scoped) ? _symbolic_domains(
        filter(_is_symbolic_variable, instance.variables), layouts, max_variables, max_domain_values).values : nothing
    sets = any(_is_set_variable, scoped) ? _finite_set_domains(
        filter(_is_set_variable, instance.variables), layouts, max_variables, max_domain_values).domains : nothing
    graphs = any(_is_graph_variable, scoped) ? _finite_graph_domains(
        filter(_is_graph_variable, instance.variables), layouts, max_variables, max_domain_values).domains : nothing
    return map(names, references) do name, (variable, domain)
        value = get(assignment, name, nothing)
        valid = if _is_symbolic_variable(variable)
            value isa AbstractString && haskey(symbols, name) && value in symbols[name]
        elseif _is_set_variable(variable)
            haskey(sets, name) && _discrete_value_matches(value, sets[name])
        elseif _is_graph_variable(variable)
            haskey(graphs, name) && _graph_value_matches(value, graphs[name])
        else
            !isnothing(domain) && _is_xcsp_integer(value) && _solution_domain_contains(domain, value)
        end
        valid || throw(ArgumentError("missing or invalid XCSP3 output value for $name"))
        if value isa GraphValue
            value = GraphValue(value.directed, value.nodes, value.edges)
        elseif value isa AbstractSet
            value = copy(value)
        end
        return (; name, value)
    end
end

@testitem "XCSP3 output advice projects an ordered integer view" tags=[:annotations, :solution] begin
    using XCSP3
    wide = big(typemax(Int)) + 2
    source = """
        <instance format="XCSP3" type="CSP"><variables>
          <array id="a" size="[2]" startIndex="2">0..1</array>
          <var id="other">1</var><var id="y">$wide..+infinity</var>
        </variables><constraints/><annotations><variables><output>y a[]</output></variables></annotations>
        </instance>
        """
    model = parse_instance(source)
    full = Dict("a[2]" => 0, "a[3]" => 1, "y" => wide, "other" => 1)
    expected = [(; name = "y", value = wide), (; name = "a[2]", value = 0), (; name = "a[3]", value = 1)]
    for replay in (model, parse_instance(write_instance(model; preserve_structure = false)),
            parse_instance_json(write_instance_json(model)))
        @test solution_output(replay, full) == expected
        @test verify_integer_assignment(replay, full)
    end
    partial = Dict("y" => wide, "a[2]" => 0)
    @test_throws ArgumentError solution_output(model, partial)
    @test_throws ArgumentError solution_output(model, merge(full, Dict("y" => wide-1)))
    @test_throws ArgumentError solution_output(model, merge(Dict{String,Any}(full), Dict("a[2]" => true)))
    @test solution_output(parse_instance(replace(source, "<output>y a[]</output>" => "")), full) === nothing
    invalid = parse_instance(replace(source, "<output>y a[]</output>" => "<output>y y</output>"))
    @test_throws ArgumentError solution_output(invalid, full)
    # Output is independent of the choice of search heuristic.
    malformed = parse_instance(replace(source, "</output>" => "</output><valHeuristic><xyz/></valHeuristic>"))
    @test solution_output(malformed, full) == expected
end

@testitem "XCSP3 constructs mixed ordered output metadata" tags=[:annotations, :solution] begin
    declarations = parse_instance("""
        <instance type="CSP"><variables>
          <var id="i">1</var>
          <var id="s" type="set"><required>2</required><possible>3</possible></var>
          <var id="g" type="directed graph">
            <possible><nodes>a b</nodes><arcs>(a,b)</arcs></possible>
          </var>
        </variables><constraints/></instance>
        """)
    graph = GraphValue(true, ["a", "b"], [("a", "b")])
    output = CoreElement("output", Dict{String,String}(), "g i s", CoreElement[])
    variables = CoreElement("variables", Dict{String,String}(), "", [output])
    section = CoreElement("annotations", Dict{String,String}(), "", [variables])
    model = Instance(; type="CSP", variables=declarations.variables,
        annotations=Dict{String,Any}("element" => section))
    assignment = Dict{String,Any}("g" => graph, "i" => 1, "s" => Set([2, 3]))
    expected = [(; name="g", value=graph), (; name="i", value=1), (; name="s", value=Set([2, 3]))]
    xml = write_instance(model; preserve_structure=false)
    @test occursin("<annotations><variables><output>g i s</output></variables></annotations>", xml)
    for replay in (model, parse_instance(xml), parse_instance_json(write_instance_json(model)))
        @test solution_output(replay, assignment) == expected
        @test_throws ArgumentError solution_output(replay,
            merge(assignment, Dict("g" => GraphValue(true, ["a", "b"], [("b", "a")]))))
    end
end

@testitem "XCSP3 output advice projects typed symbolic and set values" tags=[:annotations, :typed_output] begin
    xml = """
        <instance format="XCSP3" type="CSP">
          <variables>
            <var id="color" type="symbolic">red blue</var><var id="x">0..1</var>
            <array id="source" type="set" size="[2]" startIndex="2">
              <domain for="source[]"><required>1</required><possible>2</possible></domain>
            </array>
            <array id="a" type="set" size="[2]" startIndex="5" as="source"/>
            <var id="tags" type="symbolic set"><possible>red</possible></var>
          </variables>
          <constraints/>
          <annotations><variables><output>color a[] x tags</output></variables></annotations>
        </instance>
        """
    source = parse_instance(xml)
    witness = Dict{String,Any}("color" => "blue", "a[5]" => Set([1]), "a[6]" => Set([1, 2]),
        "x" => 1, "tags" => Set{String}())
    for model in (source, parse_instance(write_instance(source; preserve_structure = false)),
            parse_instance_json(write_instance_json(source)))
        output = solution_output(model, witness)
        @test [record.name for record in output] == ["color", "a[5]", "a[6]", "x", "tags"]
        @test Dict(record.name => record.value for record in output) == witness
        empty!(output[2].value)
        @test witness["a[5]"] == Set([1])
        for (name, value) in (("color", "absent"), ("a[5]", Set([2])), ("a[6]", Set([1, 3])),
                ("x", 2), ("tags", Set(["blue"])), ("tags", Set([1])))
            @test_throws ArgumentError solution_output(model, merge(witness, Dict(name => value)))
        end
        @test_throws ArgumentError solution_output(model, Dict("color" => "blue"))
    end
end

"""
Check the fixed values of an integer `instantiation` constraint. If a solution
was posted directly as a constraint, its wildcard entries impose no equality.
"""
function satisfies_instantiation(constraint::CoreConstraint, assignment)
    arguments = constraint.arguments
    if constraint.semantic !== :instantiation || hasproperty(arguments, :element) ||
            any(name -> !(name in ("id", "class", "type", "cost")), keys(constraint.attributes))
        throw(ArgumentError("expected a typed integer instantiation constraint"))
    end
    validate_core_constraint(constraint)
    return all(isnothing(value) || _assigned_integer(assignment, name) == value
               for (name, value) in zip(arguments.list, arguments.values))
end

@testitem "XCSP3-core constructs fixed and posted integer instantiations" tags=[:solution, :core] begin
    using XCSP3: IntegerVariable

    variables = [IntegerVariable(name, [0, 1]) for name in ("x", "y")]
    list = ["x", "y"]
    fixed = CoreConstraint("fixed", :instantiation, (; list, values=[1, 0]))
    posted = CoreConstraint("posted", :instantiation, (; list, values=[1, nothing]),
        Dict("id" => "posted", "type" => "solution"))
    for (constraint, fragment, allows_other_y) in (
        (fixed, "<values>1 0</values>", false),
        (posted, "<values>1 *</values>", true),
    )
        @test validate_core_constraint(constraint)
        source = Instance(; type="CSP", variables, constraints=[constraint])
        xml = write_instance(source)
        @test occursin(fragment, xml)
        @test occursin("type=\"solution\"", xml) == allows_other_y
        for replay in (parse_instance(xml), parse_instance_json(write_instance_json(source)))
            rule = only(replay.constraints)
            @test rule == constraint
            @test satisfies_instantiation(rule, Dict("x" => 1, "y" => 0))
            @test satisfies_instantiation(rule, Dict("x" => 1, "y" => 1)) == allows_other_y
            @test !satisfies_instantiation(rule, Dict("x" => 0, "y" => 0))
        end
    end
end

@testitem "XCSP3 integer result exchange and instantiation constraints" tags=[:solution, :core] begin
    using XCSP3

    result(kind, scope, values; cost = nothing) =
        "<instantiation type=\"$kind\"" *
        (isnothing(cost) ? "" : " cost=\"$cost\"") *
        "><list>$scope</list><values>$values</values></instantiation>"
    instance = parse_instance("""
    <instance format="XCSP3" type="CSP">
      <variables><array id="x" size="[2][2]">0..9</array><var id="y">0..9</var></variables>
      <constraints>
        <instantiation id="fix"><list>x[0][]</list><values>2x2</values></instantiation>
        <extension><list>x[1][0] y</list><supports>(3,5)</supports></extension>
      </constraints>
    </instance>
    """)
    xml = result("solution", "x[][] y", "2x2 3 * 5")
    solution = parse_solution(xml; instance)
    @test solution.list == ["x[0][0]", "x[0][1]", "x[1][0]", "x[1][1]", "y"]
    @test solution.values == [2, 2, 3, nothing, 5]
    @test parse_solution(result("solution", "x[][] y", "+2x2 +3 * +5"); instance) == solution
    @test validate_solution(solution; instance)
    @test parse_solution(write_solution(solution)) == solution
    @test parse_solution(write_solution(solution); instance) == solution
    assignment = solution_assignment(solution)
    @test !haskey(assignment, "x[1][1]")
    compact = instance.constraints[1]
    @test compact.arguments.list == ["x[0][0]", "x[0][1]"]
    @test compact.arguments.values == [2, 2]
    @test validate_core_constraint(compact)
    @test satisfies_instantiation(compact, assignment)
    @test satisfies_extension(instance.constraints[2], assignment)
    @test !satisfies_instantiation(instance.constraints[1], merge(assignment, Dict("x[0][1]" => 8)))
    @test only(parse_core_constraints(write_core_constraints(instance.constraints[1:1]))) ==
          instance.constraints[1]
    @test parse_core_constraints(write_core_constraints(instance.constraints)) ==
          parse_constraints(write_core_constraints(instance.constraints))

    names = ["x[0][0]", "x[0][1]"]
    list = CoreElement("list", Dict{String,String}(), join(names, ' '), CoreElement[])
    values = CoreElement("values", Dict{String,String}(), "2x2", CoreElement[])
    element = CoreElement("instantiation", Dict("id" => "fix"), "", [list, values])
    authored = CoreConstraint("fix", :instantiation, (; element))
    generated_xml = write_core_constraints([authored])
    @test occursin("<values>2x2</values>", generated_xml)
    generated_fix = only(parse_core_constraints(generated_xml))
    @test generated_fix == compact
    @test satisfies_instantiation(generated_fix, assignment)
    @test !satisfies_instantiation(generated_fix, merge(assignment, Dict(names[2] => 8)))

    embedded = replace(xml, "x[][]" => join(solution.list[1:4], ' '))
    fixed = only(parse_core_constraints("<constraints>$embedded</constraints>"))
    @test fixed.attributes["type"] == "solution"
    @test satisfies_instantiation(fixed, assignment)
    @test only(parse_core_constraints(write_core_constraints([fixed]))) == fixed

    large = big(typemax(Int)) + 70
    cop = parse_instance("""
    <instance format="XCSP3" type="COP"><variables><var id="y">0..$large</var></variables>
      <constraints/><objectives><minimize>y</minimize></objectives>
    </instance>
    """)
    for kind in (:solution, :optimum)
        parsed = parse_solution(result(kind, "y", large; cost = -large); instance = cop)
        generated = IntegerSolution(kind, ("y",), (large,); cost = -large)
        @test generated == parsed
        @test validate_solution(generated; instance=cop)
        @test parse_solution(write_solution(generated); instance = cop) == generated
        @test solution_assignment(parsed)["y"] == large
    end

    @test_throws ArgumentError parse_solution(xml)
    @test_throws ArgumentError parse_solution(result("solution", "missing", 2); instance)
    @test_throws ArgumentError parse_solution(result("solution", "x[2][0]", 2); instance)
    @test_throws ArgumentError parse_solution(result("solution", "x[0..1000000000][0]", 2); instance)
    @test_throws ArgumentError parse_solution(result("solution", "x[0]", 2); instance)
    @test_throws ArgumentError parse_solution(result("solution", "y[0]", 2); instance)
    @test_throws ArgumentError parse_solution(result("solution", "x[0][] x[0][1]", "2x3"); instance)
    @test_throws ArgumentError parse_solution(result("solution", "y y", "2 3"))
    @test_throws ArgumentError parse_solution(result("solution", "y", "3.0"))
    @test_throws ArgumentError parse_solution(result("optimum", "y", 3))
    @test_throws ArgumentError parse_solution(result("unknown", "y", 3))
    @test_throws ArgumentError parse_solution(result("solution", "y", 3; cost = 42); instance)
    @test_throws ArgumentError parse_solution(result("solution", "y", 3); instance = cop)
    @test_throws DimensionMismatch parse_solution(result("solution", "y", "2x999999999999999999999"))
    @test_throws DimensionMismatch parse_solution(result("solution", "y", "2x2"))
    @test_throws DimensionMismatch parse_solution(result("solution", "y y2", "2"))
    @test_throws DimensionMismatch parse_solution(result("solution", "y", "2x0"))
    @test_throws ArgumentError parse_solution("<instantiation><list>y</list><values>3</values></instantiation>")
    @test_throws ArgumentError parse_solution("<instantiation type=\"solution\"><values>3</values><list>y</list></instantiation>")

    @test_throws ArgumentError parse_core_constraints(
        "<constraints><instantiation><list>y</list><values>*</values></instantiation></constraints>")
    @test_throws ArgumentError parse_core_constraints(
        "<constraints><instantiation><list>y y</list><values>1 2</values></instantiation></constraints>")
    @test_throws ArgumentError satisfies_instantiation(instance.constraints[2], assignment)
    @test_throws ArgumentError satisfies_instantiation(instance.constraints[1],
        Dict("x[0][0]" => 2.0, "x[0][1]" => 2))
    symbolic = only(parse_core_constraints(
        "<constraints><instantiation><list>y</list><values>green</values></instantiation></constraints>"))
    @test occursin("<values>green</values>", write_core_constraints([symbolic]))
    @test_throws ArgumentError satisfies_instantiation(symbolic, Dict("y" => 2))

    for variant in (:integer_csp, :integer_cop_solution, :integer_cop_optimum)
        entry = coverage_entry(:solution, variant)
        @test entry.read_xml && entry.generate && entry.validate && entry.write_xml
        @test entry.verify_assignment
    end
end

@testitem "XCSP3 result validation against finite integer domains" tags=[:solution, :variables, :core] begin
    using XCSP3

    limit = big(typemax(Int)) + 5
    instance = parse_instance("""
    <instance format="XCSP3" type="CSP">
      <variables>
        <var id="s">-$limit -4..-2 0 $limit..$(limit + 2)</var>
        <var id="sCopy" as="s"/>
        <array id="x" size="[2][3]">
          <domain for="x[0][0..1] x[1][2]">1 4..$limit</domain>
          <domain for="others">8 10</domain>
        </array>
        <array id="xCopy" size="[2][3]" as="x"/>
        <array id="partial" size="[3]">
          <domain for="partial[0..1]">2 3</domain>
        </array>
        <array id="shifted" size="[2]" startIndex="9">0..2</array>
      </variables><constraints/>
    </instance>
    """)
    accept(scope, values) =
        validate_solution(IntegerSolution(:solution, scope, values); instance)
    @test accept(["s", "sCopy", "x[0][1]", "x[1][2]", "x[0][2]", "xCopy[1][0]",
                  "xCopy[1][2]", "partial[0]", "partial[2]", "shifted[9]"],
                 [-limit, limit + 2, 1, limit, 8, 10, 4, 3, nothing, 2])
    @test accept(["s", "x[0][1]"], [-3, 4])
    @test_throws ArgumentError accept(["s"], [-1])
    @test_throws ArgumentError accept(["sCopy"], [limit + 3])
    @test_throws ArgumentError accept(["x[0][1]"], [2])
    @test_throws ArgumentError accept(["x[1][0]"], [9])
    @test_throws ArgumentError accept(["xCopy[0][1]"], [2])
    @test_throws ArgumentError accept(["partial[2]"], [3])
    @test_throws ArgumentError accept(["shifted[8]"], [0])

    compact = """
    <instantiation type="solution"><list>xCopy[1][] shifted[]</list>
      <values>8 10 4 1x2</values></instantiation>
    """
    @test parse_solution(compact; instance).list ==
          ["xCopy[1][0]", "xCopy[1][1]", "xCopy[1][2]", "shifted[9]", "shifted[10]"]
    @test_throws ArgumentError parse_solution(replace(compact, "8 10 4" => "8 9 4"); instance)

    @test XCSP3.IntegerVariable("big", [limit]).domain == [limit]
    @test XCSP3.VariableArray("big", [2], Dict("big[1]" => [(limit, limit + 1)]), [limit]).default_domain ==
          [limit]
end

@testitem "XCSP3 solution selectors keep explicit match and rank invariants" tags=[:solution, :annotations] begin
    using XCSP3

    @testset "selector ranges resolve against the declared layout" begin
        layout = (dimensions = [3, 2], starts = [4, 0])
        @test XCSP3._solution_selector_ranges("v[4..5][0..1]", "v", layout) == [4:5, 0:1]
        @test XCSP3._solution_selector_ranges("v[6][1]", "v", layout) == [6:6, 1:1]
        @test XCSP3._solution_selector_ranges("v[][]", "v", layout) == [4:6, 0:1]
        @test_throws ArgumentError XCSP3._solution_selector_ranges("v", "v", layout)
        @test_throws ArgumentError XCSP3._solution_selector_ranges("w[4][0]", "v", layout)
        @test_throws ArgumentError XCSP3._solution_selector_ranges("v[4]", "v", layout)
        @test_throws ArgumentError XCSP3._solution_selector_ranges("v[4][0][1]", "v", layout)
        @test_throws ArgumentError XCSP3._solution_selector_ranges("v[7][0]", "v", layout)
        @test_throws ArgumentError XCSP3._solution_selector_ranges("v[4][2]", "v", layout)
        @test_throws ArgumentError XCSP3._solution_selector_ranges("v[3][0]", "v", layout)
    end

    @testset "array domain selectors validate solutions end to end" begin
        source = """
        <instance format="XCSP3" type="CSP">
          <variables>
            <array id="v" size="[3]" startIndex="4">
              <domain for="v[4..5]">0..2</domain>
              <domain for="others">8</domain>
            </array>
          </variables>
          <constraints/>
        </instance>
        """
        instance = parse_instance(source)
        @test validate_solution(IntegerSolution(:solution, ["v[4]", "v[5]", "v[6]"], [0, 2, 8]); instance)
        @test_throws ArgumentError validate_solution(IntegerSolution(:solution, ["v[4]"], [7]); instance)
        @test_throws ArgumentError validate_solution(IntegerSolution(:solution, ["v[6]"], [0]); instance)
        outside = parse_instance(replace(source, "v[4..5]" => "v[9]"))
        @test_throws ArgumentError validate_solution(IntegerSolution(:solution, ["v[4]"], [0]); instance = outside)
    end

    @testset "variable annotations resolve array selectors end to end" begin
        source = """
        <instance format="XCSP3" type="CSP">
          <variables>
            <array id="v" size="[3]" startIndex="4">
              <domain for="v[4..5]">0..2</domain>
              <domain for="others">8</domain>
            </array>
          </variables>
          <constraints/>
          <annotations><decision>v[4..5] v[6]</decision></annotations>
        </instance>
        """
        instance = parse_instance(source)
        @test variable_annotations(instance).decision == ["v[4]", "v[5]", "v[6]"]
        outside = parse_instance(replace(source, "v[4..5] v[6]" => "v[9]"))
        @test_throws ArgumentError variable_annotations(outside)
    end
end
