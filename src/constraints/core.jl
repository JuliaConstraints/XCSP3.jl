"""Lossless semantic carrier for the first XCSP3-core global-constraint slice."""
struct CoreConstraint{A <: NamedTuple} <: AbstractConstraint
    id::Union{Nothing, String}
    semantic::Symbol
    arguments::A
    attributes::Dict{String, String}
end


function CoreConstraint(id, semantic::Symbol, arguments::NamedTuple{names}) where {names}
    identifier = isnothing(id) ? nothing : String(id)
    attributes = isnothing(identifier) ? Dict{String,String}() : Dict("id" => identifier)
    if semantic === :extension && :hybrid in names
        level = getfield(arguments, :hybrid)
        level isa Int && 1 <= level <= length(_HYBRID_TYPES) ||
            throw(ArgumentError("invalid hybrid table level"))
        attributes["type"] = _HYBRID_TYPES[level]
    elseif semantic in _COUNTED_SUCCESSOR_CONSTRAINTS &&
            :count_loops in names && getfield(arguments, :count_loops) === false
        attributes["countLoops"] = "false"
    end
    return CoreConstraint(identifier, semantic, arguments, attributes)
end

"""Structure-preserving XML subtree for forms without a dedicated Julia carrier."""
struct CoreElement
    tag::String
    attributes::Dict{String, String}
    text::String
    children::Vector{CoreElement}
end

Base.:(==)(left::CoreElement, right::CoreElement) =
    left.tag == right.tag && left.attributes == right.attributes &&
    left.text == right.text && left.children == right.children
Base.hash(e::CoreElement, h::UInt) = hash((e.tag, e.attributes, e.text, e.children), h)

_constraint_fields(c::CoreConstraint) = (c.id, c.semantic, c.arguments, c.attributes)
Base.hash(c::CoreConstraint, h::UInt) = hash(_constraint_fields(c), h)
Base.isequal(a::CoreConstraint, b::CoreConstraint) = isequal(_constraint_fields(a), _constraint_fields(b))

Base.:(==)(left::CoreConstraint, right::CoreConstraint) =
    left.id == right.id && left.semantic == right.semantic &&
    left.arguments == right.arguments && left.attributes == right.attributes

semantic_id(constraint::CoreConstraint) = constraint.semantic

const CORE_TAG_TO_SEMANTIC = Dict(
    "intension" => :intension,
    "extension" => :extension,
    "regular" => :regular,
    "grammar" => :grammar,
    "mdd" => :mdd,
    "allDifferent" => :all_different,
    "allIncomparable" => :all_incomparable,
    "adhoc" => :adhoc,
    "allEqual" => :all_equal,
    "allDistant" => :all_distant,
    "ordered" => :ordered,
    "lex" => :lex,
    "precedence" => :precedence,
    "sum" => :sum,
    "count" => :count,
    "nValues" => :nvalues,
    "cardinality" => :cardinality,
    "balance" => :balance,
    "spread" => :spread,
    "deviation" => :deviation,
    "sumCosts" => :sum_costs,
    "minimum" => :minimum,
    "maximum" => :maximum,
    "minimumArg" => :minimum_arg,
    "maximumArg" => :maximum_arg,
    "element" => :element,
    "channel" => :channel,
    "permutation" => :permutation,
    "flow" => :flow,
    "stretch" => :stretch,
    "noOverlap" => :no_overlap,
    "cumulative" => :cumulative,
    "binPacking" => :bin_packing,
    "knapsack" => :knapsack,
    "instantiation" => :instantiation,
    "slide" => :slide,
    "seqbin" => :seqbin,
    "sequence" => :sequence,
    "circuit" => :circuit,
    "path" => :path,
    "tree" => :tree,
    "nCircuits" => :n_circuits,
    "nPaths" => :n_paths,
    "nTrees" => :n_trees,
    "clause" => :clause,
    "and" => :and,
    "or" => :or,
    "not" => :not,
    "xor" => :xor,
    "iff" => :iff,
    "ifThen" => :if_then,
    "ifThenElse" => :if_then_else,
)
const CORE_SEMANTIC_TO_TAG = Dict(value => key for (key, value) in CORE_TAG_TO_SEMANTIC)

function _child_text(node::EzXML.Node, name::AbstractString; required = true)
    for child in EzXML.eachelement(node)
        EzXML.nodename(child) == name && return strip(EzXML.nodecontent(child))
    end
    required && throw(ArgumentError("<$(EzXML.nodename(node))> requires a <$name> child"))
    return nothing
end

_tokens(text::AbstractString) = split(strip(text))
_contains_compact_reference(value) = occursin("[]", string(value))
_contains_compact_reference(::Int) = false
_contains_compact_reference(value::Tuple) = any(_contains_compact_reference, value)
_has_compact_reference(values) = any(_contains_compact_reference, values)
_is_scalar_reference(text) =
    text isa AbstractString && occursin(r"\A[A-Za-z][A-Za-z_0-9]*(?:\[[0-9]+\])*\z", text)

function _parsed_scalar_list(text::AbstractString, arrays)
    tokens = split(text)
    all(_is_scalar_reference, tokens) && return String[t for t in tokens]
    expanded = _expanded_tokens(text, arrays)
    return all(_is_scalar_reference, expanded) ? expanded : nothing
end

function _tryparse_exact_integer(text)
    value = tryparse(Int, text)
    return isnothing(value) ? tryparse(BigInt, text) : value
end

function _parse_integer_literal(text)
    stripped = strip(text)
    occursin(r"\A[+-]?[0-9]+\z", stripped) ||
        throw(ArgumentError("invalid XCSP3 integer literal: $stripped"))
    return something(_tryparse_exact_integer(stripped))
end

_is_xcsp_integer(value) = value isa Integer && !(value isa Bool)

function _assigned_integer(assignment, variable)
    value = assignment[variable]
    value isa Integer || throw(ArgumentError("assignment for $variable must be an integer"))
    return value
end

function _direct_text(node::EzXML.Node)
    runs = String[]
    buffer = IOBuffer()
    for child in EzXML.eachnode(node)
        if EzXML.istext(child) || EzXML.iscdata(child)
            print(buffer, EzXML.nodecontent(child))
        elseif EzXML.iselement(child)
            run = strip(String(take!(buffer)))
            isempty(run) || push!(runs, run)
        end
    end
    run = strip(String(take!(buffer)))
    isempty(run) || push!(runs, run)
    return join(runs, ' ')
end

function _attributes(node::EzXML.Node)
    attributes = Dict{String, String}()
    for attribute in EzXML.eachattribute(node)
        attributes[EzXML.nodename(attribute)] = EzXML.nodecontent(attribute)
    end
    return attributes
end

function _core_element(node::EzXML.Node)
    return CoreElement(
        EzXML.nodename(node),
        _attributes(node),
        _direct_text(node),
        CoreElement[_core_element(child) for child in EzXML.eachelement(node)],
    )
end

function _list_text(node::EzXML.Node)
    list = _child_text(node, "list"; required = false)
    isnothing(list) || return list
    isempty(collect(EzXML.eachelement(node))) || return nothing
    text = _direct_text(node)
    return isempty(text) ? nothing : text
end

function _token(text::AbstractString)
    integer = _tryparse_exact_integer(text)
    !isnothing(integer) && return integer
    float = tryparse(Float64, text)
    !isnothing(float) && return float
    return String(text)
end

function _parse_core_constraint(node::EzXML.Node, arrays = Dict{String, Vector{Int}}())
    tag = EzXML.nodename(node)
    semantic = get(CORE_TAG_TO_SEMANTIC, tag, nothing)
    isnothing(semantic) && throw(ArgumentError("unsupported XCSP3-core element <$tag>"))
    attributes = _attributes(node)
    id = get(attributes, "id", nothing)
    reification = _reification(attributes)
    if get(attributes, "type", nothing) in ("soft", "fuzzy") || haskey(attributes, "threshold")
        return CoreConstraint(id, semantic, (element = _core_element(node),), attributes)
    end
    isnothing(reification) || delete!(attributes, first(reification))
    if semantic in _COMPARISON_CONSTRAINTS
        arguments = _parse_comparison_arguments(node, semantic, arrays)
        if (semantic === :all_distant && hasproperty(arguments, :collections)) ||
            (semantic === :ordered && !hasproperty(arguments, :element))
            pop!(attributes, "case", nothing)
        end
    elseif semantic === :sum
        arguments = _parse_sum_arguments(node, arrays)
    elseif semantic in (:no_overlap, :cumulative)
        arguments = _parse_scheduling_arguments(node, semantic, arrays, attributes)
    elseif semantic === :circuit
        arguments = _parse_circuit_arguments(node, arrays, attributes)
    elseif semantic in _ROOTED_SUCCESSOR_CONSTRAINTS
        arguments = _parse_rooted_successors(node, semantic, arrays)
    elseif semantic in _COUNTED_SUCCESSOR_CONSTRAINTS
        arguments = _parse_counted_successors(node, arrays, attributes)
    elseif semantic === :extension
        arguments = _parse_extension_table(node, arrays, attributes)
    elseif semantic in (:regular, :mdd)
        arguments = _parse_language_constraint(node, semantic, arrays, attributes)
    elseif semantic === :grammar
        arguments = _parse_grammar(node, arrays)
    elseif semantic === :instantiation
        arguments = _parse_instantiation_constraint(node, arrays, attributes)
    elseif semantic === :intension
        arguments = _parse_intension_arguments(node, attributes)
    elseif semantic in _COUNTING_CONSTRAINTS
        arguments = _parse_counting_arguments(node, semantic, arrays, attributes)
    elseif semantic === :sum_costs
        arguments = _parse_sum_costs(node, arrays, attributes)
    elseif semantic in _CONNECTION_CONSTRAINTS
        arguments = _parse_connection_arguments(node, semantic, arrays, attributes)
    elseif semantic in (:channel, :precedence)
        arguments = _parse_relation_arguments(node, semantic, arrays, attributes)
    elseif semantic === :permutation
        arguments = _parse_permutation(node, arrays)
    elseif semantic === :flow
        arguments = _parse_flow(node, arrays)
    elseif semantic in (:bin_packing, :knapsack)
        arguments = _parse_packing_arguments(node, semantic, arrays, attributes)
    elseif semantic === :slide
        arguments = _parse_slide_arguments(node, arrays, attributes)
    elseif semantic === :seqbin
        arguments = _parse_seqbin(node, arrays)
    elseif semantic === :sequence
        arguments = _parse_sequence(node, arrays)
    elseif semantic === :stretch
        arguments = _parse_stretch(node, arrays)
    elseif semantic === :clause
        arguments = _parse_clause(node, arrays)
    elseif semantic === :adhoc
        arguments = _adhoc_arguments(_core_element(node))
    elseif semantic in _LOGICAL_CONSTRAINTS
        arguments = _parse_logical_arguments(node, arrays)
    else
        arguments = (element = _core_element(node),)
    end
    if !isnothing(reification)
        attribute, variable = reification
        attributes[attribute] = variable
    end
    constraint = CoreConstraint(id, semantic, arguments, attributes)
    validate_core_constraint(constraint)
    return constraint
end

function _is_core_argument_shape(node, allowed)
    EzXML.haselement(node) && !isempty(_direct_text(node)) && return false
    seen = Set{String}()
    for child in EzXML.eachelement(node)
        tag = EzXML.nodename(child)
        tag in allowed && !(tag in seen) && !EzXML.haselement(child) &&
            iszero(EzXML.countattributes(child)) || return false
        push!(seen, tag)
    end
    return true
end

function _constraints_node(root::EzXML.Node)
    EzXML.nodename(root) == "constraints" && return root
    for child in EzXML.eachelement(root)
        EzXML.nodename(child) == "constraints" && return child
    end
    throw(ArgumentError("XCSP3 input has no <constraints> element"))
end

"""Parse the supported XCSP3-core constraint slice from a fragment or instance document."""
function parse_core_constraints(xml::AbstractString; huge::Bool = false)
    document, _ = _resolve_document_aliases(_parse_xml(xml; huge), xml; huge)
    root = EzXML.root(document)::EzXML.Node
    container = _constraints_node(root)
    arrays = _array_sizes(root)
    set_names = _set_declaration_names(root)
    constraints = CoreConstraint[]
    for node in EzXML.eachelement(container)
        _collect_core_constraints!(constraints, node, arrays, set_names)
    end
    return constraints
end

function validate_core_constraint(constraint::CoreConstraint)
    _reification(constraint.attributes)
    arguments = constraint.arguments
    if hasproperty(arguments, :element) && haskey(CORE_SEMANTIC_TO_TAG, constraint.semantic)
        return true
    end
    if constraint.semantic === :adhoc
        _validate_adhoc(arguments)
    elseif constraint.semantic in _COMPARISON_CONSTRAINTS
        _validate_comparison_arguments(constraint.semantic, arguments)
    elseif constraint.semantic === :sum
        _validate_sum_arguments(arguments)
    elseif constraint.semantic in (:no_overlap, :cumulative)
        _validate_scheduling_arguments(constraint.semantic, arguments)
    elseif constraint.semantic === :circuit && !hasproperty(arguments, :element)
        _validate_circuit_arguments(arguments)
    elseif constraint.semantic in _ROOTED_SUCCESSOR_CONSTRAINTS
        _validate_rooted_successors(constraint.semantic, arguments)
    elseif constraint.semantic in _COUNTED_SUCCESSOR_CONSTRAINTS
        _validate_counted_successors(arguments)
        if haskey(constraint.attributes, "countLoops")
            parse(Bool, constraint.attributes["countLoops"]) == arguments.count_loops ||
                throw(ArgumentError("countLoops disagrees with the successor graph arguments"))
        end
    elseif constraint.semantic === :extension && !hasproperty(arguments, :element)
        _validate_extension_table(arguments)
        if hasproperty(arguments, :hybrid)
            get(constraint.attributes, "type", "") == _HYBRID_TYPES[arguments.hybrid] ||
                throw(ArgumentError("hybrid table arguments and type attribute must agree"))
        end
    elseif constraint.semantic in (:regular, :mdd) && !hasproperty(arguments, :element)
        _validate_language_constraint(constraint.semantic, arguments)
    elseif constraint.semantic === :grammar && !hasproperty(arguments, :element)
        _validate_grammar(arguments)
    elseif constraint.semantic === :instantiation && !hasproperty(arguments, :element)
        _validate_instantiation(arguments.list, arguments.values;
            wildcards = haskey(constraint.attributes, "type"))
    elseif constraint.semantic === :intension
        _validate_expression(arguments.expression)
    elseif constraint.semantic in _COUNTING_CONSTRAINTS
        _validate_counting_arguments(constraint.semantic, arguments)
    elseif constraint.semantic === :sum_costs
        _validate_sum_costs(arguments)
        if haskey(constraint.attributes, "defaultCost")
            _parse_integer_literal(constraint.attributes["defaultCost"]) == arguments.default ||
                throw(ArgumentError("sumCosts default attribute differs from its cost model"))
        end
    elseif constraint.semantic in _CONNECTION_CONSTRAINTS
        _validate_connection_arguments(constraint.semantic, arguments)
    elseif constraint.semantic in (:channel, :precedence)
        _validate_relation_arguments(constraint.semantic, arguments)
    elseif constraint.semantic === :permutation
        _validate_permutation(arguments)
    elseif constraint.semantic === :flow && !hasproperty(arguments, :element)
        _validate_flow(arguments)
    elseif constraint.semantic in (:bin_packing, :knapsack)
        _validate_packing_arguments(constraint.semantic, arguments)
    elseif constraint.semantic === :slide
        _validate_slide_arguments(arguments)
    elseif constraint.semantic === :seqbin
        _validate_seqbin(arguments)
    elseif constraint.semantic === :sequence
        _validate_sequence(arguments)
    elseif constraint.semantic === :stretch
        _validate_stretch(arguments)
    elseif constraint.semantic === :clause
        _validate_clause(arguments)
    elseif constraint.semantic in _LOGICAL_CONSTRAINTS
        _validate_logical_arguments(constraint.semantic, arguments)
    elseif haskey(CORE_SEMANTIC_TO_TAG, constraint.semantic)
        hasproperty(arguments, :element) ||
            throw(ArgumentError("generic core constraint requires a retained XML element"))
    else
        throw(ArgumentError("unsupported semantic identity $(constraint.semantic)"))
    end
    return true
end

_xml_escape(value) = replace(string(value), '&' => "&amp;", '<' => "&lt;", '>' => "&gt;",
    '\"' => "&quot;", '\'' => "&apos;", '\r' => "&#13;")
_xml_attribute_escape(value) = replace(_xml_escape(value), '\t' => "&#9;", '\n' => "&#10;")
_token_list(values) = join(_xml_escape.(values), ' ')

function _write_element!(io, element::CoreElement)
    print(io, '<', element.tag)
    for (name, value) in sort!(collect(element.attributes); by = first)
        print(io, ' ', name, "=\"", _xml_attribute_escape(value), '\"')
    end
    if isempty(element.text) && isempty(element.children)
        print(io, "/>" )
        return nothing
    end
    print(io, '>')
    isempty(element.text) || print(io, _xml_escape(element.text))
    for child in element.children
        _write_element!(io, child)
    end
    print(io, "</", element.tag, '>')
    return nothing
end

function _element_xml(element::CoreElement)
    io = IOBuffer()
    _write_element!(io, element)
    return String(take!(io))
end

function _write_child!(io, tag, value; id = nothing)
    print(io, "    <", tag)
    isnothing(id) || print(io, " id=\"", _xml_escape(id), '"')
    println(io, '>', value, "</", tag, '>')
end

function _write_core_constraint!(io, constraint::CoreConstraint)
    validate_core_constraint(constraint)
    arguments = constraint.arguments
    if hasproperty(arguments, :element)
        println(io, "  ", _element_xml(arguments.element))
        return nothing
    end
    tag = CORE_SEMANTIC_TO_TAG[constraint.semantic]
    print(io, "  <$tag")
    attributes = copy(constraint.attributes)
    isnothing(constraint.id) || (attributes["id"] = constraint.id)
    if constraint.semantic === :no_overlap && !arguments.zero_ignored
        attributes["zeroIgnored"] = "false"
    end
    if constraint.semantic in _ARG_EXTREMA && arguments.rank !== :any
        attributes["rank"] = String(arguments.rank)
    end
    if constraint.semantic === :slide && arguments.circular
        attributes["circular"] = "true"
    end
    if constraint.semantic === :sum_costs && !isnothing(arguments.default)
        attributes["defaultCost"] = string(arguments.default)
    end
    if constraint.semantic in _COUNTED_SUCCESSOR_CONSTRAINTS && !arguments.count_loops
        attributes["countLoops"] = "false"
    end
    for (name, value) in sort!(collect(attributes); by = first)
        print(io, ' ', name, "=\"", _xml_attribute_escape(value), '\"')
    end
    println(io, '>')
    if constraint.semantic === :adhoc
        _write_adhoc!(io, arguments)
    elseif constraint.semantic in _COMPARISON_CONSTRAINTS
        _write_comparison!(io, constraint.semantic, arguments)
    elseif constraint.semantic === :sum
        _write_sum!(io, arguments)
    elseif constraint.semantic in (:no_overlap, :cumulative)
        _write_scheduling!(io, constraint.semantic, arguments)
    elseif constraint.semantic === :circuit
        list = _token_list(arguments.list)
        if arguments.inline
            println(io, "    ", list)
        else
            index_attribute = iszero(arguments.start_index) ? "" :
                              " startIndex=\"$(arguments.start_index)\""
            println(io, "    <list$index_attribute>$list</list>")
        end
        isnothing(arguments.size) || _write_child!(io, "size", _xml_escape(arguments.size))
    elseif constraint.semantic in _ROOTED_SUCCESSOR_CONSTRAINTS
        _write_rooted_successors!(io, constraint.semantic, arguments)
    elseif constraint.semantic in _COUNTED_SUCCESSOR_CONSTRAINTS
        _write_counted_successors!(io, arguments)
    elseif constraint.semantic === :extension
        _write_extension_table!(io, arguments)
    elseif constraint.semantic in (:regular, :mdd)
        _write_language_constraint!(io, constraint.semantic, arguments)
    elseif constraint.semantic === :grammar
        _write_grammar!(io, arguments)
    elseif constraint.semantic === :instantiation
        _write_instantiation!(io, arguments.list, arguments.values)
    elseif constraint.semantic === :intension
        expression = _xml_escape(_expression_text(arguments.expression))
        if arguments.wrapped
            _write_child!(io, "function", expression)
        else
            println(io, "    ", expression)
        end
    elseif constraint.semantic in _COUNTING_CONSTRAINTS
        _write_counting!(io, constraint.semantic, arguments)
    elseif constraint.semantic === :sum_costs
        _write_sum_costs!(io, arguments)
    elseif constraint.semantic in _CONNECTION_CONSTRAINTS
        _write_connection!(io, constraint.semantic, arguments)
    elseif constraint.semantic in (:channel, :precedence)
        _write_relation!(io, constraint.semantic, arguments)
    elseif constraint.semantic === :permutation
        _write_permutation!(io, arguments)
    elseif constraint.semantic === :flow
        _write_flow!(io, arguments)
    elseif constraint.semantic in (:bin_packing, :knapsack)
        _write_packing!(io, constraint.semantic, arguments)
    elseif constraint.semantic === :slide
        _write_slide!(io, arguments)
    elseif constraint.semantic === :seqbin
        _write_seqbin!(io, arguments)
    elseif constraint.semantic === :sequence
        _write_sequence!(io, arguments)
    elseif constraint.semantic === :stretch
        _write_stretch!(io, arguments)
    elseif constraint.semantic === :clause
        _write_clause!(io, arguments)
    elseif constraint.semantic in _LOGICAL_CONSTRAINTS
        for child in arguments.children
            _write_core_constraint!(io, child)
        end
    end
    println(io, "  </$tag>")
    return nothing
end

"""Serialize supported constraints to a deterministic XCSP3 `<constraints>` fragment."""
function write_core_constraints(constraints)
    io = IOBuffer()
    println(io, "<constraints>")
    foreach(constraint -> _write_core_constraint!(io, constraint), constraints)
    println(io, "</constraints>")
    return String(take!(io))
end

@testitem "XCSP3-core constructs integer sums and relations from Julia declarations" tags=[:constraints, :core] begin
    using XCSP3: IntegerVariable, parse_expression

    scope = ["x", "y"]
    pair = ["u", "v"]
    equate = (operator=:eq, target=0)
    window = (operator=:in, target=(-2, 2))
    function sum_rule(id; list=scope, coeffs=nothing, condition=equate)
        return CoreConstraint(id, :sum, (; list, coeffs, condition))
    end
    function channel(id; other=nothing, value=nothing, inline=false)
        return CoreConstraint(id, :channel,
            (; list=scope, other, value, first_index=0, other_index=0, inline))
    end
    function precedence(id; values=nothing, covered=false, inline=false)
        return CoreConstraint(id, :precedence, (; list=scope, values, covered, inline))
    end
    cases = (
        (sum_rule("unit"), "<condition>(eq,0)</condition>"),
        (sum_rule("variable"; coeffs=pair), "<coeffs>u v</coeffs>"),
        (sum_rule("interval"; condition=window), "<condition>(in,-2..2)</condition>"),
        (sum_rule("view_scope"; list=[parse_expression("abs(x)"), "y"]), "<list>abs(x) y</list>"),
        (sum_rule("view_coefficient"; coeffs=[parse_expression("abs(u)"), "v"]), "<coeffs>abs(u) v</coeffs>"),
        (channel("involution"), "<list>x y</list>"),
        (channel("inline"; inline=true), "\n    x y\n"),
        (channel("inverse"; other=pair), "<list>u v</list>"),
        (channel("partial"; other=["u", "v", "z"]), "<list>u v z</list>"),
        (channel("select"; value="z"), "<value>z</value>"),
        (precedence("explicit"; values=[1, 0]), "<values>1 0</values>"),
        (precedence("covered"; values=[1, 0], covered=true), "<values covered=\"true\">1 0</values>"),
        (precedence("implicit"), "<list>x y</list>"),
        (precedence("inline_precedence"; inline=true), "\n    x y\n"),
    )
    variables = [IntegerVariable(name, [0, 1, 2]) for name in ("x", "y", "u", "v", "z")]
    for (constraint, fragment) in cases
        @test validate_core_constraint(constraint)
        instance = Instance(; type="CSP", variables, constraints=[constraint])
        xml = write_instance(instance)
        @test occursin(fragment, xml)
        @test parse_instance(xml).constraints == [constraint]
        # Appendix D represents an inline channel scope with a list member.
        json_constraint = if constraint.semantic === :channel && constraint.arguments.inline
            CoreConstraint(constraint.id, :channel, merge(constraint.arguments, (; inline=false)))
        else
            constraint
        end
        @test parse_instance_json(write_instance_json(instance)).constraints == [json_constraint]
    end
end

@testitem "XCSP3-core constructs templates, aliases and remaining integer operands" tags=[:constraints, :core] begin
    using XCSP3: IntegerVariable

    node(tag, text=""; attrs=Dict{String,String}(), children=CoreElement[]) =
        CoreElement(tag, attrs, text, children)
    structured(semantic, element) = CoreConstraint(nothing, semantic, (; element))
    variables = [IntegerVariable(name, [0, 1, 2, 3]) for name in ("a", "b", "c", "d")]
    model(constraints) = Instance(; type="CSP", variables, constraints)
    replays(instance, xml) = (parse_instance(xml), parse_instance_json(write_instance_json(instance)))

    @testset "slide windows and templates" begin
        predicate = node("intension", "lt(%0,%1)")
        table = node("extension"; children=[node("list", "%0 %1"), node("supports", "(0,1)(1,0)")])
        for (circular, template, names, expected, rejected) in (
            (false, predicate, "a b c d", Dict("a"=>0, "b"=>1, "c"=>0, "d"=>1),
                Dict("a"=>0, "b"=>1, "c"=>1, "d"=>0)),
            (true, predicate, "a b c", Dict("a"=>1, "b"=>2, "c"=>0),
                Dict("a"=>0, "b"=>2, "c"=>1)),
            (true, table, "a b c d", Dict("a"=>0, "b"=>1, "c"=>0, "d"=>1),
                Dict("a"=>0, "b"=>0, "c"=>1, "d"=>1)),
        )
            offset = template === table ? 1 : 2
            attrs = circular ? Dict("circular"=>"true") : Dict{String,String}()
            scope = node("list", names; attrs=offset == 1 ? Dict{String,String}() : Dict("offset"=>"2"))
            instance = model([structured(:slide, node("slide"; attrs, children=[scope, template]))])
            xml = write_instance(instance)
            @test occursin(circular ? "<slide circular=\"true\">" : "<slide>", xml)
            @test occursin(offset == 1 ? "<list>$names</list>" : "<list offset=\"2\">$names</list>", xml)
            fragment = template === table ? "<supports>(0,1)(1,0)</supports>" : "<intension>lt(%0,%1)</intension>"
            @test occursin(fragment, xml)
            for replay in replays(instance, xml)
                rule = only(replay.constraints)
                @test rule.arguments.circular == circular
                @test rule.arguments.offsets == [offset]
                @test rule.arguments.template.tag == template.tag
                @test satisfies_slide(rule, expected)
                @test !satisfies_slide(rule, rejected)
            end
        end
    end

    @testset "lex lists and matrix" begin
        lists = CoreConstraint("tuples", :lex, (; lists=[["a","b"], ["c","d"]], operator=:lt))
        matrix = CoreConstraint("matrix", :ordered, (; matrix=[("a","b"), ("c","d")], operator=:lt))
        pos = Dict("a"=>0, "b"=>1, "c"=>1, "d"=>2)
        column_only_rejection = Dict("a"=>1, "b"=>0, "c"=>2, "d"=>1)
        for (rule, fragment, rejected) in (
            (lists, "<list>c d</list>", Dict("a"=>2, "b"=>0, "c"=>1, "d"=>2)),
            (matrix, "<matrix>(a,b) (c,d)</matrix>", column_only_rejection),
        )
            instance = model([rule])
            xml = write_instance(instance)
            @test occursin(fragment, xml)
            for replay in replays(instance, xml)
                recovered = only(replay.constraints)
                @test recovered == rule
                @test satisfies_comparison(recovered, pos)
                @test !satisfies_comparison(recovered, rejected)
            end
        end
    end

    @testset "compact coefficients and expression view" begin
        repeated = structured(:sum, node("sum"; children=[
            node("list", "a b"), node("coeffs", "2x2"), node("condition", "(eq,4)")]))
        view = CoreConstraint("view", :sum, (; list=[parse_expression("add(a,1)"), "b"],
            coeffs=nothing, condition=(operator=:eq, target=3)))
        assignment = Dict("a"=>1, "b"=>1)
        for (rule, fragment) in ((repeated, "<coeffs>2x2</coeffs>"), (view, "<list>add(a,1) b</list>"))
            instance = model([rule])
            xml = write_instance(instance)
            @test occursin(fragment, xml)
            for replay in replays(instance, xml)
                recovered = only(replay.constraints)
                @test rule === repeated ? recovered.arguments.coeffs == [2,2] : recovered == rule
                @test satisfies_sum(recovered, assignment)
                @test !satisfies_sum(recovered, merge(assignment, Dict("b"=>2)))
            end
        end
    end

    @testset "table-content alias" begin
        supports = node("supports", "(0,1)(1,0)"; attrs=Dict("id"=>"pairs"))
        conflicts = node("conflicts"; attrs=Dict("as"=>"pairs"))
        instance = model([structured(:extension, node("extension"; children=[node("list", "a b"), supports])),
            structured(:extension, node("extension"; children=[node("list", "c b"), conflicts]))])
        xml = write_instance(instance)
        @test occursin("<conflicts as=\"pairs\"/>", xml)
        for replay in replays(instance, xml)
            support, conflict = replay.constraints
            @test support.arguments.positive && !conflict.arguments.positive
            @test support.arguments.entries == conflict.arguments.entries
            @test verify_integer_assignment(replay, Dict("a"=>1, "b"=>0, "c"=>0, "d"=>0))
            @test !verify_integer_assignment(replay, Dict("a"=>1, "b"=>0, "c"=>1, "d"=>0))
        end
    end
end

@testitem "XCSP3-core semantic round trips" tags=[:constraints, :core, :roundtrip] begin
    import Test: @test, @test_throws
    import XCSP3

    xml = """
    <instance format="XCSP3" type="COP">
      <constraints>
        <allDifferent id="ad"><list>x y z</list><except>0</except></allDifferent>
        <sum id="capacity" class="redundant-constraints" reifiedBy="b"><list>x y z</list><coeffs>2 -1 3</coeffs><condition>(le,12)</condition></sum>
        <noOverlap id="machine"><origins>s0 s1</origins><lengths>2 3</lengths><zeroIgnored>false</zeroIgnored></noOverlap>
        <cumulative id="resource"><origins>s0 s1</origins><lengths>2 3</lengths><heights>1 2</heights><condition>(le,3)</condition></cumulative>
      </constraints>
    </instance>
    """
    parsed = XCSP3.parse_core_constraints(xml)
    @test XCSP3.semantic_id.(parsed) ==
          [:all_different, :sum, :no_overlap, :cumulative]
    @test all(XCSP3.validate_core_constraint, parsed)
    @test XCSP3.parse_core_constraints(XCSP3.write_core_constraints(parsed)) == parsed
    @test parsed[2].arguments.coeffs == [2, -1, 3]
    @test parsed[2].attributes["class"] == "redundant-constraints"
    @test parsed[2].attributes["reifiedBy"] == "b"
    @test parsed[3].arguments.zero_ignored === false

    @test_throws DimensionMismatch XCSP3.parse_core_constraints("""
    <constraints><sum><list>x y</list><coeffs>1</coeffs><condition>(eq,1)</condition></sum></constraints>
    """)
    @test XCSP3.semantic_id(only(XCSP3.parse_core_constraints(
        "<constraints><element><list>x</list></element></constraints>"))) == :element
    @test_throws ArgumentError XCSP3.parse_core_constraints(
        "<constraints><notAConstraint/></constraints>")
end

@testitem "XCSP3-core constructor keys derived attributes on explicit argument names" tags=[:constraints, :core] begin
    using XCSP3

    @testset "extension arguments without hybrid keep no type attribute" begin
        plain = CoreConstraint(nothing, :extension,
            (; list = ["x", "y"], entries = [(1, 2), (3, 4)], positive = true))
        @test !haskey(plain.attributes, "type")
        @test validate_core_constraint(plain)
        @test occursin("<supports>(1,2)(3,4)</supports>", write_core_constraints([plain]))
        through_abstract(id, arguments::NamedTuple) = CoreConstraint(id, :extension, arguments)
        @test through_abstract(nothing,
            (; list = ["x", "y"], entries = [(1, 2), (3, 4)], positive = true)) == plain
    end

    @testset "hybrid level derives and validates the type attribute" begin
        hybrid_args(level) = (; list = ["x", "y"], entries = [(1, 2)], positive = true, hybrid = level)
        for (level, expected) in ((1, "hybrid-1"), (2, "hybrid-2"))
            constraint = CoreConstraint("h$level", :extension, hybrid_args(level))
            @test constraint.attributes["type"] == expected
            @test constraint.attributes["id"] == "h$level"
        end
        for invalid in (0, 3, -1, nothing, "2", 1.0, true)
            @test_throws ArgumentError CoreConstraint("bad", :extension, hybrid_args(invalid))
        end
    end

    @testset "counted successors key countLoops on the argument names" begin
        counted(id, arguments) = CoreConstraint(id, :n_paths, arguments)
        @test counted("a", (; list = ["x"], count_loops = false)).attributes["countLoops"] == "false"
        @test !haskey(counted("b", (; list = ["x"], count_loops = true)).attributes, "countLoops")
        @test !haskey(counted("c", (; list = ["x"])).attributes, "countLoops")
        @test !haskey(CoreConstraint("d", :extension, (; list = ["x"], count_loops = false)).attributes, "countLoops")
        @test !haskey(CoreConstraint("e", :n_paths, (; list = ["x"], hybrid = 2)).attributes, "countLoops")
        @test !haskey(CoreConstraint("f", :n_paths, (; list = ["x"], hybrid = 2)).attributes, "type")
    end
end
