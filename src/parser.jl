const _CORE_CONTAINER_TAGS = Set(("block", "group"))

const XCSP3_SPEC_VERSION = v"3.2"

"""Constraint tags from XCSP3 3.2, with `networkFlow` for older inputs."""
const XCSP3_CONSTRAINT_TAGS = Set((
    "extension", "intension", "regular", "grammar", "mdd",
    "allDifferent", "allEqual", "allDistant", "ordered", "allIncomparable",
    "sum", "count", "nValues", "cardinality", "balance", "spread", "deviation",
    "sumCosts", "sequence", "maximum", "minimum", "element", "channel",
    "maximumArg", "minimumArg",
    "permutation", "precedence", "stretch", "noOverlap", "cumulative",
    "binPacking", "knapsack", "flow", "networkFlow", "circuit", "nCircuits", "path",
    "nPaths", "tree", "nTrees", "clause", "instantiation", "allIntersecting",
    "range", "roots", "partition", "arbo", "nArbos", "nCliques",
    "adhoc", "point", "interval", "region", "dbd",
))

"""Meta-constraint tags from chapter 8 and appendix B of XCSP3 3.2."""
const XCSP3_META_CONSTRAINT_TAGS = Set((
    "slide", "seqbin", "and", "or", "not", "xor", "iff", "ifThen", "ifThenElse",
))

"""Framework identifiers in the complete XCSP3 syntax."""
const XCSP3_FRAMEWORK_TYPES = Set((
    "CSP", "COP", "WCSP", "FCSP", "QCSP", "QCSP+", "QCOP", "QCOP+",
    "SCSP", "SCOP", "QSTR", "TCSP", "NCSP", "NCOP", "DisCSP", "DisWCSP",
))

"""Variable kinds in the complete XCSP3 syntax."""
const XCSP3_VARIABLE_TYPES = Set((
    "integer", "symbolic", "real", "set", "symbolic set", "undirected graph",
    "directed graph", "stochastic", "symbolic stochastic", "point", "interval", "region",
))

is_xcsp3_constraint_tag(tag::AbstractString) =
    tag in XCSP3_CONSTRAINT_TAGS || tag in XCSP3_META_CONSTRAINT_TAGS

"""Structure-preserving carrier for a non-core or not-yet-typed XCSP3 constraint."""
struct GenericConstraint <: AbstractConstraint
    id::Union{Nothing, String}
    tag::String
    semantic::Symbol
    element::CoreElement
end

"""Structure-preserving carrier for a non-integer XCSP3 variable declaration."""
struct GenericVariable <: AbstractVariable
    id::String
    kind::Symbol
    element::CoreElement
end

"""Structure-preserving carrier for an objective not represented by the typed API."""
struct GenericObjective <: AbstractObjective
    id::Union{Nothing, String}
    sense::Symbol
    element::CoreElement
end

semantic_id(constraint::GenericConstraint) = constraint.semantic

function _semantic_name(tag::AbstractString)
    separated = replace(String(tag), r"([a-z0-9])([A-Z])" => s"\1_\2")
    return Symbol(lowercase(replace(separated, '-' => '_', ' ' => '_')))
end

function _top_level_tokens(text::AbstractString)
    tokens = String[]
    buffer = IOBuffer()
    depth = 0
    for character in text
        if isspace(character) && iszero(depth)
            token = String(take!(buffer))
            isempty(token) || push!(tokens, token)
            continue
        end
        write(buffer, character)
        character in ('(', '[', '{') && (depth += 1)
        character in (')', ']', '}') && (depth -= 1)
        depth < 0 && throw(ArgumentError("unbalanced XCSP3 argument list: $text"))
    end
    iszero(depth) || throw(ArgumentError("unbalanced XCSP3 argument list: $text"))
    token = String(take!(buffer))
    isempty(token) || push!(tokens, token)
    return tokens
end

function _selector_range(selector::AbstractString, size::Int, start::Int = 0)
    stop = Base.Checked.checked_add(start, size - 1)
    isempty(selector) && return start:stop
    interval = match(r"^(\d+)\.\.(\d+)$", selector)
    if !isnothing(interval)
        lower = tryparse(Int, interval.captures[1]::AbstractString)
        upper = tryparse(Int, interval.captures[2]::AbstractString)
        if !isnothing(lower) && !isnothing(upper) && start <= lower <= upper <= stop
            return (lower::Int):(upper::Int)
        end
        return nothing
    end
    value = tryparse(Int, selector)
    return !isnothing(value) && start <= value <= stop ? (value:value) : nothing
end

function _expand_compact_reference(token::AbstractString, arrays)
    matched = match(r"^([A-Za-z_][A-Za-z0-9_.-]*)((?:\[[^\]]*\])+)$", token)
    isnothing(matched) && return String[token]
    id = String(something(matched.captures[1]))
    layout = get(arrays, id, nothing)
    isnothing(layout) && return String[token]
    dimensions = layout isa AbstractVector ? layout : layout.dimensions
    starts = layout isa AbstractVector ? zeros(Int, length(dimensions)) : layout.starts
    selectors = [String(something(captures.captures[1])) for
                 captures in eachmatch(r"\[([^\]]*)\]", something(matched.captures[2]))]
    length(selectors) == length(dimensions) || return String[token]
    values = UnitRange{Int}[]
    for (selector, size, start) in zip(selectors, dimensions, starts)
        selected = _selector_range(selector, size, start)
        isnothing(selected) && return String[token]
        push!(values, selected)
    end
    references = String[]
    function append_reference!(indices, dimension)
        if dimension > length(values)
            push!(references, id * join(("[$index]" for index in indices)))
            return
        end
        for index in values[dimension]
            push!(indices, index)
            append_reference!(indices, dimension + 1)
            pop!(indices)
        end
    end
    append_reference!(Int[], 1)
    return references
end

function _expanded_tokens(text::AbstractString, arrays; limit::Int=typemax(Int))
    expanded = String[]
    for token in _top_level_tokens(text)
        repetition = match(r"^([+-]?(?:\d+(?:\.\d+)?|\d+/\d+))x(\d+)$", token)
        if isnothing(repetition)
            references = _expand_compact_reference(token, arrays)
            length(references) <= limit - length(expanded) ||
                throw(DimensionMismatch("too many XCSP3 operands"))
            append!(expanded, references)
        else
            value = String(something(repetition.captures[1]))
            count = tryparse(Int, something(repetition.captures[2]))
            !isnothing(count) && count <= limit - length(expanded) ||
                throw(DimensionMismatch("XCSP3 operand repetition exceeds the expected length"))
            append!(expanded, Iterators.repeated(value, count::Int))
        end
    end
    return expanded
end

const _XML_PARSE_NODICT = Cint(4096)
const _XML_PARSE_HUGE = Cint(1 << 19)

function _parse_xml(xml::AbstractString; huge::Bool = false)
    huge || return EzXML.parsexml(xml)
    isempty(xml) && throw(ArgumentError("empty XML string"))
    options = _XML_PARSE_NODICT | _XML_PARSE_HUGE
    document_pointer = ccall(
        (:xmlReadMemory, EzXML.libxml2),
        Ptr{EzXML._Node},
        (Cstring, Cint, Cstring, Cstring, Cint),
        xml, sizeof(xml), C_NULL, C_NULL, options,
    )
    document_pointer == C_NULL && throw(ArgumentError("libxml2 could not parse XCSP3 input"))
    return EzXML.Document(document_pointer)
end

function _expand_element_aliases(root::CoreElement, copy_budget::Int)
    declarations = Dict{String,Tuple{CoreElement,Int,Bool}}()
    remaining = copy_budget
    function expand(element::CoreElement, parent::String)
        id = get(element.attributes, "id", nothing)
        target_id = get(element.attributes, "as", nothing)
        domain_alias = parent == "variables" && element.tag in ("var", "array")
        if !isnothing(target_id) && !domain_alias
            isempty(element.text) && isempty(element.children) ||
                throw(ArgumentError("XCSP3 alias <$(element.tag)> cannot declare its own content"))
            target = get(declarations, target_id, nothing)
            isnothing(target) && throw(ArgumentError("XCSP3 alias requires an earlier element identified by $target_id"))
            template, payload_bytes, aliasable = target
            aliasable || throw(ArgumentError("XCSP3 alias target $target_id is an alias or contains a descendant id"))
            payload_bytes <= remaining || throw(ArgumentError("XCSP3 alias expansion exceeds the copied XML budget"))
            remaining -= payload_bytes
            attributes = copy(element.attributes)
            delete!(attributes, "as")
            expanded = CoreElement(element.tag, attributes, template.text, template.children)
            nested_ids = false
        else
            children = CoreElement[]
            nested_ids = false
            payload_bytes = 6 * ncodeunits(element.text)
            for child in element.children
                resolved, bytes, contains_id = expand(child, element.tag)
                push!(children, resolved)
                payload_bytes += bytes
                nested_ids |= contains_id
            end
            expanded = CoreElement(element.tag, element.attributes, element.text, children)
        end
        if !isnothing(id)
            haskey(declarations, id) && throw(ArgumentError("duplicate XCSP3 XML id $id"))
            declarations[id] = (expanded, payload_bytes, isnothing(target_id) && !nested_ids)
        end
        element_bytes = 5 + 2 * ncodeunits(expanded.tag)
        for (name, value) in expanded.attributes
            element_bytes += 4 + ncodeunits(name) + 6 * ncodeunits(value)
        end
        return expanded, element_bytes + payload_bytes, nested_ids || !isnothing(id)
    end
    return first(expand(root, ""))
end

function _resolve_document_aliases(document, xml; huge)
    root = EzXML.root(document)::EzXML.Node
    # Variable domain aliases keep their typed representation and layout checks.
    expression = "descendant-or-self::*[@as and not((self::var or self::array) and parent::variables)]"
    isnothing(findfirst(expression, root)) && return document, nothing
    authored = _core_element(root)
    expanded = _expand_element_aliases(authored, max(64 * 1024^2, ncodeunits(xml)))
    return _parse_xml(_element_xml(expanded); huge), authored
end

function _array_sizes(root::EzXML.Node)
    layouts = Dict{String, NamedTuple{(:dimensions, :starts), Tuple{Vector{Int},Vector{Int}}}}()
    EzXML.nodename(root) == "instance" || return layouts
    for container in EzXML.eachelement(root)
        EzXML.nodename(container) == "variables" || continue
        for node in EzXML.eachelement(container)
            EzXML.nodename(node) == "array" || continue
            haskey(node, "id") && haskey(node, "size") || continue
            dimensions = _parse_array_size(String(node["size"]))
            start = haskey(node, "startIndex") ? parse(Int, String(node["startIndex"])) : 0
            layouts[String(node["id"])] = (dimensions = dimensions,
                starts = fill(start, length(dimensions)))
        end
    end
    return layouts
end

function _hybrid_relation_nodes!(relations::Vector{EzXML.Node}, node::EzXML.Node)
    if EzXML.nodename(node) == "extension" && haskey(node, "type") && node["type"] in _HYBRID_TYPES
        for child in EzXML.eachelement(node)
            EzXML.nodename(child) in ("supports", "conflicts") && push!(relations, child)
        end
    else
        for child in EzXML.eachelement(node)
            _hybrid_relation_nodes!(relations, child)
        end
    end
    return relations
end

function _mask_template_columns(template::EzXML.Node, xml = string(template); reserved = "")
    isempty(_hybrid_relation_nodes!(EzXML.Node[], template)) && return (xml, nothing)
    marker = "__xcsp3_column_reference__"
    # These placeholders bind to the instantiated scope's column positions.
    while occursin(marker, xml) || occursin(marker, reserved)
        marker *= "_"
    end
    copy_root = EzXML.root(_parse_xml(xml; huge = true))::EzXML.Node
    for relation in _hybrid_relation_nodes!(EzXML.Node[], copy_root)
        relation.content = replace(EzXML.nodecontent(relation), "%" => marker)
    end
    return (string(copy_root), marker)
end

_restore_template_columns(xml, marker) = isnothing(marker) ? xml : replace(xml, marker => "%")

function _instantiate_group_template(template::EzXML.Node, arguments::AbstractString,
        arrays = Dict{String, Vector{Int}}())
    _contains_window_constraint(template) &&
        throw(ArgumentError("slide and seqbin cannot occur in a group template"))
    tokens = _expanded_tokens(arguments, arrays)
    expanded_arguments = join(tokens, ' ')
    xml, marker = _mask_template_columns(template; reserved = expanded_arguments)
    xml = replace(xml, "%..." => expanded_arguments)
    xml = replace(xml, r"%(\d+)" => matched -> begin
        external_index = parse(Int, matched[2:end])
        julia_index = external_index + 1
        checkbounds(Bool, tokens, julia_index) || throw(ArgumentError(
            "group placeholder %$external_index has no argument in $(repr(arguments))",
        ))
        tokens[julia_index]
    end)
    occursin('%', xml) && throw(ArgumentError("unresolved group placeholder in $xml"))
    # The template and its arguments already came from the parsed XCSP3 document. Large
    # extension/MDD tables can legitimately exceed libxml2's default text-node limit.
    document = _parse_xml(_restore_template_columns(xml, marker); huge = true)
    return EzXML.root(document)::EzXML.Node
end

function _set_declaration_names(root)
    names = Set{String}()
    for container in EzXML.eachelement(root)
        EzXML.nodename(container) == "variables" || continue
        for child in EzXML.eachelement(container)
            haskey(child, "id") && haskey(child, "type") && child["type"] in ("set", "symbolic set") &&
                push!(names, child["id"])
        end
    end
    return names
end

_expression_reference_tokens(text::AbstractString) = (token.captures[1]::AbstractString for token in
    eachmatch(r"([A-Za-z][A-Za-z_0-9]*(?:\[[0-9]+\])*)(\s*\()?", text) if isnothing(token.captures[2]))

function _parse_declared_core_constraint(node::EzXML.Node, arrays, set_names)
    tag = EzXML.nodename(node)
    if tag == "intension" && !isempty(set_names)
        text = EzXML.nodecontent(node)
        if any(name -> first(split(name, '['; limit = 2)) in set_names, _expression_reference_tokens(text))
            element = _core_element(node)
            constraint = CoreConstraint(get(element.attributes, "id", nothing), :intension, (; element), element.attributes)
            validate_core_constraint(constraint)
            return constraint
        end
    elseif tag == "channel" && !isempty(set_names)
        for child in EzXML.eachelement(node)
            EzXML.nodename(child) in ("list", "value") || continue
            if any(token -> first(split(token, '['; limit = 2)) in set_names, _top_level_tokens(EzXML.nodecontent(child)))
                element = _core_element(node)
                constraint = CoreConstraint(get(element.attributes, "id", nothing), :channel, (; element), element.attributes)
                validate_core_constraint(constraint)
                return constraint
            end
        end
    end
    return _parse_core_constraint(node, arrays)
end

function _collect_core_constraints!(constraints, node::EzXML.Node,
        arrays = Dict{String, Vector{Int}}(), set_names = Set{String}())
    tag = EzXML.nodename(node)
    if tag == "block"
        for child in EzXML.eachelement(node)
            _collect_core_constraints!(constraints, child, arrays, set_names)
        end
    elseif tag == "group"
        _collect_group_constraints!(constraints, node,
            child -> _parse_declared_core_constraint(child, arrays, set_names), arrays)
    elseif haskey(CORE_TAG_TO_SEMANTIC, tag)
        push!(constraints, _parse_declared_core_constraint(node, arrays, set_names))
    else
        throw(ArgumentError("unsupported XCSP3-core constraint or container <$tag>"))
    end
    return constraints
end

function _parse_domain(text::AbstractString)
    domain = Domain()
    for token in split(strip(text))
        interval = match(r"^([+-]?[0-9]+)\.\.([+-]?[0-9]+)$", token)
        if isnothing(interval)
            push!(domain, _parse_integer_literal(token))
        else
            lower = _parse_integer_literal(interval.captures[1]::AbstractString)
            upper = _parse_integer_literal(interval.captures[2]::AbstractString)
            lower <= upper || throw(ArgumentError("decreasing domain interval: $token"))
            push!(domain, (lower, upper))
        end
    end
    return domain
end

function _parse_array_size(text::AbstractString)
    # Normalize once: on Julia 1.13, regex captures of annotated inputs iterate
    # AnnotatedChar, which fails the Char typeassert inside parse(Int, ...).
    text = convert(String, text)
    dimensions = Int[parse(Int, something(matched.captures[1])) for
                     matched in eachmatch(r"\[(\d+)\]", text)]
    isempty(dimensions) && throw(ArgumentError("invalid XCSP3 array size: $text"))
    any(<=(0), dimensions) && throw(ArgumentError("XCSP3 array dimensions must be positive"))
    return dimensions
end

@testitem "XCSP3 array sizes parse from annotated and abstract strings" tags=[:parser] begin
    using XCSP3: _parse_array_size

    @test _parse_array_size("[3]") == [3]
    @test _parse_array_size("[2][4][6]") == [2, 4, 6]
    @test _parse_array_size(SubString("xx[3][5]yy", 3:8)) == [3, 5]
    # Regression: regex captures of AnnotatedString inputs are SubString{AnnotatedString}
    # whose iteration yields AnnotatedChar, which fails the Char typeassert in parse(Int, ...).
    annotated = Base.AnnotatedString("[3][7]")
    @test _parse_array_size(annotated) == [3, 7]
    @test _parse_array_size(SubString(annotated, firstindex(annotated):lastindex(annotated))) == [3, 7]
    @test_throws ArgumentError _parse_array_size("3")
    @test_throws ArgumentError _parse_array_size("[]")
    @test_throws ArgumentError _parse_array_size("[0]")
end

function _parse_variable(node::EzXML.Node)
    tag = EzXML.nodename(node)
    id = haskey(node, "id") ? String(node["id"]) :
         throw(ArgumentError("XCSP3 <$tag> requires an id"))
    kind = haskey(node, "type") ? _semantic_name(String(node["type"])) : :integer
    kind === :integer || return GenericVariable(id, kind, _core_element(node))
    haskey(node, "as") && return GenericVariable(id, kind, _core_element(node))
    occursin("infinity", EzXML.nodecontent(node)) &&
        return GenericVariable(id, kind, _core_element(node))
    if tag == "var"
        text = strip(EzXML.nodecontent(node))
        return IntegerVariable(id, _parse_domain(text))
    elseif tag == "array"
        haskey(node, "size") || throw(ArgumentError("XCSP3 <array> requires a size"))
        domains = Dict{String, Domain}()
        for child in EzXML.eachelement(node)
            EzXML.nodename(child) == "domain" ||
                throw(ArgumentError("unsupported child <$(EzXML.nodename(child))> in <array>"))
            haskey(child, "for") || throw(ArgumentError("array <domain> requires for=..."))
            selectors = String(strip(child["for"]))
            haskey(domains, selectors) && throw(ArgumentError("duplicate domain selector $selectors for $id"))
            domains[selectors] = _parse_domain(EzXML.nodecontent(child))
        end
        default_text = _direct_text(node)
        default_domain = isempty(default_text) && !isempty(domains) ? nothing : _parse_domain(default_text)
        return VariableArray(id, _parse_array_size(String(node["size"])),
            domains, default_domain)
    end
    throw(ArgumentError("unsupported XCSP3 variable element <$tag>"))
end


function _parse_generic_constraint(node::EzXML.Node)
    id = haskey(node, "id") ? String(node["id"]) : nothing
    tag = EzXML.nodename(node)
    return GenericConstraint(id, tag, _semantic_name(tag), _core_element(node))
end

function _collect_group_constraints!(constraints, group::EzXML.Node, parser::F, arrays) where {F}
    children = collect(EzXML.eachelement(group))
    isempty(children) && throw(ArgumentError("an XCSP3 <group> cannot be empty"))
    template = first(children)
    EzXML.nodename(template) == "args" &&
        throw(ArgumentError("an XCSP3 <group> must start with a constraint template"))
    arguments = filter(node -> EzXML.nodename(node) == "args", children[2:end])
    isempty(arguments) && throw(ArgumentError("an XCSP3 <group> requires <args> entries"))
    for argument in arguments
        instantiated = _instantiate_group_template(template, EzXML.nodecontent(argument), arrays)
        push!(constraints, parser(instantiated))
    end
    return constraints
end

function _collect_constraints!(constraints, node::EzXML.Node, arrays, set_names)
    tag = EzXML.nodename(node)
    if tag == "block"
        for child in EzXML.eachelement(node)
            _collect_constraints!(constraints, child, arrays, set_names)
        end
    elseif tag == "group"
        _collect_group_constraints!(constraints, node,
            (child::EzXML.Node) -> haskey(CORE_TAG_TO_SEMANTIC, EzXML.nodename(child)) ?
                     _parse_declared_core_constraint(child, arrays, set_names) : _parse_generic_constraint(child),
            arrays)
    elseif haskey(CORE_TAG_TO_SEMANTIC, tag)
        push!(constraints, _parse_declared_core_constraint(node, arrays, set_names))
    else
        push!(constraints, _parse_generic_constraint(node))
    end
    return constraints
end

function _parse_constraints(root::EzXML.Node)
    container = _constraints_node(root)
    arrays = _array_sizes(root)
    set_names = _set_declaration_names(root)
    constraints = AbstractConstraint[]
    for node in EzXML.eachelement(container)
        _collect_constraints!(constraints, node, arrays, set_names)
    end
    return constraints
end


"""Parse and expand every constraint and group in an XCSP3 document."""
function parse_constraints(xml::AbstractString; huge::Bool = false)
    document, _ = _resolve_document_aliases(_parse_xml(xml; huge), xml; huge)
    return _parse_constraints(EzXML.root(document)::EzXML.Node)
end

function _parse_variables(root::EzXML.Node)
    container = nothing
    for child in EzXML.eachelement(root)
        EzXML.nodename(child) == "variables" && (container = child; break)
    end
    isnothing(container) && throw(ArgumentError("XCSP3 instance has no <variables> element"))
    variables = AbstractVariable[]
    for node in EzXML.eachelement(container)
        push!(variables, _parse_variable(node))
    end
    return variables
end

const _OBJECTIVE_TYPES = Dict(
    "expression" => Expression,
    "sum" => Sum,
    "minimum" => Minimum,
    "maximum" => Maximum,
    "nValues" => NValues,
    "lex" => Lex,
)

function _parse_objective(node::EzXML.Node)
    tag = EzXML.nodename(node)
    tag in ("minimize", "maximize") ||
        throw(ArgumentError("unsupported XCSP3 objective <$tag>"))
    id = haskey(node, "id") ? String(node["id"]) : nothing
    type_name = haskey(node, "type") ? String(node["type"]) : "expression"
    objective_type = get(_OBJECTIVE_TYPES, type_name, nothing)
    if isnothing(objective_type) || any(name -> !(name in ("id", "type")), keys(_attributes(node)))
        return GenericObjective(id, Symbol(tag), _core_element(node))
    end
    constructor = tag == "minimize" ? MinimizeObjective : MaximizeObjective
    if objective_type == Expression
        EzXML.haselement(node) && return GenericObjective(id, Symbol(tag), _core_element(node))
        expression = _direct_text(node)
        isempty(expression) && (expression = strip(EzXML.nodecontent(node)))
        return constructor(; id, type = objective_type, expression)
    end
    _is_core_argument_shape(node, ("list", "coeffs")) ||
        return GenericObjective(id, Symbol(tag), _core_element(node))
    list = _child_text(node, "list"; required = false)
    isnothing(list) && (list = _direct_text(node))
    variables = String.(_tokens(list))
    coefficients_text = _child_text(node, "coeffs"; required = false)
    coefficients = Int[]
    if !isnothing(coefficients_text)
        for token in _tokens(coefficients_text)
            coefficient = tryparse(Int, token)
            isnothing(coefficient) && return GenericObjective(id, Symbol(tag), _core_element(node))
            push!(coefficients, coefficient)
        end
    end
    return constructor(; id, type = objective_type, variables, coefficients)
end

function _parse_objectives(root::EzXML.Node)
    for child in EzXML.eachelement(root)
        EzXML.nodename(child) == "objectives" || continue
        return AbstractObjective[_parse_objective(node) for node in EzXML.eachelement(child)]
    end
    return nothing
end

function _parse_annotations(root::EzXML.Node)
    metadata = Dict{String, Any}("source" => _core_element(root))
    for child in EzXML.eachelement(root)
        EzXML.nodename(child) == "annotations" || continue
        metadata["xml"] = string(child)
        metadata["element"] = _core_element(child)
        break
    end
    return metadata
end

@testitem "XCSP3 aliases share element content across table polarities" tags=[:aliases] begin
    variables = """<variables><var id="x">0..1</var><var id="y">0..1</var><var id="z">0..1</var></variables>"""
    body = """
        <extension><list>x y</list><supports id="tuples">(0,1)(1,0)</supports></extension>
        <extension><list>z y</list><conflicts as="tuples"/></extension>
        """
    xml = """<instance format="XCSP3" type="CSP">$variables<constraints>$body</constraints></instance>"""
    expanded = replace(xml, """<conflicts as="tuples"/>""" => "<conflicts>(0,1)(1,0)</conflicts>")
    model = parse_instance(xml)
    @test model.constraints == parse_instance(expanded).constraints
    @test parse_constraints(xml) == model.constraints
    @test parse_core_constraints("<constraints>$body</constraints>") == model.constraints
    @test occursin("""<conflicts as="tuples"/>""", write_instance(model))
    flat = write_instance(model; preserve_structure=false)
    @test !occursin(" as=", flat)
    @test parse_instance(flat).constraints == model.constraints
    @test parse_instance_json(write_instance_json(model)).constraints == model.constraints
    @test verify_integer_assignment(model, Dict("x" => 1, "y" => 0, "z" => 0))
    @test !verify_integer_assignment(model, Dict("x" => 1, "y" => 0, "z" => 1))

    duplicate_body = """
        <intension id="original" class="first">eq(x,1)</intension>
        <intension id="copy" as="original" class="second"/>
        """
    duplicated = parse_instance("""<instance format="XCSP3" type="CSP">
        $variables<constraints>$duplicate_body</constraints></instance>""")
    original, copied = duplicated.constraints
    @test original.arguments == copied.arguments
    @test copied.id == "copy" && copied.attributes["class"] == "second"
    @test parse_instance(write_instance(duplicated; preserve_structure=false)).constraints == duplicated.constraints

    for malformed in (
        replace(xml, "as=\"tuples\"" => "as=\"missing\""),
        replace(xml, """<conflicts as="tuples"/>""" => """<conflicts as="tuples">(1,1)</conflicts>"""),
        replace(xml, """<conflicts as="tuples"/>""" =>
            """<conflicts id="copy" as="tuples"/>""", "</constraints>" =>
            """<extension><list>x y</list><supports as="copy"/></extension></constraints>"""),
        replace(xml, "<constraints>$body</constraints>" =>
            """<constraints><block id="outer">$body</block><block as="outer"/></constraints>"""),
        replace(xml, "<constraints>$body</constraints>" =>
            """<constraints><extension><list>z y</list><conflicts as="tuples"/></extension>$body</constraints>"""),
    )
        @test_throws ArgumentError parse_instance(malformed)
    end
    @test_throws ArgumentError XCSP3._expand_element_aliases(model.annotations["authored_source"], 2)
end

"""
Parse a complete XCSP3 instance from XML text.

Resolve element content aliases before parsing their receiving elements. The
conservative copied XML size bound is the larger of 64 MiB and the input
size. Named variable domain aliases retain their typed domain references.
"""
function parse_instance(xml::AbstractString; huge::Bool = false)
    document, authored = _resolve_document_aliases(_parse_xml(xml; huge), xml; huge)
    root = EzXML.root(document)::EzXML.Node
    EzXML.nodename(root) == "instance" ||
        throw(ArgumentError("XCSP3 document root must be <instance>"))
    format = haskey(root, "format") ? String(root["format"]) : "XCSP3"
    framework = haskey(root, "type") ? String(root["type"]) : ""
    constraints = _parse_constraints(root)
    annotations = _parse_annotations(root)
    isnothing(authored) || (annotations["authored_source"] = authored)
    return Instance(;
        format,
        type = framework,
        variables = _parse_variables(root),
        constraints,
        objectives = _parse_objectives(root),
        annotations,
    )
end

function _read_instance_text(path::AbstractString)
    lowercase_path = lowercase(path)
    if endswith(lowercase_path, ".lzma") || endswith(lowercase_path, ".xz")
        command = `$(XZ_jll.xz()) -dc $path`
        return read(command, String)
    end
    return read(path, String)
end

"""Read an uncompressed, `.xz`, or legacy `.lzma` XCSP3 instance."""
read_instance(path::AbstractString; huge::Bool = false) =
    parse_instance(_read_instance_text(path); huge)

@testitem "XCSP3 instance parsing across the typed constraint registry" tags=[:parser, :core, :instance] begin
    import XCSP3

    generic = [
        "intension", "extension", "regular", "mdd", "allEqual", "ordered", "lex",
        "precedence", "count", "nValues", "cardinality", "minimum", "maximum",
        "minimumArg", "maximumArg",
        "element", "channel", "stretch", "binPacking", "knapsack", "instantiation",
        "slide", "circuit",
    ]
    generic_xml = join(("<$tag><list>x y</list></$tag>" for tag in generic), '\n')
    xml = """
    <instance format="XCSP3" type="COP">
      <variables>
        <var id="z"> 0 2..4 </var>
        <array id="x" size="[2]"> 0..3 <domain for="x[1]"> 1 3 </domain></array>
      </variables>
      <constraints>
        <allDifferent> x[] </allDifferent>
        <sum><list>x[0] x[1]</list><coeffs>1 2</coeffs><condition>(le,4)</condition></sum>
        <noOverlap><origins>x[0] x[1]</origins><lengths>1 2</lengths></noOverlap>
        <cumulative><origins>x[0] x[1]</origins><lengths>1 2</lengths><heights>2 1</heights><condition>(le,2)</condition></cumulative>
        $generic_xml
        <clause>b not(a)</clause>
        <and><clause>a</clause><clause>b</clause></and>
        <or><clause>a</clause><clause>b</clause></or>
        <not><clause>a</clause></not>
        <xor><clause>a</clause><clause>b</clause></xor>
        <iff><clause>a</clause><clause>b</clause></iff>
        <ifThen><clause>a</clause><clause>b</clause></ifThen>
        <ifThenElse><clause>a</clause><clause>b</clause><clause>c</clause></ifThenElse>
        <seqbin><list>x[]</list><intension>ne(%0,%1)</intension>
          <intension violable="true">lt(%0,%1)</intension><number>0</number></seqbin>
        <sequence><list window="2">x[]</list><values>1</values><condition>(eq,1)</condition></sequence>
        <grammar><list>x[]</list><terminal>0 1</terminal><rules>(S,0 1)</rules><start>S</start></grammar>
        <allDistant><list>x[]</list><condition>(ge,2)</condition></allDistant>
        <allIncomparable><list>x[0] x[1]</list><list>z x[0]</list></allIncomparable>
        <adhoc><form>demoOrder</form><scope>x[]</scope></adhoc>
        <balance><list>x[]</list><condition>(eq,0)</condition></balance>
        <spread><list>x[]</list><condition>(ge,0)</condition></spread>
        <deviation><list>x[]</list><condition>(ge,0)</condition></deviation>
        <sumCosts defaultCost="0"><list>x[]</list><values cost="1">1</values><condition>(ge,0)</condition></sumCosts>
        <permutation><list>x[]</list><list>x[]</list></permutation>
        <flow><list>x[]</list><balance>0 0</balance><arcs>(0,1)(1,0)</arcs></flow>
        <path><list>x[]</list><start>0</start><final>1</final></path>
        <tree><list>x[]</list><root>1</root></tree>
        <nCircuits><list>x[]</list><condition>(eq,1)</condition></nCircuits>
        <nPaths><list>x[]</list><condition>(eq,1)</condition></nPaths>
        <nTrees><list>x[]</list><condition>(eq,1)</condition></nTrees>
        <block>
          <group>
            <allEqual> %... </allEqual>
            <args> x[0] x[1] </args>
            <args> z x[0] </args>
          </group>
        </block>
      </constraints>
      <objectives><minimize type="sum"><list>x[]</list><coeffs>2 1</coeffs></minimize></objectives>
      <annotations><decision><list>x[]</list></decision></annotations>
    </instance>
    """
    instance = XCSP3.parse_instance(xml)
    @test instance.format == "XCSP3"
    @test instance.type == "COP"
    @test length(instance.variables) == 2
    @test instance.variables[1].domain == [0, (2, 4)]
    @test instance.variables[2].size == [2]
    @test instance.variables[2].default_domain == [(0, 3)]
    @test instance.variables[2].domains["x[1]"] == [1, 3]
    @test length(instance.constraints) == 4 + length(generic) + 25 + 2
    @test Set(XCSP3.semantic_id.(instance.constraints)) == Set(values(XCSP3.CORE_TAG_TO_SEMANTIC))
    @test instance.constraints[end - 1].arguments.list == ["x[0]", "x[1]"]
    @test instance.objectives[1].type == XCSP3.Sum
    @test instance.objectives[1].coefficients == [2, 1]
    @test instance.annotations["element"].tag == "annotations"
    @test instance.annotations["source"].tag == "instance"

    reparsed = XCSP3.parse_core_constraints(XCSP3.write_core_constraints(instance.constraints))
    @test XCSP3.semantic_id.(reparsed) == XCSP3.semantic_id.(instance.constraints)

    mktempdir() do directory
        plain = joinpath(directory, "sample.xml")
        compressed = plain * ".lzma"
        write(plain, xml)
        open(compressed, "w") do output
            run(pipeline(`$(XCSP3.XZ_jll.xz()) --format=lzma --stdout $plain`, stdout = output))
        end
        @test length(XCSP3.read_instance(plain).constraints) == length(instance.constraints)
        @test length(XCSP3.read_instance(compressed).constraints) == length(instance.constraints)
    end
end

@testitem "Complete XCSP3 vocabulary is preserved" tags=[:parser, :full] begin
    import XCSP3

    non_core = sort!(collect(setdiff(
        union(XCSP3.XCSP3_CONSTRAINT_TAGS, XCSP3.XCSP3_META_CONSTRAINT_TAGS),
        keys(XCSP3.CORE_TAG_TO_SEMANTIC),
    )))
    constraints = join(("<$tag id=\"$tag\"><list>x y</list></$tag>" for tag in non_core), '\n')
    xml = """
    <instance format="XCSP3" type="WCSP">
      <variables>
        <var id="x">0..2</var>
        <var id="color" type="symbolic">red green blue</var>
        <array id="alias" size="[2]" as="source"/>
        <var id="unbounded">-infinity..5</var>
        <array id="oneBased" size="[2]" startIndex="1">0..1</array>
      </variables>
      <constraints>$constraints</constraints>
      <objectives><minimize type="product">x</minimize></objectives>
    </instance>
    """
    instance = XCSP3.parse_instance(xml)
    @test instance.type == "WCSP"
    @test instance.variables[2] isa XCSP3.GenericVariable
    @test instance.variables[2].kind == :symbolic
    @test instance.variables[3] isa XCSP3.GenericVariable
    @test instance.variables[4] isa XCSP3.GenericVariable
    @test instance.objectives[1] isa XCSP3.GenericObjective
    @test Set(constraint.tag for constraint in instance.constraints) == Set(non_core)
    @test all(XCSP3.is_xcsp3_constraint_tag, non_core)
    @test XCSP3._element_xml(instance.constraints[1].element) |>
          text -> XCSP3.parse_constraints("<constraints>$text</constraints>") isa Vector

    indexed = XCSP3.parse_instance("""
    <instance format="XCSP3" type="CSP">
      <variables><array id="x" size="[2]" startIndex="1">0..1</array></variables>
      <constraints><group><allEqual>%...</allEqual><args>x[]</args></group></constraints>
    </instance>
    """)
    @test only(indexed.constraints).arguments.list == ["x[1]", "x[2]"]
    @test XCSP3._expanded_tokens("1x3", Dict()) == ["1", "1", "1"]
    @test XCSP3._expanded_tokens("+1x2 +3/5x2", Dict()) == ["+1", "+1", "+3/5", "+3/5"]

    @test all(tag -> tag in XCSP3.XCSP3_CONSTRAINT_TAGS, ("point", "interval", "region", "dbd"))
    @test length(XCSP3.XCSP3_META_CONSTRAINT_TAGS) == 9
    @test length(XCSP3.XCSP3_FRAMEWORK_TYPES) == 16
    @test length(XCSP3.XCSP3_VARIABLE_TYPES) == 12

    noninteger_types = sort!(collect(setdiff(
        XCSP3.XCSP3_VARIABLE_TYPES, Set(("integer",)),
    )))
    variable_xml = join([
        "<var id=\"v$i\" type=\"$kind\">domain-$i</var>"
        for (i, kind) in enumerate(noninteger_types)
    ], '\n')
    typed = XCSP3.parse_instance("""
    <instance format="XCSP3" type="CSP">
      <variables><var id="integer">0..1</var>$variable_xml</variables>
      <constraints/>
    </instance>
    """)
    @test Set(variable.kind for variable in typed.variables[2:end]) ==
          Set(XCSP3._semantic_name(kind) for kind in XCSP3.XCSP3_VARIABLE_TYPES if kind != "integer")

    for framework in XCSP3.XCSP3_FRAMEWORK_TYPES
        framework_instance = XCSP3.parse_instance("""
        <instance format="XCSP3" type="$framework">
          <variables><var id="x">0..1</var></variables><constraints/>
        </instance>
        """)
        @test framework_instance.type == framework
    end
end
