# Appendix D uses separate object members for nonconsecutive runs of the same tag.
# Capture parser insertions in order instead of overwriting earlier occurrences.
struct _XCSPJSONObject <: AbstractDict{String,Any}
    members::Vector{Pair{String,Any}}
end

_XCSPJSONObject() = _XCSPJSONObject(Pair{String,Any}[])
Base.length(object::_XCSPJSONObject) = length(object.members)
Base.iterate(object::_XCSPJSONObject, state...) = iterate(object.members, state...)
function Base.setindex!(object::_XCSPJSONObject, value, key)
    push!(object.members, String(key) => value)
    return object
end

const _XCSP3_LIST_TEXT_TAGS = ("allDifferent", "allEqual", "ordered", "channel",
    "circuit", "clause", "cube", "allIntersecting")

function _xcsp3_text_key(tag, attributes)
    tag in ("var", "array") && return "domain"
    tag == "intension" && return "function"
    tag in _XCSP3_LIST_TEXT_TAGS && return "list"
    if tag in ("minimize", "maximize")
        return get(attributes, "type", "expression") == "expression" ? "expression" : "list"
    end
    return "#text"
end

function _write_xcsp3_json_member!(io, key, index)
    index == 1 || print(io, ',')
    JSON.json(io, key)
    print(io, ':')
    return nothing
end

function _write_xcsp3_json_element!(io, element::CoreElement; force_object::Bool = false)
    if !force_object && isempty(element.attributes) && isempty(element.children)
        JSON.json(io, isempty(element.text) ? nothing : element.text)
        return nothing
    end
    print(io, '{')
    index = 1
    for name in sort!(collect(keys(element.attributes)))
        _write_xcsp3_json_member!(io, "@" * name, index)
        JSON.json(io, element.attributes[name])
        index += 1
    end
    if !isempty(element.text)
        key = _xcsp3_text_key(element.tag, element.attributes)
        # Direct text and an explicit child with the same spelling need distinct keys.
        any(child -> child.tag == key, element.children) && (key = "#text")
        _write_xcsp3_json_member!(io, key, index)
        JSON.json(io, element.text)
        index += 1
    end
    children = element.children
    start = 1
    while start <= length(children)
        tag = children[start].tag
        stop = start
        while stop < length(children) && children[stop + 1].tag == tag
            stop += 1
        end
        _write_xcsp3_json_member!(io, tag, index)
        multiple = stop > start
        multiple && print(io, '[')
        for position in start:stop
            position == start || print(io, ',')
            _write_xcsp3_json_element!(io, children[position])
        end
        multiple && print(io, ']')
        start = stop + 1
        index += 1
    end
    print(io, '}')
    return nothing
end

# XCSP3 has no namespace-qualified element names.
function _xcsp3_xml_name(name)
    occursin(r"\A[_\p{L}][-._\p{L}\p{N}\p{M}]*\z", name) ||
        throw(ArgumentError("invalid XCSP3 XML name: $name"))
    return name
end

function _xcsp3_xml_text(value)
    value isa AbstractString || throw(ArgumentError("XCSP3 JSON XML text must be a string"))
    all(c -> c in ('\t', '\n', '\r') || '\u0020' <= c <= '\ud7ff' ||
             '\ue000' <= c <= '\ufffd' || '\U00010000' <= c <= '\U0010ffff', value) ||
        throw(ArgumentError("XCSP3 JSON contains a character forbidden by XML"))
    return value
end

function _xcsp3_json_attributes(object::_XCSPJSONObject)
    attributes = Dict{String,String}()
    for (key, value) in object
        startswith(key, '@') || continue
        name = _xcsp3_xml_name(chop(key; head = 1, tail = 0))
        haskey(attributes, name) && throw(ArgumentError("duplicate XCSP3 JSON attribute @$name"))
        attributes[name] = _xcsp3_xml_text(value)
    end
    return attributes
end

function _xcsp3_json_element(tag, object::_XCSPJSONObject)
    attributes = _xcsp3_json_attributes(object)
    children = CoreElement[]
    text = nothing
    text_key = _xcsp3_text_key(tag, attributes)
    has_explicit_text = any(member -> first(member) == "#text", object)
    objective_list = text_key == "list" && tag in ("minimize", "maximize") &&
        any(member -> first(member) == "coeffs", object)
    for (key, value) in object
        startswith(key, '@') && continue
        # domain/function/list can also be child names. For list and function the
        # explicit child is valid in both cases; a plain domain is direct text.
        alias_text = !has_explicit_text && !objective_list && text_key == key && value isa AbstractString &&
            (key in ("domain", "expression") || tag in ("minimize", "maximize"))
        if key == "#text" || alias_text
            isnothing(text) || throw(ArgumentError("duplicate XCSP3 JSON direct text"))
            text = _xcsp3_xml_text(value)
        else
            _xcsp3_xml_name(key)
            if value isa AbstractVector
                isempty(value) && throw(ArgumentError("an XCSP3 sibling array cannot be empty"))
                append!(children, (_xcsp3_json_element(key, item) for item in value))
            else
                push!(children, _xcsp3_json_element(key, value))
            end
        end
    end
    return CoreElement(tag, attributes, something(text, ""), children)
end

_xcsp3_json_element(tag, value::Union{Nothing,AbstractString}) =
    CoreElement(tag, Dict{String,String}(), _xcsp3_xml_text(something(value, "")), CoreElement[])
_xcsp3_json_element(tag, value) =
    throw(ArgumentError("XCSP3 JSON element <$tag> must be null, a string, or an object"))

"""
    xml_to_json(xml; huge=false)

Convert an XCSP3 document to the mapping in Appendix D. Consecutive siblings
with the same name form arrays. Separate runs of the same name use repeated
object members to preserve order. Keep the JSON text intact when exchanging it,
since many generic JSON decoders discard repeated members.
"""
function xml_to_json(xml::AbstractString; huge::Bool = false)
    document = _parse_xml(xml; huge)
    root = EzXML.root(document)::EzXML.Node
    EzXML.nodename(root) == "instance" || throw(ArgumentError("XCSP3 XML root must be <instance>"))
    return sprint(io -> _write_xcsp3_json_element!(io, _core_element(root); force_object = true))
end

"""
    json_to_xml(json)

Decode XCSP3 JSON in member order, including repeated members. Appendix D uses
the same representation for some inline and explicit child forms. The decoder
uses explicit children for ambiguous `list` and `function` fields where allowed.
"""
function json_to_xml(json::AbstractString)
    object = JSON.parse(json; dicttype = _XCSPJSONObject)
    object isa _XCSPJSONObject || throw(ArgumentError("XCSP3 JSON root must be an object"))
    return write_instance(_xcsp3_json_element("instance", object))
end

"""Serialize an instance through the XCSP3 XML and Appendix D mappings."""
write_instance_json(instance::Instance; preserve_structure::Bool = true, huge::Bool = false) =
    xml_to_json(write_instance(instance; preserve_structure); huge)

"""Read an XCSP3 instance from its Appendix D JSON representation."""
parse_instance_json(json::AbstractString; huge::Bool = false) =
    parse_instance(json_to_xml(json); huge)

@testitem "XCSP3 Appendix D XML and JSON exchange" tags=[:instance, :json] begin
    using XCSP3: AbstractConstraint, IntegerVariable, MinimizeObjective

    xml = """
        <instance format="XCSP3" type="COP">
          <variables><var id="x">0..2</var><var id="y" as="x"/></variables>
          <constraints>
            <intension id="a">ge(x,0)</intension>
            <intension id="b">le(y,2)</intension>
            <allDifferent id="c">x y</allDifferent>
            <intension id="d">lt(x,y)</intension>
          </constraints>
          <objectives><minimize id="z">add(x,y)</minimize></objectives>
        </instance>
        """
    instance = parse_instance(xml)
    encoded = xml_to_json(xml)
    @test encoded == write_instance_json(instance)
    @test startswith(encoded, "{\"@format\":\"XCSP3\",\"@type\":\"COP\"")
    @test occursin("\"intension\":[{", encoded)
    @test length(findall("\"intension\":", encoded)) == 2
    @test occursin("\"@id\":\"c\",\"list\":\"x y\"", encoded)
    @test occursin("\"@id\":\"z\",\"expression\":\"add(x,y)\"", encoded)
    @test occursin("\"@id\":\"x\",\"domain\":\"0..2\"", encoded)
    decoded = parse_instance_json(encoded)
    @test getproperty.(decoded.constraints, :id) == ["a","b","c","d"]
    @test write_instance_json(decoded) == encoded
    answer = IntegerSolution(:optimum, ["x","y"], [0,1]; cost = 1)
    @test verify_solution(decoded, answer; optimality_budget=9, time_limit_sec=60).optimality == :proven

    distinct = CoreConstraint("c", :all_different, (; list=["x", "y"], matrix=nothing, except=nothing))
    authored = Instance(; type="COP", variables=[IntegerVariable(name, [(0, 2)]) for name in ("x", "y")],
        constraints=AbstractConstraint[IntensionConstraint("a", "ge(x,0)"), IntensionConstraint("b", "le(y,2)"),
            distinct, IntensionConstraint("d", "lt(x,y)")],
        objectives=[MinimizeObjective("z", "add(x,y)")])
    authored_xml = write_instance(authored; preserve_structure=false)
    authored_json = write_instance_json(authored; preserve_structure=false)
    @test authored_json == xml_to_json(authored_xml)
    @test occursin("\"intension\":[{", authored_json)
    @test length(findall("\"intension\":", authored_json)) == 2
    for replay in (parse_instance(authored_xml), parse_instance_json(authored_json))
        @test getproperty.(replay.constraints, :id) == ["a", "b", "c", "d"]
        @test verify_solution(replay, answer; optimality_budget=9, time_limit_sec=60).optimality === :proven
    end

    fragmented = replace(xml, "0..2</var>" => "0<![CDATA[..]]>2</var>",
        "ge(x,0)" => "ge(x,<!-- embedded comment -->0)",
        "add(x,y)" => "add(x,<![CDATA[y]]>)")
    @test xml_to_json(fragmented) == encoded
    @test verify_solution(parse_instance(fragmented), answer; optimality_budget=9, time_limit_sec=60).optimality == :proven

    weighted_xml = replace(xml, "<minimize id=\"z\">add(x,y)</minimize>" =>
        "<minimize type=\"lex\"><list>x y</list><coeffs>2 -1</coeffs></minimize>")
    weighted = parse_instance_json(xml_to_json(weighted_xml))
    @test objective_value(only(weighted.objectives), Dict("x" => 1, "y" => 2); instance = weighted) == (2, -2)
    @test xml_to_json(weighted_xml) == write_instance_json(weighted)

    # Appendix D explicitly requires preserving alternation in quantification.
    qxml = "<instance><quantification><exists>w x</exists><forall>y</forall><exists>z</exists></quantification></instance>"
    @test json_to_xml(xml_to_json(qxml)) == qxml * "\n"
    mixed = "<instance><variables><array id=\"a\" size=\"[2]\">0..1<domain for=\"a[1]\">0..2</domain></array></variables></instance>"
    @test xml_to_json(json_to_xml(xml_to_json(mixed))) == xml_to_json(mixed)
    escapes = "<instance><annotations><note title=\"&quot;&amp;\">à &lt; b &amp; c</note><empty/></annotations></instance>"
    @test xml_to_json(json_to_xml(xml_to_json(escapes))) == xml_to_json(escapes)
    @test occursin("\"empty\":null", xml_to_json(escapes))
    whitespace = "<instance><annotations><note title=\"a&#9;b&#10;c&#13;d\">x&#13;y</note></annotations></instance>"
    escaped_whitespace = xml_to_json(whitespace)
    @test json_to_xml(escaped_whitespace) == whitespace * "\n"
    @test xml_to_json(json_to_xml(escaped_whitespace)) == escaped_whitespace
    for bad in ("[]", "{\"@type\":1}", "{\"@type\":\"CSP\",\"@type\":\"COP\"}",
                "{\"variables\":[[]]}", "{\"constraints\":[]}", "{\"@\":\"CSP\"}",
                "{\"<invalid>\":null}", "{\"a\":\"\\u0000\"}", "{} extra")
        @test_throws ArgumentError json_to_xml(bad)
    end
end
