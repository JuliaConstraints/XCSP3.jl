_instance_metadata(instance, key) =
    isnothing(instance.annotations) ? nothing : get(instance.annotations, key, nothing)

const _SEARCH_CONSISTENCIES = ("FC", "BC", "AC", "SAC", "FPWC", "PC", "CDC", "FDAC", "EDAC", "VAC")
const _FILTERING_TYPES = ("boundsZ", "boundsD", "boundsR", "AC", "FC")

function _variable_annotation(elements, tag)
    matches = filter(child -> child.tag == tag, elements)
    isempty(matches) && return nothing
    length(matches) == 1 || throw(ArgumentError("duplicate XCSP3 <$tag> annotation"))
    return only(matches)
end

function _variable_annotation_scope(element, layouts)
    references = String[]
    for token in split(element.text)
        append!(references, _expand_compact_reference(token, layouts))
    end
    all(_is_scalar_reference, references) && allunique(references) ||
        throw(ArgumentError("invalid or duplicate XCSP3 variable annotation reference"))
    return references
end

function _annotation_heuristic(element, layouts, variable_order)
    tag = element.tag
    attributes = element.attributes
    isempty(element.children) || throw(ArgumentError("unexpected child in XCSP3 <$tag> heuristic"))
    references = _variable_annotation_scope(element, layouts)
    criterion = nothing
    order = Union{Int,BigInt}[]
    if tag == "static"
        isempty(references) && throw(ArgumentError("XCSP3 static heuristic requires variables"))
        if variable_order
            isempty(attributes) || throw(ArgumentError("unexpected XCSP3 static variable heuristic attribute"))
        else
            length(attributes) == 1 && haskey(attributes, "order") ||
                throw(ArgumentError("XCSP3 static value heuristic requires an order"))
            values = split(attributes["order"])
            !isempty(values) ||
                throw(ArgumentError("XCSP3 static value heuristic order must contain integers"))
            for value in values
                push!(order, _parse_integer_literal(value))
            end
            allunique(order) || throw(ArgumentError("duplicate XCSP3 static value heuristic entry"))
        end
    elseif tag in ("min", "max")
        length(attributes) == 1 && haskey(attributes, "type") ||
            throw(ArgumentError("XCSP3 <$tag> heuristic requires a type"))
        criterion = strip(attributes["type"])
        valid = if variable_order
            occursin(r"\A(?:lexico|dom|deg|ddeg|wdeg|impact|immpact|activity)(?:\s*[/+]\s*(?:lexico|dom|deg|ddeg|wdeg|impact|immpact|activity))*\z", criterion)
        else
            criterion in ("conflicts", "value")
        end
        valid || throw(ArgumentError("invalid XCSP3 heuristic type $criterion"))
    elseif tag != "random" || !isempty(attributes)
        throw(ArgumentError("invalid XCSP3 <$tag> heuristic"))
    end
    return (; kind = Symbol(tag), variables = references, criterion, order)
end

function _variable_annotation_heuristics(element, layouts, variable_order)
    rules = NamedTuple{(:kind, :variables, :criterion, :order),
        Tuple{Symbol,Vector{String},Union{Nothing,String},Vector{Union{Int,BigInt}}}}[]
    isnothing(element) && return rules, nothing
    attributes = element.attributes
    allowed = variable_order ? ("lc",) : ()
    isempty(strip(element.text)) && all(name -> name in allowed, keys(attributes)) ||
        throw(ArgumentError("invalid XCSP3 <$(element.tag)> structure"))
    lc = get(attributes, "lc", nothing)
    if !isnothing(lc)
        occursin(r"\A[0-9]+\z", lc) ||
            throw(ArgumentError("XCSP3 last-conflict size must be an unsigned integer"))
    end
    assigned = Set{String}()
    for (index, child) in enumerate(element.children)
        rule = _annotation_heuristic(child, layouts, variable_order)
        isempty(rule.variables) && index != length(element.children) &&
            throw(ArgumentError("the default XCSP3 heuristic must be last"))
        isdisjoint(assigned, rule.variables) ||
            throw(ArgumentError("overlapping XCSP3 heuristic variable groups"))
        union!(assigned, rule.variables)
        push!(rules, rule)
    end
    return rules, isnothing(lc) ? nothing : parse(BigInt, lc)
end

function _variable_annotation_elements(instance)
    section = _instance_metadata(instance, "element")
    elements = section isa CoreElement ? section.children : CoreElement[]
    container = _variable_annotation(elements, "variables")
    if !isnothing(container)
        isempty(container.attributes) && isempty(strip(container.text)) ||
            throw(ArgumentError("invalid XCSP3 <variables> annotation structure"))
        elements = vcat(elements, container.children)
    end
    return elements
end

function _variable_annotation_scope(element, layouts, tag)
    isnothing(element) && return String[]
    isempty(element.children) && isempty(element.attributes) ||
        throw(ArgumentError("invalid XCSP3 <$tag> annotation structure"))
    references = _variable_annotation_scope(element, layouts)
    isempty(references) && throw(ArgumentError("XCSP3 <$tag> annotation requires variables"))
    return references
end

"""
    variable_annotations(instance::Instance)

Decode XCSP3 3.2 §12.1 integer variable advice. Return the ordered `decision`
and `output` scopes, `variable_order` and `value_order` rules and the optional
`last_conflict` size. An empty rule scope applies to the remaining variables.
Static value orders and the last-conflict size retain exact integers.
Solvers may choose whether to use this advice.
"""
variable_annotations(instance::Instance) = _variable_annotations(instance; include_output = true)

function _variable_annotations(instance::Instance; include_output::Bool)
    elements = _variable_annotation_elements(instance)
    layouts = _solution_array_layouts(instance)
    decision = _variable_annotation_scope(_variable_annotation(elements, "decision"), layouts, "decision")
    output = include_output ?
        _variable_annotation_scope(_variable_annotation(elements, "output"), layouts, "output") : String[]
    variable_order, last_conflict =
        _variable_annotation_heuristics(_variable_annotation(elements, "varHeuristic"), layouts, true)
    value_order, _ =
        _variable_annotation_heuristics(_variable_annotation(elements, "valHeuristic"), layouts, false)

    variables = Dict(variable.id => (variable, position) for (position, variable) in enumerate(instance.variables))
    declarations = _alias_source_declarations(instance)
    array_domains = Dict{String,_SolutionArrayDomains}()
    function check_reference(reference)
        _, domain = _solution_reference_domain(reference, variables, layouts, declarations, array_domains)
        !isnothing(domain) ||
            throw(ArgumentError("XCSP3 variable annotation references an undefined or noninteger variable $reference"))
    end
    foreach(check_reference, decision)
    foreach(check_reference, output)
    for rules in (variable_order, value_order), rule in rules
        foreach(check_reference, rule.variables)
    end
    return (; decision, output, variable_order, value_order, last_conflict)
end

@testitem "Variable annotation scopes and heuristic orders round-trip" tags=[:annotations] begin
    fixture(hints) = parse_instance("""
        <instance format="XCSP3" type="CSP">
          <variables>
            <var id="x">0..2</var><var id="unbounded">-infinity..5</var>
            <array id="v" size="[3]" startIndex="4"><domain for="v[4] v[5]">0..2</domain></array>
            <var id="color" type="symbolic">red blue</var>
          </variables>
          <constraints><intension>eq(x,1)</intension></constraints>
          <annotations>$hints</annotations>
        </instance>
        """)
    hints = """
        <decision>v[4..5]</decision><output>unbounded x</output>
        <varHeuristic lc="9007199254740993">
          <static>v[5] v[4]</static><min type="dom/wdeg+activity">x</min><random/>
        </varHeuristic>
        <valHeuristic>
          <static order="+2 -9007199254740993 0">v[4]</static>
          <random>v[5]</random><max type="value"/>
        </valHeuristic>
        """
    instance = fixture(hints)
    expected = (;
        decision = ["v[4]", "v[5]"], output = ["unbounded", "x"],
        variable_order = [
            (; kind = :static, variables = ["v[5]", "v[4]"], criterion = nothing, order = Int[]),
            (; kind = :min, variables = ["x"], criterion = "dom/wdeg+activity", order = Int[]),
            (; kind = :random, variables = String[], criterion = nothing, order = Int[]),
        ],
        value_order = [
            (; kind = :static, variables = ["v[4]"], criterion = nothing, order = [2, -9007199254740993, 0]),
            (; kind = :random, variables = ["v[5]"], criterion = nothing, order = Int[]),
            (; kind = :max, variables = String[], criterion = "value", order = Int[]),
        ],
        last_conflict = big"9007199254740993",
    )
    @test variable_annotations(instance) == expected
    @test variable_annotations(fixture("<variables>$hints</variables>")) == expected
    @test variable_annotations(parse_instance(write_instance(instance))) == expected
    @test variable_annotations(parse_instance(write_instance(instance; preserve_structure = false))) == expected
    @test variable_annotations(parse_instance_json(write_instance_json(instance))) == expected
    @test variable_annotations(fixture("")).last_conflict === nothing
    for invalid in ("<decision/>", "<decision>x x</decision>", "<output>missing</output>",
            "<output>v[6]</output>", "<output>v[7]</output>", "<output>color</output>",
            "<decision>x</decision><variables><decision>x</decision></variables>",
            "<varHeuristic lc=\"-1\"/>", "<varHeuristic><min type=\"dom/\"/></varHeuristic>",
            "<varHeuristic><random/><static>x</static></varHeuristic>",
            "<varHeuristic><static>x</static><random>x</random></varHeuristic>",
            "<valHeuristic><min type=\"dom\"/></valHeuristic>",
            "<valHeuristic><static order=\"1 1\">x</static></valHeuristic>",
            "<valHeuristic><static order=\"-1 *\">x</static></valHeuristic>")
        @test_throws ArgumentError variable_annotations(fixture(invalid))
    end
    for variant in (:output_metadata, :variable_order_metadata, :value_order_metadata, :last_conflict_metadata)
        entry = coverage_entry(:annotations, variant)
        @test entry.read_xml && entry.generate && entry.validate && entry.write_xml
    end
end

"""
    filtering_annotations(instance::Instance)

Decode XCSP3 3.2 §12.2 filtering advice in declaration order. Each entry
contains a `type`, a list of `constraints` and an optional forward-checking
`delay`. An empty constraint list applies to all other constraints. An
invalid declaration or a reference to an unknown constraint raises
`ArgumentError`. Solvers may choose whether to use this advice.
"""
function filtering_annotations(instance::Instance)
    entries = NamedTuple{(:type, :constraints, :delay),
        Tuple{String,Vector{String},Union{Nothing,BigInt}}}[]
    section = _instance_metadata(instance, "element")
    section isa CoreElement || return entries
    filters = filter(child -> child.tag == "filtering", section.children)
    isempty(filters) && return entries

    known = Set{String}()
    for constraint in instance.constraints
        hasproperty(constraint, :id) || continue
        id = constraint.id
        id isa String && !isempty(id) && push!(known, id)
    end
    assigned = Set{String}()
    for (index, element) in enumerate(filters)
        isempty(element.children) && all(name -> name in ("type", "delay"), keys(element.attributes)) ||
            throw(ArgumentError("invalid XCSP3 <filtering> annotation structure"))
        kind = get(element.attributes, "type", "")
        kind in _FILTERING_TYPES || throw(ArgumentError("invalid XCSP3 filtering type"))
        delay = get(element.attributes, "delay", nothing)
        if !isnothing(delay)
            kind == "FC" && occursin(r"\A[0-9]+\z", delay) ||
                throw(ArgumentError("XCSP3 filtering delay must be an unsigned integer for FC"))
        end

        ids = String.(split(element.text))
        isempty(ids) && index != length(filters) &&
            throw(ArgumentError("the default XCSP3 filtering annotation must be last"))
        for id in ids
            id in known || throw(ArgumentError("unknown XCSP3 filtering constraint $id"))
            id in assigned && throw(ArgumentError("duplicate XCSP3 filtering constraint $id"))
            push!(assigned, id)
        end
        push!(entries, (; type = kind, constraints = ids,
            delay = isnothing(delay) ? nothing : parse(BigInt, delay)))
    end
    return entries
end

function _search_annotation(section, tag, attributes)
    section isa CoreElement || return nothing
    elements = filter(child -> child.tag == tag, section.children)
    isempty(elements) && return nothing
    length(elements) == 1 || throw(ArgumentError("duplicate XCSP3 <$tag> annotation"))
    element = only(elements)
    isempty(element.children) && isempty(strip(element.text)) &&
        all(name -> name in attributes, keys(element.attributes)) ||
        throw(ArgumentError("invalid XCSP3 <$tag> annotation structure"))
    return element.attributes
end

function _search_annotation_choice(attributes, name, choices; required::Bool = false)
    value = get(attributes, name, nothing)
    isnothing(value) && !required && return nothing
    value in choices || throw(ArgumentError("invalid XCSP3 search annotation $name"))
    return value
end

function _restart_annotation(attributes)
    kind = _search_annotation_choice(attributes, "type", ("luby", "geometric"); required = true)
    cutoff = get(attributes, "cutoff", "")
    occursin(r"\A[0-9]+\z", cutoff) || throw(ArgumentError("invalid XCSP3 restart cutoff"))
    factor = get(attributes, "factor", nothing)
    if kind == "geometric"
        factor isa AbstractString ||
            throw(ArgumentError("XCSP3 geometric restarts require a decimal factor"))
        occursin(r"\A[+-]?[0-9]+\.[0-9]+\z", factor) ||
            throw(ArgumentError("XCSP3 geometric restarts require a decimal factor"))
        return (; type = kind, cutoff = parse(BigInt, cutoff), factor = _exact_real(factor))
    end
    isnothing(factor) || throw(ArgumentError("XCSP3 Luby restarts do not take a factor"))
    return (; type = kind, cutoff = parse(BigInt, cutoff), factor = nothing)
end

"""
    search_annotations(instance::Instance)

Decode the optional XCSP3 3.2 §12.3 preprocessing, search and restart advice.
Absent elements and optional attributes are returned as `nothing`. The restart
cutoff is an exact integer and a geometric factor is an exact rational.
Malformed advice raises `ArgumentError`. Solvers may choose whether to use it.
"""
function search_annotations(instance::Instance)
    section = _instance_metadata(instance, "element")
    prepro = _search_annotation(section, "prepro", ("consistency",))
    search = _search_annotation(section, "search", ("consistency", "branching"))
    restarts = _search_annotation(section, "restarts", ("type", "cutoff", "factor"))
    return (;
        prepro = isnothing(prepro) ? nothing :
            _search_annotation_choice(prepro, "consistency", _SEARCH_CONSISTENCIES; required = true),
        search = isnothing(search) ? nothing : (;
            consistency = _search_annotation_choice(search, "consistency", _SEARCH_CONSISTENCIES),
            branching = _search_annotation_choice(search, "branching", ("2-way", "d-way"))),
        restarts = isnothing(restarts) ? nothing : _restart_annotation(restarts))
end

function _instance_section(source, tag)
    source isa CoreElement || return nothing
    for child in source.children
        child.tag == tag && return child
    end
    return nothing
end

@testitem "Constraint filtering advice round-trips and validates references" begin
    fixture(hints) = parse_instance("""
        <instance format="XCSP3" type="CSP">
          <variables><var id="x">0..2</var><var id="y">0..2</var></variables>
          <constraints>
            <intension id="pin">eq(x,1)</intension>
            <block><intension id="match">eq(x,y)</intension></block>
            <intension>ne(y,2)</intension>
          </constraints>
          <annotations>$hints</annotations>
        </instance>
        """)
    hints = """
        <filtering type="boundsZ">pin</filtering>
        <filtering type="FC" delay="9007199254740993">match</filtering>
        <filtering type="AC"/>
        """
    instance = fixture(hints)
    expected = [
        (; type = "boundsZ", constraints = ["pin"], delay = nothing),
        (; type = "FC", constraints = ["match"], delay = big(9007199254740993)),
        (; type = "AC", constraints = String[], delay = nothing),
    ]
    for model in (instance, parse_instance(write_instance(instance)),
        parse_instance(write_instance(instance; preserve_structure = false)),
        parse_instance_json(write_instance_json(instance)))
        @test filtering_annotations(model) == expected
        @test solve_integer(model; time_limit_sec = 60).assignment == Dict("x" => 1, "y" => 1)
    end
    @test isempty(filtering_annotations(fixture("<search/>")))
    @test filtering_annotations(fixture("""<filtering type="boundsD">pin match</filtering>""")) ==
        [(; type = "boundsD", constraints = ["pin", "match"], delay = nothing)]
    for invalid in ("<filtering/>", """<filtering type="unknown"/>""",
        """<filtering type="AC" delay="1"/>""", """<filtering type="FC" delay="-1"/>""",
        """<filtering type="FC" delay="1.5"/>""", """<filtering type="AC"><scope>pin</scope></filtering>""",
        """<filtering type="AC" unknown="1"/>""", """<filtering type="AC">x</filtering>""",
        """<filtering type="AC">pin pin</filtering>""",
        """<filtering type="AC">pin</filtering><filtering type="FC">pin</filtering>""",
        """<filtering type="AC"/><filtering type="FC">pin</filtering>""",
        """<filtering type="AC"/><filtering type="boundsR"/>""")
        @test_throws ArgumentError filtering_annotations(fixture(invalid))
    end
    for variant in (:constraint_filtering, :default_filtering, :forward_checking_delay)
        entry = coverage_entry(:annotations, variant)
        @test entry.full_section == "12.2" && entry.read_xml && entry.generate && entry.validate && entry.write_xml
    end
end

@testitem "Preprocessing, branching and restart advice round-trip as metadata" begin
    fixture(hints) = parse_instance("""
        <instance format="XCSP3" type="CSP">
          <variables><var id="x">0..1</var></variables>
          <constraints><intension>eq(x,1)</intension></constraints>
          <annotations>$hints</annotations>
        </instance>
        """)
    hints = """<prepro consistency="SAC"/><search branching="d-way"/>
        <restarts type="geometric" cutoff="9007199254740993" factor="1.0000000000000001"/>"""
    instance = fixture(hints)
    expected = (; prepro = "SAC", search = (; consistency = nothing, branching = "d-way"),
        restarts = (; type = "geometric", cutoff = big(9007199254740993),
            factor = 10000000000000001 // big(10000000000000000)))
    @test search_annotations(instance) == expected
    @test search_annotations(parse_instance(write_instance(instance))) == expected
    @test search_annotations(parse_instance(write_instance(instance; preserve_structure = false))) == expected
    @test search_annotations(parse_instance_json(write_instance_json(instance))) == expected
    @test search_annotations(fixture("")).restarts === nothing
    @test search_annotations(fixture("""<search consistency="BC"/>""")).search ==
        (; consistency = "BC", branching = nothing)
    @test search_annotations(fixture("""<restarts cutoff="7" type="luby"/>""")).restarts ==
        (; type = "luby", cutoff = 7, factor = nothing)
    @test solve_integer(instance; time_limit_sec = 60).assignment ==
        solve_integer(fixture(""); time_limit_sec = 60).assignment == Dict("x" => 1)
    for invalid in ("<prepro/>", """<prepro consistency="invalid"/>""",
        """<search branching="3-way"/>""", "<search/><search/>", "<search><child/></search>",
        """<search unknown="AC"/>""", """<restarts cutoff="1" type="geometric"/>""",
        """<restarts cutoff="1" type="geometric" factor="3/2"/>""",
        """<restarts cutoff="1" type="geometric" factor="2"/>""",
        """<restarts cutoff="1" type="luby" factor="1.1"/>""",
        """<restarts cutoff="-1" type="luby"/>""")
        @test_throws ArgumentError search_annotations(fixture(invalid))
    end
end

@testitem "Constructed XCSP3 annotation metadata survives XML and JSON generation" tags=[:annotations] begin
    using XCSP3: IntegerVariable

    element(tag, text=""; attrs=Dict{String,String}(), children=CoreElement[]) =
        CoreElement(tag, attrs, text, children)
    shape(node) = (node.tag, node.attributes, node.text, map(shape, node.children))

    wide = big(typemax(Int)) + 7
    variable_advice = element("variables"; children=[
        element("decision", "y x"),
        element("output", "x y"),
        element("varHeuristic"; attrs=Dict("lc" => string(wide)), children=[
            element("static", "y x"),
        ]),
        element("valHeuristic"; children=[
            element("static", "x"; attrs=Dict("order" => "$wide 1")),
            element("max", "y"; attrs=Dict("type" => "value")),
        ]),
    ])
    advice = [
        variable_advice,
        element("filtering", "pin"; attrs=Dict("type" => "FC", "delay" => string(wide))),
        element("filtering"; attrs=Dict("type" => "AC")),
        element("prepro"; attrs=Dict("consistency" => "SAC")),
        element("search"; attrs=Dict("consistency" => "BC", "branching" => "2-way")),
    ]
    expected_variables = (;
        decision=["y", "x"],
        output=["x", "y"],
        variable_order=[(; kind=:static, variables=["y", "x"], criterion=nothing, order=Int[])],
        value_order=[
            (; kind=:static, variables=["x"], criterion=nothing, order=[wide, 1]),
            (; kind=:max, variables=["y"], criterion="value", order=Int[]),
        ],
        last_conflict=wide,
    )
    expected_filters = [
        (; type="FC", constraints=["pin"], delay=wide),
        (; type="AC", constraints=String[], delay=nothing),
    ]

    for (kind, factor) in (("luby", nothing), ("geometric", 11//10))
        restart_attrs = Dict("type" => kind, "cutoff" => string(wide))
        factor === nothing || (restart_attrs["factor"] = "1.1")
        annotation = element("annotations"; children=[advice...,
            element("restarts"; attrs=restart_attrs)])
        instance = Instance(; type="CSP",
            variables=[IntegerVariable("x", [0, 1]), IntegerVariable("y", [0, 1])],
            constraints=[IntensionConstraint("pin", "eq(x,1)")],
            annotations=Dict{String,Any}("element" => annotation))
        xml = write_instance(instance)
        json = write_instance_json(instance)
        @test occursin("<decision>y x</decision>", xml)
        @test occursin("<restarts", xml)
        @test occursin("restarts", json)
        for replay in (parse_instance(xml), parse_instance_json(json))
            @test shape(replay.annotations["element"]) == shape(annotation)
            @test variable_annotations(replay) == expected_variables
            @test filtering_annotations(replay) == expected_filters
            @test search_annotations(replay) ==
                (; prepro="SAC", search=(; consistency="BC", branching="2-way"),
                    restarts=(; type=kind, cutoff=wide, factor))
        end
    end
end

@testitem "XCSP3 constructs integer filtering, branching and restart annotations" tags=[:annotations, :generation] begin
    import XCSP3: IntegerVariable

    leaf(tag, attributes; text="") = CoreElement(tag, attributes, text, CoreElement[])
    variables = [IntegerVariable("x", [0, 2]), IntegerVariable("y", [0, 2])]
    constraints = [IntensionConstraint("pin", "eq(x,y)"), IntensionConstraint("limit", "le(x,2)")]
    function authored(advice...)
        section = CoreElement("annotations", Dict{String,String}(), "", collect(advice))
        return Instance(; type = "CSP", variables, constraints,
            annotations = Dict{String,Any}("element" => section))
    end
    read_back(advice...) = parse_instance(write_instance(authored(advice...); preserve_structure=false))
    filter_type(type; text="pin") = leaf("filtering", Dict("type" => type); text)
    rules(model) = XCSP3._integer_filtering_rules(model)
    wide = big(typemax(Int)) + 7

    named_fc = filter_type("FC")
    default_ac = filter_type("AC"; text="")
    mixed_filters = read_back(named_fc, default_ac)
    @test filtering_annotations(mixed_filters) == [(; type="FC", constraints=["pin"], delay=nothing),
        (; type="AC", constraints=String[], delay=nothing)]
    @test rules(mixed_filters).search == [(1, :domain, 2), (2, :domain, nothing)]
    @test_throws ArgumentError filtering_annotations(read_back(filter_type("FC"; text="missing")))
    @test_throws ArgumentError filtering_annotations(read_back(default_ac, named_fc))

    delayed = read_back(leaf("filtering", Dict("type" => "FC", "delay" => string(wide)); text="pin"))
    @test only(filtering_annotations(delayed)) == (; type="FC", constraints=["pin"], delay=wide)
    @test rules(delayed).search == [(1, :domain, wide)]
    @test_throws ArgumentError filtering_annotations(read_back(leaf("filtering",
        Dict("type" => "FC", "delay" => "-1"); text="pin")))

    for (mode, kind) in (("boundsD", :bounds_domain), ("boundsZ", :bounds_integer), ("boundsR", :bounds_real))
        model = read_back(filter_type(mode))
        @test only(filtering_annotations(model)) == (; type=mode, constraints=["pin"], delay=nothing)
        @test rules(model).search == [(1, kind, nothing)]
        @test_throws ArgumentError filtering_annotations(read_back(leaf("filtering",
            Dict("type" => mode, "delay" => "2"); text="pin")))
    end

    for (mode, kind, delay) in (("FC", :domain, 2), ("BC", :bounds_domain, nothing),
            ("AC", :domain, nothing), ("SAC", :domain, nothing)), branching in ("2-way", "d-way")
        model = read_back(leaf("prepro", Dict("consistency" => mode)),
            leaf("search", Dict("consistency" => mode, "branching" => branching)))
        advice = search_annotations(model)
        @test advice.prepro == mode && advice.search == (; consistency=mode, branching)
        prepared = rules(model)
        @test prepared.preprocessing == prepared.search == [(i, kind, delay) for i in 1:2]
        @test prepared.singleton_preprocessing == prepared.singleton_search == (mode == "SAC")
        @test prepared.binary == (branching == "2-way")
    end
    @test_throws ArgumentError search_annotations(read_back(leaf("prepro", Dict("consistency" => "unknown"))))
    @test_throws ArgumentError search_annotations(read_back(leaf("search", Dict("consistency" => "unknown"))))
    @test_throws ArgumentError search_annotations(read_back(leaf("search", Dict("branching" => "3-way"))))

    for mode in ("PC", "FPWC", "CDC"), tag in ("prepro", "search")
        directive = leaf(tag, Dict("consistency" => mode))
        model = read_back(directive)
        advice = search_annotations(model)
        @test (tag == "prepro" ? advice.prepro : advice.search.consistency) == mode
        prepared = rules(model)
        @test prepared.relational_preprocessing == (tag == "prepro" ? mode : nothing)
        @test prepared.relational_search == (tag == "search" ? mode : nothing)
        @test_throws ArgumentError search_annotations(read_back(directive, directive))
    end

    for (kind, factor) in (("luby", nothing), ("geometric", 11//10))
        attributes = Dict("type" => kind, "cutoff" => string(wide))
        factor === nothing || (attributes["factor"] = "1.1")
        model = read_back(leaf("restarts", attributes))
        expected = (; type=kind, cutoff=wide, factor)
        @test search_annotations(model).restarts == rules(model).restarts == expected
        malformed = merge(attributes, Dict("factor" => "11/10"))
        @test_throws ArgumentError search_annotations(read_back(leaf("restarts", malformed)))
    end
end

@testitem "XCSP3 constructs variable and value heuristic annotations" tags=[:annotations, :generation] begin
    using XCSP3: IntegerVariable

    leaf(tag, text=""; attrs=Dict{String,String}()) = CoreElement(tag, attrs, text, CoreElement[])
    container(tag, children; attrs=Dict{String,String}()) = CoreElement(tag, attrs, "", children)
    variables = [IntegerVariable("x", [0, 1]), IntegerVariable("y", [0, 1, 2])]
    authored(advice) = Instance(; type="CSP", variables,
        annotations=Dict{String,Any}("element" => container("annotations", [advice])))
    cases = (
        ("varHeuristic", "min", "lexico", "", nothing),
        ("varHeuristic", "min", "dom", "", nothing),
        ("valHeuristic", "max", "value", "x", nothing),
        ("varHeuristic", "max", "deg", "", nothing),
        ("varHeuristic", "min", "dom / deg", "", nothing),
        ("varHeuristic", "min", "deg + lexico", "", nothing),
        ("varHeuristic", "static", nothing, "y x", big(typemax(Int)) + 7),
        ("varHeuristic", "max", "wdeg", "x y", nothing),
        ("valHeuristic", "min", "conflicts", "x", nothing),
        ("varHeuristic", "max", "activity", "x y", nothing),
        ("varHeuristic", "max", "impact", "x y", nothing),
        ("varHeuristic", "max", "ddeg", "", nothing),
        ("varHeuristic", "min", "dom/ddeg", "", nothing),
        ("varHeuristic", "min", "dom+ddeg", "", nothing),
        ("varHeuristic", "random", nothing, "", nothing),
        ("valHeuristic", "random", nothing, "", nothing),
        ("varHeuristic", "min", "dom / ddeg / deg", "", nothing),
    )
    for (tag, kind, criterion, scope, lc) in cases
        attrs = isnothing(criterion) ? Dict{String,String}() : Dict("type" => criterion)
        group_attrs = isnothing(lc) ? Dict{String,String}() : Dict("lc" => string(lc))
        directive = leaf(kind, scope; attrs)
        model = authored(container(tag, [directive]; attrs=group_attrs))
        xml = write_instance(model; preserve_structure=false)
        type_attribute = isnothing(criterion) ? "" : " type=\"$criterion\""
        rule_xml = isempty(scope) ? "<$kind$type_attribute/>" : "<$kind$type_attribute>$scope</$kind>"
        lc_attribute = isnothing(lc) ? "" : " lc=\"$lc\""
        @test occursin("<$tag$lc_attribute>$rule_xml</$tag>", xml)
        for replay in (model, parse_instance(xml), parse_instance_json(write_instance_json(model)))
            advice = variable_annotations(replay)
            rules = tag == "varHeuristic" ? advice.variable_order : advice.value_order
            @test only(rules) == (; kind=Symbol(kind), variables=split(scope), criterion, order=Int[])
            @test advice.last_conflict == lc
        end
    end
    for (tag, criterion) in (("varHeuristic", "conflicts"), ("valHeuristic", "dom"))
        directive = leaf("min"; attrs=Dict("type" => criterion))
        @test_throws ArgumentError variable_annotations(authored(container(tag, [directive])))
    end
    static = leaf("static", "x y")
    @test_throws ArgumentError variable_annotations(authored(container("varHeuristic", [static];
        attrs=Dict("lc" => "-1"))))
end

@testitem "XCSP3 constructs weighted directional consistency annotations" tags=[:annotations, :weighted] begin
    using XCSP3

    source = parse_instance("""
        <instance type="WCSP"><variables><var id="x">0..1</var><var id="y">0..1</var></variables>
        <constraints>
          <intension type="soft">mul(4,x)</intension><intension type="soft">mul(4,y)</intension>
          <intension type="soft">mul(3,eq(x,y))</intension>
        </constraints></instance>
        """)
    function authored(tag, consistency)
        directive = CoreElement(tag, Dict("consistency" => consistency), "", CoreElement[])
        annotations = CoreElement("annotations", Dict{String,String}(), "", [directive])
        return Instance(; type="WCSP", variables=source.variables, constraints=source.constraints,
            annotations=Dict{String,Any}("element" => annotations))
    end
    for consistency in ("FDAC", "EDAC", "VAC"), tag in ("prepro", "search")
        original = authored(tag, consistency)
        xml = write_instance(original; preserve_structure=false)
        @test occursin("<$tag consistency=\"$consistency\"/>", xml)
        for replay in (original, parse_instance(xml), parse_instance_json(write_instance_json(original)))
            metadata = search_annotations(replay)
            @test (tag == "prepro" ? metadata.prepro : metadata.search.consistency) == consistency
            result = solve_weighted(replay; time_limit_sec=60)
            @test result.optimality_proven && result.objective_value == 3
            @test verify_weighted_solution(replay, result.assignment, 3)
        end
    end
    @test_throws ArgumentError search_annotations(authored("prepro", "FDAC/EDAC"))
end

function _write_instance_open!(io, tag, attributes)
    print(io, '<', tag)
    for (name, value) in sort!(collect(attributes); by = first)
        print(io, ' ', name, "=\"", _xml_attribute_escape(value), '"')
    end
    print(io, '>')
    return nothing
end

_section_attributes(section) = isnothing(section) ? Dict{String,String}() : copy(section.attributes)

_domain_token(value::Integer) = string(value)
_domain_token(interval::Tuple) = string(first(interval), "..", last(interval))

function _instance_domain_text(domain, validate)
    if validate
        last_bound = nothing
        for entry in domain
            lower, upper = entry isa Tuple ? entry : (entry, entry)
            lower <= upper && (isnothing(last_bound) || last_bound < lower) ||
                throw(ArgumentError("integer domain entries must increase without overlap"))
            last_bound = upper
        end
    end
    return join(_domain_token.(domain), ' ')
end

function _write_instance_variable!(io, variable::IntegerVariable, attributes, validate)
    pop!(attributes, "as", nothing)
    attributes["id"] = variable.id
    _write_instance_open!(io, "var", attributes)
    println(io, _instance_domain_text(variable.domain, validate), "</var>")
end

function _write_instance_variable!(io, variable::VariableArray, attributes, validate)
    pop!(attributes, "as", nothing)
    if validate
        !isempty(variable.size) && all(>(0), variable.size) ||
            throw(ArgumentError("array dimensions must be positive"))
        !isnothing(variable.default_domain) || !isempty(variable.domains) ||
            throw(ArgumentError("an array requires a domain declaration"))
        start = parse(Int, get(attributes, "startIndex", "0"))
        layout = (dimensions = variable.size, starts = fill(start, length(variable.size)))
        rules = _solution_array_domains(variable, layout).rules
        for i in eachindex(rules), j in 1:i-1
            left, right = rules[i][1], rules[j][1]
            any(first(a) > last(b) || first(b) > last(a) for (a,b) in zip(left, right)) ||
                throw(ArgumentError("overlapping domain selectors in array $(variable.id)"))
        end
    end
    attributes["id"] = variable.id
    attributes["size"] = join("[$n]" for n in variable.size)
    _write_instance_open!(io, "array", attributes)
    # The typed fallback is part of the mixed-domain XML as an `others`
    # clause. Retain the explicit clause's precedence when normalizing older
    # input that supplied both a direct default and an explicit clause.
    default = variable.default_domain
    explicit_default = false
    mixed = false
    selectors = sort!(collect(variable.domains); by = first)
    for (selector, domain) in selectors
        if strip(selector) == "others"
            validate && explicit_default && throw(ArgumentError("duplicate others domain for array $(variable.id)"))
            default = domain
            explicit_default = true
            continue
        end
        mixed = true
        print(io, "<domain for=\"", _xml_escape(selector), "\">",
              _instance_domain_text(domain, validate), "</domain>")
    end
    if !isnothing(default)
        text = _instance_domain_text(default, validate)
        mixed ? print(io, "<domain for=\"others\">", text, "</domain>") : print(io, text)
    end
    println(io, "</array>")
    return nothing
end

_write_instance_variable!(io, variable::GenericVariable, attributes, validate) =
    println(io, _element_xml(variable.element))

_has_nested_declaration_id(element::CoreElement) =
    any(child -> haskey(child.attributes, "id") || _has_nested_declaration_id(child), element.children)

_source_variable_declarations(variables::Nothing) = Dict{String,CoreElement}()
_source_variable_declarations(variables::CoreElement) =
    Dict(node.attributes["id"] => node for node in variables.children if haskey(node.attributes, "id"))

function _validate_written_integer_alias(variable, index, layouts, variables, declarations)
    _is_integer_alias(variable) || return nothing
    target = _solution_domain_source(variable, variables, index, declarations)
    if target isa VariableArray || _is_concrete_generic_integer(target, "array")
        get(layouts, variable.id, nothing) !== nothing &&
            layouts[variable.id].dimensions == layouts[target.id].dimensions ||
            throw(ArgumentError("domain alias $(variable.id) has a different shape from $(target.id)"))
    end
    return nothing
end

_instance_reference(name::AbstractString) = name
_instance_reference(ref::VariableRef) = ref.array_id * join("[$index]" for index in ref.indices)

_write_instance_constraint!(io, constraint::CoreConstraint) = _write_core_constraint!(io, constraint)
_write_instance_constraint!(io, constraint::GenericConstraint) = println(io, _element_xml(constraint.element))
_write_instance_constraint!(io, constraint::Union{IntensionConstraint,RegularConstraint,MDDConstraint}) =
    _write_core_constraint!(io, CoreConstraint(constraint))

_instance_table_cell(cell) = cell == "*" ? nothing : cell

function _write_instance_constraint!(io, constraint::ExtensionConstraint)
    isempty(constraint.supports) || isempty(constraint.conflicts) ||
        throw(ArgumentError("extension must use either supports or conflicts"))
    list = _instance_reference.(constraint.list)
    positive = isempty(constraint.conflicts)
    raw = positive ? constraint.supports : constraint.conflicts
    entries = length(list) == 1 ? raw : [Tuple(_instance_table_cell(cell) for cell in row) for row in raw]
    arguments = (; list, entries, positive)
    _validate_extension_table(arguments)
    print(io, "  <extension")
    isempty(constraint.id) || print(io, " id=\"", _xml_attribute_escape(constraint.id), "\"")
    println(io, ">")
    _write_extension_table!(io, arguments)
    println(io, "  </extension>")
    return nothing
end

function _write_instance_objective!(io, objective::Union{MinimizeObjective,MaximizeObjective}, validate)
    tag = objective isa MinimizeObjective ? "minimize" : "maximize"
    attributes = Dict{String,String}()
    isempty(objective.id) || (attributes["id"] = objective.id)
    if objective.type === Expression
        validate && isempty(strip(objective.expression)) &&
            throw(ArgumentError("an expression objective requires an expression"))
        _write_instance_open!(io, tag, attributes)
        print(io, _xml_escape(objective.expression))
    else
        objective_type = only(name for (name, kind) in _OBJECTIVE_TYPES if kind === objective.type)
        names = _instance_reference.(objective.variables)
        validate && isempty(names) && throw(ArgumentError("a specialized objective requires variables"))
        # A compact scope is resolved by the reader against the generated declarations.
        validate && !isempty(objective.coefficients) && !_has_compact_reference(names) &&
            all(_is_scalar_reference, names) && length(names) != length(objective.coefficients) &&
            throw(DimensionMismatch("objective requires one coefficient per variable"))
        attributes["type"] = objective_type
        _write_instance_open!(io, tag, attributes)
        _write_child!(io, "list", _token_list(names))
        isempty(objective.coefficients) || _write_child!(io, "coeffs", _token_list(objective.coefficients))
    end
    println(io, "</$tag>")
end

_write_instance_objective!(io, objective::GenericObjective, validate) =
    println(io, _element_xml(objective.element))

function _framework_section_name(framework)
    framework in ("QCSP", "QCSP+", "QCOP", "QCOP+") && return "quantification"
    framework in ("SCSP", "SCOP") && return "stages"
    framework in ("DisCSP", "DisWCSP") && return "agents"
    return nothing
end

function _write_instance_model!(io, instance, source; validate)
    if validate
        instance.format == "XCSP3" || throw(ArgumentError("expected an XCSP3 instance"))
        isempty(instance.type) || instance.type in XCSP3_FRAMEWORK_TYPES ||
            throw(ArgumentError("unknown XCSP3 framework $(instance.type)"))
        has_objectives = !isnothing(instance.objectives) && !isempty(instance.objectives)
        instance.type == "CSP" && has_objectives && throw(ArgumentError("a CSP cannot have objectives"))
        instance.type == "COP" && !has_objectives && throw(ArgumentError("a COP requires an objective"))
    end
    variables = _instance_section(source, "variables")
    constraints = _instance_section(source, "constraints")
    objectives = _instance_section(source, "objectives")
    declarations = _source_variable_declarations(variables)
    root_attributes = _section_attributes(source)
    root_attributes["format"] = instance.format
    if isempty(instance.type)
        pop!(root_attributes, "type", nothing)
    else
        root_attributes["type"] = instance.type
    end
    _write_instance_open!(io, "instance", root_attributes)
    _write_instance_open!(io, "variables", _section_attributes(variables))
    preceding = Dict{String,Tuple{AbstractVariable,Int}}()
    layouts = validate ? _solution_array_layouts(instance) : nothing
    for (index, variable) in enumerate(instance.variables)
        id = variable.id
        if validate
            occursin(r"\A[A-Za-z][A-Za-z_0-9]*\z", id) || throw(ArgumentError("invalid variable id $id"))
            haskey(preceding, id) && throw(ArgumentError("duplicate variable id $id"))
            _validate_written_integer_alias(variable, index, layouts, preceding, declarations)
            preceding[id] = (variable, index)
        end
        declaration = get(declarations, id, nothing)
        attributes = _section_attributes(declaration)
        _write_instance_variable!(io, variable, attributes, validate)
    end
    println(io, "</variables>")
    _write_instance_open!(io, "constraints", _section_attributes(constraints))
    for constraint in instance.constraints
        _write_instance_constraint!(io, constraint)
    end
    println(io, "</constraints>")
    framework_section = _framework_section_name(instance.type)
    section = isnothing(framework_section) ? nothing : _instance_section(source, framework_section)
    isnothing(section) || println(io, _element_xml(section))
    if !isnothing(instance.objectives)
        _write_instance_open!(io, "objectives", _section_attributes(objectives))
        foreach(objective -> _write_instance_objective!(io, objective, validate), instance.objectives)
        println(io, "</objectives>")
    end
    annotations = _instance_metadata(instance, "element")
    isnothing(annotations) || println(io, _element_xml(annotations))
    println(io, "</instance>")
    return nothing
end

"""Write a structured XCSP3 XML document rooted at an `instance` element."""
function write_instance(source::CoreElement)
    source.tag == "instance" || throw(ArgumentError("XCSP3 document root must be <instance>"))
    return _element_xml(source) * "\n"
end

"""
    write_instance(instance::Instance; preserve_structure=true)

Serialize an XCSP3 instance as XML. Parsed instances retain their XML hierarchy
by default, including groups, blocks, annotations, element aliases and the original selectors.
After editing a parsed model, pass `preserve_structure=false` to serialize its
current declarations and expanded constraints. Element content copied by aliases
is written at each use outside named variable domain aliases. The source quantification,
stages and agents remain in the document. Generated instances serialize
directly from their Julia declarations.
Mixed integer arrays write their default domain as a final `others` clause.
Finite integer domain aliases must refer to an earlier concrete declaration.
"""
function write_instance(instance::Instance; preserve_structure::Bool = true)
    candidate = _instance_metadata(instance, "source")
    source = candidate isa CoreElement ? candidate : nothing
    if preserve_structure && !isnothing(source)
        authored = _instance_metadata(instance, "authored_source")
        xml = write_instance(authored isa CoreElement ? authored : source)
        original = parse_instance(xml)
        render(instance) = sprint(io -> _write_instance_model!(io, instance, source; validate = false))
        render(instance) == render(original) ||
            throw(ArgumentError("instance differs from its retained XML; pass preserve_structure=false to write the edited model"))
        return xml
    end
    return sprint(io -> _write_instance_model!(io, instance, source; validate = true))
end

"""
    generate_framework_instance(framework, section; variables, constraints,
        objectives=nothing, constraint_attributes=Dict(), max_variables=10000,
        max_table_entries=100000, max_domain_values=100000)

Construct and validate a specialized XCSP3 instance from Julia model
declarations and a structured `CoreElement` framework section. Supply
`quantification` for QCSP(+) and QCOP(+), `stages` for SCSP and SCOP, or
`agents` for DisCSP and DisWCSP. Put global probability thresholds or
distributed cost bounds in `constraint_attributes`. Supply stochastic variables
as `GenericVariable` declarations with kind `:stochastic`.

The returned instance supports retained and normalized XML and XCSP3-JSON
exchange. Validation checks the declarations without searching for a solution.
Distributed integer instances also accept domains with infinite endpoints.
QCOP(+) accepts an infinite terminal existential domain bounded by a mandatory
`element` equality with a constant list or matrix.
"""
function generate_framework_instance(framework::AbstractString, section::CoreElement;
        variables::Vector{<:AbstractVariable}, constraints::Vector{<:AbstractConstraint},
        objectives::Union{Nothing,Vector{<:AbstractObjective}} = nothing,
        constraint_attributes::AbstractDict{<:AbstractString,<:AbstractString} = Dict{String,String}(),
        max_variables::Integer = 10000, max_table_entries::Integer = 100000,
        max_domain_values::Integer = 100000)
    expected = _framework_section_name(framework)
    !isnothing(expected) || throw(ArgumentError("unsupported XCSP3 specialized framework $framework"))
    section.tag == expected || throw(ArgumentError("expected <$expected> for $framework"))
    constraint_section = CoreElement("constraints", Dict{String,String}(constraint_attributes), "", CoreElement[])
    source = CoreElement("instance", Dict{String,String}(), "", [constraint_section, section])
    draft = Instance(; type = String(framework), variables, constraints, objectives,
        annotations = Dict{String,Any}("source" => source))
    instance = parse_instance(write_instance(draft; preserve_structure = false))
    if framework in ("QCSP", "QCSP+")
        _prepare_quantified(instance, max_variables)
    elseif framework in ("QCOP", "QCOP+")
        _prepare_qcop(instance, max_variables)
    elseif expected == "stages"
        _prepare_stochastic(instance, max_variables)
    else
        _prepare_distributed(instance, max_variables, max_table_entries, max_domain_values;
            domain_type = _integer_witness_domain_type(instance))
    end
    return instance
end

@testitem "XCSP3 generate an ordered quantifier prefix from Julia declarations" tags=[:instance, :framework_generation] begin
    using XCSP3: IntegerVariable

    element(tag, text = "", children = CoreElement[]) =
        CoreElement(tag, Dict{String,String}(), text, children)
    variables = [IntegerVariable("x", [0, 1]), IntegerVariable("y", [0, 1])]
    constraints = [IntensionConstraint("goal", "eq(x,y)")]
    forall = element("forall", "x")
    exists = element("exists", "y")
    prefix = element("quantification", "", [forall, exists])
    winning = generate_framework_instance("QCSP", prefix; variables, constraints)
    losing = generate_framework_instance("QCSP", element("quantification", "", [exists, forall]);
        variables, constraints)
    @test solve_quantified(winning; time_limit_sec = 60).truth === true
    @test solve_quantified(losing; time_limit_sec = 60).truth === false
    @test write_instance(parse_instance(write_instance(winning))) == write_instance(winning)
    @test_throws ArgumentError generate_framework_instance("SCSP", prefix; variables, constraints)
    @test_throws ArgumentError generate_framework_instance("QCSP", prefix; variables, constraints, max_variables = 1)
    @test_throws ArgumentError generate_framework_instance("QCSP",
        element("quantification", "", [forall, element("exists", "x")]); variables, constraints)
end

@testitem "XCSP3 full instance XML exchange" tags=[:instance, :xml, :core] begin
    using XCSP3
    using XCSP3: IntegerVariable, VariableArray

    original = """
      <instance format="XCSP3" type="CSP">
        <variables>
          <var id="a" class="source">0..2</var>
          <var id="b" as="a"/>
          <array id="x" size="[2]" startIndex="1">
            <domain for="x[1]">1..2</domain><domain for="others">0..1</domain>
          </array>
        </variables>
        <constraints><block class="selected"><group id="different">
          <allDifferent>%0 %1</allDifferent><args>a b</args><args>x[1] x[2]</args>
        </group></block></constraints>
        <annotations><decision><list>x[]</list></decision></annotations>
      </instance>
      """
    instance = parse_instance(original)
    retained = write_instance(instance)
    @test retained == write_instance(instance.annotations["source"])
    @test occursin("<block class=\"selected\"><group id=\"different\">", retained)
    @test occursin("<var as=\"a\" id=\"b\"/>", retained)
    @test occursin("<decision><list>x[]</list></decision>", retained)
    replayed = parse_instance(retained)
    @test replayed.constraints == instance.constraints
    @test write_instance(replayed) == retained
    result = IntegerSolution(:solution, ["a","b","x[1]","x[2]"], [0,1,2,1])
    @test verify_solution(instance, result) == verify_solution(replayed, result)
    @test verify_solution(replayed, result).feasible
    flat = write_instance(instance; preserve_structure=false)
    @test !occursin("<group", flat)
    @test occursin("startIndex=\"1\"", flat)
    @test verify_solution(parse_instance(flat), result).feasible

    push!(instance.constraints, IntensionConstraint("extra", "lt(a,b)"))
    @test_throws ArgumentError write_instance(instance)
    modified = parse_instance(write_instance(instance; preserve_structure=false))
    @test length(modified.constraints) == 3
    @test verify_solution(modified, result).feasible

    bound = big(typemax(Int)) + 10
    model = Instance(type = "COP",
        variables = [IntegerVariable("t", [bound]), VariableArray("y", [2],
            Dict("y[0]" => [0,2], "others" => [1]), nothing)],
        constraints = [ExtensionConstraint(list = ["y[0]","y[1]"], supports = [[0,"*"],[2,"*"]]),
            IntensionConstraint("onlyzero", "eq(y[0],0)")],
        objectives = [MinimizeObjective("cost", Sum, ["t","y[]"], [1,2,3])])
    generated = parse_instance(write_instance(model))
    @test generated.variables[1].domain == [bound]
    @test generated.variables[2].domains["y[0]"] == [0,2]
    solution = IntegerSolution(:optimum, ["t","y[0]","y[1]"], [bound,0,1]; cost = bound + 3)
    @testset "solution/integer_cop_optimum" begin
        @test verify_solution(generated, solution; optimality_budget = 2) ==
              (feasible = true, objective_value = bound + 3, cost_matches = true, optimality = :proven)
    end

    @test_throws ArgumentError write_instance(Instance(type = "CSP", variables = [IntegerVariable("bad", [2,1])]))
    @test_throws ArgumentError write_instance(Instance(type = "CSP", variables = [IntegerVariable("i", [1]), IntegerVariable("i", [1])]))
    overlap = VariableArray("p", [3], Dict("p[0..1]" => [0], "p[1..2]" => [1]), nothing)
    @test_throws ArgumentError write_instance(Instance(type = "CSP", variables = [overlap]))
    @test_throws ArgumentError write_instance(Instance(type = "COP"))
end

@testitem "XCSP3-core generated finite domains, aliases and bounded instances" tags=[:instance, :core_domains] begin
    using XCSP3
    using XCSP3: IntegerVariable, VariableArray

    element(tag, text=""; attrs=Dict{String,String}(), children=CoreElement[]) =
        CoreElement(tag, attrs, text, children)
    function alias(tag, id, target; extra=Dict{String,String}(), text="")
        return GenericVariable(id, :integer, element(tag, text;
            attrs=merge(Dict("id"=>id, "as"=>target), extra)))
    end

    large = big(typemax(Int)) + 7
    a = IntegerVariable("a", [-2, (large, large+1)])
    b = alias("var", "b", "a")
    x = VariableArray("x", [2,2], Dict("x[0][1]"=>[3]), [0,2])
    y = alias("array", "y", "x"; extra=Dict("size"=>"[2][2]", "startIndex"=>"4"))
    p = VariableArray("p", [2], Dict("p[0]"=>[6]), nothing)
    variables = [a, b, x, y, p]
    constraints = [IntensionConstraint("independent", "ne(a,b)"),
        IntensionConstraint("overrides", "eq(x[0][1],y[4][5])")]
    csp = Instance(; type="CSP", variables, constraints)
    xml = write_instance(csp)
    replay = parse_instance(xml)
    result = solve_integer(replay; max_assignments=1000, time_limit_sec=60)
    @testset "integer/finite_domain" begin
        @test occursin(">-2 $large..$(large+1)</var>", xml)
        @test replay.variables[1].domain == a.domain
    end
    @testset "array/finite_mixed_domains" begin
        @test occursin("<domain for=\"x[0][1]\">3</domain><domain for=\"others\">0 2</domain>", xml)
        @test count("<domain for=\"others\">", xml) == 1
        @test result.assignment["x[0][1]"] == 3
    end
    @testset "alias/finite_integer_domain" begin
        @test occursin("<var as=\"a\" id=\"b\"/>", xml)
        @test occursin("<array as=\"x\" id=\"y\" size=\"[2][2]\" startIndex=\"4\"/>", xml)
        @test result.assignment["a"] != result.assignment["b"]
        @test result.assignment["x[0][1]"] == result.assignment["y[4][5]"] == 3
        @test !verify_integer_assignment(replay, merge(result.assignment, Dict("y[4][5]"=>0)); time_limit_sec=60)
    end
    @testset "undefined_variables/sparse_integer_array" begin
        @test result.assignment["p[0]"] == 6 && !haskey(result.assignment, "p[1]")
    end
    @testset "instance/generated_integer_csp and instance/bounded_integer_csp" begin
        @test write_instance(replay; preserve_structure=false) == xml
        @test result.status === :feasible
        @test verify_integer_assignment(replay, result.assignment; time_limit_sec=60)
        @test solve_integer(replay; max_assignments=0, time_limit_sec=60).status === :assignment_limit
    end

    duplicate_default = replace(xml, "<domain for=\"others\">0 2</domain>" =>
        "<domain for=\"others\">0</domain><domain for=\" others \">2</domain>")
    @test_throws ArgumentError parse_instance(duplicate_default)
    legacy = replace(xml, "<domain for=\"x[0][1]\">3</domain><domain for=\"others\">0 2</domain>" =>
        "0 2<domain for=\"x[0][1]\">3</domain>")
    @test write_instance(parse_instance(legacy); preserve_structure=false) == xml
    aliased_child_id = replace(xml, "<domain for=\"x[0][1]\">" => "<domain id=\"inner\" for=\"x[0][1]\">")
    invalid_alias = parse_instance(aliased_child_id)
    @test_throws ArgumentError write_instance(invalid_alias; preserve_structure=false)
    @test_throws ArgumentError solve_integer(invalid_alias; time_limit_sec=60)
    @test_throws ArgumentError validate_solution(
        IntegerSolution(:solution, ["y[4][5]"], [3]); instance=invalid_alias)
    uniform = VariableArray("v", [2], Dict("others"=>[1, 2]), nothing)
    @test occursin("<array id=\"v\" size=\"[2]\">1 2</array>", write_instance(Instance(;
        type="CSP", variables=[uniform])))
    duplicate = VariableArray("v", [2], Dict("others"=>[1], " others "=>[2]), nothing)
    @test_throws ArgumentError write_instance(Instance(; type="CSP", variables=[duplicate]))
    for invalid in ([b,a], [a,b,alias("var","c","b")],
            [a,alias("var","b","a"; text="10")],
            [a,alias("array","y","a"; extra=Dict("size"=>"[2]"))],
            [x,alias("array","y","x"; extra=Dict("size"=>"[2]"))])
        @test_throws ArgumentError write_instance(Instance(; type="CSP", variables=invalid))
    end
    @test_throws ArgumentError write_instance(Instance(; type="CSP",
        variables=[IntegerVariable("overlap", [(0,2),2])]))
    edited = parse_instance(xml)
    edited.variables[2] = IntegerVariable("b", [5])
    @test_throws ArgumentError write_instance(edited)
    @test occursin("<var id=\"b\">5</var>", write_instance(edited; preserve_structure=false))

    cop = Instance(; type="COP", variables=[a,b], constraints=[first(constraints)],
        objectives=[MinimizeObjective("c", "b")])
    optimization = parse_instance(write_instance(cop))
    optimum = solve_integer(optimization; max_assignments=9, time_limit_sec=60)
    @testset "instance/generated_integer_cop and instance/bounded_integer_cop" begin
        @test optimum.optimality_proven && optimum.objective_value == -2
        @test verify_integer_assignment(optimization, optimum.assignment; objective_value=-2,
            require_optimality=true, max_assignments=9, time_limit_sec=60)
        @test !verify_integer_assignment(optimization, optimum.assignment; objective_value=large,
            require_optimality=true, max_assignments=9, time_limit_sec=60)
    end
    impossible = Instance(; type="CSP", variables=[a,b], constraints=[
        first(constraints), IntensionConstraint("equal", "eq(a,b)")])
    @test solve_integer(parse_instance(write_instance(impossible)); max_assignments=9,
        time_limit_sec=60).infeasibility_proven

    structure = element("instance"; attrs=Dict("format"=>"XCSP3","type"=>"CSP"), children=[
        element("variables"; children=[element("var","1..2"; attrs=Dict("id"=>"s")),
            element("var"; attrs=Dict("id"=>"t","as"=>"s"))]),
        element("constraints"; children=[element("block"; attrs=Dict("class"=>"grouped"),
            children=[element("group"; children=[element("intension","lt(%0,%1)"),
                element("args","s t")])])])])
    retained = parse_instance(write_instance(structure))
    @testset "instance/retained_integer_csp, block/classed_block_with_group and group/positional_constraint_template" begin
        @test write_instance(retained) == write_instance(structure)
        @test verify_integer_assignment(retained, Dict("s"=>1,"t"=>2); time_limit_sec=60)
        @test !verify_integer_assignment(retained, Dict("s"=>2,"t"=>1); time_limit_sec=60)
        @test solve_integer(retained; max_assignments=4, time_limit_sec=60).assignment == Dict("s"=>1,"t"=>2)
    end
end

@testitem "XCSP3-core generated objectives preserve integer views and exact costs" tags=[:core, :core_objectives] begin
    using XCSP3
    using XCSP3: IntegerVariable, VariableArray

    variables = [IntegerVariable("x", [1, 2]), IntegerVariable("y", [2]),
        IntegerVariable("c", [-2])]
    expected_assignment = Dict("x" => 1, "y" => 2, "c" => -2)
    generated(objective) = Instance(; type="COP", variables, objectives=[objective])
    function check_optimum(instance, expected)
        for model in (instance, parse_instance(write_instance(instance; preserve_structure=false)))
            result = solve_integer(model; time_limit_sec=60)
            @test result.optimality_proven && result.objective_value == expected
            @test result.assignment == expected_assignment
            @test verify_integer_assignment(model, result.assignment;
                objective_value=expected, require_optimality=true, time_limit_sec=60)
            @test !verify_integer_assignment(model, result.assignment;
                objective_value=999, time_limit_sec=60)
        end
    end
    @testset "functional_objective/integer_atom" begin
        check_optimum(generated(MinimizeObjective("value", "x")), 1)
    end
    @testset "functional_objective/integer_expression" begin
        check_optimum(generated(MaximizeObjective("value", "sub(y,x)")), 1)
    end
    objectives = ((:sum, Sum, "sum", 4, 5), (:minimum, Minimum, "minimum", 2, 1),
        (:maximum, Maximum, "maximum", 2, 4), (:nvalues, NValues, "nValues", 1, 2),
        (:lex, Lex, "lex", (2, 2), (4, 1)))
    @testset "specialized_objective/$variant and view/integer_expression_operand" for (variant, kind, name, typed_score, view_score) in objectives
        check_optimum(generated(MinimizeObjective("value", kind, ["x", "y"], [2, 1])), typed_score)
        @test_throws DimensionMismatch write_instance(
            generated(MinimizeObjective("value", kind, ["x", "y"], [2])))
        source = """
            <instance format="XCSP3" type="COP">
              <variables><var id="x">1..2</var><var id="y">2</var><var id="c">-2</var></variables>
              <constraints/><objectives><minimize type="$name">
                <list>add (x,1) sub(y,1)</list><coeffs>abs(c) x</coeffs>
              </minimize></objectives>
            </instance>
            """
        check_optimum(parse_instance(source), view_score)
        @test_throws DimensionMismatch solve_integer(parse_instance(replace(source, "abs(c) x" => "x")))
        @test_throws ArgumentError solve_integer(parse_instance(replace(source, "sub(y,1)" => "set(y)")))
    end
    compact = Instance(; type="COP",
        variables=[VariableArray("x", [2], Dict{String,XCSP3.Domain}(), [2])],
        objectives=[MinimizeObjective("cost", Sum, [XCSP3.VariableRef("x",[0]), XCSP3.VariableRef("x",[1])], [1, 2])])
    for model in (compact, parse_instance(write_instance(compact)))
        @test solve_integer(model; time_limit_sec=60).objective_value == 6
    end
end

@testitem "XCSP3 normalized exchange retains specialized framework sections" tags=[:instance, :framework_transport] begin
    for (framework, section, metadata) in (
        ("QCSP", "quantification", "<forall>x</forall><exists>y</exists><forall>z</forall>"),
        ("QCSP+", "quantification", """<forall><vars>x</vars></forall>
            <exists><vars>y z</vars><ctrs>original</ctrs></exists>"""),
        ("QCOP", "quantification", """<exists><vars>x y z</vars><minimize>x</minimize></exists>"""),
        ("SCSP", "stages", "<decision>x</decision><stochastic>y</stochastic><decision>z</decision>"),
        ("SCOP", "stages", "<decision>x</decision><stochastic>y</stochastic><decision>z</decision>"),
        ("DisCSP", "agents", """<agent id="a"><vars>x y</vars><ctrs>original</ctrs><comm>b</comm></agent>
            <agent id="b"><vars>z</vars><ctrs>original</ctrs><comm>a</comm></agent>"""),
        ("DisWCSP", "agents", """<agent id="a"><vars>x y z</vars><ctrs>original</ctrs></agent>"""),
    )
        stochastic = framework in ("SCSP", "SCOP") ? """<var id="y" type="stochastic">0..1:1/2</var>""" :
            """<var id="y">0..1</var>"""
        objective = framework == "SCOP" ? "<objectives><minimize>x</minimize></objectives>" : ""
        threshold = framework in ("SCSP", "SCOP") ? """ threshold="1/2" """ : ""
        cost = framework == "DisWCSP" ? """ type="soft" violationCost="2" """ : ""
        source = parse_instance("""
            <instance format="XCSP3" type="$framework">
              <variables><var id="x">0..1</var>$stochastic<var id="z">0..1</var></variables>
              <constraints$threshold><intension id="original"$cost>eq(x,z)</intension></constraints>
              <$section>$metadata</$section>
              $objective
            </instance>
            """)
        expected = XCSP3._instance_section(source.annotations["source"], section)
        push!(source.constraints, IntensionConstraint("added", "le(x,z)"))
        xml = write_instance(source; preserve_structure = false)
        for replayed in (parse_instance(xml), parse_instance_json(write_instance_json(source; preserve_structure = false)))
            retained = XCSP3._instance_section(replayed.annotations["source"], section)
            @test retained isa CoreElement
            @test XCSP3._element_xml(retained) == XCSP3._element_xml(expected)
            @test length(replayed.constraints) == 2
            @test replayed.constraints[2].id == "added"
        end
    end
end

@testitem "Extension XML agrees with core serialization" begin
    for id in ("", "a&b")
        list = ["x", "y"]
        table = ExtensionConstraint(; id, list, supports = [[0, 1]])
        core = XCSP3.CoreConstraint(isempty(id) ? nothing : id, :extension,
            (; list, entries = [(0, 1)], positive = true))
        xml = sprint(XCSP3._write_instance_constraint!, table)
        @test xml == sprint(XCSP3._write_core_constraint!, core)
        @test isempty(id) || occursin("a&amp;b", xml)
    end
end
