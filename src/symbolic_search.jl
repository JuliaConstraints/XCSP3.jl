const _SymbolicTableCell = Union{String,Nothing,Vector{String}}

function _symbolic_atom(value)
    value isa AbstractString || throw(ArgumentError("an XCSP3 symbol must be a string"))
    value = strip(value)
    occursin(r"\A[A-Za-z][A-Za-z_0-9]*\z", value) ||
        throw(ArgumentError("invalid XCSP3 symbol $value"))
    return String(value)
end

function _symbolic_domain(text)
    values = _symbolic_atom.(split(text))
    !isempty(values) && allunique(values) ||
        throw(ArgumentError("a supported XCSP3 symbolic domain must contain distinct values"))
    return values
end

function _symbolic_domains(variables, layouts, max_variables, max_domain_values)
    names = String[]
    values = Dict{String,Vector{String}}()
    declarations = Dict{String,GenericVariable}()
    function add(name, domain)
        length(domain) <= max_domain_values || throw(ArgumentError("XCSP3 symbolic domain value budget exceeded"))
        max_domain_values -= length(domain)
        push!(names, name)
        values[name] = domain
    end
    for variable in variables
        variable isa GenericVariable ||
            throw(ArgumentError("unsupported XCSP3 symbolic variable declaration"))
        id, element = variable.id, variable.element
        _symbolic_atom(id)
        attributes = element.tag == "var" ? ("id", "type", "as") : ("id", "type", "as", "size", "startIndex")
        element.tag in ("var", "array") && get(element.attributes, "id", nothing) == id &&
            get(element.attributes, "type", nothing) == "symbolic" &&
            all(key -> key in attributes, keys(element.attributes)) ||
            throw(ArgumentError("unsupported XCSP3 symbolic declaration"))
        haskey(declarations, id) && throw(ArgumentError("duplicate XCSP3 symbolic variable $id"))
        alias = get(element.attributes, "as", nothing)
        source = variable
        if !isnothing(alias)
            target = get(declarations, alias, nothing)
            isnothing(target) &&
                throw(ArgumentError("symbolic alias $id requires an earlier matching declaration"))
            target.element.tag == element.tag &&
                !haskey(target.element.attributes, "as") &&
                isempty(element.children) && isempty(element.text) ||
                throw(ArgumentError("symbolic alias $id requires an earlier matching declaration"))
            source = target
        end
        declarations[id] = variable
        body = source.element
        if element.tag == "var"
            max_variables > 0 || throw(ArgumentError("XCSP3 variable budget exceeded"))
            isempty(body.children) || throw(ArgumentError("invalid symbolic scalar domain"))
            add(id, _symbolic_domain(body.text))
            max_variables -= 1
            continue
        end
        layout = get(layouts, id, nothing)
        source_layout = get(layouts, source.id, nothing)
        isnothing(layout) && throw(ArgumentError("missing symbolic array layout for $id"))
        isnothing(source_layout) && throw(ArgumentError("missing symbolic array source layout for $id"))
        layout.dimensions == source_layout.dimensions ||
            throw(ArgumentError("symbolic array $id requires a matching shape"))
        count = prod(big, layout.dimensions)
        count <= max_variables || throw(ArgumentError("XCSP3 variable budget exceeded"))
        max_variables -= Int(count)
        domains = Dict{String,Vector{String}}()
        default = isempty(body.text) ? nothing : _symbolic_domain(body.text)
        for child in body.children
            child.tag == "domain" && isempty(child.children) && Set(keys(child.attributes)) == Set(("for",)) ||
                throw(ArgumentError("unsupported symbolic array domain"))
            selectors = strip(child.attributes["for"])
            !isempty(selectors) && !haskey(domains, selectors) &&
                !(selectors == "others" && !isnothing(default)) ||
                throw(ArgumentError("duplicate or empty symbolic array selector"))
            domains[selectors] = _symbolic_domain(child.text)
        end
        rules = _solution_array_domains(source.id, domains, default, source_layout)
        for indices in CartesianIndices(Tuple(layout.dimensions))
            offsets = Tuple(indices) .- 1
            source_indices = Base.Checked.checked_add.(Tuple(source_layout.starts), offsets)
            domain = _solution_cell_domain(rules, source_indices, source.id)
            isnothing(domain) && continue
            declared_indices = Base.Checked.checked_add.(Tuple(layout.starts), offsets)
            add(id * join("[$i]" for i in declared_indices), domain)
        end
    end
    return (; names, values, max_variables, max_domain_values)
end

abstract type _SourcePredicate end

struct _SymbolicPredicate{F,L} <: _SourcePredicate
    scope::Vector{String}
    accepts::F
    lowering::L
end

_SymbolicPredicate(scope, accepts) = _SymbolicPredicate(scope, accepts, nothing)

struct _IntegerPredicate{C} <: _SourcePredicate
    body::C
end

struct _LogicalPredicate <: _SourcePredicate
    semantic::Symbol
    children::Vector{_SourcePredicate}
    controller::Union{Nothing,Pair{String,String}}
end

_predicate_truth(predicate::_SymbolicPredicate, assignment, domains) = predicate.accepts(assignment)
_predicate_truth(predicate::_IntegerPredicate, assignment, domains) =
    _verify_core_constraint(predicate.body, assignment, domains)

function _predicate_truth(predicate::_LogicalPredicate, assignment, domains)
    children = map(child -> _predicate_truth(child, assignment, domains), predicate.children)
    value = _logical_truth(predicate.semantic, children)
    isnothing(predicate.controller) && return value
    attribute, name = predicate.controller
    return _reified_truth(Symbol(attribute), assignment[name] == 1, value)
end

_source_predicate_scope!(scope, predicate::_SymbolicPredicate, domains) = union!(scope, predicate.scope)
_source_predicate_scope!(scope, predicate::_IntegerPredicate, domains) =
    _quantified_scope!(scope, predicate.body, domains, identity)

function _source_predicate_scope!(scope, predicate::_LogicalPredicate, domains)
    isnothing(predicate.controller) || push!(scope, last(predicate.controller))
    foreach(child -> _source_predicate_scope!(scope, child, domains), predicate.children)
    return nothing
end

function _symbolic_constraint_element(constraint::CoreConstraint)
    if hasproperty(constraint.arguments, :element)
        return constraint.arguments.element::CoreElement
    end
    xml = sprint(io -> _write_core_constraint!(io, constraint))
    return _core_element(EzXML.root(_parse_xml(xml)))
end

function _symbolic_table_cell(text::AbstractString)
    cell = strip(text)
    cell == "*" && return nothing
    if startswith(cell, '{') && endswith(cell, '}')
        values = _symbolic_atom.(split(chop(cell; head = 1, tail = 1), ','))
        allunique(values) || throw(ArgumentError("duplicate symbolic table cell value"))
        return values
    end
    return _symbolic_atom(cell)
end

@testitem "XCSP3 symbolic source verification and bounded search" tags=[:symbolic, :solver] begin
    using XCSP3

    xml = """
        <instance format="XCSP3" type="CSP">
          <variables>
            <var id="x" type="symbolic">blue red</var>
            <var id="y" type="symbolic" as="x"/>
            <array id="a" size="[2]" startIndex="2" type="symbolic">
              <domain for="a[2]">blue red</domain><domain for="others">green</domain>
            </array>
            <array id="z" size="[2]" startIndex="4" type="symbolic" as="a"/>
          </variables>
          <constraints>
            <extension><list>x y a[3]</list><supports>(red,{blue,green},green)</supports></extension>
            <extension><list>x y a[3]</list><conflicts>(red,red,*)</conflicts></extension>
            <extension><list>x</list><conflicts>blue</conflicts></extension>
            <allDifferent><list>x y a[2]</list><except>blue</except></allDifferent>
            <allEqual>x z[4]</allEqual>
            <instantiation><list>a[]</list><values>blue green</values></instantiation>
          </constraints>
        </instance>
        """
    expected = Dict("x" => "red", "y" => "blue", "a[2]" => "blue", "a[3]" => "green",
        "z[4]" => "red", "z[5]" => "green")
    instance = parse_instance(xml)
    @test verify_symbolic_solution(instance, expected)
    @test !verify_symbolic_solution(instance, merge(expected, Dict("z[4]" => "blue")))
    @test !verify_symbolic_solution(instance, merge(expected, Dict("y" => "green")))
        @test verify_symbolic_solution(instance, filter(pair -> first(pair) != "z[5]", expected))
        @test !verify_symbolic_solution(instance, filter(pair -> first(pair) != "z[4]", expected))
    for preserve_structure in (false, true)
        roundtrip = parse_instance(write_instance(instance; preserve_structure))
        result = solve_symbolic(roundtrip; max_assignments = 16, time_limit_sec = 60)
        @test result.status === :feasible
        @test result.assignment == expected
        @test result.search_space == 16
    end
    impossible = parse_instance(replace(xml, "<conflicts>(red,red,*)" => "<conflicts>(red,blue,*)"))
    @test solve_symbolic(impossible; max_assignments = 16, time_limit_sec = 60).infeasibility_proven
    @test solve_symbolic(impossible; max_assignments = 15, time_limit_sec = 60).status === :assignment_limit
    @test solve_symbolic(impossible; time_limit_sec = 0).status === :time_limit
    @test_throws ArgumentError solve_symbolic(instance; max_variables = 5)
    @test_throws ArgumentError solve_symbolic(instance; max_domain_values = 9)
    @test_throws ArgumentError verify_symbolic_solution(parse_instance(replace(xml, "blue red</var>" => "blue blue</var>")), expected)
    @test_throws DimensionMismatch verify_symbolic_solution(parse_instance(replace(xml, "red,{blue,green},green" => "red,blue")), expected)
    @test_throws ArgumentError verify_symbolic_solution(parse_instance(replace(xml,
        "(red,{blue,green},green)" => "(red,red,green)(red,blue,green)")), expected)
    @test_throws ArgumentError solve_symbolic(parse_instance(replace(xml, "<allEqual>x z[4]</allEqual>" =>
        "<intension>eq(add(x,1),z[4])</intension>")))
end

_symbolic_matches(::Nothing, value) = true
_symbolic_matches(cell::String, value) = cell == value
_symbolic_matches(cell::Vector{String}, value) = value in cell

@testitem "XCSP3 symbolic automata preserve language semantics through exchange" tags=[:full, :symbolic] begin
    using XCSP3
    for family in (:regular, :mdd)
        @test :finite_symbolic_reference in coverage_entry(family, :symbolic_labels).execution_profiles
    end
    fixture = """
        <instance format="XCSP3" type="CSP">
          <variables><array id="x" type="symbolic" size="[2]">blue red</array></variables>
          <constraints>
            <regular><list>x[]</list><transitions>(a,red,b)(a,red,c)(b,blue,d)(c,red,d)</transitions><start>a</start><final>d</final></regular>
            <mdd><list>x[]</list><transitions>(root,red,middle)(middle,blue,terminal)</transitions></mdd>
          </constraints>
        </instance>
        """
    model = parse_instance(fixture)
    expected = Dict("x[0]" => "red", "x[1]" => "blue")
    for candidate in (model, parse_instance(write_instance(model; preserve_structure=false)),
            parse_instance_json(write_instance_json(model; preserve_structure=false)))
        @test verify_symbolic_solution(candidate, expected)
        @test !verify_symbolic_solution(candidate, Dict("x[0]" => "red", "x[1]" => "red"))
        @test solve_symbolic(candidate; time_limit_sec=60).assignment == expected
    end
    malformed = parse_instance(replace(fixture, "(middle,blue,terminal)" => "(middle,blue,root)"))
    @test_throws ArgumentError verify_symbolic_solution(malformed, expected)

    leaf(tag, value) = CoreElement(tag, Dict{String,String}(), value, CoreElement[])
    for (family, transitions, endpoints, accepted) in (
        (:regular, "(a,red,b)(a,red,c)(b,blue,d)(c,red,d)",
            [leaf("start", "a"), leaf("final", "d")], (("red", "red"), ("red", "blue"))),
        (:mdd, "(root,red,middle)(middle,blue,terminal)", CoreElement[], (("red", "blue"),)),
    )
        children = [leaf("list", "x[0] x[1]"), leaf("transitions", transitions), endpoints...]
        element = CoreElement(string(family), Dict{String,String}(), "", children)
        rule = CoreConstraint(nothing, family, (; element))
        @test validate_core_constraint(rule)
        authored = Instance(; type="CSP", model.variables, constraints=[rule])
        xml = write_instance(authored; preserve_structure=false)
        @test occursin("<transitions>$transitions</transitions>", xml)
        parsed = parse_instance(xml)
        @test only(parsed.constraints).semantic === family
        for candidate in (authored, parsed, parse_instance_json(write_instance_json(parsed)))
            for left in ("blue", "red"), right in ("blue", "red")
                @test verify_symbolic_solution(candidate, Dict("x[0]"=>left, "x[1]"=>right)) ==
                    ((left, right) in accepted)
            end
            result = solve_symbolic(candidate; time_limit_sec=60)
            @test (result.assignment["x[0]"], result.assignment["x[1]"]) in accepted
        end
    end
end

@testitem "XCSP3 constructs symbolic tables, list predicates and reification" tags=[:full, :symbolic, :generation] begin
    using XCSP3: AbstractVariable, IntegerVariable

    leaf(tag, text; attrs=Dict{String,String}()) = CoreElement(tag, attrs, text, CoreElement[])
    function declaration(name)
        attributes = Dict("id" => name, "type" => "symbolic")
        return GenericVariable(name, :symbolic, leaf("var", "blue green red"; attrs=attributes))
    end
    variables = [declaration(name) for name in ("x", "y")]
    function authored(semantic, tag, args...; attrs=Dict{String,String}(), vars=variables)
        element = CoreElement(tag, attrs, "", collect(args))
        constraint = CoreConstraint(nothing, semantic, (; element), attrs)
        return Instance(; type="CSP", variables=vars, constraints=[constraint])
    end
    assignment(x, y) = Dict("x" => x, "y" => y)
    colors = ("blue", "green", "red")
    function replay(model, fragment)
        xml = write_instance(model; preserve_structure=false)
        @test occursin(fragment, xml)
        return (model, parse_instance(xml), parse_instance_json(write_instance_json(model)))
    end
    list = leaf("list", "x y")
    cases = (
        ("x", "supports", "red", (x,y) -> x == "red"),
        ("x", "conflicts", "red", (x,y) -> x != "red"),
        ("x y", "supports", "(blue,green)(red,blue)", (x,y) -> (x,y) in (("blue","green"), ("red","blue"))),
        ("x y", "conflicts", "(red,blue)", (x,y) -> (x,y) != ("red","blue")),
        ("x y", "supports", "(red,*)", (x,y) -> x == "red"),
        ("x y", "supports", "(red,{blue,green})", (x,y) -> x == "red" && y in ("blue", "green")),
    )
    for (scope, polarity, rows, accepts) in cases
        model = authored(:extension, "extension", leaf("list", scope), leaf(polarity, rows))
        for source in replay(model, "<extension><list>$scope</list><$polarity>$rows</$polarity></extension>")
            for x in colors, y in colors
                @test verify_symbolic_solution(source, assignment(x,y)) == accepts(x,y)
            end
        end
        invalid = authored(:extension, "extension", leaf("list", "$scope missing"), leaf(polarity, rows))
        @test_throws ArgumentError solve_symbolic(invalid; time_limit_sec=60)
    end
    short_row = authored(:extension, "extension", list, leaf("supports", "(red)"))
    @test_throws DimensionMismatch solve_symbolic(short_row; time_limit_sec=60)

    predicates = (
        (:all_equal, "allEqual", "", (), (x,y) -> x == y),
        (:all_different, "allDifferent", "", (), (x,y) -> x != y),
        (:all_different, "allDifferent", "<except>blue</except>", (leaf("except", "blue"),),
            (x,y) -> x != y || x == "blue"),
        (:instantiation, "instantiation", "<values>red green</values>", (leaf("values", "red green"),),
            (x,y) -> (x,y) == ("red","green")),
    )
    for (semantic, tag, suffix, args, accepts) in predicates
        model = authored(semantic, tag, list, args...)
        for source in replay(model, "<$tag><list>x y</list>$suffix</$tag>")
            for x in colors, y in colors
                @test verify_symbolic_solution(source, assignment(x,y)) == accepts(x,y)
            end
        end
        invalid = authored(semantic, tag, leaf("list", "x missing"), args...)
        @test_throws ArgumentError solve_symbolic(invalid; time_limit_sec=60)
    end
    for (attribute, relation) in (("reifiedBy", ==), ("hreifiedFrom", (flag, body) -> !flag || body),
            ("hreifiedTo", (flag, body) -> !body || flag))
        attrs = Dict(attribute => "flag")
        model = authored(:extension, "extension", leaf("list", "x"), leaf("supports", "red");
            attrs, vars=AbstractVariable[variables[1], IntegerVariable("flag", [0, 1])])
        for source in replay(model, "<extension $attribute=\"flag\"><list>x</list><supports>red</supports></extension>")
            for x in colors, flag in 0:1
                witness = Dict("x" => x, "flag" => flag)
                @test verify_symbolic_solution(source, witness) == relation(flag == 1, x == "red")
            end
        end
        invalid = authored(:extension, "extension", leaf("list", "x"), leaf("supports", "red");
            attrs, vars=AbstractVariable[variables[1], IntegerVariable("flag", [0, 1, 2])])
        @test_throws ArgumentError solve_symbolic(invalid; time_limit_sec=60)
    end
end

@testitem "XCSP3 constructs symbolic domains and table-content aliases" tags=[:full, :symbolic, :generation] begin
    using XCSP3

    leaf(tag, text=""; attrs=Dict{String,String}()) = CoreElement(tag, attrs, text, CoreElement[])
    function declaration(tag, name, text=""; attrs=Dict{String,String}(), children=CoreElement[])
        attributes = merge(attrs, Dict("id" => name, "type" => "symbolic"))
        return GenericVariable(name, :symbolic, CoreElement(tag, attributes, text, children))
    end
    scalar = declaration("var", "x", "blue red")
    scalar_alias = declaration("var", "y"; attrs=Dict("as" => "x"))
    array = declaration("array", "a"; attrs=Dict("size" => "[2]", "startIndex" => "2"),
        children=[leaf("domain", "blue red"; attrs=Dict("for" => "a[2]")),
            leaf("domain", "green"; attrs=Dict("for" => "others"))])
    array_alias = declaration("array", "z"; attrs=Dict("size" => "[2]", "startIndex" => "4", "as" => "a"))
    domains = Instance(; type="CSP", variables=[scalar, scalar_alias, array, array_alias])
    xml = write_instance(domains; preserve_structure=false)
    @test occursin("<var id=\"x\" type=\"symbolic\">blue red</var>", xml)
    @test occursin("<var as=\"x\" id=\"y\" type=\"symbolic\"/>", xml)
    @test occursin("<array id=\"a\" size=\"[2]\" startIndex=\"2\" type=\"symbolic\">", xml)
    @test occursin("<domain for=\"a[2]\">blue red</domain><domain for=\"others\">green</domain>", xml)
    @test occursin("<array as=\"a\" id=\"z\" size=\"[2]\" startIndex=\"4\" type=\"symbolic\"/>", xml)
    witness = Dict("x" => "red", "y" => "blue", "a[2]" => "blue", "a[3]" => "green",
        "z[4]" => "red", "z[5]" => "green")
    for model in (domains, parse_instance(xml), parse_instance_json(write_instance_json(domains)))
        @test verify_symbolic_solution(model, witness)
        for (name, value) in (("x", "green"), ("y", "green"), ("a[2]", "green"), ("a[3]", "blue"),
                ("z[4]", "green"), ("z[5]", "red"))
            @test !verify_symbolic_solution(model, merge(witness, Dict(name => value)))
        end
    end
    duplicate = declaration("var", "x", "red red")
    out_of_range = declaration("array", "a"; attrs=Dict("size" => "[2]", "startIndex" => "2"),
        children=[leaf("domain", "red"; attrs=Dict("for" => "a[1]"))])
    wrong_shape = declaration("array", "z"; attrs=Dict("size" => "[3]", "as" => "a"))
    for variables in ([duplicate], [out_of_range], [array, wrong_shape], [scalar_alias, scalar])
        @test_throws ArgumentError solve_symbolic(Instance(; type="CSP", variables); time_limit_sec=60)
    end

    function extension(scope, rows)
        element = CoreElement("extension", Dict{String,String}(), "", [leaf("list", scope), rows])
        return CoreConstraint(nothing, :extension, (; element))
    end
    support = extension("x a[3]", leaf("supports", "(red,green)"; attrs=Dict("id" => "palette")))
    function authored_alias(target)
        conflict = extension("y z[5]", leaf("conflicts"; attrs=Dict("as" => target)))
        return Instance(; type="CSP", variables=domains.variables, constraints=[support, conflict])
    end
    original = authored_alias("palette")
    alias_xml = write_instance(original; preserve_structure=false)
    @test occursin("<supports id=\"palette\">(red,green)</supports>", alias_xml)
    @test occursin("<conflicts as=\"palette\"/>", alias_xml)
    for model in (parse_instance(alias_xml), parse_instance_json(write_instance_json(original)))
        @test verify_symbolic_solution(model, witness)
        @test !verify_symbolic_solution(model, merge(witness, Dict("y" => "red")))
        @test !verify_symbolic_solution(model, merge(witness, Dict("x" => "blue")))
        @test solve_symbolic(model; time_limit_sec=60).status === :feasible
    end
    @test_throws ArgumentError parse_instance(write_instance(authored_alias("missing"); preserve_structure=false))
end

@testitem "XCSP3 constructs explicit costs of symbolic predicates" tags=[:full, :symbolic, :generation] begin
    using XCSP3: AbstractVariable, IntegerVariable

    leaf(tag, text; attrs=Dict{String,String}()) = CoreElement(tag, attrs, text, CoreElement[])
    node(tag, attrs, children...) = CoreElement(tag, attrs, "", collect(children))
    color = GenericVariable("color", :symbolic,
        leaf("var", "blue red"; attrs=Dict("id" => "color", "type" => "symbolic")))
    variables = AbstractVariable[color, IntegerVariable("x", [0, 1]), IntegerVariable("c", [0, 1, 2, 3])]
    table = [leaf("list", "color"), leaf("supports", "red")]
    function authored(tag, children, target; attrs=Dict("type" => "soft"))
        constraint = CoreConstraint(nothing, Symbol(tag), (; element=node(tag, attrs,
            children..., leaf("cost", target))), attrs)
        return Instance(; type="CSP", variables, constraints=[constraint])
    end
    cases = (
        ("extension", table, Dict("type" => "soft", "violationCost" => "3"),
            "<extension type=\"soft\" violationCost=\"3\"><list>color</list><supports>red</supports><cost>c</cost></extension>",
            (red, x) -> red ? 0 : 3),
        ("and", [node("extension", Dict{String,String}(), table...), leaf("intension", "eq(x,1)")],
            Dict("type" => "soft"), "<intension>eq(x,1)</intension><cost>c</cost></and>",
            (red, x) -> Int(!red) + Int(x != 1)),
    )
    for (tag, children, attrs, fragment, cost) in cases
        model = authored(tag, children, "c"; attrs)
        xml = write_instance(model; preserve_structure=false)
        @test occursin(fragment, xml)
        for replay in (model, parse_instance(xml), parse_instance_json(write_instance_json(model)))
            for value in ("blue", "red"), x in 0:1, c in 0:3
                witness = Dict("color" => value, "x" => x, "c" => c)
                @test verify_symbolic_solution(replay, witness) == (c == cost(value == "red", x))
            end
        end
        @test_throws ArgumentError solve_symbolic(authored(tag, children, "missing"; attrs); time_limit_sec=60)
    end
end

@testitem "XCSP3 symbolic counting supports references and exceptions" tags=[:full, :symbolic] begin
    using XCSP3
    @test :finite_symbolic_reference in coverage_entry(:count, :symbolic_values).execution_profiles
    @test :finite_symbolic_reference in coverage_entry(:nvalues, :symbolic_exceptions).execution_profiles
    fixture = """
        <instance format="XCSP3" type="CSP">
          <variables>
            <array id="x" type="symbolic" size="[3]">blue red yellow</array>
            <var id="color" type="symbolic">red</var>
            <var id="limit">1..2</var>
          </variables>
          <constraints>
            <count><list>x[]</list><values>color blue</values><condition>(eq,limit)</condition></count>
            <nValues><list>x[]</list><except>yellow</except><condition>(in,1..2)</condition></nValues>
          </constraints>
        </instance>
        """
    model = parse_instance(fixture)
    leaf(tag, value) = CoreElement(tag, Dict{String,String}(), value, CoreElement[])
    count_rule(condition) = CoreConstraint(nothing, :count,
        (; element=CoreElement("count", Dict{String,String}(), "",
            [leaf("list", "x[]"), leaf("values", "color blue"), leaf("condition", condition)])))
    authored(condition) = Instance(; type="CSP", variables=model.variables,
        constraints=[count_rule(condition), last(model.constraints)])
    direct = authored("(eq,limit)")
    @test_throws ArgumentError solve_symbolic(authored("(eq,color)"); time_limit_sec=60)
    expected = Dict{String,Any}("x[0]" => "blue", "x[1]" => "red", "x[2]" => "yellow",
        "color" => "red", "limit" => 2)
    for candidate in (model, direct, parse_instance(write_instance(direct; preserve_structure=false)),
            parse_instance_json(write_instance_json(direct; preserve_structure=false)))
        @test verify_symbolic_solution(candidate, expected)
        @test !verify_symbolic_solution(candidate, merge(expected, Dict("limit" => 1)))
        @test !verify_symbolic_solution(candidate, merge(expected,
            Dict("x[0]" => "yellow", "x[1]" => "yellow", "limit" => 1)))
        result = solve_symbolic(candidate; time_limit_sec=60)
        @test verify_symbolic_solution(candidate, result.assignment)
    end

    declaration = CoreElement("array", Dict("id" => "x", "type" => "symbolic", "size" => "[3]"),
        "blue red yellow", CoreElement[])
    function nvalues(condition)
        variable = GenericVariable("x", :symbolic, declaration)
        body = CoreElement("nValues", Dict{String,String}(), "",
            [leaf("list", "x[]"), leaf("except", "yellow"), leaf("condition", condition)])
        return Instance(; type="CSP", variables=[variable],
            constraints=[CoreConstraint(nothing, :nvalues, (; element=body))])
    end
    exceptions = nvalues("(eq,1)")
    xml = write_instance(exceptions; preserve_structure=false)
    @test occursin("<nValues><list>x[]</list><except>yellow</except><condition>(eq,1)</condition></nValues>", xml)
    colors = ("blue", "red", "yellow")
    for candidate in (exceptions, parse_instance(xml), parse_instance_json(write_instance_json(exceptions)))
        for values in Iterators.product(colors, colors, colors)
            witness = Dict("x[$(i-1)]" => value for (i, value) in enumerate(values))
            @test verify_symbolic_solution(candidate, witness) == (length(Set(values) ∩ Set(("blue", "red"))) == 1)
        end
        solved = solve_symbolic(candidate; time_limit_sec=60)
        @test solved.status === :feasible && verify_symbolic_solution(candidate, solved.assignment)
    end
    @test_throws ArgumentError solve_symbolic(nvalues("(eq,missing)"); time_limit_sec=60)
end

@testitem "XCSP3 symbolic grammars accept recursive and general productions" tags=[:full, :symbolic, :grammar] begin
    using XCSP3
    @test :finite_symbolic_reference in coverage_entry(:grammar, :symbolic_terminals).execution_profiles
    base = parse_instance("""
        <instance format="XCSP3" type="CSP">
          <variables><array id="x" type="symbolic" size="[2]">blue red yellow</array></variables>
          <constraints/>
        </instance>
        """)
    leaf(tag, value) = CoreElement(tag, Dict{String,String}(), value, CoreElement[])
    function fixture(rules; terminals="red blue")
        element = CoreElement("grammar", Dict{String,String}(), "",
            [leaf("list", "x[]"), leaf("terminal", terminals), leaf("rules", rules), leaf("start", "S")])
        rule = CoreConstraint(nothing, :grammar, (; element))
        return Instance(; type="CSP", variables=base.variables, constraints=[rule])
    end
    expected = Dict("x[0]" => "red", "x[1]" => "blue")
    for model in (fixture("(S,red A)(A,A)(A,B blue)(B,)"), fixture("(S,A B)(A B,red blue)"))
        for candidate in (model, parse_instance(write_instance(model; preserve_structure=false)),
                parse_instance_json(write_instance_json(model; preserve_structure=false)))
            @test verify_symbolic_solution(candidate, expected)
            @test !verify_symbolic_solution(candidate, Dict("x[0]" => "red", "x[1]" => "yellow"))
            @test solve_symbolic(candidate; time_limit_sec=60).assignment == expected
        end
    end
    @test solve_symbolic(fixture("(S,A B)(A B,red blue)"); max_grammar_work=0,
        time_limit_sec=60).status === :resource_limit
    @test_throws ArgumentError solve_symbolic(fixture("(S,red blue)"; terminals="red red"); time_limit_sec=60)
end

@testitem "XCSP3 symbolic cardinality preserves open and closed value lists" tags=[:full, :symbolic] begin
    using XCSP3
    @test :finite_symbolic_reference in coverage_entry(:cardinality, :symbolic_occurrences).execution_profiles
    fixture = """
        <instance format="XCSP3" type="CSP">
          <variables>
            <array id="x" type="symbolic" size="[3]">blue red yellow</array>
            <array id="color" type="symbolic" size="[1]">red</array>
            <var id="n">1..2</var>
          </variables>
          <constraints>
            <cardinality><list>x[]</list><values closed="true">blue color[]</values>
              <occurs>1..2 n</occurs></cardinality>
          </constraints>
        </instance>
        """
    model = parse_instance(fixture)
    leaf(tag, value; attributes=Dict{String,String}()) = CoreElement(tag, attributes, value, CoreElement[])
    cardinality(occurs) = CoreConstraint(nothing, :cardinality,
        (; element=CoreElement("cardinality", Dict{String,String}(), "",
            [leaf("list", "x[]"), leaf("values", "blue color[]"; attributes=Dict("closed"=>"true")),
                leaf("occurs", occurs)])))
    authored(occurs) = Instance(; type="CSP", variables=model.variables, constraints=[cardinality(occurs)])
    direct = authored("1..2 n")
    @test_throws DimensionMismatch solve_symbolic(authored("n"); time_limit_sec=60)
    expected = Dict{String,Any}("x[0]" => "blue", "x[1]" => "blue", "x[2]" => "red",
        "color[0]" => "red", "n" => 1)
    with_untracked = merge(expected, Dict("x[1]" => "yellow"))
    for candidate in (model, direct, parse_instance(write_instance(direct; preserve_structure=false)),
            parse_instance_json(write_instance_json(direct; preserve_structure=false)))
        @test verify_symbolic_solution(candidate, expected)
        @test !verify_symbolic_solution(candidate, with_untracked)
        @test !verify_symbolic_solution(candidate, merge(expected, Dict("n" => 2)))
        result = solve_symbolic(candidate; time_limit_sec=60)
        @test verify_symbolic_solution(candidate, result.assignment)
    end
    open = parse_instance(replace(fixture, "closed=\"true\"" => "closed=\"false\""))
    @test verify_symbolic_solution(open, with_untracked)
end

@testitem "XCSP3 symbolic precedence follows explicit declaration order" tags=[:full, :symbolic] begin
    using XCSP3
    @test :finite_symbolic_reference in coverage_entry(:precedence, :symbolic_explicit_order).execution_profiles
    fixture = """
        <instance format="XCSP3" type="CSP">
          <variables><array id="x" type="symbolic" size="[4]">blue red yellow white</array></variables>
          <constraints><precedence><list>x[]</list><values covered="true">red blue yellow</values>
          </precedence></constraints>
        </instance>
        """
    model = parse_instance(fixture)
    expected = Dict("x[0]" => "white", "x[1]" => "red", "x[2]" => "blue", "x[3]" => "yellow")
    missing = merge(expected, Dict("x[3]" => "white"))
    for candidate in (model, parse_instance(write_instance(model; preserve_structure=false)),
            parse_instance_json(write_instance_json(model; preserve_structure=false)))
        @test verify_symbolic_solution(candidate, expected)
        @test !verify_symbolic_solution(candidate, missing)
        @test !verify_symbolic_solution(candidate, merge(expected, Dict("x[0]" => "yellow")))
        @test verify_symbolic_solution(candidate, solve_symbolic(candidate; time_limit_sec=60).assignment)
    end
    open = parse_instance(replace(fixture, "covered=\"true\"" => "covered=\"false\""))
    @test verify_symbolic_solution(open, missing)
    @test !verify_symbolic_solution(open, merge(missing, Dict("x[1]" => "white")))
end

@testitem "XCSP3 symbolic allDifferent supports matrices and tuple lists" tags=[:full, :symbolic] begin
    using XCSP3
    @test :finite_symbolic_reference in coverage_entry(:all_different_matrix, :symbolic_exceptions).execution_profiles
    @test :finite_symbolic_reference in coverage_entry(:all_different_lists, :symbolic_tuple_exceptions).execution_profiles
    fixture(body) = parse_instance("""
        <instance format="XCSP3" type="CSP">
          <variables><array id="x" type="symbolic" size="[2][2]">blue red</array></variables>
          <constraints><allDifferent>$body</allDifferent></constraints>
        </instance>
        """)
    matrix = fixture("<matrix>x[][]</matrix><except>red</except>")
    tuples = fixture("<list>x[0][]</list><list>x[1][]</list><except>(red,red)</except>")
    names = ["x[0][0]", "x[0][1]", "x[1][0]", "x[1][1]"]
    same_column = Dict(zip(names, ("blue", "red", "blue", "red")))
    diagonal = Dict(zip(names, ("blue", "red", "red", "blue")))
    all_red = Dict(zip(names, fill("red", 4)))
    for model in (matrix, tuples)
        for candidate in (model, parse_instance(write_instance(model; preserve_structure=false)),
                parse_instance_json(write_instance_json(model; preserve_structure=false)))
            @test verify_symbolic_solution(candidate, diagonal)
            @test verify_symbolic_solution(candidate, all_red)
            @test !verify_symbolic_solution(candidate, same_column)
            @test verify_symbolic_solution(candidate, solve_symbolic(candidate; time_limit_sec=60).assignment)
        end
    end
    @test verify_symbolic_solution(tuples, Dict(zip(names, ("blue", "blue", "red", "red"))))
    @test !verify_symbolic_solution(matrix, Dict(zip(names, ("blue", "blue", "red", "red"))))
end

@testitem "XCSP3 symbolic comparisons distinguish lists, sets, and multisets" tags=[:full, :symbolic] begin
    using XCSP3
    @test :finite_symbolic_reference in coverage_entry(:all_equal, :symbolic_lifted_collections).execution_profiles
    @test :finite_symbolic_reference in coverage_entry(:all_different, :symbolic_lifted_sets_multisets).execution_profiles
    function fixture(tag, family; except = "")
        parse_instance("""
            <instance format="XCSP3" type="CSP">
              <variables><array id="x" type="symbolic" size="[2][3]">blue red</array></variables>
              <constraints><$family><$tag>x[0][]</$tag><$tag>x[1][]</$tag>$except</$family></constraints>
            </instance>
            """)
    end
    names = ["x[$i][$j]" for i in 0:1 for j in 0:2]
    reordered = Dict(zip(names, ("red", "red", "blue", "blue", "red", "red")))
    counts_differ = Dict(zip(names, ("red", "red", "blue", "blue", "red", "blue")))
    both_red = Dict(zip(names, fill("red", 6)))
    for (model, expected) in (
        (fixture("list", "allEqual"), (false, false, true)),
        (fixture("set", "allEqual"), (true, true, true)),
        (fixture("mset", "allEqual"), (true, false, true)),
        (fixture("set", "allDifferent"), (false, false, false)),
        (fixture("mset", "allDifferent"; except="<except>{{red,red,red}}</except>"), (false, true, true)))
        for candidate in (model, parse_instance(write_instance(model; preserve_structure=false)),
                parse_instance_json(write_instance_json(model; preserve_structure=false)))
            for (assignment, accepted) in zip((reordered, counts_differ, both_red), expected)
                @test verify_symbolic_solution(candidate, assignment) == accepted
            end
            solved = solve_symbolic(candidate; time_limit_sec=60)
            @test solved.status === :feasible && verify_symbolic_solution(candidate, solved.assignment)
        end
    end
end

@testitem "XCSP3 constructs symbolic comparison, counting and selection constraints" tags=[:full, :symbolic, :generation] begin
    import XCSP3: AbstractVariable, IntegerVariable

    leaf(tag, text; attributes=Dict{String,String}()) = CoreElement(tag, attributes, text, CoreElement[])
    variables = AbstractVariable[GenericVariable(name, :symbolic,
        leaf("var", "blue red"; attributes=Dict("id" => name, "type" => "symbolic")))
        for name in ("a", "b", "c", "d")]
    append!(variables, [IntegerVariable("n", [(0, 2)]), IntegerVariable("i", [(4, 5)]),
        IntegerVariable("j", [(7, 8)])])
    function authored(semantic, tag, children)
        element = CoreElement(tag, Dict{String,String}(), "", collect(children))
        constraint = CoreConstraint(nothing, semantic, (; element))
        return Instance(; type = "CSP", variables, constraints = [constraint])
    end
    prepare(model) = only(XCSP3._prepare_symbolic(model; max_variables=7, max_domain_values=64).predicates)
    witness = Dict{String,Any}("a"=>"blue", "b"=>"red", "c"=>"red", "d"=>"blue", "n"=>1, "i"=>4, "j"=>7)
    function exercise(semantic, tag, children, malformed, error_type; assignment=witness)
        source = authored(semantic, tag, children)
        xml = write_instance(source; preserve_structure=false)
        @test occursin("<$tag>", xml)
        generated = parse_instance(xml)
        @test prepare(generated).scope == prepare(source).scope
        @test verify_symbolic_solution(source, assignment) && verify_symbolic_solution(generated, assignment)
        invalid_xml = write_instance(authored(semantic, tag, malformed); preserve_structure=false)
        @test_throws error_type prepare(parse_instance(invalid_xml))
    end

    for (group, other) in (("list", "d c"), ("set", "c d"), ("mset", "c d"))
        first_group = leaf(group, "a b")
        exercise(:all_equal, "allEqual", (first_group, leaf(group, other)),
            (first_group, leaf(group, "c missing")), ArgumentError)
    end
    for (group, first_scope, second_scope) in (("set", "a b", "a"), ("mset", "a a b", "c c d"))
        first_group = leaf(group, first_scope)
        invalid = group == "set" ? "missing" : "c d missing"
        exercise(:all_different, "allDifferent", (first_group, leaf(group, second_scope)),
            (first_group, leaf(group, invalid)), ArgumentError)
    end

    tuple_rows = (leaf("list", "a b"), leaf("list", "c d"))
    exercise(:all_different, "allDifferent", (tuple_rows..., leaf("except", "(red,red)")),
        (tuple_rows..., leaf("except", "(red,red,red)")), DimensionMismatch)
    matrix = leaf("matrix", "(a,b)(c,d)")
    ragged = leaf("matrix", "(a,b)(c)")
    exercise(:all_different, "allDifferent", (matrix, leaf("except", "red")),
        (ragged, leaf("except", "red")), DimensionMismatch)
    cardinality = (matrix, leaf("values", "blue red"), leaf("rowOccurs", "(1,n)(1,1)"))
    exercise(:cardinality, "cardinality", (cardinality..., leaf("colOccurs", "(1,1)(1,1)")),
        (cardinality..., leaf("colOccurs", "(1,1)")), DimensionMismatch)

    collections = (leaf("mset", "a b b"), leaf("mset", "c d d"), leaf("except", "{{blue,blue,blue}}"))
    exercise(:nvalues, "nValues", (collections..., leaf("condition", "(eq,n)")),
        (collections..., leaf("condition", "(eq,a)")), ArgumentError;
        assignment=merge(witness, Dict("n"=>2)))

    value = leaf("value", "d")
    shifted_list = leaf("list", "a b"; attributes=Dict("startIndex" => "4"))
    exercise(:element, "element", (shifted_list, leaf("index", "i"), value),
        (shifted_list, leaf("index", "a"), value), ArgumentError)
    shifted_matrix = leaf("matrix", matrix.text; attributes=Dict("startRowIndex" => "4", "startColIndex" => "7"))
    exercise(:element, "element", (shifted_matrix, leaf("index", "i j"), value),
        (shifted_matrix, leaf("index", "i"), value), DimensionMismatch)

    scope = leaf("list", "a b c d")
    ordered(values) = leaf("values", values; attributes=Dict("covered" => "true"))
    exercise(:precedence, "precedence", (scope, ordered("blue red")),
        (scope, ordered("blue blue")), ArgumentError)
end

@testitem "XCSP3 symbolic nValues counts distinct collections" tags=[:full, :symbolic] begin
    using XCSP3
    @test :finite_symbolic_reference in coverage_entry(:nvalues, :symbolic_lifted_collections).execution_profiles
    function fixture(tag, except=nothing)
        exclusions = isnothing(except) ? "" : "<except>$except</except>"
        return parse_instance("""
            <instance format="XCSP3" type="CSP">
              <variables>
                <array id="x" type="symbolic" size="[2][3]">blue red</array><var id="n">0..2</var>
              </variables>
              <constraints><nValues><$tag>x[0][]</$tag><$tag>x[1][]</$tag>
                $exclusions<condition>(eq,n)</condition></nValues></constraints>
            </instance>
            """)
    end
    names = ["x[$i][$j]" for i in 0:1 for j in 0:2]
    symbols = ("red", "red", "blue", "blue", "red", "red")
    for (model, count) in ((fixture("list", "(red,red,red)"), 2),
            (fixture("set", "{red}"), 1), (fixture("mset", "{{red,blue,red}}"), 0),
            (fixture("mset"), 1))
        assignment = Dict{String,Any}(zip(names, symbols))
        assignment["n"] = count
        for candidate in (model, parse_instance(write_instance(model; preserve_structure=false)),
                parse_instance_json(write_instance_json(model; preserve_structure=false)))
            @test verify_symbolic_solution(candidate, assignment)
            @test !verify_symbolic_solution(candidate, merge(assignment, Dict("n" => mod(count + 1, 3))))
            solved = solve_symbolic(candidate; time_limit_sec=60)
            @test solved.status === :feasible && verify_symbolic_solution(model, solved.assignment)
        end
    end
end

@testitem "XCSP3 symbolic cardinality-matrix constrains both axes" tags=[:full, :symbolic] begin
    using XCSP3
    @test :finite_symbolic_reference in coverage_entry(:cardinality_matrix, :symbolic_occurrences).execution_profiles
    model = parse_instance("""
        <instance format="XCSP3" type="CSP">
          <variables>
            <array id="x" type="symbolic" size="[2][2]">blue red</array><var id="n">1..2</var>
          </variables>
          <constraints><cardinality><matrix>x[][]</matrix><values>blue red</values>
            <rowOccurs>(1,n)(1,1)</rowOccurs><colOccurs>(1,1..2)(1,1)</colOccurs>
          </cardinality></constraints>
        </instance>
        """)
    names = ["x[$i][$j]" for i in 0:1 for j in 0:1]
    allowed = Dict{String,Any}(zip(names, ("blue", "red", "red", "blue")))
    allowed["n"] = 1
    same_columns = merge(allowed, Dict("x[1][0]" => "blue", "x[1][1]" => "red"))
    for candidate in (model, parse_instance(write_instance(model; preserve_structure=false)),
            parse_instance_json(write_instance_json(model; preserve_structure=false)))
        @test verify_symbolic_solution(candidate, allowed)
        @test !verify_symbolic_solution(candidate, same_columns)
        @test !verify_symbolic_solution(candidate, merge(allowed, Dict("n" => 2)))
        solved = solve_symbolic(candidate; time_limit_sec=60)
        @test solved.status === :feasible && verify_symbolic_solution(model, solved.assignment)
    end
end

@testitem "XCSP3 symbolic element selects indexed values and matrix entries" tags=[:full, :symbolic] begin
    using XCSP3
    for family in (:element, :element_matrix)
        @test :finite_symbolic_reference in coverage_entry(family, :symbolic_value_selection).execution_profiles
    end
    model = parse_instance("""
        <instance format="XCSP3" type="CSP">
          <variables>
            <array id="x" type="symbolic" size="[2][2]">blue red</array>
            <var id="color" type="symbolic">blue red</var><var id="i">4..6</var><var id="j">7..8</var>
          </variables>
          <constraints>
            <element><list>blue red</list><value>color</value></element>
            <element><list startIndex="4">blue red</list><index>i</index><value>color</value></element>
            <element><matrix startRowIndex="4" startColIndex="7">x[][]</matrix><index>i j</index>
              <condition>(ne,color)</condition></element>
          </constraints>
        </instance>
        """)
    accepted = Dict{String,Any}("x[0][0]" => "blue", "x[0][1]" => "red",
        "x[1][0]" => "blue", "x[1][1]" => "red", "color" => "blue", "i" => 4, "j" => 8)
    for candidate in (model, parse_instance(write_instance(model; preserve_structure=false)),
            parse_instance_json(write_instance_json(model; preserve_structure=false)))
        @test verify_symbolic_solution(candidate, accepted)
        @test !verify_symbolic_solution(candidate, merge(accepted, Dict("i" => 6)))
        @test !verify_symbolic_solution(candidate, merge(accepted, Dict("j" => 7)))
        @test verify_symbolic_solution(candidate, solve_symbolic(candidate; time_limit_sec=60).assignment)
    end
end

@testitem "XCSP3 recognizes a symbolic target in reified element conditions" tags=[:full, :symbolic] begin
    using XCSP3
    model = parse_instance("""
        <instance format="XCSP3" type="CSP">
          <variables>
            <var id="color" type="symbolic">blue red</var>
            <var id="i">0..1</var><var id="flag">0..1</var>
          </variables>
          <constraints>
            <element reifiedBy="flag"><list>blue red</list><index>i</index>
              <condition>(eq,color)</condition></element>
          </constraints>
        </instance>
        """)
    for candidate in (model, parse_instance(write_instance(model; preserve_structure=false)),
            parse_instance_json(write_instance_json(model; preserve_structure=false)))
        assignment = Dict{String,Any}("color" => "blue", "i" => 0, "flag" => 1)
        @test verify_symbolic_solution(candidate, assignment)
        @test !verify_symbolic_solution(candidate, merge(assignment, Dict("flag" => 0)))
        @test verify_symbolic_solution(candidate, merge(assignment, Dict("flag" => 0, "i" => 1)))
    end
end

const _SYMBOLIC_CONSTRAINTS = (:extension, :all_different, :all_equal, :instantiation,
    :regular, :mdd, :grammar, :count, :nvalues, :cardinality, :precedence, :element)

function _symbolic_predicate(constraint, layouts, domains, integers; max_grammar_work)
    constraint isa CoreConstraint && constraint.semantic in _SYMBOLIC_CONSTRAINTS ||
        throw(ArgumentError("unsupported XCSP3 symbolic constraint"))
    arguments = constraint.arguments
    if constraint.semantic in (:all_equal, :all_different) &&
            arguments isa NamedTuple{(:list, :matrix, :except)} &&
            arguments.list isa Vector{String} &&
            isnothing(arguments.matrix) && isnothing(arguments.except)
        validate_core_constraint(constraint)
        all(name -> name in ("id", "class", _REIFICATION_ATTRIBUTES...), keys(constraint.attributes)) ||
            throw(ArgumentError("unsupported structure on symbolic comparison"))
        list = arguments.list
        scope = unique(list)
        all(name -> haskey(domains, name), scope) ||
            throw(ArgumentError("symbolic comparison references an undeclared variable"))
        predicate = _symbolic_comparison_predicate(constraint.semantic, list, scope, Set{String}())
        return _symbolic_reified(predicate, constraint.attributes, integers)
    end
    element = _symbolic_constraint_element(constraint)
    valid_children = all(element.children) do child
        allowed = if constraint.semantic === :element && child.tag == "list"
            ("id", "startIndex")
        elseif constraint.semantic === :element && child.tag == "matrix"
            ("id", "startRowIndex", "startColIndex")
        elseif child.tag != "values"
            ("id",)
        elseif constraint.semantic === :cardinality
            ("id", "closed")
        elseif constraint.semantic === :precedence
            ("id", "covered")
        else
            ("id",)
        end
        isempty(child.children) && all(in(allowed), keys(child.attributes))
    end
    element.tag == CORE_SEMANTIC_TO_TAG[constraint.semantic] &&
        all(name -> name in ("id", "class", _REIFICATION_ATTRIBUTES...), keys(element.attributes)) &&
        valid_children ||
        throw(ArgumentError("unsupported structure on symbolic $(element.tag)"))
    predicate = _symbolic_body(constraint.semantic, element, layouts, domains, integers; max_grammar_work)
    return _symbolic_reified(predicate, element.attributes, integers)
end

function _symbolic_reified(predicate, attributes, integers)
    reification = _reification(attributes)
    isnothing(reification) && return predicate
    attribute, controller = reification
    _require_binary_domain(integers, controller)
    kind = Symbol(attribute)
    accepts(assignment) = _reified_truth(kind, assignment[controller] == 1, predicate.accepts(assignment))
    lowering = isnothing(predicate.lowering) ? nothing : merge(predicate.lowering, (; controller = reification))
    return _SymbolicPredicate([predicate.scope; controller], accepts, lowering)
end

function _symbolic_body(semantic, element, layouts, domains, integers; max_grammar_work)
    children = element.children
    tags = [child.tag for child in children]
    semantic === :element && return _symbolic_element(element, tags, layouts, domains, integers)
    if semantic in (:all_different, :all_equal)
        comparison_tags = !isempty(tags) && last(tags) == "except" ? tags[1:end-1] : tags
        if length(comparison_tags) >= 2 && first(comparison_tags) in ("list", "set", "mset") &&
                all(==(first(comparison_tags)), comparison_tags)
            return _symbolic_collection_comparison(semantic, element, comparison_tags, layouts, domains)
        elseif semantic === :all_different && comparison_tags == ["matrix"]
            return _symbolic_all_different_matrix(element, layouts, domains)
        end
    end
    if semantic === :nvalues && length(tags) >= 3 && last(tags) == "condition"
        count = length(tags) - 1 - (tags[end-1] == "except")
        kind = first(tags)
        if count >= 2 && kind in ("list", "set", "mset") && all(==(kind), @view tags[1:count])
            isempty(element.text) || throw(ArgumentError("symbolic nValues cannot mix text and collections"))
            scope, observed, exceptions = _symbolic_collections(
                @view(children[1:end-1]), count, kind, layouts, domains)
            condition = _symbolic_counting_condition!(scope, last(children).text, integers)
            function accepts_collections(assignment)
                distinct = Set(value for value in observed(assignment) if value ∉ exceptions)
                return _satisfies_counting_condition(condition, length(distinct), assignment)
            end
            return _SymbolicPredicate(unique!(scope), accepts_collections)
        end
    end
    if semantic === :cardinality && tags == ["matrix", "values", "rowOccurs", "colOccurs"]
        return _symbolic_cardinality_matrix(element, layouts, domains, integers)
    end
    list_text = if isempty(tags)
        element.text
    else
        first(tags) == "list" && isempty(element.text) ||
            throw(ArgumentError("symbolic $(element.tag) requires a list"))
        first(children).text
    end
    list = _parsed_scalar_list(list_text, layouts)
    list === nothing && throw(ArgumentError("expected a symbolic variable list"))
    !isempty(list) && all(name -> haskey(domains, name), list) ||
        throw(ArgumentError("symbolic $(element.tag) references an undeclared variable"))
    scope = unique(list)
    if semantic === :grammar
        tags == ["list", "terminal", "rules", "start"] ||
            throw(ArgumentError("invalid symbolic grammar"))
        declared = _symbolic_atom.(split(children[2].text))
        allunique(declared) || throw(ArgumentError("duplicate symbolic grammar terminal"))
        encoding = Dict(zip(declared, eachindex(declared)))
        start = _symbolic_atom(children[4].text)
        haskey(encoding, start) && throw(ArgumentError("grammar start must be a nonterminal"))
        function encode_word(word)
            all(_is_language_state, word) || throw(ArgumentError("invalid symbol in a symbolic grammar production"))
            return _GrammarSymbol[get(encoding, token, token) for token in word]
        end
        rules = [(encode_word(head), encode_word(body)) for (head, body) in _grammar_rules(children[3].text)]
        prepared = _prepare_grammar((; list, start, rules, terminals = collect(Base.values(encoding)));
            max_grammar_work)
        function accepts_grammar(assignment)
            word = [get(encoding, assignment[name], 0) for name in list]
            return all(!iszero, word) && _accepts_grammar_word(prepared, start, word)
        end
        return _SymbolicPredicate(scope, accepts_grammar)
    elseif semantic in (:regular, :mdd)
        expected = semantic === :regular ? ["list", "transitions", "start", "final"] : ["list", "transitions"]
        tags == expected || throw(ArgumentError("invalid symbolic language constraint"))
        transitions = _language_transitions(children[2].text, Tuple{String,String,String}, _symbolic_atom)
        isnothing(transitions) && throw(ArgumentError("invalid symbolic language transitions"))
        if semantic === :regular
            start = children[3].text
            final = String.(split(children[4].text))
            arguments = (; list, transitions, start, final)
        else
            start, terminal = _mdd_endpoints(transitions)
            final = [terminal]
            arguments = (; list, transitions, root = start, terminal)
        end
        _validate_language_constraint(semantic, arguments; valid_label = value -> value isa String)
        outgoing = Dict{Tuple{String,String},Vector{String}}()
        for (source, label, destination) in transitions
            push!(get!(Vector{String}, outgoing, (source, label)), destination)
        end
        accepting = Set(final)
        accepts_word(assignment) = _accepts_language_word(outgoing, start, accepting,
            (assignment[name] for name in list))
        return _SymbolicPredicate(scope, accepts_word)
    elseif semantic in (:count, :nvalues)
        return _symbolic_counting(semantic, element, tags, list, scope, layouts, domains, integers)
    elseif semantic === :cardinality
        return _symbolic_cardinality(element, tags, list, scope, layouts, domains, integers)
    elseif semantic === :precedence
        tags == ["list", "values"] && length(list) >= 2 ||
            throw(ArgumentError("symbolic precedence requires a list and explicit ordered values"))
        declaration = last(children)
        values = _symbolic_atom.(split(declaration.text))
        length(values) >= 2 && allunique(values) ||
            throw(ArgumentError("symbolic precedence requires two or more distinct values"))
        covered = parse(Bool, get(declaration.attributes, "covered", "false"))
        accepts_precedence(assignment) = _satisfies_explicit_precedence(
            (assignment[name] for name in list), values, covered)
        return _SymbolicPredicate(scope, accepts_precedence)
    elseif semantic === :extension
        length(tags) == 2 && last(tags) in ("supports", "conflicts") ||
            throw(ArgumentError("symbolic extension requires supports or conflicts"))
        positive = last(tags) == "supports"
        text = last(children).text
        if length(list) == 1
            entries = Set(_symbolic_atom.(split(text)))
            rows = [[entry] for entry in sort!(collect(entries))]
            accepts = assignment -> (assignment[only(list)] in entries) == positive
            return _SymbolicPredicate(scope, accepts,
                (; semantic, list, rows, controller = nothing, negated = !positive))
        end
        rows = _table_rows(_symbolic_table_cell, _SymbolicTableCell, text)
        all(row -> length(row) == length(list), rows) ||
            throw(DimensionMismatch("symbolic extension tuple arity must equal scope length"))
        previous = nothing
        for row in rows
            all(cell -> cell isa String, row) || continue
            isnothing(previous) || _table_row_precedes(previous, row) ||
                throw(ArgumentError("ordinary symbolic tuples must be in strict lexicographic order"))
            previous = row
        end
        accepts = assignment -> any(row -> all(_symbolic_matches(cell, assignment[name])
            for (cell, name) in zip(row, list)), rows) == positive
        return _SymbolicPredicate(scope, accepts, (; semantic, list, rows, controller = nothing, negated = !positive))
    elseif semantic === :instantiation
        tags == ["list", "values"] && allunique(list) ||
            throw(ArgumentError("symbolic instantiation requires distinct variables and values"))
        fixed = _symbolic_atom.(split(last(children).text))
        length(fixed) == length(list) || throw(DimensionMismatch("symbolic instantiation arity mismatch"))
        accepts = assignment -> all(assignment[name] == value for (name, value) in zip(list, fixed))
        return _SymbolicPredicate(scope, accepts, (; semantic, list, fixed, controller = nothing))
    end
    length(list) >= 2 && tags in (String[], ["list"], ["list", "except"]) ||
        throw(ArgumentError("unsupported symbolic comparison form"))
    excluded = length(tags) == 2 ? Set(_symbolic_atom.(split(last(children).text))) : Set{String}()
    return _symbolic_comparison_predicate(semantic, list, scope, excluded)
end

function _symbolic_comparison_predicate(semantic, list, scope, excluded)
    if semantic === :all_equal
        accepts = assignment -> _comparison_equal((assignment[name] for name in scope), excluded)
    else
        repeated = Set{String}()
        if length(scope) != length(list)
            seen = Set{String}()
            for name in list
                name in seen ? push!(repeated, name) : push!(seen, name)
            end
        end
        accepts = assignment -> all(name -> assignment[name] in excluded, repeated) &&
            _comparison_distinct((assignment[name] for name in scope), excluded)
    end
    return _SymbolicPredicate(scope, accepts, (; semantic, list, excluded, controller = nothing))
end

@testitem "XCSP3 symbolic comparisons preserve multiplicity with repeated references" tags=[:symbolic] begin
    for (tag, except) in Iterators.product(("allEqual", "allDifferent"), ("", "<except>blue</except>"))
        source = parse_instance("""
            <instance format="XCSP3" type="CSP">
              <variables><var id="x" type="symbolic">red blue</var><var id="y" type="symbolic">red blue</var></variables>
              <constraints><$tag><list>x x y</list>$except</$tag></constraints>
            </instance>
            """)
        for x in ("red", "blue"), y in ("red", "blue")
            observed = filter(value -> isempty(except) || value != "blue", [x, x, y])
            expected = tag == "allEqual" ? allequal(observed) : allunique(observed)
            @test verify_symbolic_solution(source, Dict("x"=>x, "y"=>y)) == expected
        end
    end
end

function _symbolic_element(element, tags, layouts, domains, integers)
    isempty(element.text) && tags in (["list", "value"], ["list", "index", "value"],
        ["list", "index", "condition"], ["matrix", "index", "value"], ["matrix", "index", "condition"]) ||
        throw(ArgumentError("invalid symbolic element form"))
    children = element.children
    source = first(children)
    matrix = first(tags) == "matrix"
    entries = matrix ? _connection_matrix(source.text, layouts) : _counting_tokens(source.text, layouts)
    length(entries) >= 2 || throw(ArgumentError("symbolic element requires at least two entries"))
    if matrix
        width = length(first(entries))
        width >= 2 && all(row -> row isa Tuple && length(row) == width, entries) ||
            throw(DimensionMismatch("symbolic element matrix must be rectangular"))
    end
    offsets = matrix ? ("startRowIndex", "startColIndex") : ("startIndex",)
    starts = [_parse_integer_literal(get(source.attributes, name, "0")) for name in offsets]
    indices = length(tags) == 2 ? String[] : _counting_tokens(children[2].text, layouts)
    length(tags) == 2 || length(indices) == length(starts) ||
        throw(DimensionMismatch("symbolic element index arity mismatch"))
    isempty(indices) && haskey(source.attributes, "startIndex") &&
        throw(ArgumentError("unindexed symbolic element cannot have an offset"))
    all(name -> haskey(integers, name), indices) || throw(ArgumentError("symbolic element indices must be integer variables"))
    condition = last(tags) == "value" ? (operator=:eq, target=last(children).text) :
        _counting_condition(last(children).text)
    condition.operator in (:eq, :ne) || throw(ArgumentError("symbolic element supports equality and disequality"))
    scope = copy(indices)
    for token in Iterators.flatten(((condition.target,), matrix ? Iterators.flatten(entries) : entries))
        haskey(integers, token) && throw(ArgumentError("symbolic element cannot compare an integer variable"))
        haskey(domains, token) ? push!(scope, token) : _symbolic_atom(token)
    end
    function accepts_element(assignment)
        value(token) = haskey(domains, token) ? assignment[token] : token
        target = value(condition.target)
        isempty(indices) && return any(token -> value(token) == target, entries)
        positions = [big(assignment[name]) - start + 1 for (name, start) in zip(indices, starts)]
        row = first(positions)
        1 <= row <= length(entries) || return false
        entry = entries[Int(row)]
        if matrix
            column = last(positions)
            1 <= column <= length(entry) || return false
            entry = entry[Int(column)]
        end
        return (value(entry) == target) == (condition.operator === :eq)
    end
    return _SymbolicPredicate(unique!(scope), accepts_element)
end

function _symbolic_collection_comparison(semantic, element, tags, layouts, domains)
    isempty(element.text) || throw(ArgumentError("symbolic comparison cannot mix text and collections"))
    scope, observed, exceptions = _symbolic_collections(
        element.children, length(tags), first(tags), layouts, domains)
    compare = semantic === :all_equal ? _comparison_equal : _comparison_distinct
    return _SymbolicPredicate(scope, assignment -> compare(observed(assignment), exceptions))
end

function _symbolic_collections(children, count, tag, layouts, domains)
    kind = Symbol(tag)
    collections = map(@view children[1:count]) do child
        list = _parsed_scalar_list(child.text, layouts)
        isnothing(list) && throw(ArgumentError("symbolic comparison requires scalar variable lists"))
        return list
    end
    valid_name(name) = _is_scalar_reference(name) && haskey(domains, name)
    if kind === :set
        all(row -> !isempty(row) && all(valid_name, row), collections) ||
            throw(ArgumentError("symbolic set comparison requires nonempty lists of symbolic variables"))
    else
        _validate_comparison_rows(collections, valid_name)
    end
    scope = unique(collect(Iterators.flatten(collections)))
    exceptions = if count == length(children)
        ()
    else
        rows = _parse_collection_exceptions(last(children).text, kind, _symbolic_atom)
        kind === :set || all(row -> length(row) == length(first(collections)), rows) ||
            throw(DimensionMismatch("symbolic collection exceptions must match the comparison width"))
        Set(_integer_collection_key(kind, row) for row in rows)
    end
    observed(assignment) = (_integer_collection_key(kind,
        [assignment[name] for name in row]) for row in collections)
    return scope, observed, exceptions
end

function _symbolic_all_different_matrix(element, layouts, domains)
    isempty(element.text) || throw(ArgumentError("symbolic comparison cannot mix text and a matrix"))
    children = element.children
    rows = _connection_matrix(first(children).text, layouts)
    _validate_comparison_rows(rows, name -> _is_scalar_reference(name) && haskey(domains, name))
    scope = unique(collect(Iterators.flatten(rows)))
    except = length(children) == 1 ? () : Set(_symbolic_atom.(split(last(children).text)))
    function accepts_rows(assignment)
        observed = [Tuple(assignment[name] for name in row) for row in rows]
        return all(row -> _comparison_distinct(row, except), observed) &&
            all(column -> _comparison_distinct(column, except), _comparison_columns(observed))
    end
    return _SymbolicPredicate(scope, accepts_rows)
end

function _symbolic_cardinality(element, tags, list, scope, layouts, domains, integers)
    tags == ["list", "values", "occurs"] || throw(ArgumentError("invalid symbolic cardinality"))
    values, occurs = element.children[2:3]
    tracked = String.(_counting_tokens(values.text, layouts))
    occurrences = _cardinality_occurrence.(_counting_tokens(occurs.text, layouts))
    !isempty(tracked) && length(tracked) == length(occurrences) ||
        throw(DimensionMismatch("symbolic cardinality requires one occurrence for each tracked value"))
    closed = parse(Bool, get(values.attributes, "closed", "false"))
    for value in tracked
        haskey(integers, value) && throw(ArgumentError("symbolic cardinality cannot compare an integer variable"))
        haskey(domains, value) ? push!(scope, value) : _symbolic_atom(value)
    end
    _symbolic_occurrence_scope!(scope, occurrences, integers)
    distinct = all(name -> haskey(domains, name), tracked) && all(_is_scalar_reference, occurrences)
    function accepts_cardinality(assignment)
        selected = String[haskey(domains, name) ? assignment[name] : name for name in tracked]
        distinct && !allunique(selected) && return false
        counts = _symbolic_occurrence_values(occurrences, assignment)
        return _matches_cardinality((assignment[name] for name in list), selected, counts, closed)
    end
    return _SymbolicPredicate(unique!(scope), accepts_cardinality)
end

function _symbolic_occurrence_scope!(scope, occurrences, integers)
    for occurrence in occurrences
        if occurrence isa AbstractString
            haskey(integers, occurrence) || throw(ArgumentError("cardinality occurrence requires an integer variable"))
            push!(scope, occurrence)
        else
            (_is_xcsp_integer(occurrence) || _is_counting_interval(occurrence)) ||
                throw(ArgumentError("invalid symbolic cardinality occurrence"))
        end
    end
    return nothing
end

_symbolic_occurrence_values(occurrences, assignment) =
    [item isa Tuple ? item : _integer_operand(item, assignment) for item in occurrences]

function _symbolic_cardinality_matrix(element, layouts, domains, integers)
    isempty(element.text) || throw(ArgumentError("symbolic cardinality cannot mix text and a matrix"))
    matrix_node, values_node, rows_node, columns_node = element.children
    !haskey(values_node.attributes, "closed") ||
        throw(ArgumentError("cardinality-matrix requires an open value list"))
    matrix = _connection_matrix(matrix_node.text, layouts)
    values = _symbolic_atom.(split(values_node.text))
    rows = _connection_matrix(rows_node.text, layouts, _cardinality_occurrence)
    columns = _connection_matrix(columns_node.text, layouts, _cardinality_occurrence)
    arguments = (; matrix, values, rows, columns)
    _validate_cardinality_matrix(arguments; valid_value = _is_language_state)
    scope = unique(collect(Iterators.flatten(matrix)))
    all(name -> haskey(domains, name), scope) || throw(ArgumentError("symbolic matrix requires symbolic variables"))
    lines = collect(_cardinality_matrix_lines(arguments))
    for (_, occurrences) in lines
        _symbolic_occurrence_scope!(scope, occurrences, integers)
    end
    function accepts_matrix(assignment)
        return all(lines) do (names, occurrences)
            _matches_cardinality((assignment[name] for name in names), values,
                _symbolic_occurrence_values(occurrences, assignment), false)
        end
    end
    return _SymbolicPredicate(unique!(scope), accepts_matrix)
end

function _symbolic_counting(semantic, element, tags, list, scope, layouts, domains, integers)
    children = element.children
    valid = semantic === :count ? tags == ["list", "values", "condition"] :
        tags in (["list", "condition"], ["list", "except", "condition"])
    valid && length(list) >= 2 || throw(ArgumentError("invalid symbolic counting constraint"))
    condition = _symbolic_counting_condition!(scope, last(children).text, integers)
    selected = if length(tags) == 2
        String[]
    elseif semantic === :count
        _counting_tokens(children[2].text, layouts)
    else
        _symbolic_atom.(split(children[2].text))
    end
    length(tags) == 2 || !isempty(selected) || throw(ArgumentError("empty symbolic counting value list"))
    if semantic === :count
        for value in selected
            haskey(integers, value) &&
                throw(ArgumentError("symbolic count cannot compare an integer variable"))
            haskey(domains, value) ? push!(scope, value) : _symbolic_atom(value)
        end
    end
    function accepts_count(assignment)
        observed = (assignment[name] for name in list)
        statistic = if semantic === :count
            allowed = Set(haskey(domains, name) ? assignment[name] : name for name in selected)
            count(in(allowed), observed)
        else
            length(Set(value for value in observed if value ∉ selected))
        end
        return _satisfies_counting_condition(condition, statistic, assignment)
    end
    return _SymbolicPredicate(unique!(scope), accepts_count)
end

function _symbolic_counting_condition!(scope, text, integers)
    condition = _counting_condition(text)
    target = condition.target
    if target isa AbstractString
        haskey(integers, target) || throw(ArgumentError("symbolic count condition requires an integer variable"))
        push!(scope, target)
    elseif target isa ExpressionCall
        for operand in target.operands
            operand isa ExpressionLiteral && continue
            operand isa ExpressionReference && haskey(integers, operand.name) ||
                throw(ArgumentError("symbolic count condition requires integer set operands"))
            push!(scope, operand.name)
        end
    end
    return condition
end

_is_symbolic_variable(variable) = variable isa GenericVariable && variable.kind === :symbolic
_has_symbolic_variables(instance) = any(_is_symbolic_variable, instance.variables)

function _mixed_relaxation_body(element, layouts)
    fixed = haskey(element.attributes, "violationCost")
    conjunction = element.tag == "and" && !haskey(element.attributes, "defaultCost") &&
        !haskey(element.attributes, "violationMeasure")
    fixed || conjunction || return nothing
    removed = ("type", "violationCost", _REIFICATION_ATTRIBUTES...)
    attributes = filter(pair -> first(pair) ∉ removed, element.attributes)
    children = _has_explicit_cost(element) ? element.children[1:end-1] : element.children
    any(child -> child.tag == "cost", children) && throw(ArgumentError("XCSP3 cost must be the last child"))
    bare = CoreElement(element.tag, attributes, element.text, children)
    return _parse_core_constraint(EzXML.root(_parse_xml(_element_xml(bare); huge = false)), layouts)
end

function _symbolic_scope(constraint::CoreConstraint, layouts, values)
    if _is_relaxed_integer_source(constraint)
        body = _mixed_relaxation_body(_valued_element(constraint), layouts)
        isnothing(body) || return _symbolic_scope(body, layouts, values)
    end
    if constraint.semantic in _LOGICAL_CONSTRAINTS && hasproperty(constraint.arguments, :children)
        return any(child -> _symbolic_scope(child, layouts, values), constraint.arguments.children)
    end
    if constraint.semantic === :intension && hasproperty(constraint.arguments, :expression)
        return _uses_symbols(constraint.arguments.expression, values)
    end
    constraint.semantic in _SYMBOLIC_CONSTRAINTS || return false
    arguments = constraint.arguments
    if !hasproperty(arguments, :element)
        if constraint.semantic === :element
            entries = arguments.matrix ? Iterators.flatten(arguments.entries) : arguments.entries
            return _uses_symbols(arguments.condition.target, values) || any(token -> _uses_symbols(token, values), entries)
        end
        body = hasproperty(arguments, :lists) ? Iterators.flatten(arguments.lists) :
            hasproperty(arguments, :matrix) && !isnothing(arguments.matrix) ?
            Iterators.flatten(arguments.matrix) :
            hasproperty(arguments, :collections) ? Iterators.flatten(arguments.collections) : arguments.list
        semantic = constraint.semantic
        if semantic in (:count, :nvalues, :cardinality)
            body = (item isa ExpressionReference ? item.name : item for item in body
                if item isa Union{ExpressionReference,AbstractString})
        end
        return any(name -> haskey(values, name), body)
    end
    element = arguments.element::CoreElement
    if constraint.semantic === :element
        comparison = findfirst(child -> child.tag in ("value", "condition"), element.children)
        if !isnothing(comparison)
            node = element.children[comparison]
            target = node.tag == "value" ? node.text : _counting_condition(node.text).target
            _uses_symbols(target, values) && return true
        end
    end
    texts = isempty(element.children) ? (element.text,) :
        (child.text for child in element.children if child.tag in ("list", "matrix", "set", "mset"))
    # Only scope tokens participate in dispatch. Symbol literals may have the same spelling as variable IDs.
    return any(texts) do text
        any(name -> haskey(values, name), _expanded_tokens(replace(text, r"[(),]" => ' '), layouts))
    end
end
_symbolic_scope(constraint, layouts, values) = false

function _prepare_source_predicate(constraint, layouts, symbols, domains; max_grammar_work=_DEFAULT_GRAMMAR_WORK,
    rows_left=Ref(_DEFAULT_RELAXED_ENTRIES))
    if _is_relaxed_integer_source(constraint)
        element = _valued_element(constraint)
        bare = _mixed_relaxation_body(element, layouts)
        if !isnothing(bare) && _symbolic_scope(bare, layouts, symbols)
            return _prepare_symbolic_relaxation(element, bare, layouts, symbols, domains, rows_left; max_grammar_work)
        end
        return _IntegerPredicate(_prepare_integer_constraint(constraint, layouts, domains, rows_left; max_grammar_work))
    end
    if constraint isa CoreConstraint && constraint.semantic in _LOGICAL_CONSTRAINTS
        hasproperty(constraint.arguments, :children) || throw(ArgumentError("unsupported XCSP3 logical constraint form"))
        all(name -> name in ("id", "class", _REIFICATION_ATTRIBUTES...), keys(constraint.attributes)) ||
            throw(ArgumentError("unsupported attributes on XCSP3 logical constraint"))
        _validate_logical_shape(constraint.semantic, constraint.arguments.children)
        controller = _reification(constraint.attributes)
        isnothing(controller) || _require_binary_domain(domains, last(controller))
        children = _SourcePredicate[_prepare_source_predicate(child, layouts, symbols, domains; max_grammar_work, rows_left)
            for child::CoreConstraint in constraint.arguments.children]
        return _LogicalPredicate(constraint.semantic, children, controller)
    elseif _symbolic_scope(constraint, layouts, symbols)
        if constraint isa CoreConstraint && constraint.semantic === :intension
            expression = constraint.arguments.expression
            expression isa ExpressionCall && expression.operator in (:eq, :ne) &&
                all(operand -> operand isa ExpressionReference, expression.operands) ||
                throw(ArgumentError("symbolic XCSP3 intension requires equality or disequality of symbols"))
            operands = [(operand::ExpressionReference).name for operand in expression.operands]
            any(name -> haskey(domains, name), operands) &&
                throw(ArgumentError("symbolic XCSP3 equality cannot compare an integer variable"))
            scope = unique(filter(name -> haskey(symbols, name), operands))
            literals = unique(filter(name -> !haskey(symbols, name), operands))
            for name in operands
                haskey(symbols, name) || _symbolic_atom(name)
            end
            negated = expression.operator === :ne
            accepts(assignment) = allequal(haskey(symbols, name) ? assignment[name] : name
                for name in operands) != negated
            lowering = if isempty(literals)
                (; semantic = :all_equal, list = scope, excluded = (), controller = nothing, negated)
            elseif length(literals) == 1
                (; semantic = :instantiation, list = scope, fixed = fill(only(literals), length(scope)),
                    controller = nothing, negated)
            else
                (; semantic = :constant, list = scope, controller = nothing, negated)
            end
            return _symbolic_reified(_SymbolicPredicate(scope, accepts, lowering), constraint.attributes, domains)
        end
        return _symbolic_predicate(constraint, layouts, symbols, domains; max_grammar_work)
    end
    body = _prepare_integer_constraint(constraint, layouts, domains, rows_left; max_grammar_work)
    _validate_constraint_domains(body, domains)
    return _IntegerPredicate(body)
end

function _prepare_symbolic_relaxation(element, bare, layouts, symbols, domains, rows_left; max_grammar_work)
    _has_explicit_cost(element) || throw(ArgumentError("a symbolic relaxed predicate requires an explicit XCSP3 cost condition"))
    condition = _weighted_cost_condition(last(element.children), domains)
    controller = _reification(element.attributes)
    scope = Set{String}()
    if controller !== nothing
        _require_binary_domain(domains, last(controller))
        push!(scope, last(controller))
    end
    condition.target isa AbstractString && push!(scope, condition.target)
    prepare(child) = _prepare_source_predicate(child, layouts, symbols, domains; max_grammar_work, rows_left)
    if haskey(element.attributes, "violationCost")
        all(name -> !haskey(element.attributes, name), ("defaultCost", "violationMeasure")) ||
            throw(ArgumentError("conflicting XCSP3 symbolic violation measures"))
        penalty = _weighted_nonnegative(element.attributes["violationCost"])
        body = prepare(bare)
        _source_predicate_scope!(scope, body, domains)
        evaluate = assignment -> _predicate_truth(body, assignment, domains) ? 0 : penalty
    else
        validate_core_constraint(bare)
        all(name -> name in ("id", "class"), keys(bare.attributes)) ||
            throw(ArgumentError("unsupported attributes on symbolic soft and"))
        children = map(prepare, bare.arguments.children)
        foreach(child -> _source_predicate_scope!(scope, child, domains), children)
        evaluate = assignment -> count(child -> !_predicate_truth(child, assignment, domains), children)
    end
    function accepts(assignment)
        valid = _satisfies_counting_condition(condition, evaluate(assignment), assignment)
        isnothing(controller) && return valid
        return _reified_truth(Symbol(first(controller)), _assigned_integer(assignment, last(controller)) == 1, valid)
    end
    return _SymbolicPredicate(sort!(collect(scope)), accepts)
end

_uses_symbols(expression::ExpressionLiteral, values) = false
_uses_symbols(expression::ExpressionReference, values) = haskey(values, expression.name)
_uses_symbols(expression::ExpressionCall, values) = any(arg -> _uses_symbols(arg, values), expression.operands)
_uses_symbols(name::AbstractString, values) = haskey(values, name)
_uses_symbols(::Union{Integer,Nothing}, values) = false
_uses_symbols(::Tuple{Integer,Integer}, values) = false
_uses_symbols(terms::AbstractVector, values) = any(term -> _uses_symbols(term, values), terms)

function _objective_uses_names(objective, layouts, values)
    if objective isa Union{MinimizeObjective,MaximizeObjective} && objective.type === Expression
        return _uses_symbols(parse_expression(objective.expression), values)
    end
    (; terms, coefficients) = _specialized_objective(objective, layouts)
    return _uses_symbols(terms, values) || _uses_symbols(coefficients, values)
end

function _prepare_symbolic(instance; max_variables, max_domain_values, max_grammar_work=_DEFAULT_GRAMMAR_WORK)
    instance.type in ("CSP", "COP") && _has_symbolic_variables(instance) ||
        throw(ArgumentError("expected an XCSP3 CSP or COP with symbolic variables"))
    for budget in (max_variables, max_domain_values)
        _is_xcsp_integer(budget) && 0 <= budget <= typemax(Int) || throw(ArgumentError("invalid symbolic budget"))
    end
    layouts = _solution_array_layouts(instance)
    symbolic_variables = filter(_is_symbolic_variable, instance.variables)
    integer_variables = filter(!_is_symbolic_variable, instance.variables)
    allunique(variable.id for variable in instance.variables) || throw(ArgumentError("duplicate XCSP3 variable declaration"))
    (; names, values, max_variables, max_domain_values) = _symbolic_domains(symbolic_variables, layouts, max_variables, max_domain_values)
    if !isnothing(instance.objectives) && any(objective -> _objective_uses_names(objective, layouts, values), instance.objectives)
        throw(ArgumentError("this XCSP3 profile requires integer objectives"))
    end
    symbolic_constraints = AbstractConstraint[]
    integer_constraints = AbstractConstraint[]
    for constraint in instance.constraints
        scoped = isempty(integer_variables) || _is_relaxed_integer_source(constraint) || _symbolic_scope(constraint, layouts, values)
        push!(scoped ? symbolic_constraints : integer_constraints, constraint)
    end
    integer = Instance(; format = instance.format, type = instance.type, variables = integer_variables,
        constraints = integer_constraints, objectives = instance.objectives, annotations = instance.annotations)
    integer_names, domains = _integer_search_domains(integer, layouts, max_variables)
    rows_left = Ref(_DEFAULT_RELAXED_ENTRIES)
    predicates = [_prepare_source_predicate(constraint, layouts, values, domains; max_grammar_work, rows_left)
        for constraint in symbolic_constraints]
    return (; names, values, predicates, integer, integer_names, domains, layouts, max_variables, max_domain_values)
end

function _valid_symbolic_assignment(prepared, assignment)
    all(name -> haskey(prepared.values, name) || haskey(prepared.domains, name), keys(assignment)) ||
        return false
    for name in prepared.names
        value = get(assignment, name, nothing)
        isnothing(value) && !isempty(prepared.values[name]) && continue
        value isa AbstractString && value in prepared.values[name] || return false
    end
    for name in prepared.integer_names
        value = get(assignment, name, nothing)
        isnothing(value) && !isempty(prepared.domains[name]) && continue
        _is_xcsp_integer(value) && _solution_domain_contains(prepared.domains[name], value) || return false
    end
    return true
end

function _verify_symbolic_scope(prepared, constraints, assignment)
    omitted = Set(name for name in Iterators.flatten((prepared.names, prepared.integer_names))
        if isnothing(get(assignment, name, nothing)))
    isempty(omitted) && return true
    scope = Set{String}()
    foreach(predicate -> _source_predicate_scope!(scope, predicate, prepared.domains), prepared.predicates)
    foreach(constraint -> _quantified_scope!(scope, constraint, prepared.domains, identity), constraints)
    isdisjoint(omitted, scope) || return false
    isnothing(prepared.integer.objectives) && return true
    missing = Dict(name => prepared.domains[name] for name in omitted if haskey(prepared.domains, name))
    return !any(objective -> _objective_uses_names(objective, prepared.layouts, missing), prepared.integer.objectives)
end

function _prepare_integer_constraints(prepared; max_grammar_work=_DEFAULT_GRAMMAR_WORK)
    constraints = map(prepared.integer.constraints) do source
        constraint = _prepare_verifiable_constraint(source; max_grammar_work)
        validate_core_constraint(source)
        _validate_constraint_domains(constraint, prepared.domains)
        return constraint
    end
    return constraints
end

function _satisfies_symbolic_assignment(prepared, constraints, assignment)
    valid = true
    for predicate in prepared.predicates
        valid &= _predicate_truth(predicate, assignment, prepared.domains)
    end
    for constraint in constraints
        valid &= _verify_core_constraint(constraint, assignment, prepared.domains)
    end
    return valid
end

function _verify_symbolic_assignment(prepared, constraints, assignment)
    return _valid_symbolic_assignment(prepared, assignment) &&
        _verify_symbolic_scope(prepared, constraints, assignment) &&
        _satisfies_symbolic_assignment(prepared, constraints, assignment)
end

"""
Verify a source assignment for a supported XCSP3 model with symbolic variables.
Unused variables with nonempty domains may be omitted or assigned `nothing`.
Check a supplied `objective_value` and optionally certify optimality by a
bounded search for a strictly better or Pareto-dominating assignment.
"""
function verify_symbolic_solution(instance::Instance, assignment::AbstractDict;
    objective_value=nothing, require_optimality::Bool = false, max_assignments::Integer = 10000,
    max_variables::Integer = 10000, max_domain_values::Integer = 100000,
    time_limit_sec::Real = 1.0,
    max_grammar_work::Integer = _DEFAULT_GRAMMAR_WORK)
    started = time_ns()
    _validate_valued_search_limits(max_assignments, time_limit_sec)
    prepared = _prepare_symbolic(instance; max_variables, max_domain_values, max_grammar_work)
    constraints = _prepare_integer_constraints(prepared; max_grammar_work)
    _verify_symbolic_assignment(prepared, constraints, assignment) || return false
    isnothing(objective_value) && !require_optimality && return true
    (; evaluate, improves) = _integer_objectives(instance, prepared.layouts)
    isnothing(evaluate) && return false
    cost = evaluate(assignment)
    isnothing(objective_value) || _integer_cost_matches(cost, objective_value) || return false
    require_optimality || return true
    return _symbolic_optimality(prepared, constraints, assignment, evaluate, improves, cost, started;
        max_assignments, time_limit_sec) === :proven
end

function _symbolic_optimality(prepared, constraints, assignment, evaluate, improves, cost, started;
    max_assignments, time_limit_sec)
    (time_ns() - started) / 1e9 < time_limit_sec || return :budget_exceeded
    better(candidate) = _satisfies_symbolic_assignment(prepared, constraints, candidate) &&
        improves(evaluate(candidate), cost)
    # Witness verification has already checked that omitted domains are nonempty
    # and their variables appear in neither constraints nor objectives.
    reported(name) = !isnothing(get(assignment, name, nothing))
    search = merge(prepared, (; names = filter(reported, prepared.names),
        integer_names = filter(reported, prepared.integer_names)))
    result = _search_symbolic(search, better, nothing, nothing, started, max_assignments, time_limit_sec)
    return _discrete_optimality_status(result, started, time_limit_sec)
end

"""
    solve_symbolic(instance; max_assignments=10000, max_variables=10000,
        max_domain_values=100000, time_limit_sec=1.0, max_grammar_work=100000)

Search a finite XCSP3 CSP or COP with symbolic variables. Supported symbolic
predicates include tables, comparisons, instantiation, automata, grammars,
counting and explicit precedence. An integer 0/1 variable can reify a
symbolic predicate. The grammar work budget applies to general productions.
Integer constraints and integer objectives use the exact source evaluator.
The assignment preserves both source types. Only exhaustion of the domain product
proves infeasibility or optimality.
"""
function solve_symbolic(instance::Instance; max_assignments::Integer = 10000,
    max_variables::Integer = 10000, max_domain_values::Integer = 100000, time_limit_sec::Real = 1.0,
    max_grammar_work::Integer = _DEFAULT_GRAMMAR_WORK)
    started = time_ns()
    _is_xcsp_integer(max_assignments) && 0 <= max_assignments <= typemax(Int) ||
        throw(ArgumentError("invalid assignment budget"))
    !(time_limit_sec isa Bool) && isfinite(time_limit_sec) && time_limit_sec >= 0 ||
        throw(ArgumentError("invalid time budget"))
    prepared = _prepare_symbolic(instance; max_variables, max_domain_values, max_grammar_work)
    (; layouts) = prepared
    constraints = _prepare_integer_constraints(prepared; max_grammar_work)
    objectives = _integer_objectives(instance, layouts)
    (; evaluate, better, combination) = objectives
    satisfies(assignment) = _satisfies_symbolic_assignment(prepared, constraints, assignment)
    result = _search_symbolic(prepared, satisfies, evaluate, better, started, max_assignments, time_limit_sec)
    return _integer_combined_result(result, combination)
end

function _search_symbolic(prepared, satisfies, evaluate, better, started, max_assignments, time_limit_sec)
    (; names, values, integer_names, domains) = prepared
    widths = [length(values[name]) for name in names]
    search_space = prod(big, widths; init = big(1))
    positions = ones(Int, length(names))
    assignment = Dict{String,Union{DomainInteger,String}}()
    varying = String[]
    remaining = big(prepared.max_domain_values)
    for name in integer_names
        domain = domains[name]
        count = sum(_domain_cardinality, domain)
        remaining -= count
        remaining >= 0 || throw(ArgumentError("XCSP3 domain value budget exceeded"))
        search_space *= count
        assignment[name] = first(_domain_bounds(first(domain)))
        count == 1 || push!(varying, name)
    end
    integer_positions = ones(Int, length(varying))
    visited = 0
    best = nothing
    cost = nothing
    status = :assignment_limit
    while visited < max_assignments
        if (time_ns() - started) / 1e9 >= time_limit_sec
            status = :time_limit
            break
        end
        visited += 1
        for (name, position) in zip(names, positions)
            assignment[name] = values[name][position]
        end
        accepted = try
            satisfies(assignment)
        catch error
            error isa _GrammarWorkLimit || rethrow()
            status = :resource_limit
            break
        end
        if accepted
            if isnothing(evaluate)
                best = assignment
                status = :feasible
                break
            end
            value = evaluate(assignment)
            if isnothing(best) || better(value, cost)
                cost, best = value, copy(assignment)
            end
        end
        if !(_advance_domain_indices!(positions, widths) || _advance_search!(assignment, varying, domains, integer_positions))
            status = isnothing(best) ? :infeasible : :optimal
            break
        end
    end
    return (; status, assignment = best, objective_value = cost, visited, search_space,
        infeasibility_proven = status === :infeasible, optimality_proven = status === :optimal)
end

function _advance_domain_indices!(positions, widths)
    for i in eachindex(positions, widths)
        if positions[i] < widths[i]
            positions[i] += 1
            return true
        end
        positions[i] = 1
    end
    return false
end

@testitem "XCSP3 projected symbolic witnesses certify source costs" tags=[:symbolic, :symbolic_projected_witness] begin
    xml = """
        <instance format="XCSP3" type="COP">
          <variables>
            <var id="color" type="symbolic">red blue</var><var id="spare" type="symbolic">green yellow</var>
            <var id="flag">0..1</var><var id="cost">2..4</var><var id="padding">0..1</var>
          </variables>
          <constraints>
            <extension reifiedBy="flag"><list>color</list><supports>red</supports></extension>
            <sum><list>flag cost</list><condition>(ge,4)</condition></sum>
          </constraints>
          <objectives><minimize>cost</minimize></objectives>
        </instance>
        """
    source = parse_instance(xml)
    witness = """
        <instantiation type="optimum" cost="3">
          <list>color flag cost spare</list><values>red 1 3 *</values>
        </instantiation>
        """
    optimum = Dict{String,Any}("color" => "red", "flag" => 1, "cost" => 3)
    authored = DiscreteSolution(:optimum, ["color", "flag", "cost", "spare"], ["red", 1, 3, nothing]; cost=3)
    for model in (source, parse_instance_json(write_instance_json(source)))
        @test verify_symbolic_solution(model, optimum; objective_value = 3,
            require_optimality = true, time_limit_sec = 60)
        @test verify_symbolic_solution(model, optimum; objective_value = 3, require_optimality = true,
            max_assignments = 12, max_domain_values = 9, time_limit_sec = 60)
        @test !verify_symbolic_solution(model, optimum; objective_value = 3, require_optimality = true,
            max_assignments = 11, max_domain_values = 9, time_limit_sec = 60)
        @test verify_symbolic_solution(model, merge(optimum, Dict("spare" => nothing)))
        @test !verify_symbolic_solution(model, optimum; objective_value = 4)
        @test !verify_symbolic_solution(model, optimum; require_optimality = true, max_assignments = 0)
        @test !verify_symbolic_solution(model, optimum; require_optimality = true, time_limit_sec = 0)
        worse = Dict("color" => "blue", "flag" => 0, "cost" => 4)
        @test verify_symbolic_solution(model, worse; objective_value = 4)
        @test !verify_symbolic_solution(model, worse; require_optimality = true, time_limit_sec = 60)
        @test !verify_symbolic_solution(model, merge(optimum, Dict("spare" => "red")))
        @test !verify_symbolic_solution(model, merge(optimum, Dict("unknown" => nothing)))
        for used in keys(optimum)
            @test !verify_symbolic_solution(model, merge(optimum, Dict(used => nothing)))
        end
        decoded = parse_solution(witness; instance = model)
        @test validate_solution(authored; instance=model)
        replay = parse_solution(write_solution(authored); instance=model)
        @test replay == authored == decoded
        @test solution_assignment(replay) == optimum
        @test verify_solution(model, replay) ==
            (; feasible = true, objective_value = 3, cost_matches = true, optimality = :unverified)
        @test verify_solution(model, replay; require_optimality = true, max_assignments = 12,
            max_domain_values = 9, time_limit_sec = 60).optimality === :proven
        @test verify_solution(model, replay; require_optimality = true, max_assignments = 11,
            max_domain_values = 9, time_limit_sec = 60).optimality === :budget_exceeded
    end
    objective_only = parse_instance(replace(xml, "<minimize>cost</minimize>" => "<minimize>padding</minimize>"))
    @test !verify_symbolic_solution(objective_only, optimum)
    @test verify_symbolic_solution(objective_only, merge(optimum, Dict("padding" => 0));
        objective_value = 0, require_optimality = true, time_limit_sec = 60)
    objectives = """<objectives combination="pareto"><minimize>cost</minimize><minimize>flag</minimize></objectives>"""
    pareto = parse_instance(replace(xml, "<objectives><minimize>cost</minimize></objectives>" => objectives))
    for (assignment, costs, proven) in ((optimum, [3, 1], true),
            (Dict("color" => "blue", "flag" => 0, "cost" => 4), [4, 0], true),
            (merge(optimum, Dict("cost" => 4)), [4, 1], false))
        @test verify_symbolic_solution(pareto, assignment; objective_value = costs,
            require_optimality = true, time_limit_sec = 60) == proven
    end
end

@testitem "XCSP3 mixed symbolic and integer reification" tags=[:symbolic, :solver] begin
    using XCSP3

    function fixture(attribute; boolean_domain = "0..1")
        parse_instance("""
            <instance format="XCSP3" type="COP">
              <variables><var id="color" type="symbolic">blue red</var>
                <var id="b">$boolean_domain</var><var id="cost">2..4</var></variables>
              <constraints>
                <extension $attribute="b"><list>color</list><supports>red</supports></extension>
                <sum><list>b cost</list><condition>(ge,4)</condition></sum>
              </constraints>
              <objectives><minimize>cost</minimize></objectives>
            </instance>
            """)
    end
    for (attribute, relation) in (("reifiedBy", ==), ("hreifiedFrom", (flag, body) -> !flag || body),
        ("hreifiedTo", (flag, body) -> !body || flag))
        instance = fixture(attribute)
        for (color, b, cost) in Iterators.product(("blue", "red"), 0:1, 2:4)
            assignment = Dict("color" => color, "b" => b, "cost" => cost)
            @test verify_symbolic_solution(instance, assignment) == (relation(b == 1, color == "red") && b + cost >= 4)
        end
        roundtrip = parse_instance(write_instance(instance; preserve_structure = false))
        result = solve_symbolic(roundtrip; time_limit_sec = 60)
        @test result.status === :optimal && result.optimality_proven
        @test result.objective_value == 3 && result.visited == result.search_space == 12
        @test verify_symbolic_solution(roundtrip, result.assignment)
        @test result.assignment["b"] === 1
    end
    instance = fixture("reifiedBy")
    vector = parse_instance(replace(write_instance(instance), "<objectives>" => "<objectives combination=\"lexico\">",
        "</objectives>" => "<maximize>b</maximize></objectives>"))
    solved = solve_symbolic(vector; time_limit_sec=60)
    @test solved.optimality_proven && solved.objective_combination === :lexico && solved.objective_value == [3, 1]
    @test verify_symbolic_solution(vector, solved.assignment)
    @test solve_symbolic(instance; max_assignments = 11, time_limit_sec = 60).status === :assignment_limit
    @test_throws ArgumentError solve_symbolic(instance; max_variables = 2)
    @test_throws ArgumentError solve_symbolic(instance; max_domain_values = 6)
    @test_throws ArgumentError solve_symbolic(fixture("hreifiedTo"; boolean_domain = "0..2"))
    @test !verify_symbolic_solution(instance, Dict("color" => "red", "b" => "1", "cost" => 3))
    unsupported = parse_instance(replace(write_instance(instance), "<minimize>cost" => "<minimize>color"))
    @test_throws ArgumentError solve_symbolic(unsupported; max_assignments = 0)
end

@testitem "XCSP3 mixed models reject symbolic names inside numeric objective views" tags=[:symbolic, :core_objectives] begin
    using XCSP3

    xml = """
      <instance format="XCSP3" type="COP">
        <variables><var id="color" type="symbolic">blue red</var>
          <var id="x">0..1</var><var id="y">1</var></variables>
        <constraints/><objectives><minimize type="sum">
          <list>add(x,1) y</list><coeffs>abs(y) 1</coeffs>
        </minimize></objectives>
      </instance>
      """
    instance = parse_instance(xml)
    result = solve_symbolic(instance; time_limit_sec=60)
    @test result.optimality_proven && result.objective_value == 2
    @test verify_symbolic_solution(instance, result.assignment)
    @test objective_value(only(instance.objectives), result.assignment; instance) == 2
    for (from, to) in (("add(x,1)", "add(color,1)"), ("abs(y)", "abs(color)"))
        bad = parse_instance(replace(xml, from=>to))
        @test_throws ArgumentError("this XCSP3 profile requires integer objectives") solve_symbolic(bad)
    end
end

@testitem "XCSP3 nested meta-constraints compose source domain types" tags=[:symbolic, :logic] begin
    using XCSP3: AbstractVariable, IntegerVariable

    function fixture(body; flag = "0..1")
        parse_instance("""
            <instance format="XCSP3" type="CSP">
              <variables><var id="color" type="symbolic">blue red</var>
                <var id="b">0..1</var><var id="c">$flag</var></variables>
              <constraints>$body</constraints>
            </instance>
            """)
    end
    leaf(tag, text; attrs=Dict{String,String}()) = CoreElement(tag, attrs, text, CoreElement[])
    logic(semantic, children...; attrs=Dict{String,String}()) =
        CoreConstraint(nothing, semantic, (; children=CoreConstraint[children...]), attrs)
    red = CoreConstraint(nothing, :extension, (; element=CoreElement("extension",
        Dict{String,String}(), "", [leaf("list", "color"), leaf("supports", "red")])))
    numeric = CoreConstraint(IntensionConstraint("", "eq(b,1)"))
    clauses = CoreConstraint(nothing, :clause, (; literals=[("c", true)], inline=true))
    negated_numeric = logic(:not, numeric)
    color = GenericVariable("color", :symbolic,
        leaf("var", "blue red"; attrs=Dict("id" => "color", "type" => "symbolic")))
    variables = AbstractVariable[color, IntegerVariable("b", [0, 1]), IntegerVariable("c", [0, 1])]
    authored(constraint) = Instance(; type="CSP", variables, constraints=[constraint])
    forms = (
        ("and", logic(:and, red, numeric), (r,b,c) -> r && b),
        ("not", logic(:not, logic(:and, red, numeric)), (r,b,c) -> !(r && b)),
        ("or", logic(:or, red, negated_numeric), (r,b,c) -> r || !b),
        ("xor", logic(:xor, red, numeric, clauses), (r,b,c) -> xor(xor(r,b),c)),
        ("iff", logic(:iff, red, numeric, clauses), (r,b,c) -> r == b == c),
        ("ifThen", logic(:if_then, red, numeric), (r,b,c) -> !r || b),
        ("ifThenElse", logic(:if_then_else, red, numeric, negated_numeric;
            attrs=Dict("reifiedBy" => "c")), (r,b,c) -> c == (r ? b : !b)),
        ("or", logic(:or, red, numeric; attrs=Dict("hreifiedFrom" => "c")), (r,b,c) -> !c || r || b),
        ("and", logic(:and, red, numeric; attrs=Dict("hreifiedTo" => "c")), (r,b,c) -> !(r && b) || c),
    )
    for (tag, constraint, oracle) in forms
        original = authored(constraint)
        xml = write_instance(original; preserve_structure=false)
        @test occursin("</$tag>", xml) && occursin("<supports>red</supports>", xml)
        @test occursin(r"<intension>\s*eq\(b,1\)\s*</intension>", xml)
        parsed = parse_instance(xml)
        normalized = write_instance(parsed; preserve_structure=false)
        @test write_instance(parse_instance(normalized); preserve_structure=false) == normalized
        for model in (original, parsed, parse_instance_json(write_instance_json(original)))
            for (value, b, c) in Iterators.product(("red", "blue"), 0:1, 0:1)
                @test verify_symbolic_solution(model, Dict("color" => value, "b" => b, "c" => c)) ==
                    oracle(value == "red", b == 1, c == 1)
            end
            result = solve_symbolic(model; time_limit_sec=60)
            @test result.status === :feasible && verify_symbolic_solution(model, result.assignment)
        end
    end
    raw_red = "<extension><list>color</list><supports>red</supports></extension>"
    raw_numeric = "<intension>eq(b,1)</intension>"
    @test_throws ArgumentError solve_symbolic(fixture("<or reifiedBy=\"c\">$raw_red$raw_numeric</or>"; flag="0..2"); max_assignments=0)
    @test_throws ArgumentError solve_symbolic(fixture("<or>$raw_red<grammar/></or>"); max_assignments=0)
    for (semantic, invalid) in ((:not, (red, numeric)), (:and, (red,)),
            (:or, (red,)), (:xor, (red,)), (:iff, (red,)),
            (:if_then, (red,)), (:if_then_else, (red, numeric)))
        @test_throws ArgumentError solve_symbolic(authored(logic(semantic, invalid...)); max_assignments=0)
    end
end

@testitem "Integer interval targets have no symbolic references" begin
    @test !XCSP3._uses_symbols((1, big(3)), Dict("x" => ["a"]))
end
