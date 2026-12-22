function _sum_cost_literals(text)
    literals = Tuple{String,DomainInteger}[]
    position = firstindex(text)
    while position <= lastindex(text)
        row = match(r"\G\s*\(\s*([^\s,()]+)\s*,\s*([+-]?[0-9]+)\s*\)", text, position)
        if isnothing(row)
            all(isspace, SubString(text, position)) && break
            throw(ArgumentError("expected a sumCosts variable-value pair"))
        end
        name, value = row.captures
        push!(literals, (String(something(name)), _parse_integer_literal(something(value))))
        position = row.offset + ncodeunits(row.match)
    end
    return literals
end

function _parse_sum_costs(node, arrays, attributes)
    children = EzXML.elements(node)
    length(children) >= 3 && isempty(_direct_text(node)) &&
        all(child -> !EzXML.haselement(child), children) || return (element = _core_element(node),)
    scope, condition_node = first(children), last(children)
    scope_tag = EzXML.nodename(scope)
    restricted = scope_tag == "list" && EzXML.countattributes(scope) == 1 &&
        haskey(scope, "restriction") && strip(scope["restriction"]) == "allDifferent"
    scope_tag in ("list", "set") && EzXML.nodename(condition_node) == "condition" &&
        (iszero(EzXML.countattributes(scope)) || restricted) && iszero(EzXML.countattributes(condition_node)) ||
        return (element = _core_element(node),)
    list = _parsed_scalar_list(EzXML.nodecontent(scope), arrays)
    isnothing(list) && return (element = _core_element(node),)
    condition = _counting_condition(EzXML.nodecontent(condition_node))
    costs = children[2:end-1]
    tags = EzXML.nodename.(costs)
    form = Symbol(first(tags))
    all(==(first(tags)), tags) || throw(ArgumentError("sumCosts cannot mix cost forms"))
    distinct = scope_tag == "set"
    !distinct || form === :values || throw(ArgumentError("sumCosts set requires value costs"))
    default = haskey(attributes, "defaultCost") ? _parse_integer_literal(attributes["defaultCost"]) : nothing
    if form === :costMatrix
        length(costs) == 1 && iszero(EzXML.countattributes(only(costs))) && isnothing(default) ||
            throw(ArgumentError("sumCosts requires one cost matrix without a default"))
        rows = _table_rows(EzXML.nodecontent(only(costs)))
        all(row -> all(_is_xcsp_integer, row), rows) || throw(ArgumentError("cost matrix entries must be integers"))
        arguments = (; list, condition, form, distinct, default, matrix = [DomainInteger[row...] for row in rows])
        return restricted ? merge(arguments, (all_different = true,)) : arguments
    end
    form in (:literals, :values) || return (element = _core_element(node),)
    groups = Pair{DomainInteger,Vector{Tuple{String,DomainInteger}}}[]
    for child in costs
        EzXML.countattributes(child) == 1 && haskey(child, "cost") ||
            throw(ArgumentError("each sumCosts group requires a cost attribute"))
        cost = _parse_integer_literal(child["cost"])
        text = strip(EzXML.nodecontent(child))
        if form === :values && text == "default"
            # Example 143 spells the default as a value group. Normalize it
            # to the same representation as the defaultCost attribute.
            isnothing(default) || throw(ArgumentError("sumCosts requires at most one default cost"))
            default = cost
            attributes["defaultCost"] = string(cost)
            continue
        end
        entries = form === :literals ? _sum_cost_literals(text) :
            Tuple{String,DomainInteger}[("*", _parse_integer_literal(token)) for token in split(text)]
        push!(groups, cost => entries)
    end
    arguments = (; list, condition, form, distinct, default, groups)
    return restricted ? merge(arguments, (all_different = true,)) : arguments
end

function _sum_cost_index(arguments)
    index = Dict{String,Dict{DomainInteger,DomainInteger}}()
    arguments.form === :costMatrix && return index
    for (cost, entries) in arguments.groups
        _is_xcsp_integer(cost) && !isempty(entries) || throw(ArgumentError("sumCosts groups require integer costs and entries"))
        for (name, value) in entries
            (name == "*" || (arguments.form === :literals && name in arguments.list)) && _is_xcsp_integer(value) ||
                throw(ArgumentError("invalid sumCosts literal"))
            costs = get!(() -> Dict{DomainInteger,DomainInteger}(), index, name)
            haskey(costs, value) && throw(ArgumentError("sumCosts cost groups must be disjoint"))
            costs[value] = cost
        end
    end
    wildcard = get(index, "*", nothing)
    if !isnothing(wildcard)
        for (name, costs) in index
            name == "*" && continue
            any(value -> haskey(wildcard, value), keys(costs)) &&
                throw(ArgumentError("a wildcard sumCosts literal overlaps an explicit literal"))
        end
    end
    return index
end

function _validate_sum_costs(arguments)
    length(arguments.list) >= 2 && all(_is_scalar_reference, arguments.list) ||
        throw(ArgumentError("sumCosts requires at least two scalar variables"))
    arguments.form in (:costMatrix, :literals, :values) && arguments.distinct isa Bool &&
        (!arguments.distinct || arguments.form === :values) ||
        throw(ArgumentError("invalid sumCosts form"))
    if hasproperty(arguments, :all_different)
        arguments.all_different === true && !arguments.distinct ||
            throw(ArgumentError("XCSP3 sumCosts allDifferent requires a list"))
    end
    isnothing(arguments.default) || _is_xcsp_integer(arguments.default) ||
        throw(ArgumentError("sumCosts default must be an integer"))
    if arguments.form === :costMatrix
        length(arguments.matrix) == length(arguments.list) ||
            throw(DimensionMismatch("sumCosts requires one cost row per variable"))
        isnothing(arguments.default) && all(row -> !isempty(row) && all(_is_xcsp_integer, row), arguments.matrix) ||
            throw(ArgumentError("invalid sumCosts cost matrix"))
    else
        !isempty(arguments.groups) || throw(ArgumentError("sumCosts requires at least one cost group"))
        _sum_cost_index(arguments)
    end
    _validate_counting_condition(arguments.condition)
    return nothing
end

function _write_sum_costs!(io, arguments)
    list = _token_list(arguments.list)
    if get(arguments, :all_different, false)
        println(io, "    <list restriction=\"allDifferent\">$list</list>")
    else
        _write_child!(io, arguments.distinct ? "set" : "list", list)
    end
    if arguments.form === :costMatrix
        _write_child!(io, "costMatrix", join("(" * join(row, ',') * ")" for row in arguments.matrix))
    else
        for (cost, entries) in arguments.groups
            form = arguments.form
            body = form === :literals ? join("($name,$value)" for (name, value) in entries) : join(last.(entries), ' ')
            println(io, "    <$form cost=\"$cost\">$body</$form>")
        end
    end
    (; operator, target) = arguments.condition
    _write_child!(io, "condition", _xml_escape("($operator,$(_counting_operand_text(target)))"))
    return nothing
end

function _validate_sum_cost_domains(arguments, domains)
    isnothing(domains) && throw(ArgumentError("sumCosts requires declared integer domains"))
    wildcard = get(arguments.index, "*", nothing)
    for (position, name) in enumerate(arguments.list)
        domain = get(domains, name, nothing)
        isnothing(domain) && throw(ArgumentError("sumCosts requires a declared domain for $name"))
        unbounded = domain isa _UnboundedSolutionDomain
        unbounded || _validate_search_domain(domain)
        if arguments.form === :costMatrix
            unbounded && throw(ArgumentError("a sumCosts matrix requires a finite domain for $name"))
            length(arguments.matrix[position]) == sum(_domain_cardinality, domain) ||
                throw(DimensionMismatch("sumCosts row does not match the domain of $name"))
        else
            specific = get(arguments.index, name, nothing)
            explicit = isnothing(specific) ? 0 : length(specific)
            isnothing(specific) || all(value -> _solution_domain_contains(domain, value), keys(specific)) ||
                throw(ArgumentError("sumCosts literal lies outside the domain of $name"))
            if isnothing(arguments.default)
                unbounded && throw(ArgumentError("sumCosts needs a default cost for unbounded domain $name"))
                shared = isnothing(wildcard) ? 0 :
                    count(value -> _solution_domain_contains(domain, value), keys(wildcard))
                explicit + shared == sum(_domain_cardinality, domain) ||
                    throw(ArgumentError("sumCosts is missing a cost for the domain of $name"))
            end
        end
    end
    return nothing
end

function _sum_cost_rank(domain, value)
    domain isa _UnboundedSolutionDomain && throw(ArgumentError("a sumCosts matrix requires a finite domain"))
    rank = big(1)
    for entry in domain
        lower, upper = _domain_bounds(entry)
        lower <= value <= upper && return Int(rank + big(value) - lower)
        rank += _domain_cardinality(entry)
    end
    throw(ArgumentError("sumCosts value is outside its domain"))
end

function _sum_cost_for_value(arguments, name, value)
    for key in (name, "*")
        costs = get(arguments.index, key, nothing)
        isnothing(costs) && continue
        haskey(costs, value) && return costs[value]
    end
    return something(arguments.default)
end

function _satisfies_sum_costs(arguments, assignment, domains)
    total = big(0)
    seen = Set{DomainInteger}()
    restricted = get(arguments, :all_different, false)
    for (position, name) in enumerate(arguments.list)
        value = _assigned_integer(assignment, name)
        if arguments.distinct || restricted
            if value in seen
                restricted && return false
                continue
            end
            push!(seen, value)
        end
        total += arguments.form === :costMatrix ?
            arguments.matrix[position][_sum_cost_rank(domains[name], value)] :
            _sum_cost_for_value(arguments, name, value)
    end
    return _satisfies_counting_condition(arguments.condition, total, assignment)
end

@testitem "XCSP3 sumCosts maps costs to literals and counts distinct values" tags=[:full, :counting] begin
    using XCSP3
    function fixture(costs; scope = "list", default = "", condition = "(eq,3)")
        return parse_instance("""
          <instance format="XCSP3" type="CSP">
            <variables><var id="x">0 2..3</var><var id="y">0 2..3</var></variables>
            <constraints><sumCosts $default><$scope>x y</$scope>$costs
              <condition>$condition</condition></sumCosts></constraints>
          </instance>
          """)
    end
    matrix = "<costMatrix>(0,-1,3)(0,-1,3)</costMatrix>"
    literals = "<literals cost=\"-1\">(*,2)</literals><literals cost=\"3\">(x,3)(y,3)</literals>"
    values = "<values cost=\"-1\">2</values><values cost=\"3\">3</values>"
    fallback = "<values cost=\"0\"> default </values>"
    result(x, y) = IntegerSolution(:solution, ["x", "y"], [x, y])
    for source in (fixture(matrix), fixture(literals; default = "defaultCost=\"0\""),
        fixture(values; default = "defaultCost=\"0\""), fixture(values * fallback))
        source_constraint = only(source.constraints)
        @test validate_core_constraint(source_constraint)
        @test only(parse_instance(write_instance(source; preserve_structure = false)).constraints) == source_constraint
        @test verify_solution(source, result(0, 3)).feasible
        @test !verify_solution(source, result(2, 3)).feasible
        @test !verify_solution(source, result(3, 3)).feasible
    end
    distinct = fixture(values; scope = "set", default = "defaultCost=\"0\"")
    @test verify_solution(distinct, result(3, 3)).feasible
    shorthand = fixture(values * fallback)
    @test only(shorthand.constraints) == only(fixture(values; default = "defaultCost=\"0\"").constraints)
    @test verify_solution(parse_instance_json(write_instance_json(shorthand)), result(0, 3)).feasible
    @test_throws ArgumentError fixture(values * fallback * fallback)
    @test_throws ArgumentError fixture(values * fallback; default = "defaultCost=\"0\"")
    @test_throws ArgumentError fixture(values * replace(fallback, "default" => "0 default"))
    @test_throws ArgumentError fixture(fallback)
    @test_throws ArgumentError solve_integer(fixture(literals); max_assignments = 0)
    @test_throws DimensionMismatch solve_integer(fixture(replace(matrix, "(0,-1,3)" => "(0,3)")); max_assignments = 0)
    @test_throws ArgumentError fixture(literals * "<literals cost=\"1\">(x,2)</literals>"; default = "defaultCost=\"0\"")
    @test_throws ArgumentError solve_integer(
        fixture("<literals cost=\"1\">(x,4)</literals>"; default = "defaultCost=\"0\""); max_assignments = 0)
    missing = "<literals cost=\"1\">(*,0)(*,2)(y,3)</literals>"
    @test_throws ArgumentError verify_solution(fixture(missing; condition = "(eq,2)"), result(0, 0))
    complete = missing * "<literals cost=\"1\">(x,3)</literals>"
    @test verify_solution(fixture(complete; condition = "(eq,2)"), result(0, 0)).feasible
end

@testitem "XCSP3 constructs real sumCosts from Julia declarations" tags=[:full, :generation] begin
    declare(name, domain) = GenericVariable(name, :real,
        CoreElement("var", Dict("id" => name, "type" => "real"), domain, CoreElement[]))
    variables = [declare("x", "[0,1]"), declare("y", "[1/2,1/2]")]
    authored(constraint) = Instance(; type = "NCSP", variables, constraints = [constraint])
    lower(model) = XCSP3._polynomial_model(model; max_variables=2, max_rows=128)
    for (form, distinct, first_entry, last_entry, fragment) in (
            (:values, true, ("*", 0), ("*", 1), "<values cost=\"3\">0</values>"),
            (:literals, false, ("x", 0), ("x", 1), "<literals cost=\"3\">(x,0)</literals>"))
        groups = [3 => [first_entry], 1 => [last_entry]]
        arguments = (list = ["x", "y"], condition = (operator = :eq, target = 3),
            form = form, distinct = distinct, default = 2, groups = groups)
        attributes = Dict("defaultCost" => "2")
        constraint = CoreConstraint(nothing, :sum_costs, arguments, attributes)
        @test validate_core_constraint(constraint)
        model = authored(constraint)
        compiled = lower(model)
        xml = write_instance(model; preserve_structure=false)
        @test occursin("defaultCost=\"2\"", xml)
        @test occursin(fragment, xml)
        replay = parse_instance(xml)
        @test only(replay.constraints) == constraint
        @test XCSP3._polynomial_smtlib(lower(replay)) == XCSP3._polynomial_smtlib(compiled)
        overlap = merge(arguments, (; groups = [groups..., 2 => [first_entry]]))
        invalid = CoreConstraint(nothing, :sum_costs, overlap, attributes)
        @test_throws ArgumentError validate_core_constraint(invalid)
    end
end
