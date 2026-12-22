function _flow_integer_capacities(text)
    return map(_tokens(text)) do token
        interval = _open_integer_interval(token)
        isnothing(interval) && throw(ArgumentError("flow capacities must be integer intervals"))
        return interval
    end
end

function _parse_flow(node, arrays; parse_capacities=_flow_integer_capacities)
    allowed = ("list", "balance", "arcs", "capacities", "weights", "condition")
    _is_core_argument_shape(node, allowed) || return (element = _core_element(node),)
    list = _parsed_scalar_list(_child_text(node, "list"), arrays)
    isnothing(list) && return (element = _core_element(node),)
    rows = _table_rows(_child_text(node, "arcs"))
    all(row -> length(row) == 2 && all(_is_xcsp_integer, row), rows) ||
        throw(ArgumentError("flow arcs must be pairs of integer node labels"))
    arcs = Tuple{DomainInteger,DomainInteger}[(first(row), last(row)) for row in rows]
    balance = _sum_coefficients(_child_text(node, "balance"), arrays, length(_flow_nodes(arcs)))
    isnothing(balance) && throw(ArgumentError("invalid flow balance"))
    capacity_text = _child_text(node, "capacities"; required = false)
    if parse_capacities === _flow_integer_capacities && !isnothing(capacity_text) &&
        occursin(r"[\[\]]|[0-9][./][0-9]", capacity_text)
        return (element = _core_element(node),)
    end
    capacities = isnothing(capacity_text) ? nothing : parse_capacities(capacity_text)
    weight_text = _child_text(node, "weights"; required = false)
    weights = isnothing(weight_text) ? nothing : _sum_coefficients(weight_text, arrays, length(arcs))
    !isnothing(weight_text) && isnothing(weights) && throw(ArgumentError("invalid flow weights"))
    condition_text = _child_text(node, "condition"; required = false)
    condition = isnothing(condition_text) ? nothing : _parse_open_integer_condition(condition_text)
    return (; list, balance, arcs, capacities, weights, condition)
end

# The XCSP3 reference checker assigns balances in ascending node label order.
_flow_nodes(arcs) = sort!(unique!(DomainInteger[node for arc in arcs for node in arc]))

_flow_operand_list(items) = all(_is_xcsp_integer, items) || all(_is_scalar_reference, items)

function _validate_flow(arguments; valid_capacity=_valid_open_integer_interval)
    (; list, balance, arcs, capacities, weights, condition) = arguments
    length(list) >= 2 && all(_is_scalar_reference, list) ||
        throw(ArgumentError("flow requires at least two scalar variables"))
    length(arcs) == length(list) ||
        throw(DimensionMismatch("flow requires one arc per variable"))
    all(arc -> arc isa Tuple && length(arc) == 2 && all(_is_xcsp_integer, arc), arcs) ||
        throw(ArgumentError("flow arcs must be pairs of integer node labels"))
    length(balance) == length(_flow_nodes(arcs)) && length(balance) >= 2 ||
        throw(DimensionMismatch("flow requires a balance for each of at least two nodes"))
    _flow_operand_list(balance) || throw(ArgumentError("flow balances must all be integers or variables"))
    if !isnothing(capacities)
        length(capacities) == length(list) || throw(DimensionMismatch("flow requires one capacity per arc"))
        all(valid_capacity, capacities) || throw(ArgumentError("invalid flow capacity interval"))
    end
    isnothing(weights) == isnothing(condition) ||
        throw(ArgumentError("flow weights and cost condition must be supplied together"))
    if !isnothing(weights)
        length(weights) == length(list) || throw(DimensionMismatch("flow requires one weight per arc"))
        _flow_operand_list(weights) || throw(ArgumentError("flow weights must all be integers or variables"))
        _validate_counting_condition(condition; allow_unbounded = true)
    end
    return nothing
end

function _write_flow!(io, arguments)
    (; list, balance, arcs, capacities, weights, condition) = arguments
    _write_child!(io, "list", _token_list(list))
    _write_child!(io, "balance", _token_list(balance))
    _write_child!(io, "arcs", join(("($tail,$head)" for (tail, head) in arcs), ' '))
    if !isnothing(capacities)
        _write_child!(io, "capacities", join(_open_integer_interval_text.(capacities), ' '))
    end
    if !isnothing(weights)
        _write_child!(io, "weights", _token_list(weights))
        _write_child!(io, "condition", _xml_escape(_schedule_condition_text(condition)))
    end
    return nothing
end

function _satisfies_flow(arguments, assignment)
    (; list, balance, arcs, capacities, weights, condition) = arguments
    totals = Dict{DomainInteger,BigInt}()
    cost = BigInt(0)
    product = BigInt(0)
    for (i, (tail, head)) in enumerate(arcs)
        amount = _integer_operand(list[i], assignment)
        isnothing(capacities) || _in_open_integer_interval(amount, capacities[i]) || return false
        # Mutate only accumulators owned by this call, never assignment values.
        tail_total = get!(() -> BigInt(0), totals, tail)
        if tail != head
            head_total = get!(() -> BigInt(0), totals, head)
            Base.GMP.MPZ.add!(tail_total, amount)
            Base.GMP.MPZ.sub!(head_total, amount)
        end
        if !isnothing(weights)
            Base.GMP.MPZ.mul!(product, amount, _integer_operand(weights[i], assignment))
            Base.GMP.MPZ.add!(cost, product)
        end
    end
    for (node, required) in zip(sort!(collect(keys(totals))), balance)
        totals[node] == _integer_operand(required, assignment) || return false
    end
    return isnothing(condition) || _satisfies_counting_condition(condition, cost, assignment)
end

@testitem "XCSP3 flow with capacities and integer or variable costs and balances" tags=[:full] begin
    using XCSP3
    wide = big(typemax(Int)) + 2
    function fixture(balance, extras; arcs = "(2,0)(0,1)(1,2)")
        return parse_instance("""
            <instance format="XCSP3" type="CSP">
              <variables>
                <array id="x" size="[3]">$wide..$(wide+4)</array>
                <array id="b" size="[3]">-2..2</array>
                <array id="w" size="[3]">-2..3</array>
                <var id="c">$wide..$(3wide)</var>
              </variables>
              <constraints><flow><list>x[]</list><balance>$balance</balance><arcs>$arcs</arcs>
                $extras</flow></constraints>
            </instance>
            """)
    end
    capacities = "<capacities>$wide..$(wide+2) -infinity..$(wide+4) $(wide+1)..+infinity</capacities>"
    plain = fixture("2 -1 -1", "")
    bounded = fixture("2 -1 -1", capacities)
    weighted = fixture("2 -1 -1", capacities *
        "<weights>1 -2 3</weights><condition>(eq,$(2wide+1))</condition>")
    variable = fixture("b[]", "<weights>w[]</weights><condition>(eq,c)</condition>")
    compact = fixture("2 -1x2", "<weights>1x3</weights><condition>(ge,0)</condition>")
    expanded = fixture("2 -1 -1", "<weights>1 1 1</weights><condition>(ge,0)</condition>")
    @test compact.constraints == expanded.constraints
    @test parse_instance_json(write_instance_json(compact; preserve_structure=false)).constraints ==
        expanded.constraints
    @test_throws DimensionMismatch fixture("2 -1x999999999", "")
    @test_throws DimensionMismatch fixture("2 -1 -1", "<weights>1x999999999</weights><condition>(ge,0)</condition>")
    for source in (plain, bounded, weighted, variable)
        @test validate_core_constraint(only(source.constraints))
        @test parse_instance(write_instance(source; preserve_structure = false)).constraints == source.constraints
    end
    names = ["x[0]", "x[1]", "x[2]", "b[0]", "b[1]", "b[2]", "w[0]", "w[1]", "w[2]", "c"]
    solution(amounts; balances = [2,-1,-1], cost = 2wide+1) =
        IntegerSolution(:solution, names, vcat(amounts, balances, [1,-2,3], cost))
    amounts = wide .+ [1,3,2]
    @test verify_solution(plain, solution(amounts)).feasible
    @test !verify_solution(plain, solution(wide .+ [1,2,3])).feasible
    @test verify_solution(bounded, solution(amounts)).feasible
    tighter = fixture("2 -1 -1", replace(capacities, "$wide..$(wide+2)" => "$wide..$wide"))
    @test !verify_solution(tighter, solution(amounts)).feasible
    @test verify_solution(weighted, solution(amounts)).feasible
    @test !verify_solution(weighted, solution(wide .+ [0,2,1])).feasible
    @test verify_solution(variable, solution(amounts)).feasible
    @test !verify_solution(variable, solution(amounts; balances = [-2,1,1])).feasible
    @test !verify_solution(variable, solution(amounts; cost = 2wide+2)).feasible
    min_cost = fixture("2 -1 -1", "<weights>1 -2 3</weights><condition>(in,$(2wide+1)..+infinity)</condition>")
    @test parse_instance(write_instance(min_cost; preserve_structure = false)).constraints == min_cost.constraints
    @test verify_solution(min_cost, solution(amounts)).feasible
    @test !verify_solution(min_cost, solution(wide .+ [0,2,1])).feasible
    @test_throws DimensionMismatch fixture("0 0", "")
    @test_throws ArgumentError fixture("2 -1 -1", "<weights>1 2 3</weights>")
    @test_throws ArgumentError fixture("2 b[1] -1", "")
    @test_throws DimensionMismatch fixture("2 -1 -1", "<capacities>0..1 0..1</capacities>")
end

@testitem "XCSP3 constructs the five integer Flow forms from Julia declarations" tags=[:constraints, :core] begin
    using XCSP3: IntegerVariable

    variables = [IntegerVariable(name, collect(-2:12)) for name in ("x", "y", "p", "q", "u", "t")]
    assignment = Dict("x" => 3, "y" => 1, "p" => 2, "q" => -2, "u" => -2, "t" => 9)
    function flow(id, balance; capacities=nothing, weights=nothing, condition=nothing)
        return CoreConstraint(id, :flow, (;
            list=["x", "y"], balance, arcs=[(-2, 7), (7, -2)], capacities, weights, condition,
        ))
    end
    balance = [2, -2]
    minimum_cost = (; operator=:eq, target="t")
    cases = (
        (flow("integer_balances", balance), "<balance>2 -2</balance>",
            assignment, merge(assignment, Dict("y" => 2))),
        (flow("variable_balances", ["p", "q"]), "<balance>p q</balance>",
            assignment, merge(assignment, Dict("p" => 3))),
        (flow("capacities", balance; capacities=[(nothing, 3), (1, nothing)]),
            "<capacities>-infinity..3 1..+infinity</capacities>",
            assignment, merge(assignment, Dict("x" => 4, "y" => 2))),
        (flow("integer_weights", balance; weights=[2, 3], condition=minimum_cost),
            "<weights>2 3</weights>", assignment, merge(assignment, Dict("t" => 10))),
        (flow("variable_weights", balance; weights=["x", "u"], condition=minimum_cost),
            "<weights>x u</weights>", merge(assignment, Dict("t" => 7)),
            merge(assignment, Dict("t" => 7, "u" => -1))),
    )
    for (constraint, fragment, feasible, infeasible) in cases
        @test validate_core_constraint(constraint)
        source = Instance(; type="CSP", variables, constraints=[constraint])
        xml = write_instance(source; preserve_structure=false)
        @test occursin(fragment, xml)
        replay = parse_instance(xml)
        @test only(replay.constraints) == constraint
        @test verify_integer_assignment(replay, feasible)
        @test !verify_integer_assignment(replay, infeasible)
    end
end
