abstract type _KnapsackRefutation end

"""A mandatory knapsack weight that exceeds the source capacity."""
struct KnapsackWeightRefutation <: _KnapsackRefutation
    constraint::Int
    weight::BigInt
    capacity::BigInt
end

"""An exact fractional upper bound below the required knapsack profit."""
struct KnapsackProfitRefutation <: _KnapsackRefutation
    constraint::Int
    multiplier::Rational{BigInt}
    bound::Rational{BigInt}
    required_profit::BigInt
end

function _knapsack_profit_requirement(condition, domains)
    condition.operator in (:eq, :ge, :gt) || return nothing
    lower, _ = _integer_resource_hull(condition.target, domains)
    isnothing(lower) && return nothing
    return big(lower) + Int(condition.operator === :gt)
end

function _knapsack_proof_data(constraint, domains, step!)
    constraint = _integer_required_body(constraint, domains)
    constraint isa CoreConstraint && constraint.semantic === :knapsack || return nothing
    args = constraint.arguments
    capacity = _integer_resource_upper(args.weight_condition, domains)
    isnothing(capacity) && return nothing
    coefficients = Dict{String,Tuple{BigInt,BigInt}}()
    for (name, weight, profit) in zip(args.list, args.weights, args.profits)
        step!()
        weight >= 0 || return nothing
        previous_weight, previous_profit = get(coefficients, name, (big(0), big(0)))
        coefficients[name] = (previous_weight + weight, previous_profit + profit)
    end
    terms = Tuple{BigInt,BigInt,BigInt,Union{Nothing,BigInt}}[]
    minimum_weight = big(0)
    for (name, (weight, profit)) in coefficients
        step!()
        iszero(weight) && iszero(profit) && continue
        lower, upper = _integer_hull(domains[name])
        isnothing(lower) && return nothing
        push!(terms, (weight, profit, big(lower), isnothing(upper) ? nothing : big(upper)))
        minimum_weight += weight * lower
    end
    required_profit = _knapsack_profit_requirement(args.profit_condition, domains)
    return (; capacity, terms, minimum_weight, required_profit)
end

function _knapsack_multiplier(data, step!)
    candidates = Tuple{_RealNumber,Union{Nothing,BigInt}}[]
    for (weight, profit, lower, upper) in data.terms
        step!()
        weight > 0 && profit > 0 && lower != upper || continue
        amount = isnothing(upper) ? nothing : weight * (upper - lower)
        push!(candidates, (profit // weight, amount))
    end
    sort!(candidates; by=first, rev=true)
    room = data.capacity - data.minimum_weight
    for (density, amount) in candidates
        step!()
        (isnothing(amount) || amount >= room) && return density
        room -= amount
    end
    return zero(_RealNumber)
end

function _knapsack_dual_bound(data, multiplier, step!)
    multiplier >= 0 || return nothing
    bound = multiplier * data.capacity
    for (weight, profit, lower, upper) in data.terms
        step!()
        coefficient = profit - multiplier * weight
        iszero(coefficient) && continue
        extremum = coefficient < 0 ? lower : upper
        isnothing(extremum) && return nothing
        bound += coefficient * extremum
    end
    return bound
end

function _find_knapsack_bound_refutation(plan, max_relation_work, check_time)
    step! = _integer_proof_stepper(max_relation_work, check_time)
    for (index, constraint) in pairs(plan.constraints)
        data = _knapsack_proof_data(constraint, plan.domains, step!)
        isnothing(data) && continue
        if data.minimum_weight > data.capacity
            return KnapsackWeightRefutation(index, data.minimum_weight, data.capacity)
        end
        isnothing(data.required_profit) && continue
        multiplier = _knapsack_multiplier(data, step!)
        bound = _knapsack_dual_bound(data, multiplier, step!)
        if !isnothing(bound) && bound < data.required_profit
            return KnapsackProfitRefutation(index, multiplier, bound, data.required_profit)
        end
    end
    return nothing
end

function _verify_knapsack_refutation(data, proof::KnapsackWeightRefutation, step!)
    return proof.weight == data.minimum_weight && proof.capacity == data.capacity && proof.weight > proof.capacity
end

function _verify_knapsack_refutation(data, proof::KnapsackProfitRefutation, step!)
    data.required_profit == proof.required_profit || return false
    bound = _knapsack_dual_bound(data, proof.multiplier, step!)
    return !isnothing(bound) && bound == proof.bound && bound < proof.required_profit
end

"""
    verify_knapsack_infeasibility(instance, proof; max_variables=10000,
        max_relation_work=100000, time_limit_sec=1.0)

Verify a mandatory weight overload or recompute a fractional profit bound
from the certificate's nonnegative multiplier. Use the source quantity
domains and conditions of a required integer knapsack with nonnegative
weights and finite quantity lower bounds.
"""
function verify_knapsack_infeasibility(instance::Instance, proof::_KnapsackRefutation;
    max_variables::Integer = 10000, max_relation_work::Integer = 100000, time_limit_sec::Real = 1.0,
    max_grammar_work::Integer = _DEFAULT_GRAMMAR_WORK)
    started = time_ns()
    _validate_valued_search_limits(max_relation_work, time_limit_sec)
    plan = _prepare_integer_search(instance, max_variables; max_grammar_work,
        domain_type = _integer_witness_domain_type(instance))
    1 <= proof.constraint <= length(plan.constraints) || return false
    check_time = _integer_bound_deadline(started, time_limit_sec)
    step! = _integer_proof_stepper(max_relation_work, check_time)
    try
        data = _knapsack_proof_data(plan.constraints[proof.constraint], plan.domains, step!)
        isnothing(data) && return false
        valid = _verify_knapsack_refutation(data, proof, step!)
        check_time()
        return valid
    catch error
        error isa _IntegerBoundLimit || rethrow()
        return false
    end
end

@testitem "XCSP3 knapsack certificates verify mandatory weight and fractional profit bounds" tags=[:knapsack_proof] begin
    import XCSP3: IntegerVariable

    xml = """
        <instance type="CSP">
          <variables><var id="a">0..1</var><var id="b">0..+infinity</var><var id="target">7..8</var></variables>
          <constraints>
            <knapsack><list>a b</list><weights>3 4</weights><condition>(le,4)</condition>
              <profits>5 6</profits><condition>(ge,target)</condition></knapsack>
          </constraints>
        </instance>
        """
    source = parse_instance(xml)
    variables = [IntegerVariable("a", [(0, 1)]), IntegerVariable("b", [(0, 2)]),
        IntegerVariable("target", [(7, 8)])]
    arguments = (list = ["a", "b"], weights = [3, 4], profits = [5, 6],
        weight_condition = (operator = :le, target = 4), profit_condition = (operator = :ge, target = "target"))
    constraint = CoreConstraint(nothing, :knapsack, arguments)
    @test validate_core_constraint(constraint)
    @test_throws DimensionMismatch validate_core_constraint(
        CoreConstraint(nothing, :knapsack, merge(arguments, (; weights = [3]))))
    authored = Instance(; type = "CSP", variables, constraints = [constraint])
    generated = parse_instance(write_instance(authored))
    @test only(generated.constraints) == constraint
    @test !verify_integer_assignment(generated, Dict("a" => 0, "b" => 1, "target" => 7))
    for model in (source, parse_instance_json(write_instance_json(source)),
            parse_instance(write_instance(source; preserve_structure=false)), generated)
        result = solve_integer(model; max_assignments=0, max_bound_pairs=0, time_limit_sec=60)
        @test result.infeasibility_proven && result.visited == 0
        proof = result.knapsack_certificate
        @test proof isa KnapsackProfitRefutation && proof.multiplier == 3//2 &&
            proof.bound == 13//2 && proof.required_profit == 7
        @test verify_knapsack_infeasibility(model, proof; time_limit_sec=60)
        @test !verify_knapsack_infeasibility(model,
            KnapsackProfitRefutation(1, proof.multiplier, proof.bound-1, big(7)); time_limit_sec=60)
        @test !verify_knapsack_infeasibility(model,
            KnapsackProfitRefutation(1, -proof.multiplier, proof.bound, big(7)); time_limit_sec=60)
        @test !verify_knapsack_infeasibility(model,
            KnapsackProfitRefutation(1, big(0)//1, proof.bound, big(7)); time_limit_sec=60)
        @test !verify_knapsack_infeasibility(model, proof; max_relation_work=0, time_limit_sec=60)
        @test !verify_knapsack_infeasibility(model, proof; time_limit_sec=0)
    end
    repaired = parse_instance(replace(xml, "7..8" => "6..8"))
    @test verify_integer_assignment(repaired, Dict("a" => 0, "b" => 1, "target" => 6))
    @test !verify_knapsack_infeasibility(repaired,
        solve_integer(source; time_limit_sec=60).knapsack_certificate; time_limit_sec=60)

    weight = parse_instance("""
        <instance type="CSP">
          <variables><var id="a">2..+infinity</var><var id="b">3..+infinity</var><var id="cap">9..10</var></variables>
          <constraints><knapsack><list>a b</list><weights>3 4</weights><condition>(lt,cap)</condition>
            <profits>5 6</profits><condition>(ge,0)</condition></knapsack></constraints></instance>
        """)
    overload = solve_integer(weight; max_assignments=0, time_limit_sec=60)
    @test overload.infeasibility_proven && overload.knapsack_certificate isa KnapsackWeightRefutation
    @test overload.knapsack_certificate.weight == 18 && overload.knapsack_certificate.capacity == 9
    @test verify_knapsack_infeasibility(weight, overload.knapsack_certificate; time_limit_sec=60)

    repeated = parse_instance("""
        <instance type="CSP"><variables><var id="x">0..+infinity</var></variables>
          <constraints><knapsack><list>x x</list><weights>1 1</weights><condition>(le,1)</condition>
            <profits>1 2</profits><condition>(ge,2)</condition></knapsack></constraints></instance>
        """)
    alias = solve_integer(repeated; max_assignments=0, time_limit_sec=60)
    @test alias.infeasibility_proven && alias.knapsack_certificate.bound == 3//2
    @test verify_knapsack_infeasibility(repeated, alias.knapsack_certificate; time_limit_sec=60)
    ample = parse_instance(replace(xml, "0..+infinity" => "0..1", "(le,4)" => "(le,10)", "7..8" => "12"))
    saturated = solve_integer(ample; max_assignments=0, time_limit_sec=60)
    @test saturated.infeasibility_proven && saturated.knapsack_certificate.multiplier == 0 &&
        saturated.knapsack_certificate.bound == 11
    @test verify_knapsack_infeasibility(ample, saturated.knapsack_certificate; time_limit_sec=60)
    @test !solve_integer(ample; max_assignments=0, check_knapsack_bound=false, time_limit_sec=60).infeasibility_proven
end
