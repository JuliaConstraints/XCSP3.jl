"""Scalar allEqual positions that cannot be exempt and share no domain value."""
struct AllEqualDomainRefutation
    constraint::Int
    positions::Vector{Int}
end

function _scalar_all_equal(constraint, domains)
    body = _integer_required_body(constraint, domains)
    body isa CoreConstraint && body.semantic === :all_equal || return nothing
    args = body.arguments
    hasproperty(args, :list) && all(key -> key in (:list, :matrix, :except), keys(args)) &&
        isnothing(get(args, :matrix, nothing)) || return nothing
    exceptions = something(get(args, :except, nothing), ())
    all(_is_xcsp_integer, exceptions) || return nothing
    return args.list, exceptions
end

function _all_equal_required(domain, exceptions, step!)
    for value in exceptions
        step!()
        _integer_proof_interval_possible(value, value, domain, step!) && return false
    end
    return true
end

function _all_equal_intersect(ranges, domain, step!)
    intersections = Tuple{Union{Nothing,BigInt},Union{Nothing,BigInt}}[]
    for (lower, upper) in ranges, (from, to) in _proof_domain_intervals(domain)
        step!()
        left = isnothing(lower) ? from : isnothing(from) ? lower : max(lower, from)
        right = isnothing(upper) ? to : isnothing(to) ? upper : min(upper, to)
        if isnothing(left) || isnothing(right) || left <= right
            push!(intersections, (left, right))
        end
    end
    return intersections
end

function _find_all_equal_refutation(plan, max_relation_work, check_time)
    step! = _integer_proof_stepper(max_relation_work, check_time)
    for (index, constraint) in pairs(plan.constraints)
        step!()
        data = _scalar_all_equal(constraint, plan.domains)
        isnothing(data) && continue
        list, exceptions = data
        positions = Int[]
        ranges = [(nothing, nothing)]
        for (position, name) in pairs(list)
            step!()
            domain = plan.domains[name]
            _all_equal_required(domain, exceptions, step!) || continue
            push!(positions, position)
            ranges = _all_equal_intersect(ranges, domain, step!)
            isempty(ranges) && return AllEqualDomainRefutation(index, positions)
        end
    end
    return nothing
end

"""
    verify_all_equal_infeasibility(instance, proof; max_variables=10000,
        max_relation_work=100000, time_limit_sec=1.0)

Verify that the named positions of a required scalar integer `allEqual`
cannot take exception values and their declared domains have empty
intersection. Bounded and unbounded integer intervals are handled exactly.
"""
function verify_all_equal_infeasibility(instance::Instance, proof::AllEqualDomainRefutation;
    max_variables=10000, max_relation_work=100000, time_limit_sec=1.0)
    started = time_ns()
    _validate_valued_search_limits(max_relation_work, time_limit_sec)
    check_time = _integer_bound_deadline(started, time_limit_sec)
    step! = _integer_proof_stepper(max_relation_work, check_time)
    try
        check_time()
        plan = _prepare_integer_search(instance, max_variables;
            max_grammar_work=_DEFAULT_GRAMMAR_WORK, domain_type=_integer_witness_domain_type(instance))
        checkbounds(Bool, plan.constraints, proof.constraint) || return false
        data = _scalar_all_equal(plan.constraints[proof.constraint], plan.domains)
        isnothing(data) && return false
        list, exceptions = data
        positions = proof.positions
        2 <= length(positions) <= length(list) && allunique(positions) || return false
        ranges = [(nothing, nothing)]
        for position in positions
            step!()
            checkbounds(Bool, list, position) || return false
            domain = plan.domains[list[position]]
            _all_equal_required(domain, exceptions, step!) || return false
            ranges = _all_equal_intersect(ranges, domain, step!)
        end
        return isempty(ranges)
    catch error
        error isa _IntegerBoundLimit || rethrow()
        return false
    end
end

@testitem "XCSP3 allEqual proves empty common domains through holey and unbounded intervals" tags=[:all_equal_proof] begin
    import XCSP3: IntegerVariable

    xml = """
        <instance type="CSP">
          <variables>
            <var id="a">-infinity..1</var><var id="b">0 2..98</var>
            <var id="c">1..2</var><var id="optional">99</var>
          </variables>
          <constraints><allEqual><list>a b c optional</list><except>99</except></allEqual></constraints>
        </instance>
        """
    # All three mandatory pairs overlap.
    source = parse_instance(xml)
    variables = [IntegerVariable("a", [(-3, 1)]), IntegerVariable("b", [0, (2, 98)]),
        IntegerVariable("c", [(1, 2)]), IntegerVariable("optional", [99])]
    arguments = (list = ["a", "b", "c", "optional"], matrix = nothing, except = [99])
    constraint = CoreConstraint(nothing, :all_equal, arguments)
    @test validate_core_constraint(constraint)
    @test_throws ArgumentError validate_core_constraint(
        CoreConstraint(nothing, :all_equal, merge(arguments, (; except = ["c"]))))
    authored = Instance(; type = "CSP", variables, constraints = [constraint])
    @test isnothing(authored.annotations)
    generated = parse_instance(write_instance(authored))
    @test only(generated.constraints) == constraint
    for model in (source, parse_instance_json(write_instance_json(source)),
            parse_instance(write_instance(source; preserve_structure=false)), generated)
        result = solve_integer(model; max_assignments=0, max_bound_pairs=0, time_limit_sec=60)
        @test result.infeasibility_proven && result.visited == 0
        proof = result.all_equal_certificate
        @test proof.positions == [1, 2, 3]
        @test verify_all_equal_infeasibility(model, proof; time_limit_sec=60)
        for positions in ([1, 2], [1, 3], [2, 3], [1, 2, 3, 4], [1, 2, 3, 9])
            @test !verify_all_equal_infeasibility(model, AllEqualDomainRefutation(1, positions); time_limit_sec=60)
        end
        @test !verify_all_equal_infeasibility(model, proof; max_relation_work=0, time_limit_sec=60)
    end
    @test !verify_integer_assignment(generated, Dict("a" => 0, "b" => 0, "c" => 1, "optional" => 99))
    repaired = parse_instance(replace(xml, ">1..2<" => ">0..2<"))
    @test verify_integer_assignment(repaired, Dict("a" => 0, "b" => 0, "c" => 0, "optional" => 99))
    @test !verify_all_equal_infeasibility(repaired, AllEqualDomainRefutation(1, [1, 2, 3]); time_limit_sec=60)
end
