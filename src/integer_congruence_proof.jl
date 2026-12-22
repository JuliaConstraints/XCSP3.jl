"""A source affine equality whose domain congruence excludes zero."""
struct AffineCongruenceProof
    constraint::Int
    modulus::BigInt
    residue::BigInt
end

function _sum_affine_equality(constraint, slots, step!)
    constraint isa CoreConstraint && constraint.semantic === :sum || return nothing
    (; list, coeffs, condition) = constraint.arguments
    condition.operator === :eq || return nothing
    result = _real_constant(0)
    try
        for (index, operand) in pairs(list)
            step!()
            term = _integer_affine_operand(operand)
            if !isnothing(coeffs)
                term = _RealCall(:mul, [term, _integer_affine_operand(coeffs[index])])
            end
            result = _real_add(result, _affine_real(term, slots))
        end
        return _real_sub(result, _affine_real(_integer_affine_operand(condition.target), slots))
    catch error
        error isa Union{_NonAffineReal,ArgumentError} || rethrow()
        return nothing
    end
end

function _domain_congruence(domain, step!)
    anchor = nothing
    stride = big(0)
    for (lower, upper) in _proof_domain_intervals(domain)
        step!()
        if isnothing(lower)
            if isnothing(anchor)
                anchor = isnothing(upper) ? big(0) : big(upper)
            end
            return anchor, big(1)
        end
        isnothing(anchor) && (anchor = big(lower))
        lower == upper || return anchor, big(1)
        stride = gcd(stride, big(lower) - anchor)
        isone(stride) && break
    end
    return anchor, stride
end

function _affine_congruence(constraint, slots, plan, step!)
    equality = _sum_affine_equality(_integer_required_body(constraint, plan.domains), slots, step!)
    isnothing(equality) && return nothing
    denominator(equality.constant) == 1 || return nothing
    modulus = big(0)
    residue = numerator(equality.constant)
    for (index, coefficient) in equality.terms
        step!()
        denominator(coefficient) == 1 || return nothing
        anchor, stride = _domain_congruence(plan.domains[plan.names[index]], step!)
        isnothing(anchor) && return nothing
        multiplier = numerator(coefficient)
        modulus = gcd(modulus, multiplier * stride)
        isone(modulus) && return nothing
        residue += multiplier * anchor
    end
    iszero(modulus) || (residue = mod(residue, modulus))
    return iszero(residue) ? nothing : (; modulus, residue)
end

function _find_affine_congruence_refutation(plan, max_relation_work, check_time)
    step! = _integer_proof_stepper(max_relation_work, check_time)
    slots = Dict(name => index for (index, name) in pairs(plan.names))
    for (index, constraint) in pairs(plan.constraints)
        result = _affine_congruence(constraint, slots, plan, step!)
        isnothing(result) || return AffineCongruenceProof(index, result.modulus, result.residue)
    end
    return nothing
end

"""
    verify_sum_infeasibility(instance, proof; max_variables=10000, max_relation_work=100000,
        time_limit_sec=1.0)

Verify that a required affine integer sum with an equality condition
cannot attain zero after subtracting its right-hand side. Recompute the
common modulus and residue from the exact declared domains. A zero modulus
certifies a nonzero constant. The check works on finite or infinite domains
without expanding the intervals.
"""
function verify_sum_infeasibility(instance::Instance, proof::AffineCongruenceProof;
    max_variables::Integer = 10000, max_relation_work::Integer = 100000, time_limit_sec::Real = 1.0,
    max_grammar_work::Integer = _DEFAULT_GRAMMAR_WORK)
    started = time_ns()
    _validate_valued_search_limits(max_relation_work, time_limit_sec)
    plan = _prepare_integer_search(instance, max_variables; max_grammar_work,
        domain_type = _integer_witness_domain_type(instance))
    1 <= proof.constraint <= length(plan.constraints) || return false
    slots = Dict(name => index for (index, name) in pairs(plan.names))
    check_time = _integer_bound_deadline(started, time_limit_sec)
    try
        result = _affine_congruence(plan.constraints[proof.constraint], slots, plan,
            _integer_proof_stepper(max_relation_work, check_time))
        check_time()
        return !isnothing(result) && result.modulus == proof.modulus && result.residue == proof.residue
    catch error
        error isa _IntegerBoundLimit || rethrow()
        return false
    end
end

@testitem "XCSP3 sum congruence certificates verify affine contradictions without finite bounds" tags=[:sum_congruence] begin
    import XCSP3: IntegerVariable

    fixture(variables, sum) = """
        <instance type="CSP"><variables>$variables</variables>
          <constraints>$sum</constraints></instance>
        """
    unbounded = """<var id="x">-infinity..+infinity</var><var id="y">0..+infinity</var>"""
    sum = "<sum><list>x y</list><coeffs>2 4</coeffs><condition>(eq,3)</condition></sum>"
    xml = fixture(unbounded, sum)
    source = parse_instance(xml)
    variables = [IntegerVariable("x", [(-3, 3)]), IntegerVariable("y", [(0, 3)])]
    arguments = (list = ["x", "y"], coeffs = [2, 4], condition = (operator = :eq, target = 3))
    constraint = CoreConstraint(nothing, :sum, arguments)
    @test validate_core_constraint(constraint)
    @test_throws DimensionMismatch validate_core_constraint(
        CoreConstraint(nothing, :sum, merge(arguments, (; coeffs = [2]))))
    authored = Instance(; type = "CSP", variables, constraints = [constraint])
    generated = parse_instance(write_instance(authored))
    @test only(generated.constraints) == constraint
    @test !verify_integer_assignment(generated, Dict("x" => 0, "y" => 1))
    for model in (source, parse_instance_json(write_instance_json(source)),
            parse_instance(write_instance(source; preserve_structure=false)), generated)
        result = solve_integer(model; max_assignments=0, max_bound_pairs=0, time_limit_sec=60)
        @test result.infeasibility_proven && result.visited == 0
        proof = result.congruence_certificate
        @test proof.modulus == 2 && proof.residue == 1
        @test verify_sum_infeasibility(model, proof; time_limit_sec=60)
        @test !verify_sum_infeasibility(model, AffineCongruenceProof(1, big(4), big(1)); time_limit_sec=60)
        @test !verify_sum_infeasibility(model, AffineCongruenceProof(1, big(2), big(0)); time_limit_sec=60)
        @test !verify_sum_infeasibility(model, proof; max_relation_work=0, time_limit_sec=60)
        @test !verify_sum_infeasibility(model, proof; time_limit_sec=0)
    end
    changed = parse_instance(replace(xml, "(eq,3)" => "(eq,4)"))
    @test verify_integer_assignment(changed, Dict("x" => 0, "y" => 1))
    @test !verify_sum_infeasibility(changed, AffineCongruenceProof(1, big(2), big(1)); time_limit_sec=60)
    strided = parse_instance(fixture("""<var id="x">1 5 9</var><var id="y">-3 1 5</var><var id="target">3 7</var>""",
        "<sum><list>x y</list><condition>(eq,target)</condition></sum>"))
    strided_result = solve_integer(strided; max_assignments=0, time_limit_sec=60)
    @test strided_result.infeasibility_proven && strided_result.congruence_certificate.modulus == 4 &&
        strided_result.congruence_certificate.residue == 3
    @test verify_sum_infeasibility(strided, strided_result.congruence_certificate; time_limit_sec=60)
    @test !solve_integer(strided; max_assignments=0, max_relation_work=0, time_limit_sec=60).infeasibility_proven
    @test !solve_integer(strided; max_assignments=0, check_sum_congruence=false, time_limit_sec=60).infeasibility_proven

    for (coeffs, modulus, residue) in (("2 2", 4, 3), ("1 -1", 0, -1))
        repeated = parse_instance(fixture(unbounded,
            "<sum><list>x x</list><coeffs>$coeffs</coeffs><condition>(eq,1)</condition></sum>"))
        exact = solve_integer(repeated; max_assignments=0, time_limit_sec=60)
        @test exact.infeasibility_proven && exact.congruence_certificate.modulus == modulus &&
            exact.congruence_certificate.residue == residue
        @test verify_sum_infeasibility(repeated, exact.congruence_certificate; time_limit_sec=60)
    end
    reified = parse_instance(replace(xml, "</variables>" => "<var id=\"flag\">0..1</var></variables>",
        "<sum>" => "<sum reifiedBy=\"flag\">"))
    @test !verify_sum_infeasibility(reified, AffineCongruenceProof(1, big(2), big(1)); time_limit_sec=60)
end
