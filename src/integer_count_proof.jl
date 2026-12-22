"""A source count whose reachable occurrence totals cannot meet the condition."""
struct CountSupportRefutation
    constraint::Int
    possible_counts::Vector{Int}
end

function _count_membership_choices(domain, tracked, step!)
    inside = false
    outside = false
    for (lower, upper) in _proof_domain_intervals(domain)
        step!()
        left = isnothing(lower) ? 1 : searchsortedfirst(tracked, lower)
        right = isnothing(upper) ? length(tracked) : searchsortedlast(tracked, upper)
        members = max(0, right - left + 1)
        inside |= members > 0
        outside |= isnothing(lower) || isnothing(upper) || big(upper) - lower + 1 > members
        inside && outside && break
    end
    return inside, outside
end

function _count_target_possible(condition, count, domains, step!)
    target = condition.target
    operator = condition.operator
    if operator in (:in, :notin)
        # Membership sets have already been validated to contain only integer literals.
        contains = target isa Tuple ? _in_open_integer_interval(count, target) :
            any(operand -> (operand::ExpressionLiteral).value == count, target.operands)
        return operator === :in ? contains : !contains
    end
    target isa Integer && return _compare_integer_condition(operator, count, target)
    domain = domains[target]
    bound = big(count)
    operator === :eq && return _integer_proof_interval_possible(bound, bound, domain, step!)
    operator === :lt && return _integer_proof_interval_possible(bound + 1, nothing, domain, step!)
    operator === :le && return _integer_proof_interval_possible(bound, nothing, domain, step!)
    operator === :gt && return _integer_proof_interval_possible(nothing, bound - 1, domain, step!)
    operator === :ge && return _integer_proof_interval_possible(nothing, bound, domain, step!)
    return _integer_proof_interval_possible(nothing, bound - 1, domain, step!) ||
        _integer_proof_interval_possible(bound + 1, nothing, domain, step!)
end

function _count_refutation_counts(constraint, domains, step!)
    constraint = _integer_required_body(constraint, domains)
    constraint isa CoreConstraint && constraint.semantic === :count || return nothing
    (; list, values, condition) = constraint.arguments
    for value in values
        step!()
        _is_xcsp_integer(value) || return nothing
    end
    tracked = sort!(unique(values))
    tracked_set = Set(tracked)
    base = 0
    weights = Dict{String,Int}()
    for term in list
        step!()
        if term isa ExpressionLiteral
            base += Int(term.value in tracked_set)
        elseif term isa ExpressionReference
            name = term.name
            weights[name] = get(weights, name, 0) + 1
        else
            return nothing
        end
    end
    target = condition.target
    target_weight = target isa AbstractString ? pop!(weights, target, 0) : 0
    if target_weight > 0 && condition.operator !== :eq
        return nothing
    end
    optional = Int[]
    for name in sort!(collect(keys(weights)))
        inside, outside = _count_membership_choices(domains[name], tracked, step!)
        inside || continue
        if outside
            push!(optional, weights[name])
        else
            base += weights[name]
        end
    end
    counts = BitSet([base])
    for weight in optional
        added = Int[]
        for value in counts
            step!()
            push!(added, value + weight)
        end
        union!(counts, added)
    end
    for value in counts
        step!()
        if iszero(target_weight)
            _count_target_possible(condition, value, domains, step!) && return nothing
        else
            member_value = value + target_weight
            if !(value in tracked_set) && _integer_proof_interval_possible(value, value, domains[target], step!)
                return nothing
            elseif member_value in tracked_set &&
                    _integer_proof_interval_possible(member_value, member_value, domains[target], step!)
                return nothing
            end
        end
    end
    return collect(counts)
end

function _find_count_refutation(plan, max_relation_work, check_time)
    step! = _integer_proof_stepper(max_relation_work, check_time)
    for (index, constraint) in pairs(plan.constraints)
        counts = _count_refutation_counts(constraint, plan.domains, step!)
        isnothing(counts) || return CountSupportRefutation(index, counts)
    end
    return nothing
end

"""
    verify_count_infeasibility(instance, proof; max_variables=10000,
        max_relation_work=100000, time_limit_sec=1.0)

Verify the reachable totals of a required scalar `count` with integer literal
targets, grouping repeated variables before combining their contributions.
When the equality operand is itself counted, the proof gives the totals of
the other variables, and verification checks both contributions of that operand.
"""
function verify_count_infeasibility(instance::Instance, proof::CountSupportRefutation;
    max_variables::Integer = 10000, max_relation_work::Integer = 100000, time_limit_sec::Real = 1.0,
    max_grammar_work::Integer = _DEFAULT_GRAMMAR_WORK)
    started = time_ns()
    _validate_valued_search_limits(max_relation_work, time_limit_sec)
    plan = _prepare_integer_search(instance, max_variables; max_grammar_work,
        domain_type = _integer_witness_domain_type(instance))
    1 <= proof.constraint <= length(plan.constraints) || return false
    check_time = _integer_bound_deadline(started, time_limit_sec)
    try
        counts = _count_refutation_counts(plan.constraints[proof.constraint], plan.domains,
            _integer_proof_stepper(max_relation_work, check_time))
        check_time()
        return !isnothing(counts) && counts == proof.possible_counts
    catch error
        error isa _IntegerBoundLimit || rethrow()
        return false
    end
end

@testitem "XCSP3 count certificates preserve repeated-variable gaps and correlated targets" tags=[:count_support_proof] begin
    import XCSP3: IntegerVariable

    xml = """
        <instance type="CSP">
          <variables><var id="x">-infinity..+infinity</var><var id="y">0..+infinity</var></variables>
          <constraints><count><list>x x y y</list><values>0</values><condition>(eq,1)</condition></count></constraints>
        </instance>
        """
    source = parse_instance(xml)
    variables = [IntegerVariable("x", [(-2, 2)]), IntegerVariable("y", [(0, 2)])]
    arguments = (list = parse_expression.(["x", "x", "y", "y"]), values = [0],
        condition = (operator = :eq, target = 1))
    constraint = CoreConstraint(nothing, :count, arguments)
    @test validate_core_constraint(constraint)
    @test_throws ArgumentError validate_core_constraint(
        CoreConstraint(nothing, :count, merge(arguments, (; list = parse_expression.(["x"])))))
    authored = Instance(; type = "CSP", variables, constraints = [constraint])
    @test isnothing(authored.annotations)
    generated = parse_instance(write_instance(authored))
    @test only(generated.constraints) == constraint
    for model in (source, parse_instance_json(write_instance_json(source)),
            parse_instance(write_instance(source; preserve_structure=false)), generated)
        result = solve_integer(model; max_assignments=0, max_bound_pairs=0, time_limit_sec=60)
        @test result.infeasibility_proven && result.visited == 0
        proof = result.count_certificate
        @test proof.possible_counts == [0, 2, 4]
        @test verify_count_infeasibility(model, proof; time_limit_sec=60)
        @test !verify_count_infeasibility(model, CountSupportRefutation(1, [0, 4]); time_limit_sec=60)
        @test !verify_count_infeasibility(model, CountSupportRefutation(1, [0, 1, 2, 4]); time_limit_sec=60)
        @test !verify_count_infeasibility(model, proof; max_relation_work=0, time_limit_sec=60)
        @test !verify_count_infeasibility(model, proof; time_limit_sec=0)
    end
    @test !verify_integer_assignment(generated, Dict("x" => 0, "y" => 1))
    proof = solve_integer(source; time_limit_sec=60).count_certificate
    changed = parse_instance(replace(xml, "(eq,1)" => "(eq,2)"))
    @test verify_integer_assignment(changed, Dict("x" => 0, "y" => 1))
    @test !verify_count_infeasibility(changed, proof; time_limit_sec=60)
    correlated_source = parse_instance("""
        <instance type="CSP"><variables><var id="x">0..1</var></variables>
          <constraints><count><list>x x</list><values>0</values><condition>(eq,x)</condition></count></constraints>
        </instance>
        """)
    correlated = solve_integer(correlated_source; max_assignments=0, time_limit_sec=60)
    @test correlated.infeasibility_proven && correlated.count_certificate.possible_counts == [0]
    @test verify_count_infeasibility(correlated_source, correlated.count_certificate; time_limit_sec=60)
    @test !solve_integer(correlated_source; max_assignments=0,
        check_count_supports=false, time_limit_sec=60).infeasibility_proven
    target = parse_instance(replace(xml, "</variables>" => "<var id=\"target\">1 3</var></variables>",
        "(eq,1)" => "(eq,target)"))
    @test verify_count_infeasibility(target, solve_integer(target; max_assignments=0, time_limit_sec=60).count_certificate;
        time_limit_sec=60)
    forbidden = parse_instance(replace(xml, "(eq,1)" => "(notin,set(0,2,4))"))
    @test verify_count_infeasibility(forbidden,
        solve_integer(forbidden; max_assignments=0, time_limit_sec=60).count_certificate; time_limit_sec=60)
    variable_values = parse_instance(replace(xml, "<values>0</values>" => "<values>x</values>"))
    @test !verify_count_infeasibility(variable_values, proof; time_limit_sec=60)
end
