"""Earliest domain-compatible positions of an incomplete covered precedence prefix."""
struct CoveredPrecedenceRefutation
    constraint::Int
    positions::Vector{Int}
end

function _covered_precedence_arguments(constraint, domains)
    body = _integer_required_body(constraint, domains)
    body isa CoreConstraint && body.semantic === :precedence || return nothing
    args = body.arguments
    return hasproperty(args, :covered) && args.covered ? args : nothing
end

function _covered_precedence_prefix(args, domains, step!)
    positions = Int[]
    cursor = 1
    for value in args.values
        step!()
        while cursor <= length(args.list)
            step!()
            if _integer_proof_interval_possible(value, value, domains[args.list[cursor]], step!)
                break
            end
            cursor += 1
        end
        cursor > length(args.list) && break
        push!(positions, cursor)
        cursor += 1
    end
    return positions
end

function _find_covered_precedence_refutation(plan, max_relation_work, check_time)
    step! = _integer_proof_stepper(max_relation_work, check_time)
    for (index, constraint) in pairs(plan.constraints)
        step!()
        args = _covered_precedence_arguments(constraint, plan.domains)
        isnothing(args) && continue
        positions = _covered_precedence_prefix(args, plan.domains, step!)
        length(positions) < length(args.values) && return CoveredPrecedenceRefutation(index, positions)
    end
    return nothing
end

"""
    verify_precedence_infeasibility(instance, proof; max_variables=10000,
        max_relation_work=100000, time_limit_sec=1.0)

Verify that no subsequence of source positions can realize every value of a
required covered integer `precedence` in order. Even the earliest possible
positions for the prefix leave no position for the next required value.
"""
function verify_precedence_infeasibility(instance::Instance, proof::CoveredPrecedenceRefutation;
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
        args = _covered_precedence_arguments(plan.constraints[proof.constraint], plan.domains)
        isnothing(args) && return false
        length(proof.positions) < length(args.values) || return false
        return _covered_precedence_prefix(args, plan.domains, step!) == proof.positions
    catch error
        error isa _IntegerBoundLimit || rethrow()
        return false
    end
end

@testitem "XCSP3 covered precedence checks earliest positions without enumeration" tags=[:precedence_proof] begin
    import XCSP3: IntegerVariable

    wide = big(typemax(Int)) + 7
    xml = """
        <instance type="CSP"><variables>
          <var id="a">-infinity..1</var><var id="b">2</var><var id="c">$wide</var>
          <var id="d">0 2</var>
        </variables><constraints>
          <precedence><list>a b c d</list><values covered="true">0 $wide 1</values></precedence>
        </constraints></instance>
        """
    source = parse_instance(xml)
    variables = [IntegerVariable("a", [(-2, 1)]), IntegerVariable("b", [2]),
        IntegerVariable("c", [wide]), IntegerVariable("d", [0, 2])]
    arguments = (list = ["a", "b", "c", "d"], values = [0, wide, 1], covered = true, inline = false)
    constraint = CoreConstraint(nothing, :precedence, arguments)
    @test validate_core_constraint(constraint)
    @test_throws ArgumentError validate_core_constraint(
        CoreConstraint(nothing, :precedence, merge(arguments, (; values = [0, wide, 0]))))
    authored = Instance(; type = "CSP", variables, constraints = [constraint])
    generated = parse_instance(write_instance(authored))
    @test only(generated.constraints) == constraint
    @test !verify_integer_assignment(generated, Dict("a" => 0, "b" => 2, "c" => wide, "d" => 2))
    for model in (source, parse_instance_json(write_instance_json(source)),
            parse_instance(write_instance(source; preserve_structure=false)), generated)
        result = solve_integer(model; max_assignments=0, max_bound_pairs=0, time_limit_sec=60)
        @test result.infeasibility_proven && result.visited == 0
        proof = result.precedence_certificate
        @test proof.positions == [1, 3]
        @test verify_precedence_infeasibility(model, proof; time_limit_sec=60)
        @test !verify_precedence_infeasibility(model, CoveredPrecedenceRefutation(1, [1]); time_limit_sec=60)
        @test !verify_precedence_infeasibility(model, proof; max_relation_work=0, time_limit_sec=60)
    end
    witness = Dict("a" => 0, "b" => 2, "c" => wide, "d" => 1)
    repaired = parse_instance(replace(xml, ">0 2<" => ">0..2<"))
    proof = CoveredPrecedenceRefutation(1, [1, 3])
    @test verify_integer_assignment(repaired, witness)
    @test !verify_precedence_infeasibility(repaired, proof; time_limit_sec=60)
    uncovered = parse_instance(replace(xml, "covered=\"true\"" => "covered=\"false\""))
    witness["d"] = 2
    @test verify_integer_assignment(uncovered, witness)
    @test !verify_precedence_infeasibility(uncovered, proof; time_limit_sec=60)
end
