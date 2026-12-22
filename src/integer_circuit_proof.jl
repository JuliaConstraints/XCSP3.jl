"""A forced directed cycle contradicted by a required outside node or the size."""
struct CircuitRefutation
    constraint::Int
    cycle::Vector{Int}
    outside::Union{Nothing,Int}
end

function _forced_circuit_successor(args, domains, index)
    lower, upper = _integer_hull(domains[args.list[index]])
    (isnothing(lower) || lower != upper) && return 0
    position = lower - big(args.start_index) + 1
    return 1 <= position <= length(args.list) && position != index ? Int(position) : 0
end

function _find_forced_circuit(args, domains, step!)
    seen = zeros(Int, length(args.list))
    for start in eachindex(seen)
        step!()
        node = start
        while node != 0 && iszero(seen[node])
            step!()
            seen[node] = start
            node = _forced_circuit_successor(args, domains, node)
        end
        if node != 0 && seen[node] == start
            cycle = Int[node]
            successor = _forced_circuit_successor(args, domains, node)
            while successor != node
                step!()
                push!(cycle, successor)
                successor = _forced_circuit_successor(args, domains, successor)
            end
            return cycle
        end
    end
    return nothing
end

function _circuit_size_possible(args, domains, count, step!)
    size = args.size
    isnothing(size) && return true
    size isa Integer && return size == count
    return _integer_proof_interval_possible(big(count), big(count), domains[size], step!)
end

function _circuit_self_possible(args, domains, position, step!)
    label = big(args.start_index) + position - 1
    return _integer_proof_interval_possible(label, label, domains[args.list[position]], step!)
end

function _find_circuit_refutation(plan, max_relation_work, check_time)
    step! = _integer_proof_stepper(max_relation_work, check_time)
    for (index, constraint) in pairs(plan.constraints)
        step!()
        body = _integer_required_body(constraint, plan.domains)
        body isa CoreConstraint && body.semantic === :circuit || continue
        args = body.arguments
        cycle = _find_forced_circuit(args, plan.domains, step!)
        isnothing(cycle) && continue
        _circuit_size_possible(args, plan.domains, length(cycle), step!) ||
            return CircuitRefutation(index, cycle, nothing)
        members = Set(cycle)
        for position in eachindex(args.list)
            step!()
            position in members && continue
            _circuit_self_possible(args, plan.domains, position, step!) ||
                return CircuitRefutation(index, cycle, position)
        end
    end
    return nothing
end

"""
    verify_circuit_infeasibility(instance, proof; max_variables=10000,
        max_relation_work=100000, time_limit_sec=1.0)

Check a forced cycle against the declared domains of a required scalar
`circuit`. Verify every cycle edge and the contradiction with either an
outside node that cannot point to itself or the declared circuit size.
"""
function verify_circuit_infeasibility(instance::Instance, proof::CircuitRefutation;
    max_variables=10000, max_relation_work=100000, time_limit_sec=1.0)
    started = time_ns()
    _validate_valued_search_limits(0, time_limit_sec)
    _is_xcsp_integer(max_relation_work) && 0 <= max_relation_work <= typemax(Int) ||
        throw(ArgumentError("invalid relational filtering work budget"))
    check_time = _integer_bound_deadline(started, time_limit_sec)
    try
        check_time()
        plan = _prepare_integer_search(instance, max_variables;
            max_grammar_work=_DEFAULT_GRAMMAR_WORK, domain_type=_integer_witness_domain_type(instance))
        checkbounds(Bool, plan.constraints, proof.constraint) || return false
        body = _integer_required_body(plan.constraints[proof.constraint], plan.domains)
        body isa CoreConstraint && body.semantic === :circuit || return false
        args = body.arguments
        cycle = proof.cycle
        2 <= length(cycle) <= length(args.list) || return false
        step! = _integer_proof_stepper(max_relation_work, check_time)
        members = Set{Int}()
        for (i, node) in pairs(cycle)
            step!()
            checkbounds(Bool, args.list, node) && !(node in members) || return false
            push!(members, node)
            successor = cycle[mod1(i + 1, length(cycle))]
            _forced_circuit_successor(args, plan.domains, node) == successor || return false
        end
        outside = proof.outside
        isnothing(outside) && return !_circuit_size_possible(args, plan.domains, length(cycle), step!)
        checkbounds(Bool, args.list, outside) && !(outside in members) || return false
        return !_circuit_self_possible(args, plan.domains, outside, step!)
    catch error
        error isa _IntegerBoundLimit || rethrow()
        return false
    end
end

@testitem "XCSP3 forced circuit cycles prove exclusion and size contradictions" tags=[:circuit_proof] begin
    import XCSP3: IntegerVariable

    start = big(typemax(Int)) + 5
    xml = """
        <instance type="CSP">
          <variables>
            <var id="a">$(start+1)</var><var id="b">$start</var>
            <var id="c">$start $(start+1)</var><var id="n">2..3</var>
          </variables>
          <constraints>
            <circuit><list startIndex="$start">a b c</list><size>n</size></circuit>
          </constraints>
        </instance>
        """
    source = parse_instance(xml)
    variables = [IntegerVariable("a", [start+1]), IntegerVariable("b", [start]),
        IntegerVariable("c", [start, start+1]), IntegerVariable("n", [(2, 3)])]
    arguments = (list = ["a", "b", "c"], start_index = start, size = "n", inline = false)
    constraint = CoreConstraint(nothing, :circuit, arguments)
    @test validate_core_constraint(constraint)
    @test_throws ArgumentError validate_core_constraint(
        CoreConstraint(nothing, :circuit, merge(arguments, (; list = ["a"]))))
    authored = Instance(; type = "CSP", variables, constraints = [constraint])
    generated = parse_instance(write_instance(authored))
    @test only(generated.constraints) == constraint
    @test !verify_integer_assignment(generated, Dict("a" => start+1, "b" => start, "c" => start, "n" => 2))
    for model in (source, parse_instance_json(write_instance_json(source)),
            parse_instance(write_instance(source; preserve_structure=false)), generated)
        result = solve_integer(model; max_assignments=0, max_bound_pairs=0, time_limit_sec=60)
        @test result.infeasibility_proven && result.visited == 0
        proof = result.circuit_certificate
        @test proof.cycle == [1, 2] && proof.outside == 3
        @test verify_circuit_infeasibility(model, proof; time_limit_sec=60)
        @test !verify_circuit_infeasibility(model, CircuitRefutation(1, [1, 1], 3); time_limit_sec=60)
        @test !verify_circuit_infeasibility(model, CircuitRefutation(1, [1, 2], 2); time_limit_sec=60)
        @test !verify_circuit_infeasibility(model, proof; max_relation_work=0, time_limit_sec=60)
    end
    changed = replace(xml, "<var id=\"c\">$start $(start+1)" => "<var id=\"c\">$(start+2)")
    feasible = parse_instance(changed)
    @test verify_integer_assignment(feasible, Dict("a" => start+1, "b" => start, "c" => start+2, "n" => 2))
    @test !verify_circuit_infeasibility(feasible, CircuitRefutation(1, [1, 2], 3); time_limit_sec=60)
    wrong_size = parse_instance(replace(changed, ">2..3<" => ">1 3<"))
    result = solve_integer(wrong_size; max_assignments=0, time_limit_sec=60)
    @test result.infeasibility_proven && isnothing(result.circuit_certificate.outside)
    @test verify_circuit_infeasibility(wrong_size, result.circuit_certificate; time_limit_sec=60)
    @test !verify_circuit_infeasibility(feasible, result.circuit_certificate; time_limit_sec=60)
end
