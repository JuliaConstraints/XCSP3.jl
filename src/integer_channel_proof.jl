"""A source position in an inverse channel with no reciprocal successor."""
struct ChannelSupportRefutation
    constraint::Int
    position::Int
end

function _inverse_channel_arguments(constraint, domains)
    body = _integer_required_body(constraint, domains)
    body isa CoreConstraint && body.semantic === :channel || return nothing
    args = body.arguments
    hasproperty(args, :value) && isnothing(args.value) || return nothing
    return args
end

function _channel_position_supported(args, domains, position, step!)
    source = args.list[position]
    source_label = big(args.first_index) + position - 1
    other = isnothing(args.other) ? args.list : args.other
    start = big(isnothing(args.other) ? args.first_index : args.other_index)
    for (index, target) in pairs(other)
        step!()
        target_label = start + index - 1
        source == target && source_label != target_label && continue
        _integer_proof_interval_possible(target_label, target_label, domains[source], step!) &&
            _integer_proof_interval_possible(source_label, source_label, domains[target], step!) && return true
    end
    return false
end

function _find_channel_support_refutation(plan, max_relation_work, check_time)
    step! = _integer_proof_stepper(max_relation_work, check_time)
    for (index, constraint) in pairs(plan.constraints)
        step!()
        args = _inverse_channel_arguments(constraint, plan.domains)
        isnothing(args) && continue
        for position in eachindex(args.list)
            step!()
            _channel_position_supported(args, plan.domains, position, step!) ||
                return ChannelSupportRefutation(index, position)
        end
    end
    return nothing
end

"""
    verify_channel_infeasibility(instance, proof; max_variables=10000,
        max_relation_work=100000, time_limit_sec=1.0)

Verify that no target can satisfy the forward and reciprocal links from the
certificate's source position in a required integer inverse or involution
`channel`. Check the declared domains and both index offsets.
"""
function verify_channel_infeasibility(instance::Instance, proof::ChannelSupportRefutation;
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
        args = _inverse_channel_arguments(plan.constraints[proof.constraint], plan.domains)
        isnothing(args) && return false
        checkbounds(Bool, args.list, proof.position) || return false
        return !_channel_position_supported(args, plan.domains, proof.position, step!)
    catch error
        error isa _IntegerBoundLimit || rethrow()
        return false
    end
end

@testitem "XCSP3 inverse channel checks domain support for reciprocal links" tags=[:channel_proof] begin
    import XCSP3: IntegerVariable

    start = big(typemax(Int)) + 6
    xml = """
        <instance type="CSP"><variables>
          <var id="a">-4</var><var id="b">-3</var>
          <var id="x">$(start+1)..+infinity</var><var id="y">$(start+1)</var>
        </variables><constraints>
          <channel><list startIndex="$start">a b</list><list startIndex="-4">x y</list></channel>
        </constraints></instance>
        """
    source = parse_instance(xml)
    variables = [IntegerVariable("a", [-4]), IntegerVariable("b", [-3]),
        IntegerVariable("x", [(start+1, start+2)]), IntegerVariable("y", [start+1])]
    arguments = (list = ["a", "b"], other = ["x", "y"], value = nothing,
        first_index = start, other_index = -4, inline = false)
    constraint = CoreConstraint(nothing, :channel, arguments)
    @test validate_core_constraint(constraint)
    @test_throws ArgumentError validate_core_constraint(
        CoreConstraint(nothing, :channel, merge(arguments, (; value = "y"))))
    authored = Instance(; type = "CSP", variables, constraints = [constraint])
    generated = parse_instance(write_instance(authored))
    @test only(generated.constraints) == constraint
    @test !verify_integer_assignment(generated, Dict("a" => -4, "b" => -3, "x" => start+1, "y" => start+1))
    for model in (source, parse_instance_json(write_instance_json(source)),
            parse_instance(write_instance(source; preserve_structure=false)), generated)
        result = solve_integer(model; max_assignments=0, max_bound_pairs=0, time_limit_sec=60)
        @test result.infeasibility_proven && result.visited == 0
        proof = result.channel_certificate
        @test proof.position == 1
        @test verify_channel_infeasibility(model, proof; time_limit_sec=60)
        @test !verify_channel_infeasibility(model, ChannelSupportRefutation(1, 2); time_limit_sec=60)
        @test !verify_channel_infeasibility(model, ChannelSupportRefutation(1, 3); time_limit_sec=60)
        @test !verify_channel_infeasibility(model, proof; max_relation_work=0, time_limit_sec=60)
    end
    repaired = parse_instance(replace(xml, "$(start+1)..+infinity" => "$start..+infinity"))
    @test verify_integer_assignment(repaired, Dict("a" => -4, "b" => -3, "x" => start, "y" => start+1))
    @test !verify_channel_infeasibility(repaired, ChannelSupportRefutation(1, 1); time_limit_sec=60)

    aliasing = parse_instance("""
        <instance type="CSP"><variables><var id="a">1</var><var id="b">0</var></variables>
          <constraints><channel>a a b</channel></constraints></instance>
        """)
    result = solve_integer(aliasing; max_assignments=0, time_limit_sec=60)
    @test result.infeasibility_proven && result.channel_certificate.position == 1
    @test verify_channel_infeasibility(aliasing, result.channel_certificate; time_limit_sec=60)
end
