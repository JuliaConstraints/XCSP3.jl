"""A mandatory load above a source cumulative resource's maximum capacity."""
struct CumulativeLoadRefutation
    constraint::Int
    resource::Int
    time::BigInt
    load::BigInt
    capacity::BigInt
end

function _cumulative_mandatory_interval(args, position, domains)
    earliest, latest = _integer_hull(domains[args.origins[position]])
    minimum_duration, _ = _integer_resource_hull(args.lengths[position], domains)
    duration = max(big(0), something(minimum_duration, 0))
    earliest_end = isnothing(earliest) ? nothing : big(earliest) + duration
    if hasproperty(args, :ends)
        lower_end, upper_end = _integer_hull(domains[args.ends[position]])
        if !isnothing(lower_end)
            earliest_end = max(big(lower_end), something(earliest_end, lower_end))
        end
        if !isnothing(upper_end)
            last_start = big(upper_end) - duration
            latest = min(last_start, something(latest, last_start))
        end
    end
    (isnothing(latest) || isnothing(earliest_end)) && return nothing
    lower = max(big(0), latest)
    lower < earliest_end || return nothing
    return lower, earliest_end
end

function _cumulative_load_data(constraint, domains, step!)
    constraint = _integer_required_body(constraint, domains)
    constraint isa CoreConstraint && constraint.semantic === :cumulative || return nothing
    args = constraint.arguments
    active_only = hasproperty(args, :machines)
    conditions = active_only ? args.conditions : (args.condition,)
    capacities = Union{Nothing,BigInt}[]
    for condition in conditions
        step!()
        push!(capacities, _integer_resource_upper(condition, domains))
    end
    all(isnothing, capacities) && return nothing
    jobs = [Tuple{BigInt,BigInt,BigInt}[] for _ in capacities]
    for position in eachindex(args.origins)
        step!()
        # A nonmandatory job with a negative height could offset compulsory load.
        height, _ = _integer_resource_hull(args.heights[position], domains)
        (isnothing(height) || height < 0) && return nothing
        resource = 1
        if active_only
            lower, upper = _integer_hull(domains[args.machines[position]])
            isnothing(lower) && continue
            lower == upper || continue
            index = big(lower) - args.start_index + 1
            1 <= index <= length(jobs) || continue
            resource = Int(index)
        end
        isnothing(capacities[resource]) && continue
        interval = _cumulative_mandatory_interval(args, position, domains)
        isnothing(interval) && continue
        push!(jobs[resource], (interval..., big(height)))
    end
    return (; capacities, jobs, active_only)
end

function _mandatory_cumulative_peak(jobs, capacity, active_only, step!)
    events = Dict{BigInt,Tuple{BigInt,Int}}()
    for (lower, upper, height) in jobs
        step!()
        for (time, delta, active_delta) in ((lower, height, 1), (upper, -height, -1))
            load, active = get(events, time, (big(0), 0))
            events[time] = (load + delta, active + active_delta)
        end
    end
    load, active = big(0), 0
    get!(events, big(0), (big(0), 0))
    for time in sort!(collect(keys(events)))
        step!()
        delta, active_delta = events[time]
        load += delta
        active += active_delta
        if (!active_only || active > 0) && load > capacity
            return time, load
        end
    end
    return nothing
end

function _find_cumulative_load_refutation(plan, max_relation_work, check_time)
    step! = _integer_proof_stepper(max_relation_work, check_time)
    for (index, constraint) in pairs(plan.constraints)
        data = _cumulative_load_data(constraint, plan.domains, step!)
        isnothing(data) && continue
        for (resource, capacity) in pairs(data.capacities)
            step!()
            isnothing(capacity) && continue
            peak = _mandatory_cumulative_peak(data.jobs[resource], capacity, data.active_only, step!)
            isnothing(peak) && continue
            time, load = peak
            return CumulativeLoadRefutation(index, resource, time, load, capacity)
        end
    end
    return nothing
end

"""
    verify_cumulative_infeasibility(instance, proof; max_variables=10000,
        max_relation_work=100000, time_limit_sec=1.0)

Verify a mandatory overload at one nonnegative integer time. Use declared
domains to bound durations, heights and capacities, and account for explicit
ends and fixed machine assignments. For sound lower bounds all heights must
be nonnegative. The check uses half-open task intervals.
"""
function verify_cumulative_infeasibility(instance::Instance, proof::CumulativeLoadRefutation;
    max_variables::Integer = 10000, max_relation_work::Integer = 100000, time_limit_sec::Real = 1.0,
    max_grammar_work::Integer = _DEFAULT_GRAMMAR_WORK)
    started = time_ns()
    _validate_valued_search_limits(max_relation_work, time_limit_sec)
    plan = _prepare_integer_search(instance, max_variables; max_grammar_work,
        domain_type = _integer_witness_domain_type(instance))
    1 <= proof.constraint <= length(plan.constraints) && proof.time >= 0 || return false
    check_time = _integer_bound_deadline(started, time_limit_sec)
    step! = _integer_proof_stepper(max_relation_work, check_time)
    try
        data = _cumulative_load_data(plan.constraints[proof.constraint], plan.domains, step!)
        isnothing(data) && return false
        1 <= proof.resource <= length(data.capacities) || return false
        capacity = data.capacities[proof.resource]
        !isnothing(capacity) && capacity == proof.capacity || return false
        load, active = big(0), false
        for (lower, upper, height) in data.jobs[proof.resource]
            step!()
            lower <= proof.time < upper || continue
            load += height
            active = true
        end
        check_time()
        return (!data.active_only || active) && load == proof.load && load > capacity
    catch error
        error isa _IntegerBoundLimit || rethrow()
        return false
    end
end

@testitem "XCSP3 cumulative overload certificates use compulsory source intervals" tags=[:cumulative_load_proof] begin
    import XCSP3: IntegerVariable

    wide = big(typemax(Int)) + 15
    xml = """
        <instance type="CSP">
          <variables>
            <var id="a">$wide..$(wide+1)</var><var id="b">$wide..$(wide+1)</var>
            <var id="d">2..+infinity</var><var id="h">3..4</var><var id="cap">4..5</var>
          </variables>
          <constraints>
            <cumulative><origins>a b</origins><lengths>d d</lengths><heights>h h</heights><condition>(le,cap)</condition></cumulative>
          </constraints>
        </instance>
        """
    source = parse_instance(xml)
    variables = [[IntegerVariable(name, [(wide, wide+1)]) for name in ("a", "b")]...,
        IntegerVariable("d", [(2, 3)]), IntegerVariable("h", [(3, 4)]), IntegerVariable("cap", [(4, 5)])]
    arguments = (origins = ["a", "b"], lengths = ["d", "d"], heights = ["h", "h"],
        condition = (operator = :le, target = "cap"))
    constraint = CoreConstraint(nothing, :cumulative, arguments)
    @test validate_core_constraint(constraint)
    @test_throws ArgumentError validate_core_constraint(
        CoreConstraint(nothing, :cumulative, merge(arguments, (; origins = ["a"]))))
    authored = Instance(; type = "CSP", variables, constraints = [constraint])
    generated = parse_instance(write_instance(authored))
    @test only(generated.constraints) == constraint
    @test !verify_integer_assignment(generated, Dict("a" => wide, "b" => wide, "d" => 2, "h" => 3, "cap" => 5))
    for model in (source, parse_instance_json(write_instance_json(source)),
            parse_instance(write_instance(source; preserve_structure=false)), generated)
        result = solve_integer(model; max_assignments=0, max_bound_pairs=0, time_limit_sec=60)
        @test result.infeasibility_proven && result.visited == 0
        proof = result.cumulative_certificate
        @test proof.time == wide + 1 && proof.resource == 1 && proof.load == 6 && proof.capacity == 5
        @test verify_cumulative_infeasibility(model, proof; time_limit_sec=60)
        @test !verify_cumulative_infeasibility(model,
            CumulativeLoadRefutation(1, 1, wide+2, big(6), big(5)); time_limit_sec=60)
        @test !verify_cumulative_infeasibility(model,
            CumulativeLoadRefutation(1, 1, wide+1, big(7), big(5)); time_limit_sec=60)
        @test !verify_cumulative_infeasibility(model, proof; max_relation_work=0, time_limit_sec=60)
        @test !verify_cumulative_infeasibility(model, proof; time_limit_sec=0)
    end
    feasible = parse_instance(replace(xml, "4..5" => "4..6"))
    @test verify_integer_assignment(feasible, Dict("a" => wide, "b" => wide, "d" => 2, "h" => 3, "cap" => 6))
    @test !verify_cumulative_infeasibility(feasible,
        solve_integer(source; time_limit_sec=60).cumulative_certificate; time_limit_sec=60)

    machines = """
        <instance type="CSP"><variables>
          <var id="a">0..2</var><var id="b">0..2</var><var id="ea">4</var><var id="eb">4</var>
          <var id="ma">8</var><var id="mb">8</var>
        </variables><constraints>
          <cumulative><origins>a b</origins><lengths>2 2</lengths><ends>ea eb</ends><heights>3 3</heights>
            <machines>ma mb</machines><conditions startIndex="8">(lt,6)(le,100)</conditions>
          </cumulative></constraints></instance>
        """
    resource = parse_instance(machines)
    assigned = solve_integer(resource; max_assignments=0, time_limit_sec=60)
    @test assigned.infeasibility_proven && assigned.cumulative_certificate.time == 2
    @test verify_cumulative_infeasibility(resource, assigned.cumulative_certificate; time_limit_sec=60)
    @test !solve_integer(resource; max_assignments=0, check_cumulative_load=false, time_limit_sec=60).infeasibility_proven
    dynamic = parse_instance(replace(machines, "id=\"mb\">8" => "id=\"mb\">8..9"))
    @test verify_integer_assignment(dynamic, Dict("a" => 2, "b" => 2, "ea" => 4, "eb" => 4, "ma" => 8, "mb" => 9))
    @test !verify_cumulative_infeasibility(dynamic, assigned.cumulative_certificate; time_limit_sec=60)

    signed = parse_instance("""
        <instance type="CSP"><variables><var id="a">0</var><var id="b">0</var></variables>
          <constraints><cumulative><origins>a b</origins><lengths>1 1</lengths><heights>6 -1</heights>
            <condition>(le,5)</condition></cumulative></constraints></instance>
        """)
    @test verify_integer_assignment(signed, Dict("a" => 0, "b" => 0))
    @test !verify_cumulative_infeasibility(signed,
        CumulativeLoadRefutation(1, 1, big(0), big(6), big(5)); time_limit_sec=60)
end
