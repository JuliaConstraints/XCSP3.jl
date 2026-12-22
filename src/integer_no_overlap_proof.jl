abstract type _NoOverlapRefutation end

"""Two source tasks that cannot be separated on any axis."""
struct NoOverlapPairRefutation <: _NoOverlapRefutation
    constraint::Int
    first_task::Int
    second_task::Int
end

"""Minimum-duration task prefixes whose total length exceeds their containing window."""
struct NoOverlapWindowRefutation <: _NoOverlapRefutation
    constraint::Int
    tasks::Vector{Int}
    lower::BigInt
    upper::BigInt
end

_no_overlap_axes(value::Tuple) = value
_no_overlap_axes(value) = (value,)

function _no_overlap_proof_arguments(constraint, domains)
    constraint = _integer_required_body(constraint, domains)
    constraint isa CoreConstraint && constraint.semantic === :no_overlap || return nothing
    return constraint.arguments
end

function _no_overlap_minimum_width(value, domains)
    lower = value isa Integer ? value : first(_integer_hull(domains[value]))
    return max(big(0), something(lower, 0))
end

function _no_overlap_cannot_precede(origin, width, other, domains)
    origin == other && return width > 0
    earliest = first(_integer_hull(domains[origin]))
    latest = last(_integer_hull(domains[other]))
    return !isnothing(earliest) && !isnothing(latest) && big(earliest) + width > latest
end

function _no_overlap_pair_conflict(args, i, j, domains, step!)
    first_origins = _no_overlap_axes(args.origins[i])
    second_origins = _no_overlap_axes(args.origins[j])
    first_lengths = _no_overlap_axes(args.lengths[i])
    second_lengths = _no_overlap_axes(args.lengths[j])
    for (a, b, length_a, length_b) in zip(first_origins, second_origins, first_lengths, second_lengths)
        step!()
        width_a = _no_overlap_minimum_width(length_a, domains)
        width_b = _no_overlap_minimum_width(length_b, domains)
        args.zero_ignored && (iszero(width_a) || iszero(width_b)) && return false
        _no_overlap_cannot_precede(a, width_a, b, domains) &&
            _no_overlap_cannot_precede(b, width_b, a, domains) || return false
    end
    return true
end

function _no_overlap_prefix_window(args, position, domains)
    width = _no_overlap_minimum_width(args.lengths[position], domains)
    earliest, latest = _integer_hull(domains[args.origins[position]])
    (iszero(width) || isnothing(earliest) || isnothing(latest)) && return nothing
    return (; lower = big(earliest), upper = big(latest) + width, width)
end

function _no_overlap_window_refutation(index, args, domains, step!)
    first(args.origins) isa Tuple && return nothing
    windows = Tuple{BigInt,BigInt,BigInt,Int}[]
    for position in eachindex(args.origins)
        step!()
        window = _no_overlap_prefix_window(args, position, domains)
        isnothing(window) && continue
        push!(windows, (window.upper, window.lower, window.width, position))
    end
    sort!(windows)
    left_endpoints = sort!(unique(window[2] for window in windows))
    for left in left_endpoints
        tasks = Int[]
        total = big(0)
        for (right, lower, width, position) in windows
            step!()
            lower >= left || continue
            push!(tasks, position)
            total += width
            total > right - left && return NoOverlapWindowRefutation(index, tasks, left, right)
        end
    end
    return nothing
end

function _find_no_overlap_refutation(plan, max_relation_work, check_time)
    step! = _integer_proof_stepper(max_relation_work, check_time)
    for (index, constraint) in pairs(plan.constraints)
        args = _no_overlap_proof_arguments(constraint, plan.domains)
        isnothing(args) && continue
        window = _no_overlap_window_refutation(index, args, plan.domains, step!)
        isnothing(window) || return window
        for j in 2:length(args.origins), i in 1:(j-1)
            _no_overlap_pair_conflict(args, i, j, plan.domains, step!) &&
                return NoOverlapPairRefutation(index, i, j)
        end
    end
    return nothing
end

function _verify_no_overlap_refutation(args, proof::NoOverlapPairRefutation, domains, step!)
    i, j = proof.first_task, proof.second_task
    return 1 <= i < j <= length(args.origins) && _no_overlap_pair_conflict(args, i, j, domains, step!)
end

function _verify_no_overlap_refutation(args, proof::NoOverlapWindowRefutation, domains, step!)
    first(args.origins) isa Tuple && return false
    2 <= length(proof.tasks) <= length(args.origins) && proof.lower < proof.upper || return false
    used = Set{Int}()
    total = big(0)
    for task in proof.tasks
        step!()
        1 <= task <= length(args.origins) && task ∉ used || return false
        push!(used, task)
        window = _no_overlap_prefix_window(args, task, domains)
        !isnothing(window) && proof.lower <= window.lower && window.upper <= proof.upper || return false
        total += window.width
    end
    return total > proof.upper - proof.lower
end

"""
    verify_no_overlap_infeasibility(instance, proof; max_variables=10000,
        max_relation_work=100000, time_limit_sec=1.0)

Verify a pair that cannot be separated along any source axis, or a
one-dimensional window too short to contain the selected minimum-duration
task prefixes. Zero-width tasks obey the source `zeroIgnored` setting.
"""
function verify_no_overlap_infeasibility(instance::Instance, proof::_NoOverlapRefutation;
    max_variables::Integer = 10000, max_relation_work::Integer = 100000, time_limit_sec::Real = 1.0,
    max_grammar_work::Integer = _DEFAULT_GRAMMAR_WORK)
    started = time_ns()
    _validate_valued_search_limits(max_relation_work, time_limit_sec)
    plan = _prepare_integer_search(instance, max_variables; max_grammar_work,
        domain_type = _integer_witness_domain_type(instance))
    1 <= proof.constraint <= length(plan.constraints) || return false
    args = _no_overlap_proof_arguments(plan.constraints[proof.constraint], plan.domains)
    isnothing(args) && return false
    check_time = _integer_bound_deadline(started, time_limit_sec)
    try
        valid = _verify_no_overlap_refutation(args, proof, plan.domains,
            _integer_proof_stepper(max_relation_work, check_time))
        check_time()
        return valid
    catch error
        error isa _IntegerBoundLimit || rethrow()
        return false
    end
end

@testitem "XCSP3 noOverlap certificates check packed windows and inseparable boxes" tags=[:no_overlap_proof] begin
    import XCSP3: IntegerVariable

    wide = -big(typemax(Int)) - 15
    xml = """
        <instance type="CSP">
          <variables>
            <var id="a">$wide..$(wide+2)</var><var id="b">$wide..$(wide+2)</var>
            <var id="c">$wide..$(wide+2)</var><var id="d">2..+infinity</var>
          </variables>
          <constraints><noOverlap><origins>a b c</origins><lengths>d d d</lengths></noOverlap></constraints>
        </instance>
        """
    source = parse_instance(xml)
    variables = [[IntegerVariable(name, [(wide, wide+2)]) for name in ("a", "b", "c")]...,
        IntegerVariable("d", [(2, 3)])]
    arguments = (origins = ["a", "b", "c"], lengths = ["d", "d", "d"], zero_ignored = true)
    constraint = CoreConstraint(nothing, :no_overlap, arguments)
    @test validate_core_constraint(constraint)
    @test_throws ArgumentError validate_core_constraint(
        CoreConstraint(nothing, :no_overlap, merge(arguments, (; origins = ["a"]))))
    authored = Instance(; type = "CSP", variables, constraints = [constraint])
    generated = parse_instance(write_instance(authored))
    @test only(generated.constraints) == constraint
    @test !verify_integer_assignment(generated, Dict("a" => wide, "b" => wide, "c" => wide, "d" => 2))
    for model in (source, parse_instance_json(write_instance_json(source)),
            parse_instance(write_instance(source; preserve_structure=false)), generated)
        result = solve_integer(model; max_assignments=0, max_bound_pairs=0, time_limit_sec=60)
        @test result.infeasibility_proven && result.visited == 0
        proof = result.no_overlap_certificate
        @test proof isa NoOverlapWindowRefutation && proof.lower == wide && proof.upper == wide + 4
        @test verify_no_overlap_infeasibility(model, proof; time_limit_sec=60)
        @test !verify_no_overlap_infeasibility(model, NoOverlapPairRefutation(1, 1, 2); time_limit_sec=60)
        @test !verify_no_overlap_infeasibility(model,
            NoOverlapWindowRefutation(1, [1, 2], proof.lower, proof.upper); time_limit_sec=60)
        @test !verify_no_overlap_infeasibility(model,
            NoOverlapWindowRefutation(1, [1, 1, 3], proof.lower, proof.upper); time_limit_sec=60)
        @test !verify_no_overlap_infeasibility(model, proof; max_relation_work=0, time_limit_sec=60)
        @test !verify_no_overlap_infeasibility(model, proof; time_limit_sec=0)
    end
    proof = solve_integer(source; time_limit_sec=60).no_overlap_certificate
    feasible = parse_instance(replace(xml, "id=\"c\">$wide..$(wide+2)" => "id=\"c\">$(wide+4)"))
    @test verify_integer_assignment(feasible, Dict("a" => wide, "b" => wide+2, "c" => wide+4, "d" => 2))
    @test !verify_no_overlap_infeasibility(feasible, proof; time_limit_sec=60)

    boxes = """
        <instance type="CSP">
          <variables><var id="x">-infinity..+infinity</var><var id="y">0..1</var><var id="z">0..1</var></variables>
          <constraints><noOverlap><origins>(x,y)(x,z)</origins><lengths>(2,2)(2,2)</lengths></noOverlap></constraints>
        </instance>
        """
    box_model = parse_instance(boxes)
    pair = solve_integer(box_model; max_assignments=0, max_bound_pairs=0, time_limit_sec=60)
    @test pair.infeasibility_proven && pair.no_overlap_certificate isa NoOverlapPairRefutation
    @test verify_no_overlap_infeasibility(box_model, pair.no_overlap_certificate; time_limit_sec=60)
    box_arguments = (origins = [("x", "y"), ("x", "z")], lengths = [(2, 2), (2, 2)], zero_ignored = true)
    box_constraint = CoreConstraint(nothing, :no_overlap, box_arguments)
    @test validate_core_constraint(box_constraint)
    @test_throws DimensionMismatch validate_core_constraint(
        CoreConstraint(nothing, :no_overlap, merge(box_arguments, (; lengths = [(2,), (2,)]))))
    box_variables = [IntegerVariable("x", [(-2, 2)]),
        IntegerVariable("y", [(0, 1)]), IntegerVariable("z", [(0, 1)])]
    authored_boxes = Instance(; type = "CSP", variables = box_variables, constraints = [box_constraint])
    generated_boxes = parse_instance(write_instance(authored_boxes))
    @test only(generated_boxes.constraints) == box_constraint
    @test !verify_integer_assignment(generated_boxes, Dict("x" => 0, "y" => 0, "z" => 0))
    generated_pair = solve_integer(generated_boxes; max_assignments=0, max_bound_pairs=0, time_limit_sec=60)
    @test generated_pair.infeasibility_proven && generated_pair.visited == 0
    @test generated_pair.no_overlap_certificate isa NoOverlapPairRefutation
    @test verify_no_overlap_infeasibility(generated_boxes, generated_pair.no_overlap_certificate; time_limit_sec=60)
    @test !verify_no_overlap_infeasibility(generated_boxes, NoOverlapPairRefutation(1, 1, 1); time_limit_sec=60)
    shifted = parse_instance(replace(boxes, "id=\"z\">0..1" => "id=\"z\">2"))
    @test verify_integer_assignment(shifted, Dict("x" => 0, "y" => 0, "z" => 2))
    @test !verify_no_overlap_infeasibility(shifted, pair.no_overlap_certificate; time_limit_sec=60)

    strict = """
        <instance type="CSP"><variables><var id="a">0</var><var id="b">1</var></variables>
          <constraints><noOverlap zeroIgnored="false"><origins>a b</origins><lengths>3 0</lengths></noOverlap></constraints>
        </instance>
        """
    zero = parse_instance(strict)
    collision = solve_integer(zero; max_assignments=0, time_limit_sec=60)
    @test collision.infeasibility_proven && collision.no_overlap_certificate isa NoOverlapPairRefutation
    @test verify_no_overlap_infeasibility(zero, collision.no_overlap_certificate; time_limit_sec=60)
    @test !solve_integer(zero; max_assignments=0, check_no_overlap=false, time_limit_sec=60).infeasibility_proven
    ignored = parse_instance(replace(strict, "zeroIgnored=\"false\"" => "zeroIgnored=\"true\""))
    @test verify_integer_assignment(ignored, Dict("a" => 0, "b" => 1))
    @test !verify_no_overlap_infeasibility(ignored, collision.no_overlap_certificate; time_limit_sec=60)
end
