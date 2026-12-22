function _real_solution_number(value)
    value isa Union{Integer,Rational,AbstractFloat} && !(value isa Bool) && isfinite(value) ||
        throw(ArgumentError("XCSP3 real solution numbers must be finite"))
    return _RealNumber(value)
end

"""
    RealSolutionInterval(lower, upper; open_lower=false, open_upper=false)

An exact enclosure for a real XCSP3 result. Use `nothing` and an open side for
an unbounded endpoint.
"""
struct RealSolutionInterval
    lower::Union{Nothing,_RealNumber}
    upper::Union{Nothing,_RealNumber}
    open_lower::Bool
    open_upper::Bool

    function RealSolutionInterval(lower, upper; open_lower::Bool = false, open_upper::Bool = false)
        lo = isnothing(lower) ? nothing : _real_solution_number(lower)
        hi = isnothing(upper) ? nothing : _real_solution_number(upper)
        (!isnothing(lo) || open_lower) && (!isnothing(hi) || open_upper) ||
            throw(ArgumentError("unbounded XCSP3 real endpoints must be open"))
        (isnothing(lo) || isnothing(hi) || lo < hi || (lo == hi && !open_lower && !open_upper)) ||
            throw(ArgumentError("empty or inverted XCSP3 result interval"))
        return new(lo, hi, open_lower, open_upper)
    end
end

Base.:(==)(a::RealSolutionInterval, b::RealSolutionInterval) =
    a.lower == b.lower && a.upper == b.upper && a.open_lower == b.open_lower && a.open_upper == b.open_upper

const _RealSolutionValue = Union{Nothing,_RealNumber,RealSolutionInterval}
_real_solution_value(value::Union{Nothing,RealSolutionInterval}) = value
_real_solution_value(value) = _real_solution_number(value)

"""
    RealSolution(kind, list, values; cost=nothing)

An ordered XCSP3 result containing finite exact real numbers or intervals.
`nothing` represents a wildcard. An optimum claim requires an exact cost.
"""
struct RealSolution
    kind::Symbol
    list::Vector{String}
    values::Vector{_RealSolutionValue}
    cost::Union{Nothing,_RealNumber}

    function RealSolution(kind::Symbol, list, values; cost = nothing)
        _validate_instantiation_shape(list, values)
        kind in (:solution, :optimum) || throw(ArgumentError("unknown XCSP3 solution type"))
        kind === :optimum && isnothing(cost) && throw(ArgumentError("an XCSP3 optimum requires a cost"))
        return new(kind, String[name for name in list],
            _RealSolutionValue[_real_solution_value(value) for value in values],
            isnothing(cost) ? nothing : _real_solution_number(cost))
    end
end

Base.:(==)(a::RealSolution, b::RealSolution) =
    a.kind === b.kind && a.list == b.list && a.values == b.values && a.cost == b.cost

function _read_real_solution(kind, list, text, cost, instance)
    tokens = r"(?<!\S)(?:[\[\]][^,\[\]]+,[^,\[\]]+[\[\]]|[^\s\[\]]+)(?!\S)"
    isempty(strip(replace(text, tokens => ""))) || throw(ArgumentError("malformed XCSP3 real result values"))
    values = _RealSolutionValue[]
    for item in eachmatch(tokens, text)
        length(values) < length(list) || throw(DimensionMismatch("instantiation contains too many values"))
        token = item.match
        value = if token == "*"
            nothing
        elseif startswith(token, '[') || startswith(token, ']')
            interval = only(_real_intervals(token))
            RealSolutionInterval(interval.lower, interval.upper;
                open_lower = interval.open_lower, open_upper = interval.open_upper)
        else
            _exact_real(token)
        end
        push!(values, value)
    end
    result = RealSolution(kind, list, values; cost)
    validate_solution(result; instance)
    return result
end

function _real_intervals_overlap(left, right)
    separated(a, b) = !isnothing(a.upper) && !isnothing(b.lower) &&
        (a.upper < b.lower || (a.upper == b.lower && (a.open_upper || b.open_lower)))
    return !separated(left, right) && !separated(right, left)
end

_real_solution_interval(point::_RealNumber) = RealSolutionInterval(point, point)
_real_solution_interval(interval::RealSolutionInterval) = interval

function _integer_result_overlap(interval, domain)
    return any(domain) do component
        lo, hi = _domain_bounds(component)
        if !isnothing(interval.lower)
            lo = max(lo, interval.open_lower ? floor(BigInt, interval.lower) + 1 : ceil(BigInt, interval.lower))
        end
        if !isnothing(interval.upper)
            hi = min(hi, interval.open_upper ? ceil(BigInt, interval.upper) - 1 : floor(BigInt, interval.upper))
        end
        lo <= hi
    end
end

function _validate_real_solution_domains(solution, names, domains, integer_domains = Dict{String,Domain}())
    declared = Dict(zip(names, domains))
    for (name, value) in zip(solution.list, solution.values)
        haskey(declared, name) || throw(ArgumentError("unknown XCSP3 real result variable $name"))
        isnothing(value) && continue
        interval = _real_solution_interval(value)
        overlaps = haskey(integer_domains, name) ? _integer_result_overlap(interval, integer_domains[name]) :
            any(domain -> _real_intervals_overlap(interval, domain), declared[name])
        overlaps ||
            throw(ArgumentError("real solution value misses the declared domain of $name"))
    end
    return true
end

function _validate_real_solution_kind(solution, instance)
    if instance.type in ("CSP", "NCSP")
        solution.kind === :solution && isnothing(solution.cost) ||
            throw(ArgumentError("a real satisfaction problem requires a solution result without cost"))
    elseif instance.type in ("COP", "NCOP")
        isnothing(solution.cost) && throw(ArgumentError("a real optimization result requires a cost"))
    else
        throw(ArgumentError("unsupported XCSP3 real result framework"))
    end
    return nothing
end

"""Validate an XCSP3 real result and check its overlap with the declared domains."""
function validate_solution(solution::RealSolution; instance::Union{Nothing,Instance} = nothing)
    _validate_instantiation_shape(solution.list, solution.values)
    isnothing(instance) && return true
    _validate_real_solution_kind(solution, instance)
    names, domains, integer_domains = _real_domains(instance, _solution_array_layouts(instance), 1000, 100000)
    return _validate_real_solution_domains(solution, names, domains, integer_domains)
end

_real_solution_token(::Nothing) = "*"
_real_solution_token(x::_RealNumber) = isone(denominator(x)) ? string(numerator(x)) :
    string(numerator(x), '/', denominator(x))

function _real_solution_token(interval::RealSolutionInterval)
    return string(interval.open_lower ? ']' : '[',
        isnothing(interval.lower) ? "-infinity" : _real_solution_token(interval.lower), ',',
        isnothing(interval.upper) ? "+infinity" : _real_solution_token(interval.upper),
        interval.open_upper ? '[' : ']')
end

"""Write exact real values and interval bounds using the XCSP3 instantiation syntax."""
function write_solution(solution::RealSolution)
    validate_solution(solution)
    io = IOBuffer()
    print(io, "<instantiation type=\"", solution.kind, "\"")
    isnothing(solution.cost) || print(io, " cost=\"", _real_solution_token(solution.cost), "\"")
    println(io, '>')
    _write_child!(io, "list", _token_list(solution.list))
    _write_child!(io, "values", join(_real_solution_token.(solution.values), ' '))
    println(io, "</instantiation>")
    return String(take!(io))
end

"""Return exact points and enclosures by name, omitting wildcard entries."""
function solution_assignment(solution::RealSolution)
    return Dict{String,Union{_RealNumber,RealSolutionInterval}}(name => value
        for (name, value) in zip(solution.list, solution.values) if !isnothing(value))
end

function _complete_real_witness!(model, values)
    length(values) == length(model.names) && return true
    used = Set{Int}()
    for group in @view(model.groups[model.source_group_start:end]), branch in group, row in branch
        union!(used, keys(row.terms))
    end
    objective = model.objective
    if objective isa _RealPiecewiseObjective
        for (guards, affine) in objective.pieces
            union!(used, keys(affine.terms))
            for row in guards
                union!(used, keys(row.terms))
            end
        end
    elseif objective !== nothing
        union!(used, keys(objective.terms))
    end
    for (index, name) in pairs(model.names)
        haskey(values, name) && continue
        (index in used || isempty(model.domains[index])) && return false
        values[name] = _real_interior(first(model.domains[index]))
    end
    return true
end

"""
    verify_solution(instance, solution::RealSolution; max_variables=1000,
        max_rows=100000, max_pairs=100000, max_branches=10000,
        max_steps=max_pairs, time_limit_sec=1.0, require_optimality=false)

Verify an exact real point or enclosure for a source model with a scalar
objective or no objective. Affine models use exact elimination. Supported
non-affine models use the optional Z3 polynomial profile. An enclosure
requires a source-feasible point within the box and checks any reported
cost there. Search limits can leave feasibility or cost matching unresolved.
With `require_optimality=true`, a matching optimum claim triggers a strict
improvement query over the original model. The query shares the time budget
and the remaining affine pair and branch budgets with witness verification.
"""
function verify_solution(instance::Instance, solution::RealSolution;
    max_variables::Integer = 1000, max_rows::Integer = 100000, max_pairs::Integer = 100000,
    max_branches::Integer = 10000, max_steps::Integer = max_pairs, time_limit_sec::Real = 1.0,
    require_optimality::Bool = false)
    started = time_ns()
    _validate_real_search_limits(max_pairs, time_limit_sec)
    _validate_instantiation_shape(solution.list, solution.values)
    _validate_real_solution_kind(solution, instance)
    prove = require_optimality && solution.kind === :optimum
    optimality = solution.kind === :optimum ? :unverified : :not_claimed
    _real_objective_combination(instance) === :scalar ||
        throw(ArgumentError("XCSP3 real XML verification requires a scalar objective"))
    model = try
        _prepare_real(instance; max_variables, max_rows, max_branches,
            check_time=() -> _check_real_deadline(started, time_limit_sec))
    catch failure
        if _real_integer_domain_limit(failure)
            return _verify_polynomial_xml_solution(instance, solution, started;
                max_variables, max_rows, max_steps, time_limit_sec, prove)
        end
        failure isa _RealSearchLimit && return (; status=failure.status, feasible=nothing,
            objective_value=nothing, cost_matches=nothing, optimality, assignment=nothing)
        failure isa _NonAffineReal || rethrow()
        return _verify_polynomial_xml_solution(instance, solution, started;
            max_variables, max_rows, max_steps, time_limit_sec, prove)
    end
    _validate_real_solution_domains(solution, model.names, model.declared_domains, model.integer_domains)
    values = solution_assignment(solution)
    function claim(feasible, cost_matches, used_pairs=0, used_branches=0)
        prove || return optimality
        (feasible === false || cost_matches === false) && return :invalid_claim
        feasible === true && cost_matches === true || return optimality
        return _prove_affine_real_xml_optimum(model, solution.cost::_RealNumber, started, max_rows,
            max_pairs - used_pairs, max_branches - used_branches, time_limit_sec)
    end
    if !_complete_real_witness!(model, values)
        return (; status = :incomplete, feasible = nothing, objective_value = nothing,
            cost_matches = nothing, optimality, assignment = nothing)
    end
    if all(value -> value isa _RealNumber, Base.values(values))
        checked = _verify_real_point(model, values)
        status = checked.feasible ? :feasible : :infeasible
        cost_matches = isnothing(checked.objective_value) ? nothing : checked.objective_value == solution.cost
        return (; status, checked..., cost_matches, optimality = claim(checked.feasible, cost_matches),
            assignment = checked.feasible ? values : nothing)
    end
    groups = copy(model.groups)
    box = _RealRow[]
    for (i, name) in pairs(model.names)
        interval = _real_solution_interval(values[name])
        append!(box, only(_real_interval_rows(_real_variable(i), interval)))
    end
    length(box) <= max_rows || return (; status = :row_limit, feasible = nothing,
        objective_value = nothing, cost_matches = nothing, optimality, assignment = nothing)
    push!(groups, [box])
    bounded = merge(model, (; groups, objective = nothing))
    result = _solve_prepared_real(bounded, started, max_rows, max_pairs, max_branches, time_limit_sec)
    status = result.status
    assignment = result.assignment
    if isnothing(assignment)
        return (; status, feasible = result.infeasibility_proven ? false : nothing,
            objective_value = nothing, cost_matches = nothing,
            optimality = claim(result.infeasibility_proven ? false : nothing, nothing), assignment)
    end
    if isnothing(model.objective)
        return (; status, feasible = true, objective_value = nothing, cost_matches = nothing, optimality, assignment)
    end
    value = _real_evaluate(model.objective, [assignment[name] for name in model.names])
    value == solution.cost && return (; status, feasible = true, objective_value = value, cost_matches = true,
        optimality = claim(true, true, result.elimination_pairs, result.visited), assignment)
    claimed_cost = solution.cost::_RealNumber
    equality = _real_objective_comparison(model.objective, :eq, claimed_cost)
    constrained = merge(bounded, (; groups = [groups; [equality]]))
    matching = _solve_prepared_real(constrained, started, max_rows,
        max_pairs - result.elimination_pairs, max_branches - result.visited, time_limit_sec)
    cost_matches = isnothing(matching.assignment) ? (matching.infeasibility_proven ? false : nothing) : true
    return (; status = isnothing(matching.assignment) && !matching.infeasibility_proven ? matching.status : status,
        feasible = true, objective_value = isnothing(matching.assignment) ? value : solution.cost,
        cost_matches, optimality = claim(true, cost_matches,
            result.elimination_pairs + matching.elimination_pairs, result.visited + matching.visited),
        assignment = isnothing(matching.assignment) ? assignment : matching.assignment)
end

_real_objective_comparison(affine::_RealAffine, operator, cost) =
    _real_comparison(operator, _real_sub(affine, _real_constant(cost)))

function _real_objective_comparison(objective::_RealPiecewiseObjective, operator, cost)
    return [vcat(guards, comparison) for (guards, affine) in objective.pieces
        for comparison in _real_objective_comparison(affine, operator, cost)]
end

function _prove_affine_real_xml_optimum(model, cost, started, max_rows, max_pairs, max_branches, time_limit_sec)
    direction = model.minimize ? :lt : :gt
    comparison = _real_objective_comparison(model.objective, direction, cost)
    better = merge(model, (; objective = nothing, groups = [model.groups; [comparison]]))
    result = _solve_prepared_real(better, started, max_rows, max_pairs, max_branches, time_limit_sec)
    result.infeasibility_proven && return :proven
    return isnothing(result.assignment) ? :budget_exceeded : :refuted
end

@testitem "XCSP3 constructs rational affine satisfaction and optimization instances" tags=[:real_affine, :generation] begin
    declare(name, domain) = GenericVariable(name, :real,
        CoreElement("var", Dict("id" => name, "type" => "real"), domain, CoreElement[]))
    constraint = CoreConstraint(IntensionConstraint("balance", "eq(add(x,y),1)"))
    objective = MinimizeObjective("cost", "x")
    function authored(framework, interval; objectives=framework == "NCOP" ? [objective] : nothing)
        variables = [declare("x", interval), declare("y", "[0,1]")]
        return Instance(; type = framework, variables, constraints = [constraint], objectives)
    end
    read_back(model) = parse_instance(write_instance(model; preserve_structure=false))
    prepare(model) = XCSP3._prepare_real(model; max_variables=2, max_rows=32, max_branches=4)
    boundary = Dict("x" => 1//3, "y" => 2//3)
    witness = Dict("x" => 2//3, "y" => 1//3)

    satisfaction = authored("NCSP", "]1/3,1]")
    decision_xml = write_instance(satisfaction; preserve_structure=false)
    @test occursin("]1/3,1]</var>", decision_xml)
    decision_model = parse_instance(decision_xml)
    @test decision_model.type == "NCSP" && isnothing(prepare(decision_model).objective)
    decision = solve_real(decision_model; time_limit_sec=60)
    @test decision.status === :feasible && verify_real_solution(satisfaction, decision.assignment).feasible
    @test verify_real_solution(decision_model, witness).feasible
    @test !verify_real_solution(decision_model, boundary).feasible
    @test_throws ArgumentError prepare(read_back(authored("NCSP", "[1/3,1]"; objectives=[objective])))

    for (interval, status) in (("[1/3,1]", :optimal), ("]1/3,1]", :infimum))
        optimization = authored("NCOP", interval)
        xml = write_instance(optimization; preserve_structure=false)
        @test occursin("$interval</var>", xml) && occursin("<minimize", xml)
        replay = parse_instance(xml)
        @test replay.type == "NCOP" && !isnothing(prepare(replay).objective)
        result = solve_real(replay; time_limit_sec=60)
        @test result.status === status && result.bound_proven && result.objective_bound == 1//3
        @test result.optimality_proven == (status === :optimal)
        @test verify_real_solution(optimization, result.assignment) ==
            (; feasible = true, objective_value = result.objective_value)
        @test verify_real_solution(optimization, boundary).feasible == (status === :optimal)
        @test (result.objective_value == result.objective_bound) == (status === :optimal)
    end
    @test_throws ArgumentError prepare(read_back(authored("NCOP", "[1/3,1]"; objectives=nothing)))
end

@testitem "XCSP3 real XML solution points and enclosures" tags=[:solution, :real_affine] begin
    using XCSP3
    model = parse_instance("""
        <instance format="XCSP3" type="NCOP"><variables>
          <array id="a" type="real" size="[1]" startIndex="3">]0,2]</array>
          <array id="b" type="real" size="[1]" startIndex="7" as="a"/>
          <var id="u" type="real">]-infinity,-1]</var>
        </variables><constraints><intension>eq(add(a[3],b[7]),1)</intension></constraints>
        <objectives><minimize>a[3]</minimize></objectives></instance>
        """)
    xml = """<instantiation type="optimum" cost="1/3"><list>a[] b[] u</list>
        <values>1/3 2/3 *</values></instantiation>"""
    point = parse_solution(xml; instance=model)
    @test point isa RealSolution && point.list == ["a[3]", "b[7]", "u"]
    @test parse_solution(write_solution(point); instance=model) == point
    @test solution_assignment(point) == Dict("a[3]" => 1//3, "b[7]" => 2//3)
    checked = verify_solution(model, point)
    @test checked.feasible && checked.cost_matches && checked.objective_value == 1//3
    @test checked.optimality === :unverified
    @test verify_solution(model, point; require_optimality=true, time_limit_sec=60).optimality === :refuted
    @test checked.assignment["u"] <= -1
    @test verify_solution(model, parse_solution(replace(xml, "a[] b[] u" => "a[] b[]",
        "2/3 *" => "2/3"); instance=model)).feasible
    @test_throws ArgumentError parse_solution(replace(xml, "1/3 2/3" => "0 1"); instance=model)
    missing = parse_solution(replace(xml, "1/3 2/3 *" => "* 2/3 *"); instance=model)
    @test verify_solution(model, missing).status === :incomplete
    wrong = parse_solution(replace(xml, "cost=\"1/3\"" => "cost=\"0.5\""); instance=model)
    @test verify_solution(model, wrong).cost_matches === false
    @test verify_solution(model, wrong; require_optimality=true).optimality === :invalid_claim

    box_xml = replace(xml, "1/3 2/3 *" => "]0, 0.75] [0.2, 1] ]-infinity,-1]")
    box = parse_solution(box_xml; instance=model)
    @test box.values[1] == RealSolutionInterval(0, 3//4; open_lower=true)
    @test parse_solution(write_solution(box); instance=model) == box
    solved = verify_solution(model, box; time_limit_sec=60)
    @test solved.feasible && solved.cost_matches && solved.objective_value == 1//3
    @test solved.assignment["a[3]"] == 1//3 && solved.assignment["b[7]"] == 2//3
    @test verify_solution(model, box; require_optimality=true, time_limit_sec=60).optimality === :refuted
    incompatible = parse_solution(replace(box_xml, "cost=\"1/3\"" => "cost=\"0.9\""); instance=model)
    rejected_cost = verify_solution(model, incompatible; time_limit_sec=60)
    @test rejected_cost.feasible && rejected_cost.cost_matches === false
    only_touching = parse_solution(replace(box_xml, "]0, 0.75] [0.2, 1]" => "]0.5, 1] [0.5, 1]");
        instance=model)
    @test verify_solution(model, only_touching; time_limit_sec=60).feasible === false
    @test verify_solution(model, only_touching; require_optimality=true,
        time_limit_sec=60).optimality === :invalid_claim
    limited = verify_solution(model, box; max_branches=0, time_limit_sec=60)
    @test limited.status === :branch_limit && limited.feasible === nothing && limited.cost_matches === nothing
    @test_throws ArgumentError parse_solution(replace(box_xml, "]0, 0.75]" => "[0, 0]"); instance=model)
    @test_throws ArgumentError parse_solution(replace(box_xml, "]0, 0.75]" => "]1,0.5]"); instance=model)
    @test_throws ArgumentError RealSolutionInterval(nothing, 1)

    csp = parse_instance(replace(write_instance(model), "type=\"NCOP\"" => "type=\"NCSP\"",
        r"<objectives>.*?</objectives>"s => ""))
    witness = parse_solution(replace(box_xml, "type=\"optimum\" cost=\"1/3\"" => "type=\"solution\"");
        instance=csp)
    @test verify_solution(csp, witness; time_limit_sec=60).feasible
    @test_throws ArgumentError parse_solution(box_xml; instance=csp)

    maximum_model = parse_instance("""
        <instance format="XCSP3" type="NCOP"><variables><var id="x" type="real">]0,1] [2,3]</var></variables>
          <constraints/><objectives><maximize>x</maximize></objectives></instance>
        """)
    optimum = RealSolution(:optimum, ["x"], [RealSolutionInterval(3, 3)]; cost=3)
    expired = verify_solution(maximum_model, optimum; max_rows=0, time_limit_sec=0, require_optimality=true)
    @test expired.status === :time_limit && expired.optimality === :unverified
    @test isnothing(expired.assignment) && isnothing(expired.feasible)
    maximum_checked = verify_solution(maximum_model, optimum; require_optimality=true, time_limit_sec=60)
    @test maximum_checked.feasible && maximum_checked.cost_matches && maximum_checked.optimality === :proven
    limited_proof = verify_solution(maximum_model, optimum; require_optimality=true,
        max_branches=2, time_limit_sec=60)
    @test limited_proof.feasible && limited_proof.cost_matches && limited_proof.optimality === :budget_exceeded
    worse = RealSolution(:optimum, ["x"], [RealSolutionInterval(1, 1)]; cost=1)
    @test verify_solution(maximum_model, worse; require_optimality=true, time_limit_sec=60).optimality === :refuted
    @test verify_solution(maximum_model, RealSolution(:solution, ["x"], [3]; cost=3);
        require_optimality=true, time_limit_sec=60).optimality === :not_claimed
end

@testitem "XCSP3 affine piecewise objectives preserve branch bounds and XML claims" tags=[:solution, :real_affine, :solver] begin
    using XCSP3
    function fixture(objective, domain = "[0,2]")
        return parse_instance("""
            <instance format="XCSP3" type="NCOP"><variables>
              <var id="x" type="real">$domain</var><var id="y" type="real">[0,2]</var>
            </variables><constraints><intension>eq(add(x,y),2)</intension></constraints>
            <objectives><minimize>$objective</minimize></objectives></instance>
            """)
    end
    model = fixture("max(abs(sub(x,1)),abs(sub(y,1)),0)")
    result = solve_real(model; time_limit_sec = 60)
    @test result.status === :optimal && result.objective_bound == 0
    @test result.assignment == Dict("x" => 1, "y" => 1)
    @test verify_real_solution(model, result.assignment) == (; feasible=true, objective_value=0)
    xml = """<instantiation type="optimum" cost="0"><list>x y</list><values>[0,2] [0,2]</values></instantiation>"""
    proof = verify_solution(model, parse_solution(xml; instance=model);
        require_optimality=true, time_limit_sec=60)
    @test proof.optimality === :proven && proof.cost_matches && proof.assignment == result.assignment
    wrong_xml = replace(xml, "cost=\"0\"" => "cost=\"1\"", "[0,2] [0,2]" => "0 2")
    wrong = verify_solution(model, parse_solution(wrong_xml; instance=model);
        require_optimality=true, time_limit_sec=60)
    @test wrong.optimality === :refuted && wrong.cost_matches

    conditional = fixture("if(gt(x,0),x,2)")
    limit = solve_real(conditional; time_limit_sec = 60)
    @test limit.status === :infimum && limit.objective_bound == 0 && limit.bound_proven
    @test verify_real_solution(conditional, limit.assignment).objective_value == limit.objective_value > 0
    partial = solve_real(conditional; max_branches = 1, time_limit_sec = 60)
    @test partial.status === :branch_limit && !partial.bound_proven
end

@testitem "XCSP3 real XML polynomial witnesses use exact Z3 certificates" tags=[:solution, :real_polynomial] begin
    using XCSP3
    source = """
        <instance format="XCSP3" type="NCOP"><variables>
          <var id="x" type="real">]0,2]</var><var id="unused" type="real">[3,4]</var>
        </variables><constraints><intension>eq(pow(x,2),2)</intension></constraints>
        <objectives><minimize>pow(x,2)</minimize></objectives></instance>
        """
    model = parse_instance(source)
    xml = """<instantiation type="optimum" cost="2"><list>x unused</list>
        <values>]1.4, 1.42] *</values></instantiation>"""
    witness = parse_solution(xml; instance=model)
    @test parse_solution(write_solution(witness); instance=model) == witness
    if isnothing(Base.get_extension(XCSP3, :XCSP3Z3Ext))
        @test_throws ArgumentError verify_solution(model, witness; time_limit_sec=60)
    else
        import z3_jll
        checked = verify_solution(model, witness; time_limit_sec=60)
        @test checked.status === :feasible && checked.cost_matches === true
        @test checked.feasible && checked.objective_value == 2 && checked.optimality === :unverified
        @test checked.assignment["x"] isa AlgebraicReal && 3 <= checked.assignment["unused"] <= 4
        certified = verify_solution(model, witness; require_optimality=true, time_limit_sec=60)
        @test certified.optimality === :proven && certified.assignment["x"] == checked.assignment["x"]
        attained_entry = coverage_entry(:ncop, :attained_scalar_polynomial_cost)
        @test attained_entry.verify_assignment && :z3_exact_polynomial_optimization in attained_entry.execution_profiles
        @test verify_polynomial_real_solution(model, checked.assignment; objective_value=2, time_limit_sec=60)
        wrong = parse_solution(replace(xml, "cost=\"2\"" => "cost=\"1\""); instance=model)
        checked_wrong = verify_solution(model, wrong; time_limit_sec=60)
        @test checked_wrong.feasible && checked_wrong.cost_matches === false && checked_wrong.objective_value == 2
        @test verify_solution(model, wrong; require_optimality=true,
            time_limit_sec=60).optimality === :invalid_claim
        empty = parse_solution(replace(xml, "]1.4, 1.42]" => "]1.42,1.5]"); instance=model)
        rejected = verify_solution(model, empty; time_limit_sec=60)
        @test rejected.status === :infeasible && rejected.feasible === false && rejected.cost_matches === nothing
        @test verify_solution(model, empty; require_optimality=true,
            time_limit_sec=60).optimality === :invalid_claim
        missing = parse_solution(replace(xml, "]1.4, 1.42]" => "*"); instance=model)
        @test verify_solution(model, missing).status === :incomplete
        limited = verify_solution(model, witness; max_steps=0, time_limit_sec=60)
        @test limited.status === :resource_limit && limited.feasible === nothing && limited.cost_matches === nothing
        @test verify_solution(model, witness; time_limit_sec=0).status === :time_limit

        rational = parse_instance(replace(source, "eq(pow(x,2),2)" => "eq(pow(x,2),1)"))
        point = parse_solution(replace(xml, "cost=\"2\"" => "cost=\"1\"", "]1.4, 1.42]" => "1"); instance=rational)
        exact = verify_solution(rational, point; time_limit_sec=60)
        @test exact.feasible && exact.cost_matches && exact.assignment["x"] == 1
        other = RealSolution(:solution, ["x"], [11//10]; cost=1)
        @test verify_solution(rational, other; time_limit_sec=60).feasible === false

        free_source = replace(source, "<constraints><intension>eq(pow(x,2),2)</intension></constraints>" => "<constraints/>")
        # A cheaper witness exists outside the reported enclosure.
        free_min = parse_instance(free_source)
        @test verify_solution(free_min, witness; require_optimality=true, time_limit_sec=60).optimality === :refuted
        free_max = parse_instance(replace(free_source, "minimize" => "maximize"))
        peak = RealSolution(:optimum, ["x"], [2]; cost=4)
        @test verify_solution(free_max, peak; require_optimality=true, time_limit_sec=60).optimality === :proven
        open_max = parse_instance(replace(free_source, "minimize" => "maximize", "]0,2]" => "]0,2["))
        @test verify_solution(open_max, witness; require_optimality=true, time_limit_sec=60).optimality === :refuted
    end
end
