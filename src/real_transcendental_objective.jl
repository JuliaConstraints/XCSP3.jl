function _real_log_objective_source(instance, check_time; max_variables, max_rows)
    instance.type in ("NCOP", "COP") && !isnothing(instance.objectives) &&
        length(instance.objectives) == length(instance.constraints) == 1 || return nothing
    objective = only(instance.objectives)
    objective isa MinimizeObjective && objective.type === Expression || return nothing
    variable = _parse_real_expression(objective.expression)
    variable isa String || return nothing
    all(variable -> _is_real_variable(variable) && variable.element.tag == "var", instance.variables) ||
        return nothing
    constraint = only(instance.constraints)
    constraint isa CoreConstraint && constraint.semantic === :intension || return nothing
    element = _symbolic_constraint_element(constraint)
    all(name -> name in ("id", "class"), keys(element.attributes)) &&
        all(child -> isempty(child.children) && isempty(child.attributes), element.children) || return nothing
    relation = _real_intension_expression(element)
    relation isa _RealCall && relation.operator in (:le, :lt, :ge, :gt) && length(relation.arguments) == 2 ||
        return nothing
    function has_log(term)
        return term isa _RealCall && (term.operator === :ln || any(has_log, term.arguments))
    end
    has_log(relation) || return nothing

    layouts = _solution_array_layouts(instance)
    names, domains, _ = _real_domains(instance, layouts, max_variables, max_rows;
        check_time, on_limit=_real_budget_limit)
    index = findfirst(==(variable), names)
    isnothing(index) && return nothing
    domain = domains[index]
    fixed = Dict{String,_RealNumber}()
    for (name, components) in zip(names, domains)
        name == variable && continue
        length(components) == 1 || return nothing
        part = only(components)
        !isnothing(part.lower) && part.lower == part.upper && !part.open_lower && !part.open_upper ||
            return nothing
        fixed[name] = part.lower
    end

    # Treat a named logarithm as a separate affine column. Only scalar
    # powers with rational bases and bounded nonnegative integer exponents
    # are evaluated during substitution.
    log_argument = Ref{Union{Nothing,_RealNumber}}(nothing)
    function substitute(term)
        check_time()
        term isa String && return get(fixed, term, term)
        term isa _RealCall || return term
        arguments = map(substitute, term.arguments)
        if term.operator === :ln && length(arguments) == 1
            q = only(arguments)
            if q isa _RealNumber && q > 0 && q != 1 && (isnothing(log_argument[]) || log_argument[] == q)
                log_argument[] = q
                return "#log"
            end
        elseif term.operator === :pow && length(arguments) == 2
            base, exponent = arguments
            if base isa _RealNumber && exponent isa _RealNumber && isinteger(exponent) && 0 <= exponent <= 32
                return base ^ Int(exponent)
            end
        end
        return _RealCall(term.operator, arguments)
    end
    slots = Dict(variable => 1, "#log" => 2)
    row = try
        lhs, rhs = [_affine_real(substitute(term), slots) for term in relation.arguments]
        relation.operator in (:ge, :gt) ? _real_sub(lhs, rhs) : _real_sub(rhs, lhs)
    catch error
        error isa Union{ArgumentError,_NonAffineReal} || rethrow()
        return nothing
    end
    coefficient = get(row.terms, 1, zero(_RealNumber))
    log_coefficient = get(row.terms, 2, zero(_RealNumber))
    coefficient > 0 && !iszero(log_coefficient) && !isnothing(log_argument[]) || return nothing
    expression = (; constant=-row.constant / coefficient,
        log_argument=log_argument[]::_RealNumber, log_coefficient=-log_coefficient / coefficient)
    return (; variable, expression, domain, strict=relation.operator in (:lt, :gt))
end

function _real_log_objective_enclosure(expression, interval)
    (; constant, log_coefficient) = expression
    lo, hi = interval.lower, interval.upper
    if lo === nothing || hi === nothing
        throw(ArgumentError("XCSP3 logarithmic objective enclosure requires finite bounds"))
    end
    lower, upper = minmax(constant + log_coefficient * lo, constant + log_coefficient * hi)
    return RealSolutionInterval(lower, upper; open_lower=true, open_upper=true)
end

function _real_log_objective_component(model, domain, enclosure)
    if _real_interval_contains(domain, enclosure)
        kind = model.strict ? :infimum : :optimum
        return (; kind, bound=model.expression, bound_enclosure=enclosure)
    end
    !isnothing(domain.upper) && !isnothing(enclosure.lower) && domain.upper <= enclosure.lower &&
        return (; kind=:infeasibility, bound=nothing, bound_enclosure=nothing)
    if !isnothing(domain.lower) && !isnothing(enclosure.upper) &&
        (enclosure.upper < domain.lower || (enclosure.upper == domain.lower && enclosure.open_upper))
        kind = domain.open_lower ? :infimum : :optimum
        return (; kind, bound=domain.lower, bound_enclosure=RealSolutionInterval(domain.lower, domain.lower))
    end
    return nothing
end

function _real_log_objective_outcome(model, enclosure, check_time)
    # Source components are ordered and disjoint. The first feasible
    # component determines the global bound once all earlier ones are ruled out.
    for domain in model.domain
        check_time()
        outcome = _real_log_objective_component(model, domain, enclosure)
        isnothing(outcome) && return nothing
        outcome.kind === :infeasibility || return outcome
    end
    return (; kind=:infeasibility, bound=nothing, bound_enclosure=nothing)
end

function _real_log_objective_result(status, certificate=nothing; bound=nothing, bound_enclosure=nothing)
    bound_proven = status in (:optimal, :infimum)
    return (; _affine_real_result(status, nothing, bound)...,
        profile=:transcendental_objective_interval, existence_proven=bound_proven,
        objective_value=status === :optimal ? bound : nothing,
        objective_bound_enclosure=bound_enclosure, certificate)
end

function _solve_real_log_objective(instance, started, time_limit_sec;
    max_variables, max_rows, max_pairs, max_branches)
    check_time() = _check_real_deadline(started, time_limit_sec)
    try
        model = _real_log_objective_source(instance, check_time; max_variables, max_rows)
        isnothing(model) && return nothing
        iszero(max_branches) && return _real_log_objective_result(:branch_limit)
        result = _real_refine_log(model.expression.log_argument, max_pairs, check_time) do log_interval
            enclosure = _real_log_objective_enclosure(model.expression, log_interval)
            outcome = _real_log_objective_outcome(model, enclosure, check_time)
            isnothing(outcome) && return nothing
            (; kind, bound, bound_enclosure) = outcome
            certificate = (; kind, model.variable, model.expression, enclosure)
            status = kind === :optimum ? :optimal : kind === :infimum ? :infimum : :infeasible
            return _real_log_objective_result(status, certificate; bound, bound_enclosure)
        end
        return isnothing(result) ? _real_log_objective_result(:resource_limit) : result
    catch error
        error isa _RealSearchLimit || rethrow()
        return _real_log_objective_result(error.status)
    end
end

"""
    verify_real_log_objective_certificate(instance, certificate;
        time_limit_sec=1.0, max_variables=1000, max_rows=100000)

Reconstruct the exact affine logarithmic threshold from an XCSP3 objective
and source constraint. Recheck a rational enclosure and determine whether
the logarithmic threshold or the rational domain endpoint gives the optimum
or infimum over the ordered domain components, or whether the model is infeasible.
"""
function verify_real_log_objective_certificate(instance::Instance, certificate;
    time_limit_sec::Real=1.0, max_variables::Integer=1000, max_rows::Integer=100000)
    _validate_real_search_limits(128, time_limit_sec)
    certificate isa NamedTuple && all(name -> hasproperty(certificate, name),
        (:kind, :variable, :expression, :enclosure)) || return false
    (; kind, variable, expression, enclosure) = certificate
    kind in (:optimum, :infimum, :infeasibility) && enclosure isa RealSolutionInterval || return false
    started = time_ns()
    check_time() = _check_real_deadline(started, time_limit_sec)
    try
        model = _real_log_objective_source(instance, check_time; max_variables, max_rows)
        !isnothing(model) && model.variable == variable && model.expression == expression || return false
        outcome = _real_log_objective_outcome(model, enclosure, check_time)
        !isnothing(outcome) && outcome.kind === kind || return false
        proved = _real_refine_log(model.expression.log_argument, 128, check_time) do log_interval
            refined = _real_log_objective_enclosure(model.expression, log_interval)
            return _real_interval_contains(enclosure, refined) ? true : nothing
        end
        return proved === true
    catch error
        error isa _RealSearchLimit || rethrow()
        return false
    end
end

@testitem "XCSP3 real NCOP certifies exact logarithmic objective bounds separately from points" tags=[:real_affine] begin
    function fixture(; operator="ge", domain="[0,4]", threshold="add(mul(3,ln(y)),pow(z,4))")
        parse_instance("""
            <instance format="XCSP3" type="NCOP">
              <variables>
                <var id="x" type="real">$domain</var><var id="y" type="real">[2,2]</var>
                <var id="z" type="real">[1,1]</var>
              </variables>
              <constraints><intension>$operator(x,$threshold)</intension></constraints>
              <objectives><minimize>x</minimize></objectives>
            </instance>
            """)
    end
    solve(model; kwargs...) = solve_real(model; polynomial_fallback=true, time_limit_sec=60, kwargs...)
    expected = (; constant=1//1, log_argument=2//1, log_coefficient=3//1)
    for (operator, status, kind) in (("ge", :optimal, :optimum), ("gt", :infimum, :infimum))
        source = fixture(; operator)
        generated = parse_instance(write_instance(source; preserve_structure=false))
        replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
        proof = solve(replay)
        @test proof.profile === :transcendental_objective_interval && proof.status === status
        @test proof.existence_proven && proof.bound_proven && proof.assignment === nothing
        @test proof.optimality_proven == (status === :optimal)
        @test proof.objective_bound == expected && proof.objective_bound_enclosure isa RealSolutionInterval
        @test proof.objective_value == (status === :optimal ? expected : nothing)
        @test proof.certificate.kind === kind && proof.certificate.expression == expected
        @test 3 <= proof.certificate.enclosure.lower < proof.certificate.enclosure.upper < 31//10
        @test verify_real_log_objective_certificate(source, proof.certificate; time_limit_sec=60)
        @test !verify_real_log_objective_certificate(source, merge(proof.certificate, (;
            expression=merge(expected, (; log_coefficient=2//1)))))
        @test !verify_real_log_objective_certificate(source, merge(proof.certificate, (;
            enclosure=RealSolutionInterval(3, 301//100))))
        other = fixture(; operator=operator == "ge" ? "gt" : "ge")
        @test !verify_real_log_objective_certificate(other, proof.certificate; time_limit_sec=60)
    end

    impossible = fixture(; domain="[0,3]")
    certificate = solve(impossible)
    @test certificate.infeasibility_proven && !certificate.existence_proven && !certificate.bound_proven
    @test verify_real_log_objective_certificate(impossible, certificate.certificate; time_limit_sec=60)
    @test !verify_real_log_objective_certificate(fixture(), certificate.certificate; time_limit_sec=60)
    for (domain, status, value) in (("[31/10,4]", :optimal, 31//10), ("]31/10,4]", :infimum, nothing))
        inactive_source = fixture(; operator="gt", domain)
        inactive = solve(inactive_source)
        @test inactive.status === status && inactive.bound_proven && inactive.objective_bound == 31//10 &&
            inactive.objective_value == value && inactive.optimality_proven == (status === :optimal)
        @test inactive.objective_bound_enclosure == RealSolutionInterval(31//10, 31//10) &&
            inactive.certificate.enclosure.upper < 31//10 &&
            verify_real_log_objective_certificate(inactive_source, inactive.certificate; time_limit_sec=60)
    end
    limited = solve(fixture(); max_pairs=0)
    @test limited.status === :resource_limit && limited.certificate === nothing && !limited.bound_proven

    negative = fixture(; threshold="sub(4,ln(y))")
    proof = solve(negative)
    @test proof.objective_bound == (; constant=4//1, log_argument=2//1, log_coefficient=-1//1)
    @test verify_real_log_objective_certificate(negative, proof.certificate; time_limit_sec=60)

    for (domain, status, bound) in (
            ("[0,1] [2,3]", :optimal, 2//1),
            ("[0,1] ]2,3]", :infimum, 2//1),
            ("[0,1] [3/2,8/5] [2,3]", :optimal, 3//2),
            ("[0,1] [11/10,6/5]", :infeasible, nothing))
        disjoint = fixture(; domain, threshold="ln(4)")
        result = solve(disjoint)
        @test result.status === status && result.objective_bound == bound
        @test result.optimality_proven == (status === :optimal) &&
            result.infeasibility_proven == (status === :infeasible)
        @test result.objective_bound_enclosure == (isnothing(bound) ? nothing : RealSolutionInterval(bound, bound))
        @test verify_real_log_objective_certificate(disjoint, result.certificate; time_limit_sec=60)
    end
    active_component = fixture(; domain="[0,1] [5/4,3/2] [2,3]", threshold="ln(4)")
    active_result = solve(active_component)
    @test active_result.optimality_proven && active_result.objective_bound.log_argument == 4
    @test verify_real_log_objective_certificate(active_component, active_result.certificate; time_limit_sec=60)
end
