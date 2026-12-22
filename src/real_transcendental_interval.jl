function _real_exponential_source(instance)
    instance.type in ("NCSP", "CSP") && (isnothing(instance.objectives) || isempty(instance.objectives)) &&
        length(instance.constraints) == 1 && !isempty(instance.variables) || return nothing
    all(variable -> _is_real_variable(variable) && variable.element.tag == "var", instance.variables) ||
        return nothing
    variables = [variable.id for variable in instance.variables]
    constraint = only(instance.constraints)
    constraint isa CoreConstraint && constraint.semantic === :intension || return nothing
    element = _symbolic_constraint_element(constraint)
    all(name -> name in ("id", "class"), keys(element.attributes)) &&
        all(child -> isempty(child.children) && isempty(child.attributes), element.children) || return nothing
    expression = _real_intension_expression(element)
    negated = false
    while expression isa _RealCall && expression.operator === :not && length(expression.arguments) == 1
        expression = only(expression.arguments)
        negated = !negated
    end
    expression isa _RealCall && hasproperty(_REAL_OPPOSITE, expression.operator) &&
        length(expression.arguments) == 2 || return nothing
    left, right = expression.arguments
    exponential, target = left isa _RealNumber ? (right, left) : (left, right)
    operator = negated ? getproperty(_REAL_OPPOSITE, expression.operator) : expression.operator
    if left isa _RealNumber && hasproperty(_REAL_REVERSE_ORDER, operator)
        operator = getproperty(_REAL_REVERSE_ORDER, operator)
    end
    target isa _RealNumber || return nothing
    target > 0 && (operator !== :eq || target != 1) || return nothing
    exponential isa _RealCall && exponential.operator === :exp && length(exponential.arguments) == 1 ||
        return nothing
    argument = try
        _affine_real(only(exponential.arguments), Dict(name => i for (i, name) in enumerate(variables)))
    catch error
        error isa Union{ArgumentError,_NonAffineReal} || rethrow()
        return nothing
    end
    return (; variables, target, operator, argument)
end

function _real_exponential_image(domains, argument, max_branches, check_time)
    any(isempty, domains) && return _RealInterval[]
    image = [_RealInterval(argument.constant, argument.constant, false, false)]
    for (index, domain) in enumerate(domains)
        check_time()
        slope = get(argument.terms, index, zero(_RealNumber))
        iszero(slope) && continue
        length(image) <= div(max_branches, length(domain)) || _real_budget_limit(:branch_limit)
        extended = _RealInterval[]
        endpoint(offset, value) = isnothing(offset) || isnothing(value) ? nothing : offset + slope * value
        for partial in image, interval in domain
            check_time()
            (; lower, upper, open_lower, open_upper) = interval
            if slope < 0
                lower, upper = upper, lower
                open_lower, open_upper = open_upper, open_lower
            end
            push!(extended, _RealInterval(endpoint(partial.lower, lower), endpoint(partial.upper, upper),
                partial.open_lower || open_lower, partial.open_upper || open_upper))
        end
        image = extended
    end
    return image
end

_real_exponential_scope(variables) = length(variables) == 1 ? (; variable=only(variables)) : (; variables)

function _real_refine_log(inspect, target, max_terms, check_time)
    if target == 1 && max_terms > 0
        check_time()
        return inspect(RealSolutionInterval(0, 0))
    end
    # Normalize target to 2^exponent * significand with 1 <= significand < 2.
    exponent = ndigits(numerator(target); base=2) - ndigits(denominator(target); base=2)
    significand = exponent >= 0 ? target / (big(1) << exponent) : target * (big(1) << -exponent)
    if significand < 1
        exponent -= 1
        significand *= 2
    end
    third = big(1)//3
    z = (significand - 1) / (significand + 1)
    power_two, power_significand = third, z
    sum_two = sum_significand = zero(_RealNumber)
    for term in 1:min(128, max_terms)
        check_time()
        denominator = 2term - 1
        sum_two += 2power_two / denominator
        sum_significand += 2power_significand / denominator
        power_two *= third^2
        power_significand *= z^2
        # The omitted terms of 2*atanh(t) are bounded by a geometric tail.
        tail_two = 2power_two / ((denominator + 2) * (1 - third^2))
        tail_significand = 2power_significand / ((denominator + 2) * (1 - z^2))
        lower = exponent * sum_two + sum_significand + min(0, exponent * tail_two)
        upper = exponent * sum_two + sum_significand + max(0, exponent * tail_two) + tail_significand
        enclosure = RealSolutionInterval(lower, upper; open_lower=true, open_upper=true)
        result = inspect(enclosure)
        isnothing(result) || return result
    end
    return nothing
end

function _real_interval_contains(outer, inner)
    lower_ok = isnothing(outer.lower) || (!isnothing(inner.lower) &&
        (outer.lower < inner.lower || (outer.lower == inner.lower && (!outer.open_lower || inner.open_lower))))
    upper_ok = isnothing(outer.upper) || (!isnothing(inner.upper) &&
        (outer.upper > inner.upper || (outer.upper == inner.upper && (!outer.open_upper || inner.open_upper))))
    return lower_ok && upper_ok
end

function _real_exponential_outcome(domains, enclosure, operator)
    if operator === :eq
        any(domain -> _real_interval_contains(domain, enclosure), domains) && return :existence
        all(domain -> !_real_intervals_overlap(domain, enclosure), domains) && return :infeasibility
        return nothing
    end
    if operator === :ne
        below = _real_exponential_outcome(domains, enclosure, :lt)
        below === :existence && return :existence
        above = _real_exponential_outcome(domains, enclosure, :gt)
        above === :existence && return :existence
        return below === above === :infeasibility ? :infeasibility : nothing
    end
    (; lower, upper, open_lower, open_upper) = enclosure
    (isnothing(lower) || isnothing(upper)) && return nothing
    strict = operator in (:lt, :gt)
    # Monotonicity transfers the comparison to the affine image and log(target).
    # Enclose the half-line from below and above, retaining open ends.
    guaranteed, possible = if operator in (:lt, :le)
        (_RealInterval(nothing, lower, true, strict && !open_lower),
         _RealInterval(nothing, upper, true, strict || open_upper))
    else
        (_RealInterval(upper, nothing, strict && !open_upper, true),
         _RealInterval(lower, nothing, strict || open_lower, true))
    end
    any(domain -> _real_intervals_overlap(domain, guaranteed), domains) && return :existence
    all(domain -> !_real_intervals_overlap(domain, possible), domains) && return :infeasibility
    return nothing
end

_real_exponential_result(status, certificate=nothing) =
    (; _affine_real_result(status)..., profile=:transcendental_interval,
        existence_proven=status === :enclosure_proven, certificate)

function _solve_real_exponential(instance, exponential, started, time_limit_sec;
    max_variables, max_rows, max_pairs, max_branches)
    iszero(max_branches) && return _real_exponential_result(:branch_limit)
    check_time() = _check_real_deadline(started, time_limit_sec)
    try
        layouts = _solution_array_layouts(instance)
        _, all_domains, _ = _real_domains(instance, layouts, max_variables, max_rows;
            check_time, on_limit=_real_budget_limit)
        domains = _real_exponential_image(all_domains, exponential.argument, max_branches, check_time)
        result = _real_refine_log(exponential.target, max_pairs, check_time) do enclosure
            kind = _real_exponential_outcome(domains, enclosure, exponential.operator)
            isnothing(kind) && return nothing
            certificate = (; kind, _real_exponential_scope(exponential.variables)..., enclosure)
            status = kind === :existence ? :enclosure_proven : :infeasible
            return _real_exponential_result(status, certificate)
        end
        unresolved = exponential.operator === :eq || max_pairs < 128 ? :resource_limit : :unknown
        return isnothing(result) ? _real_exponential_result(unresolved) : result
    catch error
        error isa _RealSearchLimit || rethrow()
        return _real_exponential_result(error.status)
    end
end

"""
    verify_real_exponential_certificate(instance, certificate; time_limit_sec=1.0, max_branches=10000)

Recheck the rational enclosure of the logarithmic threshold of an exponential
comparison and its relation to the affine image of the variable domains.
The branch budget limits the number of interval combinations in each image.
The certificate establishes existence or infeasibility independently of
any point assignment.
"""
function verify_real_exponential_certificate(instance::Instance, certificate;
    time_limit_sec::Real=1.0, max_branches::Integer=10000)
    _validate_real_search_limits(max_branches, time_limit_sec)
    certificate isa NamedTuple && all(name -> hasproperty(certificate, name), (:kind, :enclosure)) ||
        return false
    (; kind, enclosure) = certificate
    kind in (:existence, :infeasibility) && enclosure isa RealSolutionInterval || return false
    exponential = _real_exponential_source(instance)
    isnothing(exponential) && return false
    scope = _real_exponential_scope(exponential.variables)
    all(key -> isequal(get(certificate, key, nothing), getproperty(scope, key)), keys(scope)) || return false
    iszero(max_branches) && return false
    started = time_ns()
    check_time() = _check_real_deadline(started, time_limit_sec)
    try
        layouts = _solution_array_layouts(instance)
        _, all_domains, _ = _real_domains(instance, layouts, length(exponential.variables), typemax(Int);
            check_time, on_limit=_real_budget_limit)
        domains = _real_exponential_image(all_domains, exponential.argument, max_branches, check_time)
        _real_exponential_outcome(domains, enclosure, exponential.operator) === kind || return false
        proved = _real_refine_log(exponential.target, 128, check_time) do refined
            return _real_interval_contains(enclosure, refined) ? true : nothing
        end
        return proved === true
    catch error
        error isa _RealSearchLimit || rethrow()
        return false
    end
end

@testitem "XCSP3 constructs real instances for interval certificates" tags=[:real_affine, :generation] begin
    declare(name, domain) = GenericVariable(name, :real,
        CoreElement("var", Dict("id" => name, "type" => "real"), domain, CoreElement[]))
    function authored(framework, variables, expression; objectives=nothing)
        element = CoreElement("intension", Dict{String,String}(), expression, CoreElement[])
        constraint = CoreConstraint(nothing, :intension, (; element))
        return Instance(; type = framework, variables, constraints = [constraint], objectives)
    end
    read_back(model) = parse_instance(write_instance(model; preserve_structure=false))
    solve(model) = solve_real(model; polynomial_fallback=true, time_limit_sec=60)
    cases = (
        ([declare("x", "]69/100,7/10]")], "eq(exp(x),2)", :eq, "eq(exp(x),0)", ["x"]),
        ([declare("x", "[0,1/2]")], "gt(2,exp(x))", :lt, "gt(0,exp(x))", ["x"]),
        ([declare("x", "]1/4,2/5["), declare("y", "]1/4,2/5[")],
            "eq(exp(add(x,y)),2)", :eq, "eq(exp(mul(x,y)),2)", ["x", "y"]),
    )
    for (variables, expression, operator, unsupported, names) in cases
        source = authored("NCSP", variables, expression)
        xml = write_instance(source; preserve_structure=false)
        @test occursin("<intension>$expression</intension>", xml)
        replay = parse_instance(xml)
        normalized = XCSP3._real_exponential_source(replay)
        @test normalized.operator === operator && normalized.variables == names
        proof = solve(replay)
        @test proof.status === :enclosure_proven && proof.existence_proven && isnothing(proof.assignment)
        @test verify_real_exponential_certificate(source, proof.certificate; time_limit_sec=60)
        @test !verify_real_exponential_certificate(source, merge(proof.certificate, (; kind=:infeasibility)))
        unsupported_model = read_back(authored("NCSP", variables, unsupported))
        @test !verify_real_exponential_certificate(unsupported_model, proof.certificate)
        malformed = copy(variables)
        malformed[1] = declare("x", "[2,1]")
        @test_throws ArgumentError solve(read_back(authored("NCSP", malformed, expression)))
    end

    objectives = [MinimizeObjective("cost", "x")]
    variables = [declare("x", "[0,4]"), declare("y", "[2,2]")]
    for (operator, status, kind) in (("ge", :optimal, :optimum), ("gt", :infimum, :infimum))
        expression = "$operator(x,add(1,mul(3,ln(y))))"
        source = authored("NCOP", variables, expression; objectives)
        replay = read_back(source)
        proof = solve(replay)
        expected = (; constant=1//1, log_argument=2//1, log_coefficient=3//1)
        @test proof.status === status && proof.bound_proven && isnothing(proof.assignment)
        @test proof.certificate.kind === kind && proof.objective_bound == expected
        @test verify_real_log_objective_certificate(source, proof.certificate; time_limit_sec=60)
        @test !verify_real_log_objective_certificate(source, merge(proof.certificate, (; variable="y")))
        unsupported_model = authored("NCOP", [first(variables), declare("y", "[2,3]")], expression; objectives)
        @test !verify_real_log_objective_certificate(read_back(unsupported_model), proof.certificate)
        malformed = authored("NCOP", [declare("x", "[4,0]"), last(variables)], expression; objectives)
        @test_throws ArgumentError solve(read_back(malformed))
    end
end

@testitem "XCSP3 multivariate exponential comparisons certify exact affine images" tags=[:real_affine] begin
    function fixture(x, y, expression="eq(exp(add(x,y)),2)")
        parse_instance("""
            <instance format="XCSP3" type="NCSP">
              <variables><var id="x" type="real">$x</var><var id="y" type="real">$y</var></variables>
              <constraints><intension>$expression</intension></constraints>
            </instance>
            """)
    end
    solve(model; kwargs...) = solve_real(model; polynomial_fallback=true, time_limit_sec=60, kwargs...)
    admitted = fixture("]1/4,2/5[", "]1/4,2/5[")
    excluded = fixture("]0,1/3]", "]0,1/3]")
    disjoint = fixture("]0,1/10[ ]9/10,1[", "]0,1/10[")
    existence = solve(admitted)
    @test existence.existence_proven && existence.assignment === nothing
    @test existence.certificate.variables == ["x", "y"]
    @test verify_real_exponential_certificate(admitted, existence.certificate; time_limit_sec=60)
    @test !verify_real_exponential_certificate(excluded, existence.certificate; time_limit_sec=60)
    for model in (excluded, disjoint)
        infeasible = solve(model)
        @test infeasible.infeasibility_proven && infeasible.assignment === nothing
        @test verify_real_exponential_certificate(model, infeasible.certificate; time_limit_sec=60)
        @test !verify_real_exponential_certificate(admitted, infeasible.certificate; time_limit_sec=60)
    end
    limited = solve(disjoint; max_branches=1)
    @test limited.status === :branch_limit && limited.certificate === nothing
    expression = "le(exp(sub(x,y)),1)"
    at_boundary = fixture("[1,2]", "[0,1]", expression)
    outside = fixture("[1,2]", "[0,1[", expression)
    @test solve(at_boundary).existence_proven
    @test solve(outside).infeasibility_proven
    for expression in ("ne(2,exp(add(x,y)))", "not(eq(exp(add(x,y)),2))")
        singleton = fixture("[1/3,1/3]", "[1/3,1/3]", expression)
        proof = solve(singleton)
        @test proof.existence_proven && proof.assignment === nothing
        @test verify_real_exponential_certificate(singleton, proof.certificate; time_limit_sec=60)
    end
    negation = "not(le(exp(sub(x,y)),1))"
    accepted = fixture("[1,1]", "[0,1[", negation)
    rejected = fixture("[1,1]", "[1,1]", negation)
    @test solve(accepted).existence_proven
    result = solve(rejected)
    @test result.infeasibility_proven
    @test verify_real_exponential_certificate(rejected, result.certificate; time_limit_sec=60)
    @test !verify_real_exponential_certificate(accepted, result.certificate; time_limit_sec=60)
end

@testitem "XCSP3 unary exponential equations carry exact rational enclosure certificates" tags=[:real_affine] begin
    function fixture(domain, expression="eq(exp(x),2)")
        parse_instance("""
            <instance format="XCSP3" type="NCSP">
              <variables><var id="x" type="real">$domain</var></variables>
              <constraints><intension>$expression</intension></constraints>
            </instance>
            """)
    end
    source = fixture("]69/100,7/10]")
    generated = parse_instance(write_instance(source; preserve_structure=false))
    replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
    result = solve_real(replay; polynomial_fallback=true, time_limit_sec=60)
    @test result.profile === :transcendental_interval && result.status === :enclosure_proven
    @test result.existence_proven && result.assignment === nothing
    @test result.objective_value === result.objective_bound === nothing && !result.optimality_proven && !result.bound_proven
    @test result.certificate.kind === :existence && result.certificate.variable == "x"
    @test 69//100 < result.certificate.enclosure.lower < result.certificate.enclosure.upper < 7//10
    @test verify_real_exponential_certificate(source, result.certificate; time_limit_sec=60)
    @test !verify_real_exponential_certificate(source, merge(result.certificate, (; variable="y")))
    @test !verify_real_exponential_certificate(source, merge(result.certificate, (; enclosure=RealSolutionInterval(69//100, 691//1000))))

    absent = fixture("[0,1/2] [3/4,1]")
    proved = solve_real(absent; polynomial_fallback=true, time_limit_sec=60)
    @test proved.infeasibility_proven && !proved.existence_proven && proved.assignment === nothing
    @test proved.certificate.kind === :infeasibility
    @test verify_real_exponential_certificate(absent, proved.certificate; time_limit_sec=60)
    @test !verify_real_exponential_certificate(absent, result.certificate; time_limit_sec=60)
    @test !verify_real_exponential_certificate(source, proved.certificate; time_limit_sec=60)

    negative = fixture("[-7/10,-69/100[", "eq(1/2,pow(E,x))")
    inverse = solve_real(negative; polynomial_fallback=true, time_limit_sec=60)
    @test inverse.existence_proven && verify_real_exponential_certificate(negative, inverse.certificate; time_limit_sec=60)
    limited = solve_real(source; polynomial_fallback=true, max_pairs=1, time_limit_sec=60)
    @test limited.status === :resource_limit && limited.certificate === nothing &&
        !limited.existence_proven && !limited.infeasibility_proven
    @test !verify_real_exponential_certificate(source, result.certificate; time_limit_sec=0)
end

@testitem "XCSP3 unary exponential comparisons certify strict and reversed predicates" tags=[:real_affine] begin
    function fixture(domain, expression)
        parse_instance("""
            <instance format="XCSP3" type="NCSP">
              <variables><var id="x" type="real">$domain</var></variables>
              <constraints><intension>$expression</intension></constraints>
            </instance>
            """)
    end
    solve(model; kwargs...) = solve_real(model; polynomial_fallback=true, time_limit_sec=60, kwargs...)
    cases = (
        ("lt(exp(x),2)", "[0,1/2] ]3/4,1]", "]7/10,1]"),
        ("gt(2,pow(E,x))", "[0,1/2] ]3/4,1]", "]7/10,1]"),
        ("le(exp(x),2)", "[-1,0[ ]3/4,1]", "[7/10,1]"),
        ("gt(exp(x),2)", "]7/10,1]", "[-1,0[ ]1/4,1/2]"),
        ("le(2,exp(x))", "[1/4,1/2] ]7/10,1]", "[0,1/2]"),
        ("ge(exp(x),1)", "[0,0]", "[-1,0["),
        ("lt(1,exp(x))", "]0,1]", "[0,0]"),
        ("le(exp(x),1)", "[0,0]", "]0,1]"),
        ("not(eq(exp(x),1))", "]0,1]", "[0,0]"),
    )
    for (expression, accepting, rejecting) in cases
        source = fixture(accepting, expression)
        replay = parse_instance_json(write_instance_json(source; preserve_structure=false))
        accepted = solve(replay)
        @test accepted.status === :enclosure_proven && accepted.existence_proven && accepted.assignment === nothing
        @test verify_real_exponential_certificate(source, accepted.certificate; time_limit_sec=60)
        impossible = fixture(rejecting, expression)
        proved = solve(impossible)
        @test proved.infeasibility_proven && !proved.existence_proven && proved.assignment === nothing
        @test verify_real_exponential_certificate(impossible, proved.certificate; time_limit_sec=60)
        @test !verify_real_exponential_certificate(impossible, accepted.certificate; time_limit_sec=60)
    end
    narrow = fixture("[69/100,7/10]", "lt(exp(x),2)")
    limited = solve(narrow; max_pairs=1)
    @test limited.status === :resource_limit && limited.certificate === nothing &&
        !limited.existence_proven && !limited.infeasibility_proven
    @test solve(narrow).existence_proven
end

@testitem "XCSP3 exponential certificates preserve affine images and open endpoints" tags=[:real_affine] begin
    function fixture(domain, expression)
        parse_instance("""
            <instance format="XCSP3" type="NCSP">
              <variables><var id="x" type="real">$domain</var></variables>
              <constraints><intension>$expression</intension></constraints>
            </instance>
            """)
    end
    solve(model; kwargs...) = solve_real(model; polynomial_fallback=true, time_limit_sec=60, kwargs...)
    cases = (
        ("gt(exp(add(mul(-2,x),1)),2)", "]0,1/10]", "]1/5,1]"),
        ("lt(2,exp(add(mul(-2,x),1)))", "]0,1/10]", "]1/5,1]"),
        ("eq(exp(add(mul(-2,x),1)),2)", "]1/10,1/5[", "[-1,0] [1/5,1]"),
        ("lt(exp(neg(x)),1)", "]0,+infinity[", "[0,0]"),
        ("le(exp(neg(x)),1)", "[0,0]", "]-infinity,0["),
    )
    for (expression, accepting, rejecting) in cases
        source = fixture(accepting, expression)
        replay = parse_instance_json(write_instance_json(source; preserve_structure=false))
        accepted = solve(replay)
        @test accepted.status === :enclosure_proven && accepted.existence_proven && accepted.assignment === nothing
        @test verify_real_exponential_certificate(source, accepted.certificate; time_limit_sec=60)
        impossible = fixture(rejecting, expression)
        proved = solve(impossible)
        @test proved.infeasibility_proven && !proved.existence_proven
        @test verify_real_exponential_certificate(impossible, proved.certificate; time_limit_sec=60)
        @test !verify_real_exponential_certificate(impossible, accepted.certificate; time_limit_sec=60)
    end

    same = fixture("]0,1[", "lt(exp(add(mul(0,x),69/100)),2)")
    unresolved = solve(same; max_pairs=1)
    @test unresolved.status === :resource_limit && unresolved.certificate === nothing &&
        !unresolved.existence_proven && !unresolved.infeasibility_proven
    accepted = solve(same)
    @test accepted.existence_proven && verify_real_exponential_certificate(same, accepted.certificate)
    opposite = fixture("]0,1[", "ge(exp(add(mul(0,x),69/100)),2)")
    proved = solve(opposite)
    @test proved.infeasibility_proven && verify_real_exponential_certificate(opposite, proved.certificate)
    @test !verify_real_exponential_certificate(opposite, accepted.certificate)
end
