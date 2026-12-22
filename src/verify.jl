const _VERIFIABLE_CONSTRAINTS = (
    _COMPARISON_CONSTRAINTS..., _ROOTED_SUCCESSOR_CONSTRAINTS..., _COUNTED_SUCCESSOR_CONSTRAINTS...,
    :sum, :circuit, :extension,
    :regular, :mdd, :instantiation, :intension,
    _COUNTING_CONSTRAINTS..., :no_overlap, :cumulative,
    _CONNECTION_CONSTRAINTS..., :channel, :precedence, :bin_packing, :knapsack, :slide,
    :clause, :seqbin, :sequence, :stretch, :grammar, :sum_costs, :permutation, :flow,
    _LOGICAL_CONSTRAINTS...,
)

function _prepare_verifiable_constraint(constraint; max_grammar_work=_DEFAULT_GRAMMAR_WORK,
    prepare_logical_child=nothing, prepare_windows=nothing)
    constraint isa CoreConstraint && constraint.semantic === :adhoc &&
        throw(ArgumentError("use bind_adhoc with application handlers before verifying XCSP3 adhoc constraints"))
    constraint isa CoreConstraint &&
        constraint.semantic in _VERIFIABLE_CONSTRAINTS &&
        !hasproperty(constraint.arguments, :element) ||
        throw(ArgumentError("XCSP3 assignment verification is unavailable for this constraint form"))
    reification = _reification(constraint.attributes)
    attributes = isnothing(reification) ? constraint.attributes :
        filter(pair -> first(pair) != first(reification), constraint.attributes)
    allowed = constraint.semantic === :instantiation ? ("id", "class", "type", "cost") :
        constraint.semantic === :sum_costs ? ("id", "class", "defaultCost") :
        constraint.semantic in _COUNTED_SUCCESSOR_CONSTRAINTS ? ("id", "class", "countLoops") :
        constraint.semantic === :extension && hasproperty(constraint.arguments, :hybrid) ?
        ("id", "class", "type") : ("id", "class")
    all(name -> name in allowed, keys(attributes)) ||
        throw(ArgumentError("unsupported verification attributes on $(constraint.semantic)"))
    arguments = constraint.arguments
    if constraint.semantic in _LOGICAL_CONSTRAINTS
        prepare_child = isnothing(prepare_logical_child) ?
            child -> _prepare_verifiable_constraint(child; max_grammar_work) : prepare_logical_child
        children = get(arguments, :children, nothing)
        isnothing(children) &&
            throw(ArgumentError("XCSP3 $(constraint.semantic) verification requires parsed child constraints"))
        arguments = (children = map(prepare_child, children),)
    elseif prepare_windows !== nothing && constraint.semantic in (:slide, :seqbin)
        arguments = prepare_windows(constraint.semantic, arguments)
    elseif constraint.semantic === :slide
        arguments = merge(arguments, (; compiled = _prepare_verifiable_constraint(arguments.compiled; max_grammar_work)))
    elseif constraint.semantic === :seqbin
        prepare(template) = merge(template, (; compiled = _prepare_verifiable_constraint(template.compiled; max_grammar_work)))
        arguments = merge(arguments, (; hard = prepare(arguments.hard), soft = prepare(arguments.soft)))
    elseif constraint.semantic === :sequence
        arguments = merge(arguments, (; values = Set(arguments.values)))
    elseif constraint.semantic === :stretch
        arguments = merge(arguments, (; bounds = Dict(zip(arguments.values, arguments.widths)),
            allowed = isnothing(arguments.patterns) ? nothing : Set(arguments.patterns)))
    elseif constraint.semantic in (:regular, :mdd)
        bare = CoreConstraint(constraint.id, constraint.semantic, arguments, attributes)
        arguments = merge(arguments, (; prepared = prepare_language_constraint(bare)))
    elseif constraint.semantic === :grammar
        arguments = merge(arguments, (; prepared = _prepare_grammar(arguments; max_grammar_work)))
    elseif constraint.semantic === :sum_costs
        arguments = merge(arguments, (; index = _sum_cost_index(arguments)))
    end
    if isnothing(reification)
        return arguments === constraint.arguments ? constraint :
            CoreConstraint(constraint.id, constraint.semantic, arguments, attributes)
    end
    body = CoreConstraint(constraint.id, constraint.semantic, arguments, attributes)
    return _ReifiedConstraint(body, last(reification), Symbol(first(reification)))
end

function _integer_operand(value, assignment)
    _is_xcsp_integer(value) && return big(value)
    _is_scalar_reference(value) ||
        throw(ArgumentError("expected an integer or scalar variable reference"))
    return big(_assigned_integer(assignment, value))
end

function _compare_integer_condition(operator, left, right)
    operator === :eq && return left == right
    operator === :ne && return left != right
    operator === :lt && return left < right
    operator === :le && return left <= right
    operator === :gt && return left > right
    operator === :ge && return left >= right
    throw(ArgumentError("unsupported integer condition $operator"))
end

function _verify_core_constraint(constraint::CoreConstraint, assignment, domains = nothing)
    semantic = constraint.semantic
    semantic in _COMPARISON_CONSTRAINTS && return satisfies_comparison(constraint, assignment)
    semantic === :sum && return _satisfies_sum(constraint.arguments, assignment)
    semantic === :circuit && return satisfies_circuit(constraint, assignment)
    semantic in _ROOTED_SUCCESSOR_CONSTRAINTS &&
        return _satisfies_rooted_successors(semantic, constraint.arguments, assignment)
    semantic in _COUNTED_SUCCESSOR_CONSTRAINTS &&
        return _satisfies_counted_successors(semantic, constraint.arguments, assignment)
    semantic === :extension && return satisfies_extension(constraint, assignment)
    semantic === :instantiation && return satisfies_instantiation(constraint, assignment)
    semantic === :intension && return satisfies_intension(constraint, assignment)
    semantic in _COUNTING_CONSTRAINTS && return satisfies_counting(constraint, assignment)
    semantic in (:no_overlap, :cumulative) && return satisfies_scheduling(constraint, assignment)
    semantic in _CONNECTION_CONSTRAINTS && return satisfies_connection(constraint, assignment)
    semantic === :channel && return satisfies_channel(constraint, assignment)
    semantic === :precedence && return satisfies_precedence(constraint, assignment; domains)
    semantic in (:bin_packing, :knapsack) && return satisfies_packing(constraint, assignment)
    semantic === :slide && return _satisfies_slide(constraint.arguments, assignment, domains)
    semantic === :seqbin && return _satisfies_seqbin(constraint.arguments, assignment, domains)
    semantic === :sequence && return _satisfies_sequence(constraint.arguments, assignment)
    semantic === :stretch && return _satisfies_stretch(constraint.arguments, assignment)
    semantic === :grammar && return _satisfies_grammar(constraint.arguments, assignment)
    semantic === :sum_costs && return _satisfies_sum_costs(constraint.arguments, assignment, domains)
    semantic === :permutation && return _satisfies_permutation(constraint.arguments, assignment)
    semantic === :flow && return _satisfies_flow(constraint.arguments, assignment)
    semantic === :clause && return _satisfies_clause(constraint.arguments, assignment)
    semantic in _LOGICAL_CONSTRAINTS && return _satisfies_logical(constraint, assignment, domains)
    return satisfies_language_constraint(constraint.arguments.prepared, assignment)
end

function _specialized_objective_value(kind, terms, coefficients, assignment)
    values = if isnothing(coefficients)
        [_sum_value(term, assignment) for term in terms]
    else
        [_sum_value(term, assignment) * _sum_value(coefficient, assignment)
         for (term, coefficient) in zip(terms, coefficients)]
    end
    kind == Sum && return sum(values)
    kind == Minimum && return minimum(values)
    kind == Maximum && return maximum(values)
    kind == NValues && return length(Set(values))
    kind == Lex && return Tuple(values)
    throw(ArgumentError("unsupported specialized objective type $kind"))
end

function _objective_terms(text, layouts)
    terms = _SumOperand[]
    for token in _sum_tokens(text, layouts)
        term = _sum_operand(token)
        isnothing(term) && throw(ArgumentError("invalid objective operand $token"))
        _validate_sum_operand(term)
        push!(terms, term)
    end
    isempty(terms) && throw(ArgumentError("a specialized objective requires operands"))
    return terms
end

function _specialized_objective_parts(kind, terms, coefficients)
    if !isnothing(coefficients)
        length(coefficients) == length(terms) ||
            throw(DimensionMismatch("objective requires one coefficient per operand"))
        foreach(_validate_sum_operand, coefficients)
    end
    return (; kind, terms, coefficients)
end

function _specialized_objective(objective::Union{MinimizeObjective,MaximizeObjective}, layouts)
    terms = _objective_terms(join(_instance_reference.(objective.variables), ' '), layouts)
    coefficients = isempty(objective.coefficients) ? nothing : objective.coefficients
    return _specialized_objective_parts(objective.type, terms, coefficients)
end

function _specialized_objective_evaluator(objective, layouts)
    (; kind, terms, coefficients) = _specialized_objective(objective, layouts)
    return assignment -> _specialized_objective_value(kind, terms, coefficients, assignment)
end

function _objective_evaluator(objective::Union{MinimizeObjective,MaximizeObjective}, layouts)
    if objective.type == Expression
        expression = parse_expression(objective.expression)
        return assignment -> _expression_integer(evaluate_expression(expression, assignment))
    end
    return _specialized_objective_evaluator(objective, layouts)
end

function _objective_combination(instance)
    count = isnothing(instance.objectives) ? 0 : length(instance.objectives)
    source = _instance_metadata(instance, "source")
    attributes = _section_attributes(_instance_section(source, "objectives"))
    value = get(attributes, "combination", nothing)
    if count <= 1
        isnothing(value) || throw(ArgumentError("XCSP3 objective combination requires multiple objectives"))
        return :scalar
    end
    isnothing(value) && return :pareto
    value in ("lexico", "pareto") || throw(ArgumentError("unsupported XCSP3 objective combination $value"))
    return Symbol(value)
end

_objective_minimizes(objective) =
    objective isa MinimizeObjective || (objective isa GenericObjective && objective.sense === :minimize)

function _specialized_objective(objective::GenericObjective, layouts)
    element = objective.element
    type = get(_OBJECTIVE_TYPES, get(element.attributes, "type", ""), nothing)
    !isnothing(type) && type != Expression &&
        all(name -> name in ("id", "type"), keys(element.attributes)) ||
        throw(ArgumentError("unsupported XCSP3 objective form"))
    tags = [child.tag for child in element.children]
    tags == ["list", "coeffs"] && isempty(element.text) &&
        all(child -> isempty(child.attributes) && isempty(child.children), element.children) ||
        throw(ArgumentError("unsupported XCSP3 objective structure"))
    terms = _objective_terms(element.children[1].text, layouts)
    coefficients = _sum_coefficients(element.children[2].text, layouts, length(terms))
    isnothing(coefficients) && throw(ArgumentError("invalid objective coefficient"))
    return _specialized_objective_parts(type, terms, coefficients)
end

_objective_evaluator(objective::GenericObjective, layouts) =
    _specialized_objective_evaluator(objective, layouts)

"""
    objective_value(objective, assignment; instance=nothing)

Evaluate a scalar variable or integer literal objective, or a specialized
integer objective. Integer arithmetic is exact. A lex objective returns an
ordered tuple. Pass the instance to resolve compact array references.
"""
objective_value(objective::AbstractObjective, assignment; instance::Union{Nothing,Instance} = nothing) =
    _objective_evaluator(objective, _solution_array_layouts(instance))(assignment)

_domain_cardinality(value::Integer) = 1
function _domain_cardinality(interval::Tuple)
    first(interval) <= last(interval) ||
        throw(ArgumentError("cannot enumerate a decreasing XCSP3 domain interval"))
    return big(last(interval)) - big(first(interval)) + 1
end

function _integer_witness_scope(constraints, objectives, layouts, domains, check_time)
    scope = Set{String}()
    try
        for constraint in constraints
            check_time()
            _quantified_scope!(scope, constraint, domains, identity)
        end
        for objective in something(objectives, ())
            check_time()
            if objective isa Union{MinimizeObjective,MaximizeObjective} && objective.type === Expression
                _quantified_scope!(scope, parse_expression(objective.expression), domains, identity)
            else
                (; terms, coefficients) = _specialized_objective(objective, layouts)
                _quantified_scope!(scope, (terms, coefficients), domains, identity)
            end
        end
    catch error
        # Unresolved scopes conservatively require every declared value.
        error isa ArgumentError || rethrow()
        return Set(keys(domains))
    end
    return scope
end

function _integer_proof_domains(constraints, objectives, layouts, domains, assignment, check_time)
    scope = _integer_witness_scope(constraints, objectives, layouts, domains, check_time)
    search_domains = copy(domains)
    for name in keys(domains)
        check_time()
        name in scope && continue
        value = get(assignment, name, nothing)
        if isnothing(value)
            delete!(search_domains, name)
        else
            search_domains[name] = DomainValue[value]
        end
    end
    return search_domains
end

function _prove_integer_optimum(constraints, objective, evaluate, assignment, domains, search_domains,
    cost, budget, check_time)
    names = String[]
    for name in sort!(collect(keys(search_domains)))
        check_time()
        domain = search_domains[name]
        isempty(domain) && return :proven
        sum(_domain_cardinality, domain) == 1 || push!(names, name)
    end
    choices = [
        Iterators.flatten((entry isa Tuple ? (first(entry):last(entry)) : (entry,)) for entry in search_domains[name])
        for name in names
    ]
    minimize = objective isa MinimizeObjective ||
               (objective isa GenericObjective && objective.sense === :minimize)
    visited = 0
    for values in Iterators.product(choices...)
        check_time()
        visited >= budget && return :budget_exceeded
        visited += 1
        for (name, value) in zip(names, values)
            assignment[name] = value
        end
        all(constraint -> _verify_core_constraint(constraint, assignment, domains), constraints) || continue
        alternative = evaluate(assignment)
        (minimize ? alternative < cost : alternative > cost) && return :refuted
    end
    check_time()
    return :proven
end

"""
    verify_solution(instance, solution; optimality_budget=0, max_bound_pairs=100000,
        smt_optimality=false, max_steps=100000, time_limit_sec=1.0)

Check all supported constraints against the reported integer assignment and
recalculate a scalar COP objective or the implicit WCSP cost. Returns feasibility, objective value
and cost agreement. A positive `optimality_budget` and `time_limit_sec` bound
exact enumeration of finite assignments for an optimum claim. A better
feasible assignment refutes the claim as soon as it is found. Finite bounds implied by affine
constraints can also enclose the search. If an endpoint remains infinite,
the optimality claim remains unverified. Exhausting the affine projection pair
budget returns `:budget_exceeded`. An unresolved general grammar
raises a rewrite-budget error. Unsupported forms and missing required values
also raise an error.
The deadline also applies to affine bound projection.
For a scalar COP or WCSP optimum claim, set `smt_optimality=true` to use the optional Z3
profile instead of enumeration. This can certify or refute the claim over
infinite domains, with `max_steps` and `time_limit_sec` bounding the proof.
"""
function verify_solution(instance::Instance, solution::IntegerSolution; optimality_budget::Integer = 0,
    max_grammar_work::Integer = _DEFAULT_GRAMMAR_WORK, max_bound_pairs::Integer = _DEFAULT_INTEGER_BOUND_PAIRS,
    smt_optimality::Bool = false, max_steps::Integer = 100000, time_limit_sec::Real = 1.0)
    instance.type in ("CSP", "COP", "WCSP") ||
        throw(ArgumentError("integer verification requires a CSP, COP or WCSP"))
    optimality_budget >= 0 || throw(ArgumentError("optimality budget must be nonnegative"))
    _validate_integer_bound_pairs(max_bound_pairs)
    (smt_optimality || instance.type == "WCSP" || optimality_budget > 0) &&
        _validate_valued_search_limits(max_steps, time_limit_sec)
    if instance.type == "WCSP"
        return _verify_weighted_result(instance, solution;
            optimality_budget, max_grammar_work, max_bound_pairs, smt_optimality, max_steps, time_limit_sec)
    end
    smt_optimality && instance.type == "CSP" &&
        throw(ArgumentError("XML SMT optimum verification requires a COP or WCSP"))
    layouts = _solution_array_layouts(instance)
    relaxed = any(_is_relaxed_integer_source, instance.constraints)
    initial_constraints = relaxed ? nothing : _prepare_integer_constraints(instance, layouts, nothing; max_grammar_work)
    prove_natively = solution.kind === :optimum && optimality_budget > 0 && !smt_optimality
    uses_domains = relaxed || any(_constraint_needs_domains, initial_constraints)
    domains = prove_natively || uses_domains ? Dict{String,_IntegerWitnessDomain}() : nothing
    _validate_solution(solution, instance, layouts; assessed_domains = domains)
    constraints = relaxed ? _prepare_integer_constraints(instance, layouts, domains; max_grammar_work) :
        something(initial_constraints)
    assignment = solution_assignment(solution)
    objectives = instance.objectives
    try
        # Check each constraint so that an unsupported form cannot hide behind an early violation.
        feasible = true
        for constraint in constraints
            _validate_constraint_domains(constraint, domains)
            feasible &= _verify_core_constraint(constraint, assignment, domains)
        end
        if instance.type == "CSP"
            (isnothing(objectives) || isempty(objectives)) ||
                throw(ArgumentError("a CSP cannot declare objectives"))
            return (; feasible, objective_value = nothing, cost_matches = nothing, optimality = :not_claimed)
        end
        !isnothing(objectives) && length(objectives) == 1 ||
            throw(ArgumentError("integer result verification requires one objective"))
        objective = only(objectives)
        evaluate = _objective_evaluator(objective, layouts)
        cost = evaluate(assignment)
        cost isa Integer || throw(ArgumentError("the integer result format requires a scalar objective cost"))
        cost_matches = cost == solution.cost
        optimality = solution.kind === :optimum ? :unverified : :not_claimed
        if solution.kind === :optimum && (prove_natively || smt_optimality)
            if !feasible || !cost_matches
                optimality = :invalid_claim
            elseif smt_optimality
                optimality = _prove_smt_cop_optimum(instance, assignment, cost, max_steps, time_limit_sec;
                    max_grammar_work)
            else
                declared = domains::Dict{String,_IntegerWitnessDomain}
                check_time = _integer_bound_deadline(time_ns(), time_limit_sec)
                optimality = try
                    check_time()
                    projected = _integer_proof_domains(constraints, objectives, layouts, declared, assignment, check_time)
                    search_domains = _finite_integer_search_domains((; names = sort!(collect(keys(projected))),
                        domains = projected, constraints); max_bound_pairs, check_time)
                    isnothing(search_domains) ? :unverified :
                        _prove_integer_optimum(constraints, objective, evaluate, assignment,
                            declared, search_domains, cost, optimality_budget, check_time)
                catch error
                    error isa _IntegerBoundLimit || rethrow()
                    :budget_exceeded
                end
            end
        end
        return (; feasible, objective_value = cost, cost_matches, optimality)
    catch error
        error isa KeyError || rethrow()
        throw(ArgumentError("solution is missing a required value for $(error.key)"))
    end
end

@testitem "XCSP3 integer witnesses in unbounded scalar and array domains" tags=[:solution, :variables] begin
    using XCSP3
    huge = big(typemax(Int)) + 10
    xml = """
        <instance format="XCSP3" type="COP">
          <variables>
            <var id="x">-infinity..-2 5 $huge..+infinity</var><var id="y" as="x"/>
            <array id="a" size="[3]" startIndex="3">
              <domain for="a[3]">-infinity..-2</domain><domain for="a[5]">4..6</domain>
            </array>
            <array id="b" size="[3]" startIndex="7" as="a"/>
          </variables>
          <constraints>
            <allEqual>x y</allEqual><intension>eq(add(a[3],b[7]),-6)</intension>
            <intension>ge(b[9],a[5])</intension>
            <sumCosts defaultCost="3"><list>x y</list><literals cost="5">(x,$huge)</literals>
              <condition>(eq,8)</condition></sumCosts>
          </constraints>
          <objectives><minimize>add(x,y,b[9])</minimize></objectives>
        </instance>
        """
    source = parse_instance(xml)
    model_forms = (source, parse_instance(write_instance(source; preserve_structure = false)),
        parse_instance_json(write_instance_json(source)))
    cost = 2huge + 6
    result(values; declared_cost = cost) = """
        <instantiation type="optimum" cost="$declared_cost">
          <list>x y a[] b[]</list><values>$values</values>
        </instantiation>
        """
    values = "$huge $huge -3 * 4 -3 * 6"
    expected = Dict("x" => huge, "y" => huge, "a[3]" => -3, "a[5]" => 4, "b[7]" => -3, "b[9]" => 6)
    for model in model_forms
        candidate = parse_solution(result(values); instance = model)
        @test solution_assignment(candidate) == expected
        @test parse_solution(write_solution(candidate); instance = model) == candidate
        @test verify_solution(model, candidate; optimality_budget = 100, time_limit_sec = 60) ==
            (; feasible = true, objective_value = cost, cost_matches = true, optimality = :unverified)
        @test verify_integer_assignment(model, expected)
        @test verify_integer_assignment(model, expected; objective_value = cost)
        @test !verify_integer_assignment(model, expected; objective_value = cost + 1)
        @test !verify_integer_assignment(model, expected; objective_value = cost, require_optimality = true)
        @test !verify_integer_assignment(model, merge(expected, Dict("x" => 4)))
        @test !verify_integer_assignment(model, merge(expected, Dict("a[4]" => 0)))
        @test !verify_integer_assignment(model, filter(pair -> first(pair) != "b[7]", expected))
        @test !verify_integer_assignment(model, merge(expected, Dict("x" => 5, "y" => 5)))
        @test_throws ArgumentError verify_integer_assignment(model, expected; max_variables = 7)
        invalid_claim = parse_solution(result(values; declared_cost = cost + 1); instance = model)
        @test verify_solution(model, invalid_claim; optimality_budget = 100).optimality === :invalid_claim
        violated = parse_solution(result("$huge $huge -4 * 4 -3 * 6"); instance = model)
        @test !verify_solution(model, violated).feasible
    end
    for invalid in ("4 $huge -3 * 4 -3 * 6", "$huge $huge -1 * 4 -3 * 6",
        "$huge $huge -3 0 4 -3 * 6", "$huge $huge -3 * 4 -3 * 7")
        @test_throws ArgumentError parse_solution(result(invalid); instance = source)
    end
    model = parse_instance(replace(xml, "-infinity..-2 5" => "-infinity..-2 -2"))
    @test_throws ArgumentError parse_solution(result(values); instance = model)
    model = parse_instance(replace(xml, "size=\"[3]\" startIndex=\"7\"" => "size=\"[4]\" startIndex=\"7\""))
    @test_throws ArgumentError write_instance(model; preserve_structure = false)
    no_default = parse_instance(replace(xml, " defaultCost=\"3\"" => ""))
    @test_throws ArgumentError verify_integer_assignment(no_default, expected)
    matrix_xml = replace(xml, " defaultCost=\"3\"" => "",
        "<literals cost=\"5\">(x,$huge)</literals>" => "<costMatrix>(3)(3)</costMatrix>")
    @test_throws ArgumentError verify_integer_assignment(parse_instance(matrix_xml), expected)
    combined = parse_instance(replace(xml, "<objectives><minimize>add(x,y,b[9])</minimize></objectives>" =>
        "<objectives combination=\"lexico\"><minimize>x</minimize><maximize>b[9]</maximize></objectives>"))
    @test verify_integer_assignment(combined, expected; objective_value = [huge, 6])
    @test !verify_integer_assignment(combined, expected; objective_value = [huge, 5])
    @test_throws ArgumentError solve_integer(source; time_limit_sec = 60)

    begin
        import z3_jll
        # sumCosts fixes x = y = huge. The smallest possible b[9] is a[5] = 4.
        best_cost = 2huge + 4
        optimal_values = "$huge $huge -3 * 4 -3 * 4"
        for model in model_forms
            solved = solve_affine_integer(model; time_limit_sec = 60)
            @test solved.optimality_proven && solved.objective_value == solved.objective_bound == best_cost
            @test Set(keys(solved.assignment)) == Set(keys(expected))
            @test verify_integer_assignment(model, solved.assignment; objective_value = best_cost)
            candidate = parse_solution(result(optimal_values; declared_cost = best_cost); instance = model)
            checked = verify_solution(model, candidate; smt_optimality = true, time_limit_sec = 60)
            @test checked == (; feasible = true, objective_value = best_cost, cost_matches = true, optimality = :proven)
            suboptimal = parse_solution(result(values); instance = model)
            @test verify_solution(model, suboptimal; smt_optimality = true, time_limit_sec = 60).optimality === :refuted
        end
    end
end

@testitem "XCSP3 exact solution verification and objective costs" tags=[:solution, :objectives, :core] begin
    using XCSP3

    huge = big(typemax(Int)) + 2
    name = "b[0]"
    xml = """
    <instance format="XCSP3" type="COP">
      <variables><array id="b" size="[2]">0..$huge</array>
        <var id="n">1..2</var><var id="a">0..1</var><var id="optional">0..1</var>
      </variables>
      <constraints>
        <allDifferent><list>b[]</list><except>0</except></allDifferent>
        <sum><list>b[]</list><coeffs>2 n</coeffs><condition>(eq,$(2huge))</condition></sum>
        <extension><list>b[1] a</list><supports>(0,0)(0,1)</supports></extension>
        <instantiation><list>n</list><values>2</values></instantiation>
        <regular><list>a</list><transitions>(s,0,t)(s,1,t)</transitions><start>s</start><final>t</final></regular>
        <mdd><list>a</list><transitions>(s,0,t)</transitions></mdd>
      </constraints>
      <objectives><minimize type="sum"><list>b[]</list><coeffs>n $huge</coeffs></minimize></objectives>
    </instance>
    """
    instance = parse_instance(xml)
    scope = [name, "b[1]", "n", "a", "optional"]
    values = [huge, 0, 2, 0, nothing]
    result = IntegerSolution(:optimum, scope, values; cost = 2huge)
    @testset "solution/integer_cop_optimum" begin
        checked = verify_solution(instance, result)
        @test checked == (feasible = true, objective_value = 2huge, cost_matches = true, optimality = :unverified)
        parsed = parse_solution(write_solution(result); instance)
        @test verify_solution(instance, parsed) == checked
    end
    @testset "solution/integer_cop_solution" begin
        bad_cost = IntegerSolution(:solution, scope, values; cost = 2huge - 1)
        parsed = parse_solution(write_solution(bad_cost); instance)
        @test verify_solution(instance, parsed) ==
              (feasible = true, objective_value = 2huge, cost_matches = false, optimality = :not_claimed)
    end
    @test !verify_solution(instance, IntegerSolution(:solution, scope, [huge, 0, 2, 1, nothing]; cost = 2huge)).feasible
    @testset "undefined_variables/omitted_or_wildcard_useless_result" begin
        without_optional = IntegerSolution(:solution, scope[1:end-1], values[1:end-1]; cost = 2huge)
        wildcard = IntegerSolution(:solution, scope, values; cost = 2huge)
        @test validate_solution(without_optional; instance)
        @test validate_solution(wildcard; instance)
        expected = (feasible = true, objective_value = 2huge, cost_matches = true, optimality = :not_claimed)
        @test verify_solution(instance, parse_solution(write_solution(without_optional); instance)) == expected
        @test verify_solution(instance, parse_solution(write_solution(wildcard); instance)) == expected
        @test_throws ArgumentError verify_solution(instance,
            IntegerSolution(:solution, scope, [huge, 0, 2, nothing, nothing]; cost = 2huge))
    end

    csp = parse_instance("""
    <instance format="XCSP3" type="CSP"><variables><array id="b" size="[2]">0..1</array></variables>
      <constraints><circuit>b[]</circuit></constraints>
    </instance>
    """)
    @testset "solution/integer_csp" begin
        csp_solution = IntegerSolution(:solution, ["b[0]", "b[1]"], [1, 0])
        @test verify_solution(csp, parse_solution(write_solution(csp_solution); instance=csp)) ==
            (feasible = true, objective_value = nothing, cost_matches = nothing, optimality = :not_claimed)
        @test !verify_solution(csp, IntegerSolution(:solution, ["b[0]", "b[1]"], [0, 1])).feasible
    end

    assignment = Dict("x" => huge, "y" => 2)
    for (kind, expected) in (
        (Sum, 2huge - 2), (Minimum, -2), (Maximum, 2huge),
        (NValues, 2), (Lex, (2huge, -2)),
    )
        @test objective_value(MaximizeObjective("cost", kind, ["x", "y"], [2, -1]), assignment) == expected
    end
    @test objective_value(MinimizeObjective("cost", "x"), assignment) == huge
    @test objective_value(MinimizeObjective("cost", string(huge)), assignment) == huge
    @test objective_value(only(instance.objectives), solution_assignment(result); instance) == 2huge
    @test_throws ArgumentError verify_solution(parse_instance(replace(xml, "type=\"sum\"" => "type=\"lex\"")), result)

    reified = replace(xml, "<extension>" => "<extension reifiedBy=\"a\">")
    lifted = replace(xml, "<except>0</except>" => "<list>n a</list>")
    matrix = replace(xml, "<list>b[]</list><except>0</except>" => "<matrix>(b[0],b[1])(n,a)</matrix>")
    @test !verify_solution(parse_instance(reified), result).feasible
    @test verify_solution(parse_instance(lifted), result).feasible
    @test !verify_solution(parse_instance(matrix), result).feasible

    gram = replace(xml, "<mdd>" => "<grammar>", "</mdd>" => "</grammar>")
    @test_throws ArgumentError verify_solution(parse_instance(gram), result)

    bounded = """
    <instance format="XCSP3" type="COP">
      <variables><var id="x">0..2</var><var id="y">0..2</var><var id="unused">0..$huge</var></variables>
      <constraints><sum><list>x y</list><condition>(ge,3)</condition></sum></constraints>
      <objectives><minimize type="sum">x y</minimize></objectives>
    </instance>
    """
    minimum_model = parse_instance(bounded)
    maximum_model = parse_instance(replace(bounded, "minimize" => "maximize"))
    feasible_minimum = IntegerSolution(:solution, ["x", "y"], [2, 2]; cost = 4)
    @test verify_solution(minimum_model,
        parse_solution(write_solution(feasible_minimum); instance=minimum_model)) ==
        (feasible = true, objective_value = 4, cost_matches = true, optimality = :not_claimed)
    optimal_minimum = IntegerSolution(:optimum, ["x", "y"], [1, 2]; cost = 3)
    optimal_maximum = IntegerSolution(:optimum, ["x", "y"], [2, 2]; cost = 4)
    parsed_minimum = parse_solution(write_solution(optimal_minimum); instance=minimum_model)
    @test verify_solution(minimum_model, parsed_minimum; optimality_budget = 9, time_limit_sec = 60.0).optimality === :proven
    @test verify_solution(minimum_model, optimal_minimum; optimality_budget = 8, time_limit_sec = 60.0).optimality === :budget_exceeded
    @test verify_solution(minimum_model, optimal_minimum; optimality_budget = 9, time_limit_sec = 0) ==
        (; feasible = true, objective_value = 3, cost_matches = true, optimality = :budget_exceeded)
    @test verify_solution(minimum_model, optimal_maximum; optimality_budget = 9, time_limit_sec = 60.0).optimality === :refuted
    @test verify_solution(maximum_model, optimal_maximum; optimality_budget = 9, time_limit_sec = 60.0).optimality === :proven
    @test verify_solution(maximum_model, optimal_minimum; optimality_budget = 9, time_limit_sec = 60.0).optimality === :refuted
    invalid_cost = IntegerSolution(:optimum, ["x", "y"], [1, 2]; cost = 4)
    infeasible = IntegerSolution(:optimum, ["x", "y"], [0, 2]; cost = 2)
    @test verify_solution(minimum_model, invalid_cost; optimality_budget = 9).optimality === :invalid_claim
    @test verify_solution(minimum_model, infeasible; optimality_budget = 9).optimality === :invalid_claim
    @test_throws ArgumentError verify_solution(minimum_model, optimal_minimum; optimality_budget = -1)

    padded = replace(bounded, "0..$huge" => "-infinity..+infinity")
    padded_model = parse_instance(padded)
    full_claim = IntegerSolution(:optimum, ["x", "y", "unused"], [1, 2, huge]; cost = 3)
    full = solution_assignment(full_claim)
    for model in (minimum_model, padded_model, parse_instance_json(write_instance_json(padded_model)))
        replay = parse_solution(write_solution(full_claim); instance = model)
        @test verify_solution(model, replay; optimality_budget = 9, time_limit_sec = 60).optimality === :proven
        @test verify_integer_assignment(model, full; objective_value = 3, require_optimality = true,
            max_assignments = 9, time_limit_sec = 60)
        partial = Dict("x" => 1, "y" => 2)
        @test verify_integer_assignment(model, partial; objective_value = 3, require_optimality = true,
            max_assignments = 9, time_limit_sec = 60)
        @test verify_integer_assignment(model, merge(partial, Dict("unused" => nothing)))
        @test !verify_integer_assignment(model, merge(partial, Dict("unknown" => nothing)))
        @test !verify_integer_assignment(model, merge(partial, Dict("y" => nothing)))
        @test !verify_integer_assignment(model, Dict("x" => 2, "y" => 2); objective_value = 4,
            require_optimality = true, max_assignments = 9, time_limit_sec = 60)
    end
    reads_padding = parse_instance(replace(padded, """<minimize type="sum">x y</minimize>""" =>
        "<minimize>add(x,y,unused)</minimize>"))
    required_claim = IntegerSolution(:optimum, ["x", "y", "unused"], [1, 2, huge]; cost = 3 + huge)
    @test verify_solution(reads_padding, required_claim;
        optimality_budget = 9, time_limit_sec = 60).optimality === :unverified
    @test !verify_integer_assignment(reads_padding, full; objective_value = 3 + huge,
        require_optimality = true, max_assignments = 9, time_limit_sec = 60)
    @test !verify_integer_assignment(reads_padding, Dict("x" => 1, "y" => 2))
    reified_padding = parse_instance(replace(bounded, "0..$huge" => "0..1", "<sum>" => "<sum reifiedBy=\"unused\">"))
    @test !verify_integer_assignment(reified_padding, Dict("x" => 1, "y" => 2))
    @test verify_integer_assignment(reified_padding, Dict("x" => 1, "y" => 2, "unused" => 1))

    wide_model = parse_instance("""
        <instance format="XCSP3" type="COP">
          <variables><var id="wide">0..$huge</var></variables>
          <constraints/><objectives><minimize>wide</minimize></objectives>
        </instance>
        """)
    for (value, conclusion) in ((0, :budget_exceeded), (huge, :refuted))
        claim = IntegerSolution(:optimum, ["wide"], [value]; cost = value)
        replay = parse_solution(write_solution(claim); instance = wide_model)
        checked = verify_solution(wide_model, replay; optimality_budget = 1, time_limit_sec = 60)
        @test checked.feasible && checked.cost_matches && checked.optimality === conclusion
    end

    relaxed = parse_instance("""
        <instance format="XCSP3" type="COP">
          <variables><var id="x">0..1</var><var id="z">0..1</var></variables>
          <constraints><intension type="soft"><function>abs(x)</function><cost>z</cost></intension></constraints>
          <objectives><minimize>z</minimize></objectives>
        </instance>
        """)
    for (value, conclusion) in ((0, :proven), (1, :refuted))
        report = IntegerSolution(:optimum, ["x", "z"], [value, value]; cost = value)
        verified_claim = verify_solution(relaxed, report; optimality_budget = 4)
        @test verified_claim.feasible && verified_claim.cost_matches
        @test verified_claim.optimality === conclusion
    end
end

@testitem "XCSP3 SMT checks scalar COP XML optima over infinite domains" tags=[:solution, :integer_smt] begin
    using XCSP3
    origin = big(10)^25
    source = """
        <instance format="XCSP3" type="COP"><variables>
          <var id="x">-infinity..+infinity</var><var id="unused">-infinity..+infinity</var>
          </variables><constraints><intension>ne(x,$origin)</intension></constraints>
          <objectives><minimize>pow(sub(x,$origin),2)</minimize></objectives>
        </instance>
        """
    model = parse_instance(source)
    optimum = IntegerSolution(:optimum, ["x", "unused"], [origin + 1, nothing]; cost = 1)
    other = IntegerSolution(:optimum, ["x"], [origin + 2]; cost = 4)
    wrong = IntegerSolution(:optimum, ["x"], [origin + 1]; cost = 2)
    infeasible = IntegerSolution(:optimum, ["x"], [origin]; cost = 0)
    ordinary = IntegerSolution(:solution, ["x"], [origin + 1]; cost = 1)
    @test verify_solution(model, optimum; optimality_budget = 6).optimality === :unverified
    @test verify_solution(model, optimum; smt_optimality = true, max_steps = 0).optimality === :budget_exceeded
    @test verify_solution(model, optimum; smt_optimality = true, time_limit_sec = 0).optimality === :budget_exceeded
    @test verify_solution(model, wrong; smt_optimality = true).optimality === :invalid_claim
    @test verify_solution(model, infeasible; smt_optimality = true).optimality === :invalid_claim
    @test verify_solution(model, ordinary; smt_optimality = true).optimality === :not_claimed
    begin
        import z3_jll
        for instance in (model, parse_instance(write_instance(model; preserve_structure = false)),
                parse_instance_json(write_instance_json(model)))
            report = parse_solution(write_solution(optimum); instance)
            @test verify_solution(instance, report; smt_optimality = true, time_limit_sec = 60) ==
                (; feasible = true, objective_value = 1, cost_matches = true, optimality = :proven)
            @test verify_solution(instance, other; smt_optimality = true, time_limit_sec = 60).optimality === :refuted
        end
        unbounded = parse_instance(replace(source, "minimize" => "maximize"))
        @test verify_solution(unbounded, optimum; smt_optimality = true, time_limit_sec = 60).optimality === :refuted
        bounded_max = parse_instance(replace(source, "minimize" => "maximize",
            "pow(sub(x,$origin),2)" => "neg(pow(sub(x,$origin),2))"))
        maximum_report = IntegerSolution(:optimum, ["x"], [origin+1]; cost = -1)
        @test verify_solution(bounded_max, maximum_report; smt_optimality = true, time_limit_sec = 60).optimality === :proven
        incomplete = parse_instance(replace(source, "pow(sub(x,$origin),2)" =>
            "if(gt(x,$origin),pow(sub(x,$origin),2),unused)"))
        @test_throws ArgumentError verify_solution(incomplete, optimum; smt_optimality = true, time_limit_sec = 60)
    end
end

@testitem "XCSP3 logical verification requires parsed children" tags=[:solution, :core] begin
    using XCSP3

    child = CoreConstraint(nothing, :intension,
        (expression = parse_expression("eq(x,0)"), wrapped = false))
    logical = CoreConstraint(nothing, :and, (children = CoreConstraint[child],))
    prepared = XCSP3._prepare_verifiable_constraint(logical)
    @test prepared isa CoreConstraint
    @test prepared.semantic === :and
    @test length(prepared.arguments.children) == 1
    @test first(prepared.arguments.children).semantic === :intension
    malformed = CoreConstraint(nothing, :and,
        (expression = parse_expression("eq(x,0)"), wrapped = false))
    @test_throws ArgumentError XCSP3._prepare_verifiable_constraint(malformed)
end
