const _DiscreteSolutionValue = Union{_InstantiationValue,String,Set{_SetAtom}}

_solution_discrete_value(value::Nothing) = nothing
_solution_discrete_value(value::AbstractString) = _symbolic_atom(value)
function _solution_discrete_value(value::AbstractSet)
    all(_is_xcsp_integer, value) && return Set{_SetAtom}(_solution_discrete_value(atom) for atom in value)
    all(atom -> atom isa AbstractString, value) ||
        throw(ArgumentError("XCSP3 sets require integer or symbolic atoms of one type"))
    return Set{_SetAtom}(_symbolic_atom(atom) for atom in value)
end

function _solution_discrete_value(value)
    _is_xcsp_integer(value) || throw(ArgumentError("unsupported XCSP3 discrete solution value"))
    return value isa Int ? value : BigInt(value)
end

"""
    DiscreteSolution(kind, list, values; cost=nothing)

An ordered XCSP3 result containing integers, symbolic names or finite sets of
integers or symbols. Use `nothing` for an omitted value in the XML exchange.
Costs are exact integers and are required for an optimum claim.
"""
struct DiscreteSolution
    kind::Symbol
    list::Vector{String}
    values::Vector{_DiscreteSolutionValue}
    cost::Union{Nothing,DomainInteger}

    function DiscreteSolution(kind::Symbol, list, values; cost = nothing)
        _validate_instantiation_shape(list, values)
        kind in (:solution, :optimum) || throw(ArgumentError("unknown XCSP3 solution type"))
        if isnothing(cost)
            kind === :optimum && throw(ArgumentError("an XCSP3 optimum requires a cost"))
        else
            _is_xcsp_integer(cost) || throw(ArgumentError("XCSP3 solution cost must be an integer"))
        end
        return new(kind, String[name for name in list],
            _DiscreteSolutionValue[_solution_discrete_value(value) for value in values],
            _solution_discrete_value(cost))
    end
end

Base.:(==)(left::DiscreteSolution, right::DiscreteSolution) =
    left.kind === right.kind && left.list == right.list &&
    left.values == right.values && left.cost == right.cost

_discrete_variable_kind(variable::GenericVariable) = variable.kind
_discrete_variable_kind(variable) = :integer
_discrete_reference_id(reference) = first(split(reference, '['; limit=2))

function _read_discrete_solution(kind, list, text, cost, instance)
    kinds = Dict(variable.id => _discrete_variable_kind(variable) for variable in instance.variables)
    tokens = r"(?<!\S)(?:\{[^{}]*\}|[^\s{}]+)(?!\S)"
    isempty(strip(replace(text, tokens => ""))) || throw(ArgumentError("malformed XCSP3 result values"))
    values = _DiscreteSolutionValue[]
    for item in eachmatch(tokens, text)
        length(values) < length(list) || throw(DimensionMismatch("instantiation contains too many values"))
        token = item.match
        name = list[length(values) + 1]
        type = get(kinds, _discrete_reference_id(name), nothing)
        if token == "*"
            push!(values, nothing)
        elseif type === :integer
            append!(values, _read_instantiation_values(token, length(list) - length(values)))
        elseif type === :symbolic
            push!(values, _symbolic_atom(token))
        elseif type in (:set, :symbolic_set)
            push!(values, _solution_discrete_value(_parse_set_literal(token, type, Returns(nothing))))
        else
            throw(ArgumentError("unknown or unsupported XCSP3 solution variable $name"))
        end
    end
    solution = DiscreteSolution(kind, list, values; cost)
    validate_solution(solution; instance)
    return solution
end

function _discrete_value_matches(value, domain::_FiniteSetDomain)
    atom_matches = domain.kind === :set ? _is_xcsp_integer : atom -> atom isa AbstractString
    return !domain.empty_domain && value isa AbstractSet && all(atom_matches, value) &&
        issubset(domain.required, value) &&
        all(atom -> atom in domain.required || atom in domain.possible, value)
end

"""Validate the structure and declared domains of a discrete XCSP3 result."""
function validate_solution(solution::DiscreteSolution; instance::Union{Nothing,Instance} = nothing,
    max_variables::Integer = 10000, max_domain_values::Integer = 100000)
    _validate_instantiation_shape(solution.list, solution.values)
    isnothing(instance) && return true
    instance.type in ("CSP", "COP") || throw(ArgumentError("discrete solution exchange requires a CSP or COP"))
    _validate_solution_kind(solution, instance)
    layouts = _solution_array_layouts(instance)
    declarations = _alias_source_declarations(instance)
    variables = Dict(variable.id => (variable, position) for (position, variable) in enumerate(instance.variables))
    array_domains = Dict{String,_SolutionArrayDomains}()
    symbolic = _symbolic_domains(filter(_is_symbolic_variable, instance.variables),
        layouts, max_variables, max_domain_values)
    sets = _finite_set_domains(filter(_is_set_variable, instance.variables),
        layouts, symbolic.max_variables, symbolic.max_domain_values)
    for (name, value) in zip(solution.list, solution.values)
        variable, domain = _solution_reference_domain(name, variables, layouts, declarations, array_domains)
        isnothing(value) && continue
        kind = _discrete_variable_kind(variable)
        valid = if kind === :integer
            _is_xcsp_integer(value) && !isnothing(domain) && _solution_domain_contains(domain, value)
        elseif kind === :symbolic
            value isa String && haskey(symbolic.values, name) && value in symbolic.values[name]
        elseif kind in (:set, :symbolic_set)
            haskey(sets.domains, name) && _discrete_value_matches(value, sets.domains[name])
        else
            false
        end
        valid || throw(ArgumentError("solution value lies outside the declared domain of $name"))
    end
    return true
end

_discrete_solution_token(::Nothing) = "*"
_discrete_solution_token(value::Set) = "{" * join(sort!(collect(value)), ',') * "}"
_discrete_solution_token(value) = string(value)

"""Write an XCSP3 result using explicit names and exact discrete values."""
function write_solution(solution::DiscreteSolution)
    validate_solution(solution)
    io = IOBuffer()
    print(io, "<instantiation type=\"", solution.kind, "\"")
    isnothing(solution.cost) || print(io, " cost=\"", solution.cost, "\"")
    println(io, '>')
    _write_child!(io, "list", _token_list(solution.list))
    _write_child!(io, "values", join(_discrete_solution_token.(solution.values), ' '))
    println(io, "</instantiation>")
    return String(take!(io))
end

@testitem "XCSP3 symbolic and set results use their declared source types" tags=[:solution, :symbolic, :sets] begin
    using XCSP3
    symbolic = parse_instance("""
        <instance format="XCSP3" type="COP"><variables>
          <array id="s" type="symbolic" size="[2]" startIndex="3">red blue</array>
          <array id="t" type="symbolic" size="[2]" startIndex="7" as="s"/>
          <array id="x" size="[2]">1..2</array>
        </variables><constraints><allDifferent>t[]</allDifferent></constraints>
        <objectives><minimize>x[0]</minimize></objectives></instance>
        """)
    result = """<instantiation type="optimum" cost="1">
        <list>s[] t[] x[]</list><values>red red blue red 1x2</values></instantiation>"""
    decoded = parse_solution(result; instance=symbolic)
    @test decoded isa DiscreteSolution
    @test decoded.list == ["s[3]", "s[4]", "t[7]", "t[8]", "x[0]", "x[1]"]
    constructed = DiscreteSolution(:optimum, ["s[3]", "s[4]", "t[7]", "t[8]", "x[0]", "x[1]"],
        ["red", "red", "blue", "red", 1, 1]; cost=1)
    @test validate_solution(constructed; instance=symbolic)
    @test parse_solution(write_solution(constructed); instance=symbolic) == decoded == constructed
    checked = verify_solution(symbolic, decoded)
    @test checked.feasible && checked.cost_matches && checked.objective_value == 1
    @test checked.optimality === :unverified
    @test !verify_solution(symbolic, parse_solution(replace(result, "blue red" => "red red"); instance=symbolic)).feasible
    @test !verify_solution(symbolic, parse_solution(replace(result, "cost=\"1\"" => "cost=\"2\""); instance=symbolic)).cost_matches
    @test_throws ArgumentError parse_solution(replace(result, "blue red" => "green red"); instance=symbolic)
    @test_throws ArgumentError parse_solution(replace(result, "blue red" => "1x2"); instance=symbolic)
    @test_throws ArgumentError parse_solution(replace(result, "s[]" => "s[2..3]"); instance=symbolic)
    best_symbolic = solve_symbolic(symbolic; time_limit_sec=60)
    @test best_symbolic.optimality_proven && best_symbolic.objective_value == 1
    @test verify_symbolic_solution(symbolic, best_symbolic.assignment; objective_value=1)

    sets = parse_instance("""
        <instance format="XCSP3" type="CSP"><variables>
          <var id="a" type="set"><required>-1</required><possible>0..2</possible></var>
          <var id="b" type="symbolic set"><possible>red blue</possible></var>
          <var id="empty" type="set"><possible/></var>
        </variables><constraints/></instance>
        """)
    source = """<instantiation type="solution"><list>a b empty</list>
        <values>{2, -1} {blue, red} {}</values></instantiation>"""
    answer = parse_solution(source; instance=sets)
    @test solution_assignment(answer) == Dict("a" => Set([-1,2]), "b" => Set(["red","blue"]), "empty" => Set())
    @test verify_solution(sets, answer).feasible
    constructed_set = DiscreteSolution(:solution, ["a", "b", "empty"], [Set([-1, 2]), Set(["red", "blue"]), Set{Int}()])
    @test validate_solution(constructed_set; instance=sets)
    generated_xml = write_solution(constructed_set)
    @test occursin("{-1,2} {blue,red} {}", generated_xml)
    @test parse_solution(generated_xml; instance=sets) == answer == constructed_set
    feasible_sets = solve_set(sets; time_limit_sec=60)
    @test feasible_sets.status === :feasible && verify_set_solution(sets, feasible_sets.assignment)
    @test_throws ArgumentError parse_solution(replace(source, "{2, -1}" => "{2}"); instance=sets)
    @test_throws ArgumentError parse_solution(replace(source, "{2, -1}" => "{3,-1}"); instance=sets)
    @test_throws ArgumentError parse_solution(replace(source, "{blue, red}" => "{red, {blue}}"); instance=sets)
    @test_throws ArgumentError parse_solution(replace(source, "{blue, red}" => "{blue}{red}"); instance=sets)
    @test_throws ArgumentError DiscreteSolution(:solution, ["a"], [Set([1,"blue"])])
    copy_of_assignment = solution_assignment(answer)
    empty!(copy_of_assignment["a"])
    @test solution_assignment(answer)["a"] == Set([-1,2])
end

"""Return a fresh dictionary of named values with wildcard entries omitted."""
function solution_assignment(solution::DiscreteSolution)
    return Dict{String,_DiscreteSolutionValue}(name => _solution_discrete_value(value)
        for (name, value) in zip(solution.list, solution.values) if !isnothing(value))
end

function _discrete_optimality_status(result, started, time_limit_sec)
    !isnothing(result.assignment) && return :refuted
    result.infeasibility_proven && (time_ns() - started) / 1e9 < time_limit_sec && return :proven
    return :budget_exceeded
end

@testitem "XCSP3 discrete result documents certify bounded optimum claims" tags=[:solution, :discrete_optimality] begin
    for (variable, spare, constraints, objective, best, best_values, worse, bad) in (
            ("""<var id="s" type="set"><required>1</required><possible>2</possible></var>""",
                """<var id="spare" type="symbolic set"><possible>red</possible></var>""",
                "", "<maximize>card(s)</maximize>", ("s", "{1,2}", 2), [Set([1, 2])], ("s", "{1}", 1), ("s", "*", 2)),
            ("""<var id="color" type="symbolic">red blue</var><var id="score">1..2</var>""",
                """<var id="spare" type="symbolic">green yellow</var>""",
                "<extension><list>color</list><supports>red blue</supports></extension>", "<maximize>score</maximize>",
                ("color score", "red 2", 2), ["red", 2], ("color score", "blue 1", 1), ("color score", "red *", 2)))
        source = parse_instance("""
            <instance format="XCSP3" type="COP">
              <variables>$variable$spare</variables>
              <constraints>$constraints</constraints>
              <objectives>$objective</objectives>
            </instance>
            """)
        for model in (source, parse_instance_json(write_instance_json(source)))
            function witness(spec; kind = "optimum", cost = spec[3])
                names, values, _ = spec
                return parse_solution("""
                    <instantiation type="$kind" cost="$cost">
                      <list>$names spare</list><values>$values *</values>
                    </instantiation>
                    """; instance = model)
            end
            authored = DiscreteSolution(:optimum, [split(best[1])..., "spare"], [best_values..., nothing]; cost=best[3])
            @test validate_solution(authored; instance=model)
            optimum = parse_solution(write_solution(authored); instance=model)
            @test optimum == authored == witness(best)
            @test verify_solution(model, optimum).optimality === :unverified
            @test verify_solution(model, optimum; require_optimality = true, time_limit_sec = 60) ==
                (; feasible = true, objective_value = best[3], cost_matches = true, optimality = :proven)
            @test verify_solution(model, witness(worse); require_optimality = true, time_limit_sec = 60).optimality === :refuted
            @test verify_solution(model, optimum; require_optimality = true, time_limit_sec = 0).optimality === :budget_exceeded
            inaccurate = verify_solution(model, witness(best; cost = 9); require_optimality = true)
            @test inaccurate.feasible && !inaccurate.cost_matches && inaccurate.optimality === :invalid_claim
            infeasible = verify_solution(model, witness(bad); require_optimality = true)
            @test !infeasible.feasible && infeasible.optimality === :invalid_claim
            @test verify_solution(model, witness(worse; kind = "solution"); require_optimality = true).optimality === :not_claimed
        end
    end
end

"""
    verify_solution(instance, solution::DiscreteSolution)

Check a source assignment and compare an integer objective with its
reported cost. Set `require_optimality=true` to check an optimum claim within
`max_assignments` and `time_limit_sec`. The `optimality` field then reports
`:proven`, `:refuted`, `:invalid_claim`, or `:budget_exceeded`.
"""
function verify_solution(instance::Instance, solution::DiscreteSolution; require_optimality::Bool = false,
    max_assignments::Integer = 10000, max_variables::Integer = 10000,
    max_domain_values::Integer = 100000, time_limit_sec::Real = 1.0,
    max_grammar_work::Integer = _DEFAULT_GRAMMAR_WORK)
    started = time_ns()
    _validate_valued_search_limits(max_assignments, time_limit_sec)
    validate_solution(solution; instance, max_variables, max_domain_values)
    assignment = solution_assignment(solution)
    has_sets = _has_set_model(instance)
    if has_sets
        plan = _prepare_set_model(instance; max_variables, max_domain_values, max_grammar_work)
        constraints = nothing
        feasible = _verify_set_assignment(instance, assignment, plan; max_grammar_work)
    else
        plan = _prepare_symbolic(instance; max_variables, max_domain_values, max_grammar_work)
        constraints = _prepare_integer_constraints(plan; max_grammar_work)
        feasible = _verify_symbolic_assignment(plan, constraints, assignment)
    end
    optimality = solution.kind === :optimum ? :unverified : :not_claimed
    prove = require_optimality && solution.kind === :optimum
    if instance.type == "CSP" || !feasible
        prove && (optimality = :invalid_claim)
        return (; feasible, objective_value = nothing, cost_matches = nothing, optimality)
    end
    objectives = instance.objectives
    !isnothing(objectives) && length(objectives) == 1 ||
        throw(ArgumentError("discrete result verification requires one objective"))
    lowered = has_sets ? plan.model : instance
    (; evaluate, improves) = _integer_objectives(lowered, _solution_array_layouts(lowered))
    value = has_sets ? _set_objective_score(evaluate, plan, assignment) : evaluate(assignment)
    cost_matches = _integer_cost_matches(value, solution.cost)
    if prove
        optimality = if !cost_matches
            :invalid_claim
        elseif isnothing(constraints)
            _set_optimality(plan, assignment, evaluate, improves, value, started;
                max_assignments, time_limit_sec, max_variables, max_grammar_work)
        else
            _symbolic_optimality(plan, constraints, assignment, evaluate, improves, value, started;
                max_assignments, time_limit_sec)
        end
    end
    return (; feasible, objective_value = value, cost_matches, optimality)
end
