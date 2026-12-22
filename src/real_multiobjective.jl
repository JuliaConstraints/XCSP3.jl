function _polynomial_vector_script(model)
    io = IOBuffer()
    print(io, _polynomial_smtlib(model))
    costs = ["xcsp3_cost_$index" for index in eachindex(model.criteria)]
    for (symbol, criterion) in zip(costs, model.criteria)
        println(io, "(declare-const ", symbol, " Real)")
        println(io, "(assert (= ", symbol, ' ', criterion.objective, "))")
    end
    return String(take!(io)), costs
end

function _polynomial_vector_rows(costs, values)
    isnothing(values) && return ""
    values isa AbstractVector && length(values) == length(costs) &&
        all(_polynomial_exact_value, values) || return nothing
    return join(("(assert (= $symbol $(_polynomial_value(value))))\n"
        for (symbol, value) in zip(costs, values)))
end

function _polynomial_checked_vector(model, run, script, costs, evidence)
    evidence.status === :feasible || return (; status=evidence.status, witness=nothing)
    symbols = [model.symbols; costs]
    decoded = _polynomial_values(_polynomial_sexpression(evidence.values), symbols)
    count = length(model.names)
    assignment = Dict(zip(model.names, decoded))
    score = decoded[(count + 1):end]
    assignment_rows = _polynomial_assignment_rows(model, assignment)
    score_rows = _polynomial_vector_rows(costs, score)
    if isnothing(assignment_rows) || isnothing(score_rows)
        error("invalid internal XCSP3 multi-objective witness")
    end
    equations = (assignment_rows::AbstractString) * (score_rows::AbstractString)
    checked = run(script * equations)
    checked.status === :infeasible && error("invalid internal XCSP3 multi-objective witness")
    return (; status=checked.status, witness=checked.status === :feasible ? (; assignment, cost=score) : nothing)
end

function _polynomial_vector_result(model, status, witness = nothing, prefix = [])
    bound = status === :optimal ? prefix : nothing
    base = _polynomial_result(status, witness, bound)
    pareto = status === :pareto_optimal
    return (; base..., bound_proven = status === :optimal,
        optimality_proven = status === :optimal || pareto, objective_combination = model.combination,
        objective_prefix_bound = prefix, pareto_proven = pareto)
end

function _solve_polynomial_lexico(model, run, script, costs, witness, max_rounds)
    prefix = Union{_RealNumber,AlgebraicReal}[]
    locks = String[]
    symbols = [model.symbols; costs]
    for (index, criterion) in enumerate(model.criteria)
        index > max_rounds && return _polynomial_vector_result(model, :branch_limit, witness, prefix)
        stage = merge(model, criterion, (; assertions = [model.assertions; locks]))
        result = _solve_polynomial_optimization(stage, run, _polynomial_smtlib(stage),
            [model.symbols; _POLYNOMIAL_COST])
        if result.status === :optimal
            bound = "(= $(criterion.objective) $(_polynomial_value(result.objective_bound)))"
            push!(locks, bound)
        end
        if !isnothing(result.assignment)
            locked_script = script * join(("(assert $lock)\n" for lock in locks)) *
                _polynomial_assignment_rows(model, result.assignment)
            evidence = run(locked_script; symbols)
            checked = _polynomial_checked_vector(model, run, locked_script, costs, evidence)
            checked.status === :infeasible && error("invalid internal XCSP3 lexicographic objective prefix")
            checked.status === :feasible || return _polynomial_vector_result(model, checked.status, witness, prefix)
            witness = checked.witness
        end
        result.bound_proven && push!(prefix, result.objective_bound)
        if result.status !== :optimal
            result.status === :infeasible && error("inconsistent internal XCSP3 lexicographic stage")
            return _polynomial_vector_result(model, result.status, witness, prefix)
        end
    end
    return _polynomial_vector_result(model, :optimal, witness, prefix)
end

function _polynomial_dominance(model, symbols, scores)
    weak = String[]
    strict = String[]
    for (criterion, symbol, score) in zip(model.criteria, symbols, scores)
        direction = criterion.minimize ? "<" : ">"
        value = _polynomial_value(score)
        push!(strict, "($direction $symbol $value)")
        push!(weak, "($(direction)= $symbol $value)")
    end
    return _polynomial_connective("and", [weak; _polynomial_connective("or", strict)])
end

function _polynomial_vector_improvement(model, symbols, scores)
    model.combination === :pareto && return _polynomial_dominance(model, symbols, scores)
    improvement = "false"
    for (criterion, symbol, score) in zip(reverse(model.criteria), reverse(symbols), reverse(scores))
        direction = criterion.minimize ? "<" : ">"
        value = _polynomial_value(score)
        improvement = "(or ($direction $symbol $value) (and (= $symbol $value) $improvement))"
    end
    return improvement
end

function _polynomial_ranked_pareto(model, run, script, costs, witness)
    signed = [criterion.minimize ? criterion.objective : "(- $(criterion.objective))"
        for criterion in model.criteria]
    rank = _polynomial_application("+", signed)
    restrictions = ["($(criterion.minimize ? "<=" : ">=") $(criterion.objective) $(_polynomial_value(value)))"
        for (criterion, value) in zip(model.criteria, witness.cost)]
    stage = merge(model, (; objective=rank, minimize=true, assertions=[model.assertions; restrictions],
        continuous_objective=all(criterion -> criterion.continuous_objective, model.criteria),
        objective_guards=reduce(vcat, (criterion.objective_guards for criterion in model.criteria); init=String[])))
    proposed = _solve_polynomial_optimization(stage, run, _polynomial_smtlib(stage),
        [model.symbols; _POLYNOMIAL_COST])
    isnothing(proposed.assignment) && return witness
    dominance = _polynomial_dominance(model, costs, witness.cost)
    candidate = script * "(assert $dominance)\n" * _polynomial_assignment_rows(model, proposed.assignment)
    evidence = run(candidate; symbols=[model.symbols; costs])
    checked = _polynomial_checked_vector(model, run, candidate, costs, evidence)
    return checked.status === :feasible ? checked.witness : witness
end

function _solve_polynomial_pareto(model, run, script, costs, witness, max_rounds)
    symbols = [model.symbols; costs]
    for round in 0:max_rounds
        dominance = _polynomial_dominance(model, costs, witness.cost)
        strengthened = script * "(assert $dominance)\n"
        evidence = run(strengthened; symbols)
        evidence.status === :infeasible && return _polynomial_vector_result(model, :pareto_optimal, witness)
        evidence.status === :feasible || return _polynomial_vector_result(model, evidence.status, witness)
        round == max_rounds && return _polynomial_vector_result(model, :branch_limit, witness)
        checked = _polynomial_checked_vector(model, run, strengthened, costs, evidence)
        checked.status === :feasible || return _polynomial_vector_result(model, checked.status, witness)
        witness = checked.witness
        if iszero(round)
            witness = _polynomial_ranked_pareto(model, run, script, costs, witness)
        end
    end
end

function _solve_polynomial_vector(model, run, max_rounds)
    iszero(max_rounds) && return _polynomial_vector_result(model, :branch_limit)
    script, costs = _polynomial_vector_script(model)
    evidence = run(script; symbols=[model.symbols; costs])
    checked = _polynomial_checked_vector(model, run, script, costs, evidence)
    checked.status === :feasible || return _polynomial_vector_result(model, checked.status)
    return model.combination === :lexico ?
        _solve_polynomial_lexico(model, run, script, costs, checked.witness, max_rounds) :
        _solve_polynomial_pareto(model, run, script, costs, checked.witness, max_rounds)
end

@testitem "XCSP3 exact real objective priorities lock attainable algebraic costs" tags=[:real_polynomial] begin
    begin
        import z3_jll
        xml = """
            <instance format="XCSP3" type="NCOP">
              <variables><var id="x" type="real">[0,2]</var><var id="y" type="real">[0,2]</var></variables>
              <constraints><intension>eq(pow(x,2),2)</intension></constraints>
              <objectives combination="lexico"><minimize>x</minimize><maximize>y</maximize></objectives>
            </instance>
            """
        original = parse_instance(xml)
        for model in (original, parse_instance(write_instance(original; preserve_structure=false)),
                parse_instance_json(write_instance_json(original; preserve_structure=false)))
            solved = solve_real(model; polynomial_fallback=true, time_limit_sec=60)
            @test solved.status === :optimal && solved.objective_combination === :lexico
            @test solved.optimality_proven && solved.bound_proven && !solved.pareto_proven
            @test first(solved.objective_bound) isa AlgebraicReal
            @test solved.assignment["y"] == solved.objective_bound[2] == 2
            @test verify_polynomial_real_solution(model, solved.assignment;
                objective_value=solved.objective_value, require_optimality=true, time_limit_sec=60)
            suboptimal = merge(solved.assignment, Dict("y" => 1))
            @test !verify_polynomial_real_solution(model, suboptimal;
                objective_value=[first(solved.objective_value), 1], require_optimality=true, time_limit_sec=60)
        end
        budgeted = solve_polynomial_real(original; max_rounds=1, time_limit_sec=60)
        @test budgeted.status === :branch_limit && length(budgeted.objective_prefix_bound) == 1
        @test !budgeted.bound_proven && !budgeted.optimality_proven && !isnothing(budgeted.assignment)
        affine = parse_instance(replace(xml, "eq(pow(x,2),2)" => "le(add(x,y),2)"))
        @test solve_real(affine; polynomial_fallback=true, time_limit_sec=60).objective_bound == [0, 2]
        strict = parse_instance(replace(xml, "[0,2]" => "]0,2]", "<intension>eq(pow(x,2),2)</intension>" => ""))
        result = solve_polynomial_real(strict; time_limit_sec=60)
        @test result.status === :infimum && result.objective_prefix_bound == [0]
        @test !result.optimality_proven && isnothing(result.objective_bound) && !result.bound_proven
    end
end

@testitem "XCSP3 exact real Pareto feasibility and dominance are checked separately" tags=[:real_polynomial] begin
    begin
        import z3_jll
        xml = """
            <instance format="XCSP3" type="NCOP">
              <variables><var id="x" type="real">[-2,2]</var></variables><constraints/>
              <objectives><minimize>pow(sub(x,1),2)</minimize><maximize>neg(pow(sub(x,1),2))</maximize></objectives>
            </instance>
            """
        for input in (xml, replace(xml, "<objectives>" => "<objectives combination=\"pareto\">"))
            model = parse_instance(input)
            solved = solve_real(model; polynomial_fallback=true, time_limit_sec=60)
            @test solved.status === :pareto_optimal && solved.pareto_proven && solved.optimality_proven
            @test solved.objective_combination === :pareto && !solved.bound_proven
            @test solved.assignment["x"] == 1 && solved.objective_value == [0, 0]
            @test verify_polynomial_real_solution(model, solved.assignment;
                objective_value=solved.objective_value, require_optimality=true, time_limit_sec=60)
        end
        tradeoff = parse_instance(replace(xml, "neg(pow(sub(x,1),2))" => "pow(sub(x,1),2)"))
        result = solve_polynomial_real(tradeoff; time_limit_sec=60)
        @test result.pareto_proven && result.objective_value[1] == result.objective_value[2]
        @test_throws ArgumentError solve_polynomial_real(parse_instance(replace(xml,
            "<objectives>" => "<objectives combination=\"other\">")); time_limit_sec=60)
        @test !verify_polynomial_real_solution(parse_instance(xml), Dict("x" => 0);
            objective_value=[1, -1], require_optimality=true, time_limit_sec=60)
        budgeted = solve_polynomial_real(tradeoff; max_rounds=0, time_limit_sec=60)
        @test budgeted.status === :branch_limit && budgeted.objective_combination === :pareto && !budgeted.pareto_proven
        impossible = parse_instance(replace(xml, "<constraints/>" =>
            "<constraints><intension>eq(pow(x,2),-1)</intension></constraints>"))
        @test solve_polynomial_real(impossible; time_limit_sec=60).infeasibility_proven

        frontier = """
            <instance format="XCSP3" type="NCOP">
              <variables><var id="x" type="real">[0,2]</var><var id="y" type="real">[0,4]</var></variables>
              <constraints><intension>le(y,mul(x,x))</intension></constraints>
              <objectives combination="pareto"><minimize>x</minimize><maximize>y</maximize></objectives>
            </instance>
            """
        nondominated = Dict("x" => 1, "y" => 1)
        dominated = Dict("x" => 1, "y" => 0)
        origin = Dict("x" => 0, "y" => 0)
        for (combination, variant) in (("pareto", :pareto_nondominated_witness),
                ("lexico", :lexicographic_objective_priorities))
            entry = coverage_entry(:ncop, variant)
            @test entry.verify_assignment && :z3_exact_polynomial_multiobjective in entry.execution_profiles
            source = parse_instance(replace(frontier, "combination=\"pareto\"" => "combination=\"$combination\""))
            xml_replay = parse_instance(write_instance(source; preserve_structure=false))
            json_replay = parse_instance_json(write_instance_json(source; preserve_structure=false))
            for model in (source, xml_replay, json_replay)
                @test verify_polynomial_real_solution(model, nondominated;
                    objective_value=[1, 1], time_limit_sec=60)
                @test verify_polynomial_real_solution(model, nondominated;
                    objective_value=[1, 1], require_optimality=true, time_limit_sec=60) ==
                      (combination == "pareto")
                @test verify_polynomial_real_solution(model, dominated;
                    objective_value=[1, 0], time_limit_sec=60)
                @test !verify_polynomial_real_solution(model, dominated;
                    objective_value=[1, 0], require_optimality=true, time_limit_sec=60)
                @test verify_polynomial_real_solution(model, origin;
                    objective_value=[0, 0], require_optimality=true, time_limit_sec=60)
                @test !verify_polynomial_real_solution(model, origin;
                    objective_value=[0, 0], require_optimality=true, max_steps=0, time_limit_sec=60)
            end
        end
    end
end

@testitem "XCSP3 specialized real lex objectives preserve exact priorities" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(objectives; total=4, lower=0)
            parse_instance("""
                <instance format="XCSP3" type="NCOP">
                  <variables>
                    <var id="x" type="real">[0,2]</var><var id="y" type="real">[$lower,$total]</var>
                  </variables>
                  <constraints><intension>eq(add(mul(2,x),y),$total)</intension></constraints>
                  $objectives
                </instance>
                """)
        end

        specialized = "<objectives><minimize type=\"lex\"><list>x y</list></minimize></objectives>"
        equivalent = "<objectives combination=\"lexico\"><minimize>x</minimize><minimize>y</minimize></objectives>"
        source = fixture(specialized)
        assignment = Dict("x" => 0, "y" => 4)
        control = solve_real(fixture(replace(specialized, "lex" => "sum")); time_limit_sec=60)
        @test control.optimality_proven && control.assignment == Dict("x" => 2, "y" => 0)

        for model in (source, fixture(equivalent), parse_instance(write_instance(source; preserve_structure=false)),
                parse_instance_json(write_instance_json(source; preserve_structure=false)))
            local result = solve_real(model; polynomial_fallback=true, time_limit_sec=60)
            @test result.objective_combination === :lexico && result.optimality_proven && result.bound_proven
            @test result.assignment == assignment && result.objective_value == result.objective_bound == [0, 4]
            @test verify_polynomial_real_solution(source, result.assignment;
                objective_value=[0, 4], require_optimality=true, time_limit_sec=60)
            @test !verify_polynomial_real_solution(model, control.assignment;
                objective_value=[2, 0], require_optimality=true, time_limit_sec=60)
        end
        weighted = replace(specialized, "</list>" => "</list><coeffs>-1/2 1/2</coeffs>")
        reference = replace(equivalent, ">x<" => ">mul(-1/2,x)<", ">y<" => ">mul(1/2,y)<")
        for model in (fixture(weighted; total=5, lower=1), fixture(reference; total=5, lower=1))
            proof = solve_polynomial_real(model; time_limit_sec=60)
            @test proof.optimality_proven && proof.assignment == Dict("x" => 2, "y" => 1)
            @test proof.objective_bound == [-1, 1//2]
            @test verify_polynomial_real_solution(model, proof.assignment;
                objective_value=[-1, 1//2], require_optimality=true, time_limit_sec=60)
        end

        singleton = fixture(replace(specialized, ">x y<" => ">x<"))
        result = solve_polynomial_real(singleton; time_limit_sec=60)
        @test result.optimality_proven && result.objective_combination === :lexico
        @test result.objective_value == result.objective_bound == [0]
        partial = solve_polynomial_real(source; max_rounds=1, time_limit_sec=60)
        @test partial.status === :branch_limit && partial.objective_prefix_bound == [0]
        @test !partial.optimality_proven && isnothing(partial.objective_bound)
        @test_throws ArgumentError solve_polynomial_real(
            fixture(replace(specialized, "</objectives>" => "<minimize>y</minimize></objectives>"));
            time_limit_sec=60)
        @test :z3_exact_polynomial_multiobjective in
            coverage_entry(:specialized_objective, :real_lexicographic_terms).execution_profiles
    end
end
