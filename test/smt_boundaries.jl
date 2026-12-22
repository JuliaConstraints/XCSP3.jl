# Boundary regression tests for the affine integer SMT compiler (src/integer_smt.jl).
# Included from test/runtests.jl, which provides Test and XCSP3.

@testset "SMT unsupported affine term operator" begin
    # _smt_integer_term rejects operators outside its rendering set.
    # The expression front-end shields term positions from membership negations, so this
    # defensive boundary is exercised by invoking the compiler directly.
    let set = XCSP3._RealCall(:set, Union{String,XCSP3._RealNumber,XCSP3._RealCall}[
            XCSP3._RealNumber(0), XCSP3._RealNumber(1)]),
        expression = XCSP3._RealCall(:notin, Union{String,XCSP3._RealNumber,XCSP3._RealCall}["x", set])
        failure = try
            XCSP3._smt_integer_term(expression, Dict{String,Int}(), String[],
                Dict{String,XCSP3.Domain}(), Ref(false), Returns(nothing))
            nothing
        catch error
            error
        end
        @test failure isa ArgumentError
        @test failure isa ArgumentError &&
            occursin("unsupported XCSP3 integer SMT operator notin", sprint(showerror, failure))
    end
end

@testset "SMT unsupported affine constraint semantic" begin
    # _smt_integer_constraint rejects semantics outside its compilation set
    #; :adhoc is a recognized tag with no affine SMT rendering.
    let constraint = XCSP3.CoreConstraint(nothing, :adhoc, (;))
        failure = try
            XCSP3._smt_integer_constraint(constraint, Dict{String,Int}(), String[],
                Dict{String,XCSP3.Domain}(), Ref(false), Returns(nothing))
            nothing
        catch error
            error
        end
        @test failure isa ArgumentError
        @test failure isa ArgumentError &&
            occursin("unsupported XCSP3 affine integer constraint adhoc", sprint(showerror, failure))
    end
end

@testset "SMT slide window compilation" begin
    # A hard slide template reaches _smt_integer_slide_windows.
    let instance = parse_instance("""
        <instance format="XCSP3" type="CSP"><variables>
          <var id="x">0..2</var><var id="y">0..2</var><var id="z">0..2</var></variables>
        <constraints><slide><list>x y z</list><intension>ne(%0,%1)</intension></slide></constraints></instance>
        """)
        _, model = XCSP3._smt_integer_prepare(instance, 10;
            max_grammar_work=100_000, max_table_entries=100_000)
        @test !isempty(model.assertions)
        result = solve_affine_integer(instance; time_limit_sec=60)
        @test result.status === :feasible
        @test verify_integer_assignment(instance, result.assignment)
    end
end

@testset "SMT half-reified constraint compilation" begin
    # hreifiedFrom and hreifiedTo (1426) compile to implications.
    for (attribute, satisfying, violating) in (
            ("hreifiedFrom", Dict("x"=>2, "f"=>0), Dict("x"=>2, "f"=>1)),
            ("hreifiedTo", Dict("x"=>2, "f"=>0), Dict("x"=>0, "f"=>0)))
        let instance = parse_instance("""
            <instance format="XCSP3" type="CSP"><variables>
              <var id="x">0..2</var><var id="f">0..1</var></variables>
            <constraints><intension $attribute="f">lt(x,2)</intension></constraints></instance>
            """)
            result = solve_affine_integer(instance; time_limit_sec=60)
            @test result.status === :feasible
            @test verify_integer_assignment(instance, result.assignment)
            @test verify_integer_assignment(instance, satisfying)
            @test !verify_integer_assignment(instance, violating)
        end
    end
end

@testset "SMT non-affine division divisor error" begin
    # _smt_integer_prepare maps _NonAffineReal to ArgumentError:
    # div with a variable-product divisor has affine shape but no affine form.
    let instance = parse_instance("""
        <instance format="XCSP3" type="CSP"><variables>
          <var id="x">0..2</var><var id="y">0..2</var><var id="z">0..2</var></variables>
        <constraints><intension>eq(div(z,mul(x,y)),1)</intension></constraints></instance>
        """)
        failure = try
            solve_affine_integer(instance; time_limit_sec=60)
            nothing
        catch error
            error
        end
        @test failure isa ArgumentError
        @test failure isa ArgumentError &&
            occursin("non-affine XCSP3 real multiplication", sprint(showerror, failure))
    end
end

@testset "SMT fuzzy predicate compilation boundaries" begin
    # N-ary equality with a check-producing operand,
    # the iff connective (1954-1956) and the remaining connective fallback (1958).
    for degree in ("if(eq(x,1,fdiv(y,0)),1/2,1)",
            "if(iff(eq(x,0),eq(y,0)),1/2,1)",
            "if(and(eq(x,0),eq(y,0)),1/2,1)")
        let instance = parse_instance("""
            <instance format="XCSP3" type="FCSP"><variables>
              <var id="x">0..1</var><var id="y">0..1</var></variables>
            <constraints><intension type="fuzzy">$degree</intension></constraints></instance>
            """)
            _, model = XCSP3._smt_integer_prepare(instance, 10;
                max_grammar_work=100_000, max_table_entries=100_000)
            @test length(model.objectives) == 1
            @test model.directions == [false]
            @test !model.nonlinear
        end
    end
end

@testset "SMT fuzzy interval arithmetic boundaries" begin
    # _smt_fuzzy_interval: constant folding, if branches
    # (2009-2011), negation (2029) and the unbounded fallback (2043).
    let domains = Dict{String,XCSP3.Domain}("x" => XCSP3.Domain([0, 2]), "y" => XCSP3.Domain([0, 2])),
        operand = Union{String,XCSP3._RealNumber,XCSP3._RealCall}
        constant = XCSP3._smt_fuzzy_interval(XCSP3._RealCall(:add,
            operand[XCSP3._RealNumber(1), XCSP3._RealNumber(2)]), domains, Returns(nothing))
        @test constant == (3, 3)
        branch = XCSP3._smt_fuzzy_interval(XCSP3._RealCall(:if, operand[
            XCSP3._RealCall(:eq, operand["x", XCSP3._RealNumber(0)]),
            XCSP3._RealNumber(1), XCSP3._RealNumber(2)]), domains, Returns(nothing))
        @test branch == (1, 2)
        negated = XCSP3._smt_fuzzy_interval(XCSP3._RealCall(:neg, operand["x"]),
            domains, Returns(nothing))
        @test negated == (-2, 0)
        unbounded = XCSP3._smt_fuzzy_interval(XCSP3._RealCall(:fdiv, operand["x", "y"]),
            domains, Returns(nothing))
        @test unbounded == (nothing, nothing)
    end
end

@testset "SMT invalid constant radical degrees" begin
    # _smt_fuzzy_radical rejects non-integer or non-positive nroot degrees by making the
    # model unsatisfiable.
    for degree in ("1/2", "0")
        let instance = parse_instance("""
            <instance format="XCSP3" type="FCSP"><variables>
              <var id="x">0..1</var></variables>
            <constraints><intension type="fuzzy">nroot(x,$degree)</intension></constraints></instance>
            """)
            _, model = XCSP3._smt_integer_prepare(instance, 10;
                max_grammar_work=100_000, max_table_entries=100_000)
            @test "false" in model.assertions
            result = solve_affine_integer(instance; time_limit_sec=60)
            @test result.status === :infeasible
            @test result.infeasibility_proven
        end
    end
end

@testset "SMT non-affine fuzzy quotient numerator" begin
    # _smt_fuzzy_affine_form converts _NonAffineReal to nothing,
    # so fdiv with a non-affine numerator enumerates its affine divisor instead.
    let instance = parse_instance("""
        <instance format="XCSP3" type="FCSP"><variables>
          <var id="x">0..2</var><var id="y">0..2</var></variables>
        <constraints><intension type="fuzzy">fdiv(mul(x,y),add(add(x,y),1))</intension></constraints></instance>
        """)
        _, model = XCSP3._smt_integer_prepare(instance, 10;
            max_grammar_work=100_000, max_table_entries=100_000)
        @test model.nonlinear
        @test length(model.objectives) == 1
    end
end

@testset "SMT unsupported fuzzy degree operator" begin
    # _smt_fuzzy_expression rejects operators outside its rendering set
    #. The FCSP front-end only admits supported degree operators,
    # so this defensive boundary is exercised by invoking the compiler directly.
    let expression = XCSP3._RealCall(:exp, Union{String,XCSP3._RealNumber,XCSP3._RealCall}["x"]),
        scales = (; slots=Dict{String,Int}(), residues=IdDict{XCSP3._RealCall,BigInt}(),
            extrema=IdDict{XCSP3._RealCall,BigInt}(),
            quotients=IdDict{XCSP3._RealCall,XCSP3._RealNumber}())
        failure = try
            XCSP3._smt_fuzzy_expression(expression, identity, Dict{String,XCSP3.Domain}(),
                Ref(false), String[], Ref(0), String[], scales, Returns(nothing))
            nothing
        catch error
            error
        end
        @test failure isa ArgumentError
        @test failure isa ArgumentError &&
            occursin("unsupported XCSP3 fuzzy SMT operator exp", sprint(showerror, failure))
    end
end

@testset "SMT COP optimum proof boundaries" begin
    let instance = parse_instance("""
        <instance format="XCSP3" type="COP"><variables>
          <var id="x">0..2</var><var id="y">0..2</var></variables>
        <constraints><intension>ge(y,1)</intension></constraints>
        <objectives><minimize type="sum"><list>x y</list><coeffs>1 1</coeffs></minimize></objectives></instance>
        """)
        # A specialized (non-expression) objective is prepared for the proof
        #; the claimed optimum 1 at x=0, y=1 is certified.
        @test XCSP3._prove_smt_cop_optimum(instance, Dict("x"=>0, "y"=>1), 1, 100_000, 60.0;
            max_grammar_work=100_000) === :proven
        # A solution missing a required value is rejected during preparation (line 2636).
        failure = try
            XCSP3._prove_smt_cop_optimum(instance, Dict("x"=>0), 1, 100_000, 60.0;
                max_grammar_work=100_000)
            nothing
        catch error
            error
        end
        @test failure isa ArgumentError
        @test failure isa ArgumentError &&
            occursin("solution is missing a required value for y", sprint(showerror, failure))
        # A deadline already exhausted when preparation starts maps to :budget_exceeded
        # (line 2650); the negative limit makes the deadline fire deterministically.
        @test XCSP3._prove_smt_cop_optimum(instance, Dict("x"=>0, "y"=>1), 1, 100_000, -1.0;
            max_grammar_work=100_000) === :budget_exceeded
    end
end

@testset "SMT scalar optimum proof error mapping" begin
    # _prove_smt_scalar_integer_optimum maps a non-affine preparation failure to
    # ArgumentError.
    let product = XCSP3._RealCall(:mul, Union{String,XCSP3._RealNumber,XCSP3._RealCall}["x", "y"])
        failure = try
            XCSP3._prove_smt_scalar_integer_optimum(
                _ -> XCSP3._affine_real(product, Dict("x"=>1, "y"=>2)), 0, 100, 60.0)
            nothing
        catch error
            error
        end
        @test failure isa ArgumentError
        @test failure isa ArgumentError &&
            occursin("non-affine XCSP3 real multiplication", sprint(showerror, failure))
    end
    # A budget already exhausted when the improvement query runs maps to
    # :budget_exceeded (line 2665); the negative limit keeps the query from starting.
    let instance = parse_instance("""
        <instance format="XCSP3" type="COP"><variables>
          <var id="x">0..2</var></variables>
        <constraints><intension>ge(x,0)</intension></constraints>
        <objectives><minimize>mul(x,2)</minimize></objectives></instance>
        """)
        plan, model = XCSP3._smt_integer_prepare(instance, 10;
            max_grammar_work=100_000, max_table_entries=100_000)
        @test XCSP3._prove_smt_scalar_integer_optimum(_ -> (plan, model), 0, 100, -1e-9) ===
            :budget_exceeded
    end
end

@testset "SMT fractional improvement preparation timeout" begin
    # _smt_fuzzy_optimize_fractions keeps the verified incumbent when the threshold
    # preparation times out.
    let instance = parse_instance("""
        <instance format="XCSP3" type="FCSP"><variables>
          <var id="x">2..+infinity</var></variables>
        <constraints><intension type="fuzzy">fdiv(1,x)</intension></constraints></instance>
        """)
        plan = XCSP3._prepare_fuzzy(instance, 1, 0;
            domain_type=XCSP3._integer_witness_domain_type(instance))
        model = XCSP3._smt_fuzzy_prepare_model(plan, Returns(nothing))
        script = XCSP3._smt_integer_script(model)
        calls = Ref(0)
        run = function (query; symbols)
            calls[] += 1
            @test query == script
            return (; status=:feasible, values="(($(only(symbols)) 2))")
        end
        result = XCSP3._smt_fuzzy_optimize_fractions(plan, model, script, run,
            () -> throw(XCSP3._SMTPreparationTimeout()))
        @test calls[] == 1
        @test result.status === :time_limit
        @test result.assignment == Dict("x"=>2)
        @test result.objective_value == 1//2
        @test result.objective_bound === nothing
        @test !result.optimality_proven
        @test verify_fuzzy_solution(instance, Dict("x"=>2), 1//2)
    end
end

@testset "SMT optimization improvement contradiction" begin
    # _smt_integer_optimize maps a feasible strict-improvement reply to :unknown while
    # keeping the witness.
    let instance = parse_instance("""
        <instance format="XCSP3" type="COP"><variables>
          <var id="x">0..4</var></variables>
        <constraints><intension>ge(x,0)</intension></constraints>
        <objectives><minimize>mul(x,2)</minimize></objectives></instance>
        """)
        plan, model = XCSP3._smt_integer_prepare(instance, 10;
            max_grammar_work=100_000, max_table_entries=100_000)
        script = XCSP3._smt_integer_script(model)
        symbol = only(model.symbols)
        cost = only(model.costs)
        response = "(objectives ($cost 4)) (($symbol 2) ($cost 4))"
        calls = Ref(0)
        run = function (query; kwargs...)
            calls[] += 1
            return calls[] == 1 ? (; status=:feasible, values=response) :
                (; status=:feasible, values=nothing)
        end
        result = XCSP3._smt_integer_optimize(plan, model, script, run)
        @test calls[] == 2
        @test result.status === :unknown
        @test result.assignment == Dict("x"=>2)
        @test result.objective_value == 4
        @test !result.optimality_proven
    end
end
