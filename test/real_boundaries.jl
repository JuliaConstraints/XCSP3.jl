# Regression tests for boundary and error paths in real-valued XCSP3 solving.

@testset "Real boundary regressions" begin
    fresh_guards() = XCSP3._PolynomialGuards(String[], String[], typemax(Int),
        Dict{String,Vector{XCSP3._RealInterval}}(), Ref(0), Returns(nothing),
        XCSP3._real_budget_error, Set{String}())

    @testset "Exact reductions and finite refinement limits" begin
        expr = XCSP3._parse_real_expression
        @test isnothing(XCSP3._polynomial_monotone_comparison(:eq,
            (expr("add(exp(x),exp(y))"), expr("2")), Dict("x"=>"x", "y"=>"y"), fresh_guards()))
        names = Dict("x"=>"v0")
        @test isnothing(XCSP3._polynomial_refine_pi(Returns(nothing)))
        partial = sum(big(1)//factorial(big(k)) for k in 0:129)
        @test isnothing(XCSP3._polynomial_e_order(partial))
        @test !XCSP3._polynomial_strictly_positive_affine(expr("mul(x,x)"), names, Dict())
        @test_throws ArgumentError XCSP3._polynomial_decoded_value(["unknown", "1"])
        guards = fresh_guards()
        @test XCSP3._polynomial_remainder([expr("1"), expr("0")], names, guards) == "0.0"
        @test "false" in guards.rows
        op, root, shifted = XCSP3._polynomial_isolate_root(:lt, expr("sub(sqrt(x),1)"), expr("2"))
        @test op === :lt && root.operator === :sqrt
        @test XCSP3._polynomial_affine_constant(shifted) == 3
        lhs = expr("add(exp(x),exp(neg(x)))")
        reduction = XCSP3._polynomial_monotone_comparison(:eq, (lhs, expr("2")), names, fresh_guards())
        @test reduction == XCSP3._polynomial_compare(:eq, (XCSP3._polynomial_power("v0", 2), "0.0"))
        logs = expr("add(log(x,4),log(2,4))")
        @test XCSP3._polynomial_log_sum_comparison(:lt, (expr("1"), logs), names, fresh_guards()) ==
            XCSP3._polynomial_log_sum_comparison(:gt, (logs, expr("1")), names, fresh_guards())
        guards = fresh_guards()
        invalid = expr("add(log(x,1),log(2,1))")
        @test XCSP3._polynomial_log_sum_comparison(:eq, (invalid, expr("0")), names, guards) == "true"
        @test "false" in guards.rows
    end

    @testset "real_affine: interval parsing boundaries" begin
        let
            intervals = XCSP3._real_intervals("[0,1]   ")
            @test length(intervals) == 1
            @test intervals[1].lower == XCSP3._RealNumber(0)
            @test intervals[1].upper == XCSP3._RealNumber(1)
            @test_throws ArgumentError XCSP3._real_intervals("[0,1] trailing")
            @test_throws ArgumentError XCSP3._real_intervals("not_an_interval")
            @test_throws ArgumentError XCSP3._real_intervals("[0,1][2,3]")
        end
        # Multiple intervals with whitespace separator parse correctly.
        let
            intervals = XCSP3._real_intervals("[0,1]  [2,3]")
            @test length(intervals) == 2
        end
    end

    @testset "real_affine: unsupported comparison operator" begin
        let
            diff = XCSP3._real_sub(XCSP3._real_variable(1), XCSP3._real_constant(0))
            @test_throws ArgumentError XCSP3._real_comparison(:unsupported, diff)
        end
    end

    @testset "real_affine: boolean compilation of binary integer variables" begin
        let
            slots = XCSP3._RealSlots(Dict("b" => 1), Dict("b" => XCSP3.Domain([0, 1])))
            rows = XCSP3._real_boolean("b", slots, false, 100)
            @test !isempty(rows)
            rows_inverted = XCSP3._real_boolean("b", slots, true, 100)
            @test !isempty(rows_inverted)
            @test rows != rows_inverted
        end
        # A non-binary integer domain is rejected.
        let
            slots = XCSP3._RealSlots(Dict("b" => 1), Dict("b" => XCSP3.Domain([0, 2])))
            @test_throws ArgumentError XCSP3._real_boolean("b", slots, false, 100)
        end
        # An unknown variable name is rejected.
        let
            slots = XCSP3._RealSlots(Dict("b" => 1), Dict("b" => XCSP3.Domain([0, 1])))
            @test_throws ArgumentError XCSP3._real_boolean("unknown", slots, false, 100)
        end
    end

    @testset "real_affine: boolean implication operator" begin
        let
            slots = XCSP3._RealSlots(Dict("x" => 1, "y" => 2), Dict{String, XCSP3.Domain}())
            a = XCSP3._parse_real_expression("eq(x,0)")
            b = XCSP3._parse_real_expression("eq(y,0)")
            imp = XCSP3._RealCall(:imp, [a, b])
            rows = XCSP3._real_boolean(imp, slots, false, 100)
            @test !isempty(rows)
            rows_inverted = XCSP3._real_boolean(imp, slots, true, 100)
            @test !isempty(rows_inverted)
        end
    end

    @testset "real_affine: boolean if-then-else operator" begin
        let
            slots = XCSP3._RealSlots(Dict("x" => 1, "y" => 2, "z" => 3), Dict{String, XCSP3.Domain}())
            cond = XCSP3._parse_real_expression("eq(x,0)")
            yes = XCSP3._parse_real_expression("eq(y,0)")
            no = XCSP3._parse_real_expression("eq(z,0)")
            ite = XCSP3._RealCall(:if, [cond, yes, no])
            rows = XCSP3._real_boolean(ite, slots, false, 100)
            @test !isempty(rows)
            rows_inverted = XCSP3._real_boolean(ite, slots, true, 100)
            @test !isempty(rows_inverted)
        end
    end

    @testset "real_affine: unsupported boolean predicate operator" begin
        let
            slots = XCSP3._RealSlots(Dict("x" => 1), Dict{String, XCSP3.Domain}())
            bad = XCSP3._RealCall(:unsupported_predicate, ["x"])
            @test_throws ArgumentError XCSP3._real_boolean(bad, slots, false, 100)
        end
        # A non-call, non-string expression is rejected.
        let
            slots = XCSP3._RealSlots(Dict("x" => 1), Dict{String, XCSP3.Domain}())
            @test_throws ArgumentError XCSP3._real_boolean(42, slots, false, 100)
        end
    end

    @testset "real_search: budget exhaustion via verify_real_solution" begin
        let
            instance = parse_instance("""
                <instance format="XCSP3" type="NCSP">
                  <variables><var id="x" type="real">[0,1]</var></variables>
                  <constraints><intension>eq(x,0)</intension></constraints>
                </instance>
                """)
            @test_throws ArgumentError verify_real_solution(instance, Dict("x" => 0); max_variables=0)
        end
        let
            instance = parse_instance("""
                <instance format="XCSP3" type="NCSP">
                  <variables><var id="x" type="real">[0,1]</var><var id="y" type="real">[0,1]</var></variables>
                  <constraints><intension>eq(mul(x,y),0)</intension></constraints>
                </instance>
                """)
            @test_throws ArgumentError verify_real_solution(instance, Dict("x" => 0, "y" => 0))
        end
        # Row budget exhaustion also converts to ArgumentError.
        let
            instance = parse_instance("""
                <instance format="XCSP3" type="NCSP">
                  <variables><var id="x" type="real">[0,1]</var></variables>
                  <constraints><intension>eq(x,0)</intension></constraints>
                </instance>
                """)
            @test_throws ArgumentError verify_real_solution(instance, Dict("x" => 0); max_rows=0)
        end
    end

    @testset "real_search: interior point for half-bounded range" begin
        let
            bounds = (lower=XCSP3._RealNumber(1//2), upper=nothing, open_lower=false, open_upper=false)
            @test XCSP3._real_interior(bounds) == XCSP3._RealNumber(3//2)
        end
        let
            bounds = (lower=nothing, upper=XCSP3._RealNumber(1//2), open_lower=false, open_upper=false)
            @test XCSP3._real_interior(bounds) == XCSP3._RealNumber(-1//2)
        end
        # Fully unbounded returns zero.
        let
            bounds = (lower=nothing, upper=nothing, open_lower=true, open_upper=true)
            @test XCSP3._real_interior(bounds) == XCSP3._RealNumber(0)
        end
    end

    @testset "real_search: projection deadline during row normalization" begin
        let
            variable = XCSP3._real_variable(1)
            rows = only(XCSP3._real_comparison(:eq, variable))
            visits = Ref(0)
            function check_time()
                visits[] += 1
                visits[] < 2 || throw(XCSP3._RealSearchLimit(:time_limit))
            end
            check_pair() = error("No elimination pair should be generated")
            @test_throws XCSP3._RealSearchLimit XCSP3._project_real_rows(rows, 1, check_time, check_pair, 2; preserve=1)
            @test visits[] == 2
        end
    end

    @testset "real_solution: unsupported framework rejection" begin
        let
            solution = RealSolution(:solution, ["x"], [0])
            variable = GenericVariable("x", :real,
                CoreElement("var", Dict("id" => "x", "type" => "real"), "[0,1]", CoreElement[]))
            instance = Instance(; type="UNKNOWN", variables=[variable], constraints=AbstractConstraint[])
            @test_throws ArgumentError validate_solution(solution; instance)
        end
        # CSP/NCSP reject a cost-bearing solution.
        let
            solution = RealSolution(:optimum, ["x"], [0]; cost=0)
            variable = GenericVariable("x", :real,
                CoreElement("var", Dict("id" => "x", "type" => "real"), "[0,1]", CoreElement[]))
            instance = Instance(; type="NCSP", variables=[variable], constraints=AbstractConstraint[])
            @test_throws ArgumentError validate_solution(solution; instance)
        end
        # COP/NCOP reject a cost-free solution.
        let
            solution = RealSolution(:solution, ["x"], [0])
            variable = GenericVariable("x", :real,
                CoreElement("var", Dict("id" => "x", "type" => "real"), "[0,1]", CoreElement[]))
            constraint = CoreConstraint(IntensionConstraint("c", "eq(x,0)"))
            objective = MinimizeObjective("cost", "x")
            instance = Instance(; type="NCOP", variables=[variable], constraints=[constraint], objectives=[objective])
            @test_throws ArgumentError validate_solution(solution; instance)
        end
    end

    @testset "real_transcendental_objective: enclosure requires finite bounds" begin
        let
            expression = (; constant=XCSP3._RealNumber(0), log_coefficient=XCSP3._RealNumber(1), log_argument=XCSP3._RealNumber(2))
            unbounded = RealSolutionInterval(nothing, 1; open_lower=true)
            @test_throws ArgumentError XCSP3._real_log_objective_enclosure(expression, unbounded)
        end
        let
            expression = (; constant=XCSP3._RealNumber(0), log_coefficient=XCSP3._RealNumber(1), log_argument=XCSP3._RealNumber(2))
            unbounded = RealSolutionInterval(0, nothing; open_upper=true)
            @test_throws ArgumentError XCSP3._real_log_objective_enclosure(expression, unbounded)
        end
        # Finite bounds produce an open enclosure.
        let
            expression = (; constant=XCSP3._RealNumber(0), log_coefficient=XCSP3._RealNumber(1), log_argument=XCSP3._RealNumber(2))
            finite = RealSolutionInterval(1, 2)
            enclosure = XCSP3._real_log_objective_enclosure(expression, finite)
            @test enclosure.open_lower && enclosure.open_upper
        end
    end

    @testset "real_polynomial: sexpression for empty projection" begin
        let
            @test XCSP3._polynomial_sexpression(nothing) == Any[]
        end
    end

    @testset "real_polynomial: AlgebraicReal hashing and equality" begin
        let
            a = AlgebraicReal("x", 1)
            b = AlgebraicReal("x", 1)
            c = AlgebraicReal("x", 2)
            @test a == b
            @test hash(a) == hash(b)
            @test a != c
        end
    end

    @testset "real_polynomial: decoded value rejection" begin
        let
            @test_throws ArgumentError XCSP3._polynomial_decoded_value(:not_a_value)
            @test_throws ArgumentError XCSP3._polynomial_decoded_value(["/", "1", "0"])
        end
        # Valid rational decoding succeeds.
        let
            @test XCSP3._polynomial_decoded_value(["/", "1", "2"]) == XCSP3._RealNumber(1//2)
            @test XCSP3._polynomial_decoded_value("3") == XCSP3._RealNumber(3)
        end
    end

    @testset "real_polynomial: infinite bound recognition" begin
        let
            @test XCSP3._polynomial_bound("oo") == :unbounded
            @test XCSP3._polynomial_bound(["-", "oo"]) == :unbounded
            @test XCSP3._polynomial_bound(["*", "-1", "oo"]) == :unbounded
            @test_throws ArgumentError XCSP3._polynomial_bound(["*", "1", "oo"])
        end
    end

    @testset "real_polynomial: predicate compilation boundaries" begin
        let
            slots = XCSP3._RealSlots(Dict("b" => 1), Dict("b" => XCSP3.Domain([0, 1])))
            guards = fresh_guards()
            result = XCSP3._polynomial_predicate("b", slots, guards)
            @test occursin("=", result)
        end
        # Non-binary domain is rejected.
        let
            slots = XCSP3._RealSlots(Dict("b" => 1), Dict("b" => XCSP3.Domain([0, 2])))
            guards = fresh_guards()
            @test_throws ArgumentError XCSP3._polynomial_predicate("b", slots, guards)
        end
        let
            slots = XCSP3._RealSlots(Dict("x" => 1, "y" => 2), Dict{String, XCSP3.Domain}())
            guards = fresh_guards()
            cond = XCSP3._parse_real_expression("eq(x,0)")
            yes = XCSP3._parse_real_expression("eq(y,0)")
            no = XCSP3._parse_real_expression("eq(x,1)")
            ite = XCSP3._RealCall(:if, [cond, yes, no])
            result = XCSP3._polynomial_predicate(ite, slots, guards)
            @test !isempty(result)
        end
        let
            slots = XCSP3._RealSlots(Dict("x" => 1), Dict{String, XCSP3.Domain}())
            guards = fresh_guards()
            bad = XCSP3._RealCall(:unsupported_poly_pred, ["x"])
            @test_throws ArgumentError XCSP3._polynomial_predicate(bad, slots, guards)
        end
        # Non-call, non-string expression is rejected.
        let
            slots = XCSP3._RealSlots(Dict("x" => 1), Dict{String, XCSP3.Domain}())
            guards = fresh_guards()
            @test_throws ArgumentError XCSP3._polynomial_predicate(42, slots, guards)
        end
    end

end

@testset "Piecewise objective witnesses and real conditions" begin
    instance = parse_instance("""<instance format="XCSP3" type="NCOP">
        <variables><var id="x" type="real">[0,1]</var><var id="y" type="real">[0,1]</var>
        <var id="free" type="real">[0,1]</var></variables><constraints/>
        <objectives><minimize type="maximum"><list>x y</list></minimize></objectives></instance>""")
    model = XCSP3._prepare_real(instance; max_variables=8, max_rows=128, max_branches=128)
    point = Dict("x"=>XCSP3._RealNumber(0))
    @test !XCSP3._complete_real_witness!(model, point)
    point["y"] = 1
    @test XCSP3._complete_real_witness!(model, point)
    @test 0 <= point["free"] <= 1
    @test XCSP3._solve_real_polynomial(instance, time_ns(), 60, 8, 128, 128, 0).status == :branch_limit
    cost = XCSP3._real_constant_cost_satisfies
    @test cost((; operator=:lt, target=3), 2)
    @test !cost((; operator=:lt, target=3), 3)
    @test_throws ArgumentError cost((; operator=:in, target="missing"), 1)
    element(xml) = XCSP3._core_element(XCSP3.EzXML.root(XCSP3._parse_xml(xml; huge=true)))
    function minimum_rule(interval)
        rule = element("<minimum><list>x y</list><condition>(in,$interval)</condition></minimum>")
        XCSP3._real_extremum_predicate(rule, :minimum, Dict())
    end
    @test minimum_rule("0..1").operator === :and
    @test minimum_rule("]-infinity,+infinity[").operator === :eq
    @test_throws ArgumentError minimum_rule("2..1")
    index = element("<minimumArg><list>x y</list><condition>(eq,1)</condition></minimumArg>")
    @test XCSP3._real_extremum_index_predicate(index, :minimum_arg, Dict(), Dict(), 100, error).operator === :or
    distant = element("<allDistant><list>x y</list><condition>(ge,1)</condition></allDistant>")
    @test XCSP3._real_all_distant_predicate(distant, Dict(), 100, error) isa XCSP3._RealCall
end

@testset "Exact reductions decline unsupported forms" begin
    @test isnothing(XCSP3._polynomial_angle_square(1))
    args = XCSP3._parse_real_expression("lt(tanh(x),sinh(y))").arguments
    @test isnothing(XCSP3._polynomial_monotone_comparison(:lt, args, Dict("x"=>"x","y"=>"y"), nothing))
    slide = only(parse_core_constraints("""<constraints><slide><list>x y</list>
        <intension>lt(%0,%1)</intension></slide></constraints>"""))
    conjunction = XCSP3._real_slide_element(slide, 4, error)
    @test length(conjunction.children) == 2
    @test last(conjunction.children).text == "eq(0,0)"
    xml = "<noOverlap><origins>x[][]</origins><lengths>1 2 3 4</lengths></noOverlap>"
    element = XCSP3._core_element(XCSP3.EzXML.root(XCSP3._parse_xml(xml; huge=true)))
    predicate = XCSP3._real_no_overlap_predicate(element, Dict("x"=>[2,2]), 100, error)
    @test predicate.operator === :and
end

@testset "Logarithmic bounds require a conclusive enclosure" begin
    fixture(rhs) = parse_instance("""<instance format="XCSP3" type="NCOP">
        <variables><var id="x" type="real">[0,4]</var><var id="y" type="real">[2,2]</var></variables>
        <constraints><intension>ge(x,$rhs)</intension></constraints>
        <objectives><minimize>x</minimize></objectives></instance>""")
    model = fixture("ln(y)")
    child = XCSP3.CoreElement("function", Dict("id"=>"f"), "ge(x,ln(y))", XCSP3.CoreElement[])
    element = XCSP3.CoreElement("intension", Dict{String,String}(), "", [child])
    rule = XCSP3.CoreConstraint(nothing, :intension, (;element))
    cop = Instance(; type="NCOP", variables=model.variables, constraints=[rule], objectives=model.objectives)
    csp = Instance(; type="NCSP", variables=model.variables, constraints=[rule])
    @test isnothing(XCSP3._real_exponential_source(csp))
    @test isnothing(XCSP3._real_log_objective_source(cop, Returns(nothing); max_variables=8, max_rows=128))
    solve(m, t) = XCSP3._solve_real_log_objective(m, time_ns(), t;
        max_variables=8, max_rows=128, max_pairs=128, max_branches=128)
    @test solve(model, 0).status === :time_limit
    proof = solve(model, 60)
    @test proof.status === :optimal
    @test !verify_real_log_objective_certificate(model, proof.certificate; time_limit_sec=0)
    @test isnothing(solve(fixture("mul(x,ln(y))"), 60))
    domain = only(XCSP3._real_intervals("[0,1]"))
    @test isnothing(XCSP3._real_log_objective_component((; strict=false), domain, RealSolutionInterval(0,2)))
end

@testset "Polynomial certificate budgets and partial replies" begin
    instance = parse_instance("""<instance format="XCSP3" type="NCOP">
        <variables><var id="x" type="real">[0,2]</var></variables>
        <constraints/><objectives><minimize>mul(x,x)</minimize></objectives></instance>""")
    model = XCSP3._polynomial_model(instance; max_variables=8, max_rows=128)
    symbols = [model.symbols; XCSP3._POLYNOMIAL_COST]
    for (status, expected) in ((:resource_limit, :budget_exceeded), (:unknown, :unverified))
        limited = (script; symbols=String[]) -> (; status, values=nothing)
        @test XCSP3._prove_polynomial_xml_optimum(model, limited, symbols, 1) === expected
        # The candidate is better, but the independent verification was interrupted.
        interrupted = (script; symbols=String[]) -> isempty(symbols) ? limited(script) :
            (; status=:feasible, values="(($(first(symbols)) 0) (xcsp3_cost 0))")
        @test XCSP3._prove_polynomial_xml_optimum(model, interrupted, symbols, 1) === expected
    end
    report = XCSP3._verify_polynomial_xml_solution(instance,
        RealSolution(:solution, ["x"], [0]; cost=0), time_ns();
        max_variables=0, max_rows=128, max_steps=1000, time_limit_sec=60, prove=false)
    @test isnothing(report.feasible)
    @test report.status === :variable_limit
    hybrid = parse_instance("""<instance format="XCSP3" type="NCSP">
        <variables><var id="x" type="real">[0,2]</var><var id="y" type="real">[1,1]</var></variables>
        <constraints><extension type="hybrid-1"><list>x y</list><supports>({0,2},*)</supports></extension>
        </constraints></instance>""")
    for x in 0:2
        solution = RealSolution(:solution, ["x","y"], [x,1])
        result = XCSP3._verify_polynomial_xml_solution(hybrid, solution, time_ns();
            max_variables=4, max_rows=128, max_steps=100000, time_limit_sec=60, prove=false)
        @test result.feasible == (x != 1)
    end
end

@testset "Real-valued cost domains and objective guards" begin
    guards = XCSP3._PolynomialGuards(String[], String[], 128,
        Dict{String,Vector{XCSP3._RealInterval}}(), Ref(0), Returns(nothing),
        XCSP3._real_budget_error, Set{String}())
    refs = Set{String}()
    counter = XCSP3.CoreElement("realWindowCount", Dict{String,String}(), "cost", XCSP3.CoreElement[])
    comparison = XCSP3._polynomial_constraint(counter, Dict("cost"=>"v0"), guards,
        Dict(), Dict(), ["cost"], ["v0"], refs)
    @test refs == Set(["cost"])
    @test comparison == "(= 0.0 v0)"
    variables = "<variables><var id='x' type='real'>[0,1]</var><var id='y' type='real'>[0,1]</var></variables>"
    flow = parse_instance("""<instance format="XCSP3" type="NCSP">$variables
        <constraints><flow><list>x y</list><balance>1 -1</balance>
        <arcs>(0,1)(0,1)</arcs><weights>1 2</weights>
        <condition>(in,set(1,2))</condition></flow></constraints></instance>""")
    for x in (0, 1//2, 1)
        result = XCSP3._verify_polynomial_xml_solution(flow,
            RealSolution(:solution, ["x","y"], [x,1-x]), time_ns();
            max_variables=4, max_rows=128, max_steps=100000, time_limit_sec=60, prove=false)
        @test result.feasible == (x != 1//2)
    end
    # A piecewise expression with a gap must not silently return a cost.
    variable = XCSP3._real_variable(1)
    guard = only(XCSP3._real_comparison(:lt, variable))
    objective = XCSP3._RealPiecewiseObjective([(guard, variable)])
    @test_throws "no XCSP3 objective branch" XCSP3._real_evaluate(objective, [1])
end

@testset "Invalid multi-objective witness and empty optimum" begin
    # A generic objective other than a supported specialization must be rejected
    # by the affine fallback. Its successful cases (sum and expression) have
    # already been handled by _polynomial_objective.
    element = XCSP3.CoreElement("minimize", Dict("type"=>"product"), "x y", XCSP3.CoreElement[])
    source = XCSP3.GenericObjective(nothing, :minimize, element)
    @test_throws "unsupported XCSP3 affine real objective structure" XCSP3._polynomial_objective(
        source, Dict(), Dict(), Dict(), String[], String[], nothing, nothing, 128)
    model = (; names=["x","x"], symbols=["x1","x2"])
    evidence = (; status=:feasible, values="((x1 0) (x2 1) (c 0))")
    @test_throws "invalid internal XCSP3 multi-objective witness" XCSP3._polynomial_checked_vector(
        model, Returns(nothing), "", ["c"], evidence)
    x = XCSP3._real_variable(1)
    rows = [only(XCSP3._real_comparison(:lt, x)); only(XCSP3._real_comparison(:ge, x))]
    @test isnothing(XCSP3._solve_real_branch((;names=["x"], minimize=true), rows, x,
        Returns(nothing), Returns(true), 128))
end
