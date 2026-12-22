# Regression tests for integer proof certificates, annotation error isolation,
# window preparation, and filtering boundaries.

@testset "Count certificates with variable condition targets" begin
    function count_model(condition, tdomain; list = "x x", values = "0", xdomain = "0")
        parse_instance("""
            <instance format="XCSP3" type="CSP">
              <variables><var id="x">$xdomain</var><var id="t">$tdomain</var></variables>
              <constraints><count><list>$list</list><values>$values</values><condition>$condition</condition></count></constraints>
            </instance>
            """)
    end
    for (condition, tdomain) in (("(lt,t)", "0..1"), ("(le,t)", "0..1"), ("(gt,t)", "2..3"),
            ("(ge,t)", "3..4"), ("(ne,t)", "2"))
        let model = count_model(condition, tdomain)
            result = solve_integer(model; time_limit_sec = 60)
            @test result.infeasibility_proven && result.visited == 0
            @test result.count_certificate.possible_counts == [2]
            @test verify_count_infeasibility(model, result.count_certificate; time_limit_sec = 60)
        end
    end
    let model = count_model("(lt,t)", "1..2"; list = "x t")
        result = solve_integer(model; time_limit_sec = 60)
        @test result.status == :feasible && result.assignment == Dict("x" => 0, "t" => 2)
        @test !hasproperty(result, :count_certificate)
        @test verify_integer_assignment(model, result.assignment)
    end
    let model = count_model("(eq,t)", "0..1"; list = "x t")
        result = solve_integer(model; time_limit_sec = 60)
        @test result.status == :feasible && result.assignment == Dict("x" => 0, "t" => 1)
        @test !hasproperty(result, :count_certificate)
        @test verify_integer_assignment(model, result.assignment)
    end
    let model = count_model("(eq,t)", "1..2"; list = "x t", values = "1")
        result = solve_integer(model; time_limit_sec = 60)
        @test result.status == :feasible && result.assignment == Dict("x" => 0, "t" => 1)
        @test !hasproperty(result, :count_certificate)
        @test verify_integer_assignment(model, result.assignment)
    end
    let variables = [XCSP3.IntegerVariable("x", [(1, 1)])]
        literal = CoreConstraint(nothing, :count, (; list = parse_expression.(["0", "x"]),
            values = [0], condition = (operator = :eq, target = 1)))
        @test validate_core_constraint(literal)
        model = Instance(; type = "CSP", variables, constraints = [literal])
        result = solve_integer(model; time_limit_sec = 60)
        @test result.status == :feasible && result.assignment == Dict("x" => 1)
        @test !hasproperty(result, :count_certificate)
        @test verify_integer_assignment(model, result.assignment)
        repeated = CoreConstraint(nothing, :count, (; list = parse_expression.(["x", "x"]),
            values = [0], condition = (operator = :eq, target = 1)))
        contrast = Instance(; type = "CSP", variables, constraints = [repeated])
        proof = solve_integer(contrast; time_limit_sec = 60)
        @test proof.infeasibility_proven && proof.count_certificate.possible_counts == [0]
        @test verify_count_infeasibility(contrast, proof.count_certificate; time_limit_sec = 60)
    end
end

@testset "Difference certificates from constant bound rows" begin
    let model = parse_instance("""
        <instance format="XCSP3" type="CSP">
          <variables><var id="x">0..1</var></variables>
          <constraints><intension>le(0,1)</intension></constraints>
        </instance>
        """)
        result = solve_integer(model; time_limit_sec = 60)
        @test result.status == :feasible && !hasproperty(result, :difference_certificate)
        @test verify_integer_assignment(model, result.assignment)
    end
    let model = parse_instance("""
        <instance format="XCSP3" type="CSP">
          <variables><var id="x">0..1</var></variables>
          <constraints><intension>lt(1,0)</intension></constraints>
        </instance>
        """)
        result = solve_integer(model; time_limit_sec = 60)
        @test result.infeasibility_proven && result.visited == 0
        @test result.difference_certificate.cycle == [1]
        @test verify_integer_difference_infeasibility(model, result.difference_certificate; time_limit_sec = 60)
        @test !verify_integer_difference_infeasibility(model, IntegerDifferenceProof(Int[]); time_limit_sec = 60)
    end
end

@testset "Annotation errors stay isolated from valid advice" begin
    function annotated(hints)
        parse_instance("""
            <instance format="XCSP3" type="CSP">
              <variables><var id="x">0..1</var><var id="y">0..1</var></variables>
              <constraints><intension id="same">eq(x,y)</intension></constraints>
              <annotations>$hints</annotations>
            </instance>
            """)
    end
    let model = annotated("<decision>x</decision><decision>y</decision>")
        @test isnothing(XCSP3._integer_search_advice(model))
        result = solve_integer(model; time_limit_sec = 60)
        @test result.status == :feasible && result.assignment == Dict("x" => 0, "y" => 0)
    end
    let model = annotated("<decision>x</decision>")
        @test XCSP3._integer_search_advice(model) !== nothing
    end
    let model = annotated("<filtering type=\"bogus\"/><search consistency=\"FC\"/>")
        @test_throws ArgumentError XCSP3.filtering_annotations(model)
        rules = XCSP3._integer_filtering_rules(model)
        @test rules !== nothing && !isempty(rules.search)
        @test solve_integer(model; time_limit_sec = 60).status == :feasible
    end
    let model = annotated("<search consistency=\"bogus\"/><filtering type=\"FC\"/>")
        @test_throws ArgumentError XCSP3.search_annotations(model)
        rules = XCSP3._integer_filtering_rules(model)
        @test rules !== nothing && !isempty(rules.search)
        @test solve_integer(model; time_limit_sec = 60).status == :feasible
    end
    let model = annotated("<filtering type=\"FC\"/><restarts type=\"luby\" cutoff=\"0\"/>")
        rules = XCSP3._integer_filtering_rules(model)
        @test rules !== nothing && rules.restarts === nothing && !isempty(rules.search)
        result = solve_integer(model; time_limit_sec = 60)
        @test result.status == :feasible && !hasproperty(result, :restart_count)
    end
    let model = annotated("<filtering type=\"FC\"/><restarts type=\"geometric\" cutoff=\"4\" factor=\"0.5\"/>")
        rules = XCSP3._integer_filtering_rules(model)
        @test rules !== nothing && rules.restarts === nothing
    end
    let model = annotated("<filtering type=\"FC\"/><restarts type=\"luby\" cutoff=\"2\"/>")
        rules = XCSP3._integer_filtering_rules(model)
        @test rules !== nothing && rules.restarts !== nothing && rules.restarts.cutoff == 2
    end
end

@testset "Undeclared constraint references fall back to full scopes" begin
    let model = parse_instance("""
        <instance format="XCSP3" type="CSP">
          <variables><var id="x">0..1</var><var id="y">0..1</var></variables>
          <constraints><intension>eq(z,1)</intension></constraints>
          <annotations><search consistency="FC"/></annotations>
        </instance>
        """)
        err = try
            solve_integer(model; time_limit_sec = 60)
            nothing
        catch e
            e
        end
        @test err isa ArgumentError
        @test occursin("absent integer variable", sprint(showerror, err))
    end
end

@testset "Window predicates require explicit cost conditions" begin
    function slide_model(template)
        parse_instance("""
            <instance format="XCSP3" type="CSP">
              <variables><array id="x" size="[3]">0..2</array></variables>
              <constraints><slide><list>x[]</list>$template</slide></constraints>
            </instance>
            """)
    end
    let model = slide_model("<intension type=\"soft\">lt(%0,%1)</intension>")
        err = try
            solve_integer(model; time_limit_sec = 60)
            nothing
        catch e
            e
        end
        @test err isa ArgumentError
        @test occursin("window predicate", sprint(showerror, err))
    end
    let model = slide_model("<intension type=\"soft\">lt(%0,%1)<cost>(eq,1)</cost></intension>")
        result = solve_integer(model; time_limit_sec = 60)
        @test result.status == :feasible
        @test result.assignment == Dict("x[0]" => 0, "x[1]" => 1, "x[2]" => 2)
        @test verify_integer_assignment(model, result.assignment)
    end
end

@testset "Seqbin hard windows with non-table templates" begin
    function seqbin_model()
        parse_instance("""
            <instance format="XCSP3" type="CSP">
              <variables><array id="x" size="[3]">0..2</array><var id="z">0..2</var></variables>
              <constraints><seqbin><list>x[]</list>
                <sum><list>%0 %1</list><condition>(ge,1)</condition></sum>
                <intension violable="true">lt(%0,%1)</intension><number>z</number></seqbin></constraints>
            </instance>
            """)
    end
    let model = seqbin_model()
        result = solve_integer(model; time_limit_sec = 60)
        @test result.status == :feasible
        @test verify_integer_assignment(model, result.assignment)
    end
    let model = seqbin_model()
        result = solve_integer(model; max_assignments = 1, time_limit_sec = 0)
        @test result.status == :time_limit && result.visited == 0
        @test !result.infeasibility_proven && result.assignment === nothing
    end
end

@testset "Bounds preprocessing at fully assigned scopes" begin
    let model = parse_instance("""
        <instance format="XCSP3" type="CSP">
          <variables><var id="x">0</var><var id="y">1</var></variables>
          <constraints><intension>eq(mul(x,y),1)</intension></constraints>
          <annotations><prepro consistency="BC"/></annotations>
        </instance>
        """)
        result = solve_integer(model; time_limit_sec = 60)
        @test result.infeasibility_proven && result.visited == 1
        @test !verify_integer_assignment(model, Dict("x" => 0, "y" => 1))
    end
end

@testset "Singleton consistency narrows root domains" begin
    function sac_model(hints)
        parse_instance("""
            <instance format="XCSP3" type="CSP">
              <variables><var id="x">0..1</var><var id="y">0..1</var><var id="z">0..1</var></variables>
              <constraints>
                <intension>eq(x,y)</intension><intension>ne(y,z)</intension><intension>le(x,z)</intension>
              </constraints>
              $hints
            </instance>
            """)
    end
    let model = sac_model("<annotations><search consistency=\"SAC\"/></annotations>")
        result = solve_integer(model; time_limit_sec = 60)
        @test result.status == :feasible && result.visited == 1
        @test result.assignment == Dict("x" => 0, "y" => 0, "z" => 1)
        @test verify_integer_assignment(model, result.assignment)
    end
    let plain = sac_model("")
        result = solve_integer(plain; time_limit_sec = 60)
        @test result.assignment == Dict("x" => 0, "y" => 0, "z" => 1)
        @test result.visited > 1
    end
end

@testset "Adaptive weighted degree with last conflict" begin
    let model = parse_instance("""
        <instance format="XCSP3" type="CSP">
          <variables><var id="x">0..1</var><var id="y">0..1</var></variables>
          <constraints>
            <intension id="c1">eq(x,y)</intension><intension id="c2">ne(x,y)</intension>
          </constraints>
          <annotations><varHeuristic lc="1"><min type="deg/ddeg/wdeg"/></varHeuristic>
            <filtering type="boundsZ"/></annotations>
        </instance>
        """)
        result = solve_integer(model; time_limit_sec = 60)
        @test result.infeasibility_proven && result.visited == 2
        @test !verify_integer_assignment(model, Dict("x" => 0, "y" => 1))
    end
end

@testset "Restart regions record narrowed domains" begin
    let model = parse_instance("""
        <instance format="XCSP3" type="CSP">
          <variables><var id="z">0..1</var><var id="x">0..1</var><var id="w">0..1</var></variables>
          <constraints>
            <intension id="a">ne(w,x)</intension><intension id="b">ge(add(w,z),1)</intension>
          </constraints>
          <annotations><filtering type="boundsZ">b</filtering><restarts type="luby" cutoff="1"/></annotations>
        </instance>
        """)
        result = solve_integer(model; time_limit_sec = 60)
        @test result.status == :feasible
        @test result.assignment == Dict("z" => 1, "x" => 1, "w" => 0)
        @test result.restart_count >= 1
        @test verify_integer_assignment(model, result.assignment)
    end
end

@testset "Preprocessed relations prune conflicting prefixes" begin
    let model = parse_instance("""
        <instance format="XCSP3" type="CSP">
          <variables><var id="z">0..1</var><var id="x">0..1</var><var id="w">0..1</var></variables>
          <constraints>
            <intension id="a">eq(x,z)</intension><intension id="b">ge(add(w,z),1)</intension>
          </constraints>
          <annotations><prepro consistency="PC"/><filtering type="boundsZ">b</filtering></annotations>
        </instance>
        """)
        result = solve_integer(model; time_limit_sec = 60)
        @test result.status == :feasible
        @test result.assignment == Dict("z" => 1, "x" => 1, "w" => 0)
        @test verify_integer_assignment(model, result.assignment)
    end
end

@testset "BoundsR formula construction branches" begin
    rel(text) = CoreConstraint(nothing, :intension, (; expression = parse_expression(text), wrapped = false))
    let scope = Set(["x", "y"])
        inverted = XCSP3._integer_real_filter_formula(
            CoreConstraint(nothing, :not, (; children = [rel("lt(x,y)")])), scope)
        direct = XCSP3._integer_real_filter_formula(rel("ge(x,y)"), scope)
        @test inverted !== nothing && direct !== nothing
        @test length(inverted[2]) == 1 && length(direct[2]) == 1
    end
    let scope = Set(["x", "y", "z"])
        children = [rel("lt(x,y)"), rel("gt(y,z)")]
        disjunction = XCSP3._integer_real_filter_formula(CoreConstraint(nothing, :or, (; children)), scope)
        conjunction = XCSP3._integer_real_filter_formula(CoreConstraint(nothing, :and, (; children)), scope)
        @test disjunction !== nothing && length(disjunction[2]) == 2
        @test conjunction !== nothing && length(conjunction[2]) == 1 && length(only(conjunction[2])) == 2
    end
    let scope = Set(["x", "y"])
        fixed = XCSP3._integer_real_filter_formula(
            CoreConstraint(nothing, :instantiation, (; list = ["x", "y"], values = [0, 1])), scope)
        wildcard = XCSP3._integer_real_filter_formula(
            CoreConstraint(nothing, :instantiation, (; list = ["x", "y"], values = [0, nothing])), scope)
        @test fixed !== nothing && length(only(fixed[2])) == 4
        @test wildcard !== nothing && length(only(wildcard[2])) == 2
    end
    let scope = Set(["k", "x"])
        scaled = XCSP3._integer_real_filter_formula(
            CoreConstraint(nothing, :sum, (; list = ["x", 3], coeffs = [1, "k"],
                condition = (operator = :le, target = 10))), scope)
        @test scaled !== nothing && length(scaled[2]) == 1
        @test Set(keys(only(only(scaled[2])).terms)) == Set([1, 2])
    end
    let scope = Set(["k", "m", "x", "y"])
        product = CoreConstraint(nothing, :sum, (; list = ["x", "y"], coeffs = ["k", "m"],
            condition = (operator = :le, target = 10)))
        @test isnothing(XCSP3._integer_real_filter_formula(product, scope))
        @test_throws XCSP3._NonAffineReal XCSP3._integer_real_filter_rows(product,
            Dict("k" => 1, "m" => 2, "x" => 3, "y" => 4), false)
    end
    let scope = Set(["x", "y"])
        interval = XCSP3._integer_real_filter_formula(
            CoreConstraint(nothing, :sum, (; list = ["x", "y"], coeffs = nothing,
                condition = (operator = :in, target = (0, 5)))), scope)
        @test interval !== nothing && length(interval[2]) == 1 && length(only(interval[2])) == 2
    end
    let scope = Set(["x", "y"])
        unsupported = CoreConstraint(nothing, :count, (; list = parse_expression.(["x", "y"]),
            values = [0], condition = (operator = :eq, target = 0)))
        @test isnothing(XCSP3._integer_real_filter_formula(unsupported, scope))
        @test_throws XCSP3._NonAffineReal XCSP3._integer_real_filter_rows(unsupported,
            Dict("x" => 1, "y" => 2), false)
    end
    let model = parse_instance("""
        <instance format="XCSP3" type="CSP">
          <variables><var id="x">0..2</var><var id="y">0..2</var></variables>
          <constraints><or id="choice"><intension>lt(x,y)</intension><intension>gt(x,y)</intension></or></constraints>
          <annotations><filtering type="boundsR">choice</filtering></annotations>
        </instance>
        """)
        result = solve_integer(model; time_limit_sec = 60)
        @test result.status == :feasible
        @test result.assignment["x"] != result.assignment["y"]
        @test verify_integer_assignment(model, result.assignment)
    end
end
