include(joinpath(@__DIR__, "..", "perf", "variants.jl"))

@testset "Core variant witnesses" begin
    cases = VariantWorkloads.variant_cases()
    keys = [(c.family, c.variant) for c in cases]
    @test allunique(keys)
    registry = Set((e.family, e.variant) for e in coverage_registry().entries
        if e.variant !== :section && !isnothing(e.core_section) &&
            occursin(r"^[456]\.", e.core_section) && !e.proof_only)
    @test Set(keys) == registry
    @test allunique([c.xml for c in cases])
    for case in cases
        @testset "$(case.family) / $(case.variant)" begin
            ctx = VariantWorkloads.prepare(case)
            @test Set(VariantWorkloads.operations) ==
                Set((:read_xml, :write_xml, :construct, :validate, :verify_assignment))
            solution = solve_integer(ctx.instance; max_assignments=100_000, time_limit_sec=60)
            @test !isnothing(solution.assignment)
            @test verify_integer_assignment(ctx.instance, solution.assignment)
            for op in VariantWorkloads.operations
                result = getfield(VariantWorkloads, op)(ctx)
                @test VariantWorkloads.check(Val(op), ctx, result)
            end
            flat = write_instance(ctx.instance; preserve_structure = false)
            @test verify_integer_assignment(parse_instance(flat), ctx.assignment)
        end
    end
end

@testset "Core boundary semantics" begin
    constraint(body) = only(parse_core_constraints("<constraints>$body</constraints>"))
    function replay(c)
        return only(parse_core_constraints(write_core_constraints([c])))
    end

    @testset "Retain untyped XML without guessing a typed interpretation" begin
        @test_throws ArgumentError parse_core_constraints("<instance><variables/></instance>")
        @test_throws ArgumentError validate_core_constraint(CoreConstraint(nothing, :unknown, (;)))
        for body in (
            """<circuit><list>x y</list><size id="s">2</size></circuit>""",
            "<allEqual><matrix>(x,y)(a,b)</matrix></allEqual>",
            "<lex><list>x y</list><operator>lt</operator></lex>",
            """<sequence><list window="2">x y</list><values id="v">1</values><condition>(eq,1)</condition></sequence>""",
        )
            c = constraint(body)
            @test hasproperty(c.arguments, :element)
            restored = replay(c)
            @test restored == c
            @test isequal(restored, c)
            @test hash(restored) == hash(c)
            @test hash(restored.arguments.element) == hash(c.arguments.element)
            @test get(Dict(c => :original), restored, nothing) === :original
            @test CoreConstraint("other", c.semantic, c.arguments) != c
            @test CoreConstraint(c.id, c.semantic, c.arguments, Dict("class" => "other")) != c
            @test CoreConstraint(c.id, :unknown, c.arguments) != c
        end
        leaf(tag, text; attrs = Dict{String,String}()) = CoreElement(tag, attrs, text, CoreElement[])
        x = leaf("list", "x")
        y = leaf("list", "y")
        @test x != y
        @test x != leaf("set", "x")
        @test x != leaf("list", "x"; attrs = Dict("id" => "scope"))
        node(children) = CoreElement("lex", Dict{String,String}(), "", children)
        @test node([x, y]) != node([y, x])
        @test node([x, y]) != node([x])
        @test length(Set([node([x, y]), deepcopy(node([x, y])), node([y, x])])) == 2

        for (body, patch) in (("<circuit>x y</circuit>", (; size = 2)),
                ("<channel>x y</channel>", (; first_index = 1)))
            c = constraint(body)
            invalid = CoreConstraint(nothing, c.semantic, merge(c.arguments, patch))
            @test_throws ArgumentError validate_core_constraint(invalid)
        end
    end

    @testset "Bind an ad hoc child and preserve its logical sibling" begin
        original = parse_instance("""
            <instance format="XCSP3" type="CSP">
              <variables><var id="a">0..1</var><var id="b">0..1</var></variables>
              <constraints><and id="both">
                <adhoc><form>same</form><scope>a b</scope></adhoc>
                <clause>a b</clause>
              </and></constraints>
            </instance>
            """)
        function same(payload, expand)
            a, b = expand(only(payload).text)
            expression = parse_expression("eq($a,$b)")
            return CoreConstraint(nothing, :intension, (; expression, wrapped = false))
        end
        bound = bind_adhoc(original, Dict("same" => same))
        @test first(only(original.constraints).arguments.children).semantic === :adhoc
        @test only(bound.constraints).id == "both"
        regenerated = parse_instance(write_instance(bound; preserve_structure = false))
        for a in 0:1, b in 0:1
            @test verify_integer_assignment(regenerated, Dict("a" => a, "b" => b)) ==
                (a == b == 1)
        end
    end

    @testset "Compact scheduling matrix selects boxes or individual tasks" begin
        function boxes(lengths)
            xml = """
                <instance type="CSP"><variables><array id="x" size="[2][2]">0..3</array></variables>
                <constraints><noOverlap><origins>x[][]</origins><lengths>$lengths</lengths></noOverlap></constraints>
                </instance>
                """
            return only(parse_core_constraints(xml))
        end
        boxes2d = boxes("(1,1)(1,1)")
        tasks = boxes("1 1 1 1")
        @test length(boxes2d.arguments.origins) == 2
        @test length(tasks.arguments.origins) == 4
        assignment = Dict("x[0][0]" => 0, "x[0][1]" => 0, "x[1][0]" => 0, "x[1][1]" => 1)
        @test satisfies_scheduling(replay(boxes2d), assignment)
        @test !satisfies_scheduling(replay(tasks), assignment)
        assignment["x[1][1]"] = 0
        @test !satisfies_scheduling(boxes2d, assignment)
        @test_throws DimensionMismatch boxes("x[][] x[][] x[][]")
    end

    @testset "Explicit slide arity and implicit precedence domains" begin
        body = """<slide><list collect="2">x y z</list><intension>lt(%0,%1)</intension></slide>"""
        slide = constraint(body)
        assignment = Dict("x" => 0, "y" => 1, "z" => 2)
        @test satisfies_slide(slide, assignment)
        @test !satisfies_slide(slide, merge(assignment, Dict("z" => 1)))
        @test_throws DimensionMismatch constraint(replace(body, "collect=\"2\"" => "collect=\"1\""))
        precedence = constraint("<precedence>x y z</precedence>")
        @test_throws ArgumentError satisfies_slide(precedence, assignment)
        @test_throws ArgumentError satisfies_channel(slide, assignment)
        @test_throws ArgumentError satisfies_precedence(precedence, assignment;
            domains = Dict(name => [0.5] for name in keys(assignment)))
        @test !satisfies_precedence(precedence, assignment;
            domains = Dict(name => [0, 1] for name in keys(assignment)))
    end

    @testset "Hybrid tables and exact occurrence bounds" begin
        table(rows) = constraint("""
            <extension type="hybrid-1"><list>x y</list><supports>$rows</supports></extension>
            """)
        unary = constraint("<extension><list>x</list><supports>0 2..4</supports></extension>")
        @test satisfies_extension(unary, Dict("x" => 0))
        @test !satisfies_extension(unary, Dict("x" => 1))
        @test satisfies_extension(unary, Dict("x" => 4))
        ordered = table("(0,0)(*,1)(1,0)")
        @test validate_core_constraint(ordered)
        @test satisfies_extension(ordered, Dict("x" => 1, "y" => 0))
        @test !satisfies_extension(ordered, Dict("x" => 2, "y" => 0))
        @test_throws ArgumentError validate_core_constraint(table("(1,0)(*,1)(0,0)"))
        @test_throws ArgumentError validate_core_constraint(table("(0,0)(0,0)"))
        cardinality = constraint("""
            <cardinality><list>x y</list><values>a b</values><occurs>m n</occurs></cardinality>
            """)
        assignment = Dict("x" => 0, "y" => 0, "a" => 0, "b" => 1, "m" => 1, "n" => 1)
        @test XCSP3._cardinality_violation(cardinality.arguments, assignment, false) == 1
        @test XCSP3._cardinality_violation(cardinality.arguments, assignment, true) == 2
        assignment["b"] = 0
        @test isnothing(XCSP3._cardinality_violation(cardinality.arguments, assignment, true))
        count = constraint("<count><list>x y</list><values>0</values><condition>(eq,1)</condition></count>")
        invalid = merge(count.arguments, (; condition = (; operator = :unknown, target = 1)))
        @test_throws ArgumentError validate_core_constraint(CoreConstraint(nothing, :count, invalid))
    end

    @testset "Sparse costs and unreachable languages" begin
        @test XCSP3._sum_cost_literals("(x,-2) (y,3)  ") == [("x", -2), ("y", 3)]
        @test_throws ArgumentError XCSP3._sum_cost_literals("(x,1) unexpected")
        @test XCSP3._sum_cost_rank([0, (2, 4)], 3) == 3
        @test_throws ArgumentError XCSP3._sum_cost_rank([0, (2, 4)], 1)
        outgoing = [[(0, 1)], [(1, 2)]]
        for edit in (false, true)
            @test isnothing(XCSP3._regular_violation(outgoing, 1, [2], [0, 1], edit))
            @test XCSP3._regular_violation(outgoing, 1, [1], [0, 0], edit) == 0
        end
    end
end
