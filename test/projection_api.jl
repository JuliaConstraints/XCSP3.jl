@testset "Projection API extensions" begin
    @test Base.get_extension(XCSP3, :XCSP3MOIExt) !== nothing
    @test Base.get_extension(XCSP3, :XCSP3JuMPExt) !== nothing

    make_xml = function (variables, constraints="", type="CSP", objectives="")
        """<instance format="XCSP3" type="$type"><variables>$variables</variables><constraints>$constraints</constraints>$objectives</instance>"""
    end
    xy = """<var id="x">0..1</var><var id="y">0..1</var>"""
    table_constraints = """<extension><list>x y</list><supports>(0,0) (0,1) (1,0)</supports></extension>"""
    table_xml = make_xml(xy, table_constraints)

    @testset "Automatic profiles and exhaustive finite projections" begin
        @testset "multiple affine constraints" begin
            xml = make_xml(xy, """<allDifferent>x y</allDifferent><sum><list>x y</list><condition>(le,1)</condition></sum>""")
            instance = parse_instance(xml)
            lowered = XCSP3.moi_model(instance; profile=:auto)
            @test lowered.model isa MOI.Utilities.Model{Float64}
            @test lowered.profiles == [:moi_affine]
            @test sort(collect(keys(lowered.variables))) == ["x", "y"]
            @test check_projection(instance, :moi_affine) == 4

            jump = XCSP3.jump_model(instance; profile=:auto)
            @test jump[:xcsp3_profiles] == [:jump_affine]
            @test sort(collect(keys(jump[:decision_variables]))) == ["x", "y"]
            @test all(value -> value isa JuMP.VariableRef, values(jump[:decision_variables]))
            @test check_projection(instance, :jump_affine) == 4
        end

        @testset "mixed automatic formulations" begin
            mixed = parse_instance(make_xml(xy, "<allDifferent>x y</allDifferent>" * table_constraints))
            @test XCSP3.moi_model(mixed; profile=:auto).profiles ==
                [:moi_affine, :moi_bounded_table]
            @test XCSP3.jump_model(mixed; profile=:auto)[:xcsp3_profiles] ==
                [:jump_affine, :jump_bounded_table]

            table = parse_instance(table_xml)
            @test check_projection(table, :moi_bounded_table) == 4
            @test check_projection(table, :jump_bounded_table) == 4
        end

        @testset "Objective order and ties" begin
            for (objective, cost) in (
                    ("<minimize>sub(neg(x),mul(2,y))</minimize>", (x,y) -> -x-2y),
                    ("<minimize type='sum'><list>x y</list><coeffs>2 -1</coeffs></minimize>", (x,y) -> 2x-y),
                    ("<minimize type='minimum'><list>x y</list></minimize>", min),
                    ("<minimize type='minimum'><list>x y</list><coeffs>2 -1</coeffs></minimize>", (x,y) -> min(2x,-y)),
                    ("<minimize type='maximum'><list>x y</list></minimize>", max),
                    ("<minimize type='nValues'><list>x y</list></minimize>", (x,y) -> x == y ? 1 : 2))
                instance = parse_instance(make_xml(xy, "", "COP", "<objectives>$objective</objectives>"))
                for profile in (:moi_affine, :jump_affine)
                    @test check_projection(instance, profile; cost) == 4
                end
            end
        end
        @testset "COP objective formulations" begin
            for (label, objective, profile) in (
                ("affine", "<minimize>add(x,y)</minimize>", :moi_affine),
                ("lexicographic", "<minimize type=\"lex\"><list>x y</list></minimize>", :moi_affine),
                ("nonlinear", "<minimize>mul(x,y)</minimize>", :moi_bounded_table),
            )
                @testset "$label" begin
                    xml = make_xml(xy, "", "COP", "<objectives>$objective</objectives>")
                    instance = parse_instance(xml)
                    lowered = XCSP3.moi_model(instance; profile=:auto)
                    @test lowered.profiles == [profile]
                    @test check_projection(instance, profile) == 4

                    jump_profile = Symbol(replace(String(profile), r"^moi_" => "jump_"))
                    jump = XCSP3.jump_model(instance; profile=:auto)
                    @test jump[:xcsp3_profiles] == [jump_profile]
                    @test check_projection(instance, jump_profile) == 4
                end
            end
        end
    end

    @testset "Public contract errors" begin
        base = parse_instance(make_xml(xy, "<allDifferent>x y</allDifferent>"))
        @test_throws ArgumentError XCSP3.moi_model(base; profile=:unknown)
        @test_throws ArgumentError XCSP3.moi_model(base; unknown=1)
        @test_throws ArgumentError XCSP3.moi_model(base; max_variables=0)
        @test_throws ArgumentError XCSP3.moi_model(base; max_domain_values=true)
        @test_throws ArgumentError XCSP3.moi_model(base; max_table_tuples=0)
        @test_throws ArgumentError XCSP3.moi_model(base; max_total_tuples=0)
        @test_throws ArgumentError XCSP3.moi_model(base; max_grammar_work=-1)
        @test_throws ArgumentError XCSP3.moi_model(base; max_bound_pairs=-1)
        @test_throws ArgumentError XCSP3.moi_model(base; max_variables=big(typemax(Int)) + 1)
        @test XCSP3.moi_model(base; max_grammar_work=0, max_bound_pairs=0).profiles == [:moi_affine]
        @test_throws ArgumentError XCSP3.moi_model(base; max_variables=1)
        @test_throws ArgumentError XCSP3.moi_model(base; max_domain_values=1)

        table = parse_instance(table_xml)
        @test_throws ArgumentError XCSP3.moi_model(table; max_table_tuples=1)
        @test_throws ArgumentError XCSP3.moi_model(table; profile=:moi_affine)

        nonlinear = parse_instance(make_xml(xy, "", "COP",
            "<objectives><minimize>mul(x,y)</minimize></objectives>"))
        for profile in (:moi_affine, :moi_pair_tables, :moi_window_tables, :moi_layered_flow)
            @test_throws ArgumentError XCSP3.moi_model(nonlinear; profile)
        end

        @test_throws ArgumentError XCSP3.jump_model(base; profile=:moi_affine)
        @test_throws ArgumentError XCSP3.jump_model(base; profile=:jump_affine, unknown=1)
        if isnothing(Base.get_extension(XCSP3, :XCSP3CPEExt))
            @test_throws ArgumentError XCSP3.jump_model(base; profile=:cpe)
        else
            global_model = XCSP3.jump_model(base; profile=:cpe)
            @test global_model[:xcsp3_profiles] == [:cpe]
            @test Set(keys(global_model[:decision_variables])) == Set(["x", "y"])
        end

        for (label, xml) in (
            ("temporal", make_xml(xy, "", "TCSP")),
            ("real", make_xml("""<var id="x" type="real">[0,1]</var>""")),
            ("graph", make_xml("""<var id="g" type="directed graph">domain</var>""")),
            ("set", make_xml("""<var id="s" type="set">0 1</var>""")),
            ("symbolic", make_xml("""<var id="s" type="symbolic">red blue</var>""")),
            ("framework", make_xml(xy, "", "WCSP")),
            ("CSP objective", make_xml(xy, "", "CSP",
                "<objectives><minimize>x</minimize></objectives>")),
            ("COP without objective", make_xml(xy, "", "COP")),
            ("COP with multiple objectives", make_xml(xy, "", "COP",
                "<objectives><minimize>x</minimize><maximize>y</maximize></objectives>")),
        )
            @testset "$label" begin
                instance = parse_instance(xml)
                @test_throws ArgumentError XCSP3.moi_model(instance; profile=:auto)
            end
        end
    end

    @testset "Derived finite domains and empty models" begin
        unbounded = parse_instance(make_xml("""<var id="x">-infinity..+infinity</var>"""))
        @test_throws ArgumentError XCSP3.moi_model(unbounded; profile=:auto)

        implied = parse_instance(make_xml("""<var id="x">-infinity..+infinity</var>""",
            """<sum><list>x</list><condition>(eq,0)</condition></sum>"""))
        lowered = XCSP3.moi_model(implied; profile=:auto)
        @test lowered.profiles == [:moi_affine]
        @test sort(collect(keys(lowered.variables))) == ["x"]

        empty = parse_instance(make_xml("""<var id="x">-infinity..+infinity</var>""",
            """<intension>eq(x,0)</intension><intension>eq(x,1)</intension>"""))
        empty_model = XCSP3.moi_model(empty; profile=:auto)
        @test isempty(empty_model.profiles)
        @test sort(collect(keys(empty_model.variables))) == ["x"]
        optimizer = MOI.instantiate(HiGHS.Optimizer; with_bridge_type=Float64)
        MOI.set(optimizer, MOI.Silent(), true)
        MOI.set(optimizer, MOI.NumberOfThreads(), 1)
        MOI.copy_to(optimizer, empty_model.model)
        MOI.optimize!(optimizer)
        @test MOI.get(optimizer, MOI.TerminationStatus()) == MOI.INFEASIBLE
    end
end
