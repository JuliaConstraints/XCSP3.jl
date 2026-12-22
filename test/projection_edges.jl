@testset "Projection public edge regressions" begin
    let
        moie = Base.get_extension(XCSP3, :XCSP3MOIExt)
        @test moie !== nothing

        fixture = function (variables, body; type="CSP", objectives="")
            "<instance format='XCSP3' type='$type'><variables>$variables</variables><constraints>$body</constraints>$objectives</instance>"
        end
        declarations = function (domains)
            join("<var id='$(name)'>$(domain)</var>" for (name, domain) in domains)
        end
        instance_for = function (domains, body; type="CSP", objectives="")
            parse_instance(fixture(declarations(domains), body; type=type, objectives=objectives))
        end
        check_case = function (name, domains, body, expected; type="CSP", objectives="",
                profiles=(:moi_affine,), cost=nothing)
            instance = instance_for(domains, body; type=type, objectives=objectives)
            @testset "$name" begin
                for profile in profiles
                    @test check_projection(instance, profile; cost=cost) == expected
                end
            end
        end

        @testset "Counting and collection boundaries" begin
            check_case("increasing cardinality also orders its scope",
                [("x", "0..1"), ("y", "0..1")],
                "<cardinality><list restriction='increasing'>x y</list><values>0 1</values><occurs>1 1</occurs></cardinality>", 4)
            check_case("literal set count uses the counting membership row",
                [("x", "0..1"), ("y", "0..1")],
                "<count><list>x y</list><values>0</values><condition>(in,set(1))</condition></count>", 4)
            check_case("fixed values contribute to nValues",
                [("x", "0"), ("y", "0..1")],
                "<nValues><list>x y</list><condition>(eq,1)</condition></nValues>", 2)
            check_case("fixed set collections compare equal and unequal coordinates",
                [("a", "0"), ("b", "0"), ("c", "0"), ("d", "1")],
                "<nValues><set>a b</set><set>c d</set><condition>(eq,2)</condition></nValues>", 1)
            check_case("equal fixed set collections are counted once",
                [("a", "0"), ("b", "0"), ("c", "0"), ("d", "0")],
                "<nValues><set>a b</set><set>c d</set><condition>(eq,1)</condition></nValues>", 1)
            check_case("tuple collections with an exception use ranked observations",
                [("x0", "0..1"), ("x1", "0..1"), ("x2", "0..1"), ("x3", "0..1")],
                "<nValues><list>x0 x1</list><list>x2 x3</list><except>(0,0)</except><condition>(eq,2)</condition></nValues>", 16)
            check_case("fixed count positions include present and absent literal members",
                [("x0", "0"), ("x1", "1")],
                "<count><list>x0 x1</list><values>0</values><condition>(eq,1)</condition></count>", 1)
            check_case("fixed count position with a variable target keeps its indicator",
                [("x", "0"), ("t", "0..1")],
                "<count><list>x x</list><values>t</values><condition>(eq,2)</condition></count>", 2)
            check_case("count positions mix literal variable and absent memberships",
                [("x", "0..2"), ("t", "0..1")],
                "<count><list>x x</list><values>0 t</values><condition>(eq,2)</condition></count>", 6)
        end

        @testset "Scope and lowering fallbacks" begin
            check_case("bounded slide scope includes compiled window variables",
                [("x", "0..1"), ("y", "0..1")],
                "<slide><list>x y</list><intension>lt(%0,%1)</intension></slide>", 4;
                profiles=(:moi_bounded_table,))
            check_case("sequence wider than its list has an empty table scope",
                [("x", "0..1"), ("y", "0..1")],
                "<sequence><list window='3'>x y</list><values>1</values><condition>(eq,1)</condition></sequence>", 4;
                profiles=(:moi_bounded_table,))
            check_case("bounded seqbin scope includes its number and both templates",
                [("x", "0..1"), ("y", "0..1"), ("z", "0..1"), ("n", "1")],
                "<seqbin><list>x y z</list><intension>ne(%0,%1)</intension><intension violable='true'>lt(%0,%1)</intension><number>n</number></seqbin>", 8;
                profiles=(:moi_bounded_table,))
            check_case("bounded grammar scope comes from its list",
                [("x", "0..1"), ("y", "0..1")],
                "<grammar><list>x y</list><terminal>0 1</terminal><rules>(S,0 1)</rules><start>S</start></grammar>", 4;
                profiles=(:moi_bounded_table,))
            check_case("bounded reification scope includes controller and body",
                [("x", "0..1"), ("y", "0..1"), ("f", "0..1")],
                "<sum reifiedBy='f'><list>x y</list><condition>(ge,1)</condition></sum>", 8;
                profiles=(:moi_bounded_table,))
            check_case("specialized table objective walks terms and coefficients",
                [("x", "0..1"), ("y", "0..1")], "", 4;
                type="COP",
                objectives="<objectives><minimize type='sum'><list>x y</list><coeffs>2 -1</coeffs></minimize></objectives>",
                profiles=(:moi_bounded_table,), cost=(x, y) -> 2x - y)
            check_case("logical and decomposes into affine children",
                [("x", "0..1"), ("y", "0..1")],
                "<and><allEqual><list>x y</list></allEqual><sum><list>x y</list><condition>(le,1)</condition></sum></and>", 4)
            check_case("matrix cardinality uses its dedicated affine lowering",
                [("a", "0..1"), ("b", "0..1"), ("c", "0..1"), ("d", "0..1")],
                "<cardinality><matrix>(a,b)(c,d)</matrix><values>0 1</values><rowOccurs>(1,1)(1,1)</rowOccurs><colOccurs>(1,1)(1,1)</colOccurs></cardinality>", 16)

            nonlinear = instance_for([("x", "0..1"), ("y", "0..1")],
                "<intension>eq(mul(x,y),1)</intension>")
            @test_throws ArgumentError XCSP3.moi_model(nonlinear; profile=:moi_affine)

            pair_limited = instance_for([("x", "0..1"), ("y", "0..1")],
                "<noOverlap><origins>x y</origins><lengths>1 1</lengths></noOverlap>")
            @test_throws ArgumentError XCSP3.moi_model(pair_limited;
                profile=:moi_pair_tables, max_table_tuples=1)
        end

        @testset "Connection logic scheduling and graph boundaries" begin
            check_case("reified nonlinear sum uses the sum-view comparison fallback",
                [("x", "0..1"), ("f", "0..1")],
                "<sum reifiedBy='f'><list>mul(x,2)</list><condition>(eq,2)</condition></sum>", 4)
            check_case("sliding sum takes the first affine window path",
                [("x", "0..1"), ("y", "0..1"), ("z", "0..1")],
                "<slide><list>x y z</list><sum><list>%0 %1</list><condition>(le,1)</condition></sum></slide>", 8)
            check_case("fixed circuit edges exercise constant successor and rank rows",
                [("x", "1"), ("y", "0..1")],
                "<circuit><list>x y</list><size>2</size></circuit>", 2)

            collection = instance_for(
                [("x", "0..1"), ("y", "0..1"), ("z", "0..1"), ("w", "0..1")],
                "<nValues><list>x y</list><list>z w</list><condition>(in,set(1))</condition></nValues>")
            @test XCSP3.moi_model(collection; profile=:auto).profiles == [:moi_bounded_table]
            @test_throws ArgumentError XCSP3.moi_model(collection; profile=:moi_affine)
            @test check_projection(collection, :moi_bounded_table) == 16
        end

        @testset "Objective boundaries" begin
            @testset "unsupported functional objective falls back to ranked tables" begin
                div_objective = instance_for([("x", "0..2"), ("y", "0..1")], "";
                    type="COP", objectives="<objectives><minimize>div(x,2)</minimize></objectives>")
                @test XCSP3.moi_model(div_objective; profile=:auto).profiles == [:moi_bounded_table]
                @test check_projection(div_objective, :moi_bounded_table;
                    cost=(x, y) -> div(x, 2)) == 6
            end
            check_case("zero functional objective has a unit scale",
                [("x", "0..1"), ("y", "0..1")], "", 4;
                type="COP", objectives="<objectives><minimize>sub(x,x)</minimize></objectives>",
                cost=(x, y) -> 0)
            # The source coefficients exceed HiGHS' default matrix limit.
            # Check construction here and the complete rank map below.
            wide = instance_for([("x", "-9007199254740991 0 9007199254740990")], "";
                type="COP", objectives="<objectives><minimize>x</minimize></objectives>")
            @test XCSP3.moi_model(wide; profile=:moi_affine).profiles == [:moi_affine]
        end
    end
end

@testset "Projection internal boundary regressions" begin
    let
        moie = Base.get_extension(XCSP3, :XCSP3MOIExt)
        layouts = XCSP3._solution_array_layouts(nothing)
        indexed_fixture = function (names, domains)
            values = Dict{String,Vector{XCSP3.DomainInteger}}()
            for (name, domain) in zip(names, domains)
                values[name] = XCSP3.DomainInteger[domain...]
            end
            model = MOI.Utilities.Model{Float64}()
            indexed = moie._xcsp_indexed_variables!(model, names, values)
            return (; model, values, indexed)
        end

        @testset "Extremum view rejection and literal boundaries" begin
            values = Dict("x" => [0, 1], "y" => [0, 1])
            choices = Dict{String,Vector{MOI.VariableIndex}}()
            @test moie._xcsp_extremum_view(2, values, choices, 1) == ((2,), ())

            add = XCSP3.ExpressionCall(:add, XCSP3.IntegerExpression[
                XCSP3.ExpressionReference("x"), XCSP3.ExpressionReference("y")])
            @test isnothing(moie._xcsp_extremum_view(add, values, choices, 10))

            mul = XCSP3.ExpressionCall(:mul, XCSP3.IntegerExpression[
                XCSP3.ExpressionReference("x"), XCSP3.ExpressionLiteral(2)])
            @test isnothing(moie._xcsp_extremum_view(mul, values, choices, 10))
        end

        @testset "Table scope diagnostics" begin
            values = Dict("x" => [0, 1])
            missing_row = () -> moie._xcsp_moi_rows(
                assignment -> assignment["missing"], ["x"], values, 2)
            @test_throws ArgumentError missing_row()
            @test moie._xcsp_moi_rows(assignment -> assignment["x"] == 1,
                ["x"], values, 2).rows == [[2]]
        end

        @testset "Arithmetic view fallback" begin
            bad_division = XCSP3.ExpressionCall(:div, XCSP3.IntegerExpression[
                XCSP3.ExpressionLiteral(1), XCSP3.ExpressionLiteral(0)])
            bad_sum = XCSP3.CoreConstraint(nothing, :sum,
                (; list=XCSP3.IntegerExpression[bad_division], coeffs=nothing,
                  condition=(operator=:eq, target=0)))
            values = Dict{String,Vector{XCSP3.DomainInteger}}()
            choices = Dict{String,Vector{MOI.VariableIndex}}()
            @test isnothing(moie._xcsp_sum_views(bad_sum, values, choices))
        end

        @testset "Pair table selection boundaries" begin
            fixture = indexed_fixture(["a", "b", "c"], fill(0:1, 3))
            pair = (; origins=["a", "b"], lengths=[1, 1], zero_ignored=true)
            triple = (; origins=["a", "b", "c"], lengths=[1, 1, 1], zero_ignored=true)
            @test isnothing(moie._xcsp_no_overlap_tables!(fixture.model,
                fixture.indexed.variables, pair, fixture.values, fixture.values, 100, 100))
            @test isnothing(moie._xcsp_no_overlap_tables!(fixture.model,
                fixture.indexed.variables, triple, fixture.values, fixture.values, 100, 100))
            @test moie._xcsp_no_overlap_tables!(fixture.model,
                fixture.indexed.variables, pair, fixture.values, fixture.values,
                100, 100; force=true) == 4
        end

        # The internal formulation accepts a rank even though the XML element
        # parser exposes rank only for minimumArg and maximumArg.
        @testset "First and last matches in the indexed element formulation" begin
            for (rank, expected) in ((:first, 1), (:last, 3)), condition in (
                    (; operator=:eq, target=5), (; operator=:eq, target="t"),
                    (; operator=:in, target=(4, 5)), (; operator=:in, target=XCSP3.parse_expression("set(4,5)")))
                fixture = indexed_fixture(["i","t"], [0:2,5:5])
                arguments = (; entries=[5, 6, 5], indices=["i"], starts=[0], matrix=false,
                    condition, rank)
                @test moie._xcsp_affine_element!(fixture.model, arguments, fixture.values,
                    fixture.indexed.choices, 100)
                optimizer = MOI.instantiate(HiGHS.Optimizer; with_bridge_type=Float64)
                MOI.set(optimizer, MOI.Silent(), true)
                MOI.set(optimizer, MOI.NumberOfThreads(), 1)
                mapping = MOI.copy_to(optimizer, fixture.model)
                MOI.optimize!(optimizer)
                @test MOI.get(optimizer, MOI.TerminationStatus()) == MOI.OPTIMAL
                index = mapping[fixture.indexed.variables["i"]]
                @test MOI.get(optimizer, MOI.VariablePrimal(), index) ≈ expected
            end
        end

        @testset "Wide objective rank encoding" begin
            M = big(2)^53 - 1
            fixture = indexed_fixture(["x"], [[-M, 0, M - 1]])
            for (source, expected, lower, upper) in (
                    ("x", [0, 1, 2], 0, 2),
                    ("neg(x)", [0, -1, -2], -2, 0))
                objective = XCSP3.MinimizeObjective("cost", source)
                encoding = moie._xcsp_affine_objective_encoding(objective,
                    fixture.values, fixture.indexed.choices, layouts)
                @test !isnothing(encoding)
                if !isnothing(encoding)
                    @test encoding.lower == lower
                    @test encoding.upper == upper
                    @test length(encoding.terms) == 2
                    @test [encoding.score(Dict("x" => position)) for position in 1:3] == expected
                end
            end
        end

        @testset "Lexicographic radix partition" begin
            names = ["x$i" for i in 1:7]
            fixture = indexed_fixture(names, fill(0:255, 7))
            objective = XCSP3.MinimizeObjective("lex", XCSP3.Lex, names)
            blocks = moie._xcsp_lexicographic_blocks!(fixture.model, objective,
                fixture.indexed.choices, layouts)
            @test !isnothing(blocks)
            if !isnothing(blocks)
                @test length(blocks) == 2
                @test blocks[1].names == names[1:6]
                @test blocks[2].names == names[7:7]
                base = Dict(name => 1 for name in names)
                shifted = copy(base)
                shifted[names[end]] = 2
                @test blocks[1].score(base) == blocks[1].score(shifted)
                @test blocks[2].score(base) == 0
                @test blocks[2].score(shifted) == 1
            end
        end
    end
end
