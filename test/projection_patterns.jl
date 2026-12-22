@testset "Projection table patterns and MOI primitives" begin
    let
        moi_ext = Base.get_extension(XCSP3, :XCSP3MOIExt)
        @test moi_ext !== nothing

        make_xml = function (variables, constraints)
            """<instance format="XCSP3" type="CSP"><variables>$variables</variables><constraints>$constraints</constraints></instance>"""
        end
        check_xml = function (xml, moi_profile, jump_profile, expected)
            for profile in (moi_profile, jump_profile)
                @test check_projection(parse_instance(xml), profile) == expected
            end
        end
        pair01 = "<var id=\"x\">0..1</var><var id=\"y\">0..1</var>"
        wide2 = "<var id=\"x\">0..2</var><var id=\"y\">0..1</var>"

        @testset "Extension set cells and repeated scope entries" begin
            # Braced set cells take the vector rank path; unsorted, duplicate and
            # out-of-domain members collapse to the ranks the verifier accepts.
            check_xml(make_xml(wide2,
                    "<extension><list>x y</list><supports>({2,0,2},1) (1,0)</supports></extension>"),
                :moi_bounded_table, :jump_bounded_table, 6)
            check_xml(make_xml(wide2,
                    "<extension><list>x y</list><conflicts>({0,5},1) (2,{0,1})</conflicts></extension>"),
                :moi_bounded_table, :jump_bounded_table, 6)

            # A repeated scope entry intersects the ranks of every position in
            # both cell orders, and contradictory positions empty the intersection.
            check_xml(make_xml(wide2,
                    "<extension><list>x x y</list><supports>(0,{0,1},*) ({0,1},0,*) (1,1,0)</supports></extension>"),
                :moi_bounded_table, :jump_bounded_table, 6)
            check_xml(make_xml(wide2,
                    "<extension><list>x x x y</list><supports>({0,1},2,0,*) (2,2,2,1)</supports></extension>"),
                :moi_bounded_table, :jump_bounded_table, 6)
        end

        @testset "Unary sets map to sorted unique domain ranks" begin
            patterns = Tuple[]
            arguments = (; list=["x"], entries=[[8, 2, 8, 100]])
            moi_ext._xcsp_foreach_table_pattern(["x"], arguments, Dict("x"=>[2, 4, 8])) do pattern
                push!(patterns, pattern)
            end
            @test patterns == [([1, 3],)]
        end

        @testset "Extension tables whose rows admit no rank" begin
            # Every row admits an empty rank set, so the support lowering posts an
            # infeasible constraint while the verifier rejects every assignment.
            check_xml(make_xml(pair01,
                    "<extension><list>x y</list><supports>(*,{})</supports></extension>"),
                :moi_bounded_table, :jump_bounded_table, 4)
            check_xml(make_xml(pair01,
                    "<extension><list>x y</list><supports>(5,5)</supports></extension>"),
                :moi_bounded_table, :jump_bounded_table, 4)
            check_xml(make_xml("<var id=\"x\">0..1</var>",
                    "<extension><list>x</list><supports>5..7</supports></extension>"),
                :moi_bounded_table, :jump_bounded_table, 2)
        end

        @testset "Strict sum comparisons normalize to inclusive bounds" begin
            check_xml(make_xml(pair01,
                    "<sum><list>x y</list><condition>(lt,1)</condition></sum>"),
                :moi_affine, :jump_affine, 4)
            check_xml(make_xml(pair01,
                    "<sum><list>x y</list><condition>(gt,0)</condition></sum>"),
                :moi_affine, :jump_affine, 4)
        end

        @testset "Sum exclusion of literal set members" begin
            # The excluded member sits at the lower bound, strictly inside the
            # affine range, and at the upper bound of the expression range.
            for member in (0, 1, 2)
                xml = make_xml("<var id=\"x\">0..2</var>",
                    "<sum><list>x</list><condition>(notin,set($member))</condition></sum>")
                for profile in (:moi_affine, :jump_affine)
                    @test check_projection(parse_instance(xml), profile) == 3
                end
            end
        end

        @testset "Native support table expansion" begin
            # The only public caller passes native=false, so the native MOI.Table
            # path is driven through the extension module with valid table
            # arguments and checked against exhaustive rank assignments.
            build_fixture = function ()
                model = MOI.Utilities.Model{Float64}()
                values = Dict("x" => [0, 1, 2], "y" => [0, 1])
                variables = Dict{String, MOI.VariableIndex}()
                choices = Dict{String, Vector{MOI.VariableIndex}}()
                for name in ("x", "y")
                    domain = values[name]
                    rank = MOI.add_variable(model)
                    MOI.add_constraint(model, rank, MOI.Integer())
                    MOI.add_constraint(model, rank, MOI.Interval(1.0, Float64(length(domain))))
                    variables[name] = rank
                    indicators = [MOI.add_constrained_variable(model, MOI.ZeroOne())[1] for _ in domain]
                    choices[name] = indicators
                    moi_ext._moi_linear!(model,
                        [moi_ext._moi_term(1, indicator) for indicator in indicators], 0, MOI.EqualTo(1.0))
                    terms = [moi_ext._moi_term(-index, indicator) for (index, indicator) in enumerate(indicators)]
                    push!(terms, moi_ext._moi_term(1, rank))
                    moi_ext._moi_linear!(model, terms, 0, MOI.EqualTo(0.0))
                end
                return (; model, variables, choices, values)
            end
            arguments = (list = ["x", "y"], positive = true, entries = [[0, 1], [2, nothing]])
            expected = Set([(1, 2), (3, 1), (3, 2)])

            check_ranks = function (model, variables)
                for rx in 1:3, ry in 1:2
                    optimizer = MOI.instantiate(HiGHS.Optimizer; with_bridge_type=Float64)
                    MOI.set(optimizer, MOI.Silent(), true)
                    MOI.set(optimizer, MOI.NumberOfThreads(), 1)
                    mapping = MOI.copy_to(optimizer, model)
                    for (name, rank) in (("x", rx), ("y", ry))
                        term = MOI.ScalarAffineTerm(1.0, mapping[variables[name]])
                        MOI.add_constraint(optimizer, MOI.ScalarAffineFunction([term], 0.0),
                            MOI.EqualTo(Float64(rank)))
                    end
                    MOI.optimize!(optimizer)
                    status = MOI.get(optimizer, MOI.TerminationStatus())
                    @test (status == MOI.OPTIMAL) == ((rx, ry) in expected)
                end
            end

            @testset "native table within the pattern budget" begin
                (; model, variables, choices, values) = build_fixture()
                result = moi_ext._xcsp_supports!(model, variables, choices, arguments, values, 100; native=true)
                @test result.scanned == 3
                @test result.tables == 1
                @test result.patterns == 0
                present = MOI.get(model, MOI.ListOfConstraintTypesPresent())
                table_types = filter(pair -> pair[2] <: MOI.Table, present)
                @test length(table_types) == 1
                F, S = only(table_types)
                index = only(MOI.get(model, MOI.ListOfConstraintIndices{F, S}()))
                @test MOI.get(model, MOI.ConstraintSet(), index).table == [1.0 2.0; 3.0 1.0; 3.0 2.0]
                @test MOI.get(model, MOI.ConstraintFunction(), index).variables == [variables["x"], variables["y"]]
                check_ranks(model, variables)
            end

            @testset "expansion over the remaining budget falls back to selectors" begin
                (; model, variables, choices, values) = build_fixture()
                result = moi_ext._xcsp_supports!(model, variables, choices, arguments, values, 2; native=true)
                @test result.scanned == 2
                @test result.tables == 0
                @test result.patterns == 2
                present = MOI.get(model, MOI.ListOfConstraintTypesPresent())
                @test isempty(filter(pair -> pair[2] <: MOI.Table, present))
                check_ranks(model, variables)
            end
        end

        @testset "Logic gate encodings" begin
            # Only :and and :or gates have public callers, so the remaining gate
            # semantics are driven through the extension module and checked
            # against their truth tables under every binary input assignment.
            gates = (
                (:not, 1, bits -> 1 - only(bits)),
                (:xor, 3, bits -> sum(bits) % 2),
                (:iff, 3, bits -> all(==(first(bits)), bits) ? 1 : 0),
                (:if_then, 2, bits -> (1 - bits[1]) | bits[2]),
                (:if_then_else, 3, bits -> bits[1] == 1 ? bits[2] : bits[3]),
            )
            for (semantic, width, expected) in gates
                @testset "$semantic" begin
                    model = MOI.Utilities.Model{Float64}()
                    children = [MOI.add_constrained_variable(model, MOI.ZeroOne())[1] for _ in 1:width]
                    output = moi_ext._xcsp_logic_gate!(model, semantic, children)
                    for mask in 0:(2^width - 1)
                        bits = ntuple(index -> (mask >> (index - 1)) & 1, width)
                        for value in 0:1
                            optimizer = MOI.instantiate(HiGHS.Optimizer; with_bridge_type=Float64)
                            MOI.set(optimizer, MOI.Silent(), true)
                            MOI.set(optimizer, MOI.NumberOfThreads(), 1)
                            mapping = MOI.copy_to(optimizer, model)
                            for (child, bit) in zip(children, bits)
                                term = MOI.ScalarAffineTerm(1.0, mapping[child])
                                MOI.add_constraint(optimizer, MOI.ScalarAffineFunction([term], 0.0),
                                    MOI.EqualTo(Float64(bit)))
                            end
                            term = MOI.ScalarAffineTerm(1.0, mapping[output])
                            MOI.add_constraint(optimizer, MOI.ScalarAffineFunction([term], 0.0),
                                MOI.EqualTo(Float64(value)))
                            MOI.optimize!(optimizer)
                            status = MOI.get(optimizer, MOI.TerminationStatus())
                            @test (status == MOI.OPTIMAL) == (expected(bits) == value)
                        end
                    end
                end
            end
        end
    end
end
