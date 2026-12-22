@testset "Weighted search boundary regressions" begin
    @testset "legacy hard extensions and generic soft carriers" begin
        let
            hard = XCSP3.ExtensionConstraint(; id="hard", list=["x", "y"],
                supports=[[0, 0], [1, 1]])
            element = XCSP3.CoreElement("intension",
                Dict{String,String}("type" => "soft"), "x", XCSP3.CoreElement[])
            soft = XCSP3.CoreConstraint(nothing, :intension, (; element),
                Dict{String,String}("type" => "soft"))
            model = XCSP3.Instance(; type="WCSP",
                variables=[XCSP3.IntegerVariable("x", [0, 1]),
                    XCSP3.IntegerVariable("y", [0, 1])],
                constraints=[hard, soft])
            result = XCSP3.solve_weighted(model; max_assignments=4, time_limit_sec=60)
            @test result.optimality_proven
            @test result.objective_value == 0
            @test result.assignment == Dict("x" => 0, "y" => 0)
            @test XCSP3.verify_weighted_solution(model, result.assignment, 0)
            @test !XCSP3.verify_weighted_solution(model, Dict("x" => 0, "y" => 1), 0)
        end
        let
            element = XCSP3.CoreElement("intension",
                Dict{String,String}("type" => "soft"), "x", XCSP3.CoreElement[])
            source = XCSP3.GenericConstraint("soft-x", "intension", :intension, element)
            model = XCSP3.Instance(; type="WCSP",
                variables=[XCSP3.IntegerVariable("x", [0, 1])], constraints=[source])
            @test XCSP3._valued_element(source) === element
            result = XCSP3.solve_weighted(model; max_assignments=2, time_limit_sec=60)
            @test result.optimality_proven && result.objective_value == 0
            @test XCSP3.verify_weighted_solution(model, Dict("x" => 0), 0)
            @test XCSP3.verify_weighted_solution(model, Dict("x" => 1), 1)
        end
    end

    @testset "valued unary intervals merge within one tuple group" begin
        let
            model = XCSP3.parse_instance("""
                <instance format="XCSP3" type="WCSP">
                  <variables><var id="x">0..4</var></variables>
                  <constraints>
                    <extension type="soft" defaultCost="9"><list>x</list>
                      <tuples cost="2">0..1 1..2</tuples>
                      <tuples cost="4">4</tuples>
                    </extension>
                  </constraints>
                </instance>
                """)
            plan = XCSP3._prepare_weighted(model, 1, 16)
            @test only(plan.terms).evaluate.intervals ==
                [(0, 2, big(2), 1), (4, 4, big(4), 2)]
            result = XCSP3.solve_weighted(model; max_assignments=5, time_limit_sec=60)
            @test result.optimality_proven && result.objective_value == 2
            for (value, cost) in ((0, 2), (1, 2), (2, 2), (3, 9), (4, 4))
                @test XCSP3.verify_weighted_solution(model, Dict("x" => value), cost)
            end
            @test !XCSP3.verify_weighted_solution(model, Dict("x" => 2), 3)
        end
    end

    @testset "unsupported soft functions are rejected" begin
        let
            model = XCSP3.parse_instance("""
                <instance format="XCSP3" type="WCSP">
                  <variables><var id="x">0..1</var><var id="y">0..1</var></variables>
                  <constraints><allDifferent type="soft"><list>x y</list></allDifferent></constraints>
                </instance>
                """)
            @test_throws ArgumentError XCSP3.solve_weighted(model; time_limit_sec=60)
        end
    end

    @testset "arc bounds include hard scopes and constant terms" begin
        let
            model = XCSP3.parse_instance("""
                <instance format="XCSP3" type="WCSP">
                  <variables><var id="x">0..1</var><var id="y">0..1</var></variables>
                  <constraints>
                    <intension>ne(x,y)</intension>
                    <intension type="soft">add(x,y)</intension>
                  </constraints>
                  <annotations><prepro consistency="FDAC"/></annotations>
                </instance>
                """)
            scopes = Vector{String}[]
            plan = XCSP3._prepare_weighted(model, 2, 64; term_scopes=scopes)
            bounds = XCSP3._weighted_arc_bounds(plan, scopes, 64, time_ns(), 60, :fdac)
            @test !isnothing(bounds)
            result = XCSP3.solve_weighted(model; max_assignments=4, time_limit_sec=60)
            @test result.optimality_proven && result.objective_value == 1
            @test XCSP3.verify_weighted_solution(model, result.assignment, 1)
            @test !XCSP3.verify_weighted_solution(model, Dict("x" => 0, "y" => 0), 0)
        end
        let
            model = XCSP3.parse_instance("""
                <instance format="XCSP3" type="WCSP">
                  <variables><var id="x">0..1</var></variables>
                  <constraints><intension type="soft">4</intension></constraints>
                  <annotations><prepro consistency="FDAC"/></annotations>
                </instance>
                """)
            result = XCSP3.solve_weighted(model; max_assignments=2, time_limit_sec=60)
            @test result.optimality_proven && result.objective_value == 4
            @test XCSP3.verify_weighted_solution(model, Dict("x" => 0), 4)
            @test XCSP3.verify_weighted_solution(model, Dict("x" => 1), 4)
        end
    end

    @testset "missing variables follow the weighted error boundaries" begin
        let
            term = XCSP3._WeightedTerm(
                XCSP3._WeightedIntension(XCSP3.parse_expression("missing")), nothing)
            table = zeros(BigInt, 1, 1)
            filled = XCSP3._weighted_cost_table!(table, (1, 0), [[0]], ["x"],
                assignment -> XCSP3._weighted_contribution(term, assignment), Returns(false))
            @test !filled
            @test iszero(table[1, 1])
        end
        let
            term = XCSP3._WeightedTerm(
                XCSP3._WeightedIntension(XCSP3.parse_expression("missing")), nothing)
            plan = (; lower=big(0), upper=nothing, names=["x"],
                domains=Dict("x" => XCSP3.Domain([0])), hard=Any[], terms=[term])
            @test_throws ArgumentError XCSP3._solve_valued(nothing, plan,
                XCSP3._weighted_value, (<), time_ns(), 1, 60)
        end
    end

    @testset "malformed search advice falls back to ordinary weighted search" begin
        let
            model = XCSP3.parse_instance("""
                <instance format="XCSP3" type="WCSP">
                  <variables><var id="x">0..1</var></variables>
                  <constraints><intension type="soft">x</intension></constraints>
                  <annotations><prepro consistency="unknown"/></annotations>
                </instance>
                """)
            @test_throws ArgumentError XCSP3.search_annotations(model)
            result = XCSP3.solve_weighted(model; max_assignments=2, time_limit_sec=60)
            @test result.optimality_proven && result.objective_value == 0
            @test result.assignment == Dict("x" => 0)
        end
    end

    @testset "EDAC projects a conflict at a left endpoint" begin
        let
            first = BigInt[0 1; 1 0]
            second = BigInt[1 0; 0 1]
            unary = [BigInt[0, 1], BigInt[0, 0], BigInt[0, 1]]
            edges = [(1, 2, first), (2, 3, second)]
            lower = XCSP3._weighted_close_arcs!(unary, edges, big(0), big(99),
                :edac, Returns(false))
            @test lower == 1
            for x in 0:1, z in 0:1, y in 0:1
                original = big(x + y + (x != z) + (z == y))
                reweighted = lower + unary[1][x + 1] + unary[2][z + 1] + unary[3][y + 1] +
                    edges[1][3][x + 1, z + 1] + edges[2][3][z + 1, y + 1]
                @test reweighted == original
            end
        end
    end

    @testset "conditioned bounds project a fixed left row" begin
        let
            cost = BigInt[3 4; 5 6]
            bounds = (; lower=big(0), indexes=Dict("x" => 1, "y" => 2),
                ranks=[Dict(0 => 1, 1 => 2), Dict(0 => 1, 1 => 2)],
                unary=[zeros(BigInt, 2), zeros(BigInt, 2)], edges=[(1, 2, cost)])
            branching = XCSP3._weighted_branching(bounds, ["y", "x"])
            @test XCSP3._weighted_conditioned_bound(bounds, branching, [1, 1], 2,
                big(0), big(100), :none, Returns(false)) == 3
            @test XCSP3._weighted_conditioned_bound(bounds, branching, [2, 1], 2,
                big(0), big(100), :none, Returns(false)) == 5
        end
    end
end

# A test deadline that expires between entering the search and checking the
# pruning result. This exercises the race deterministically without sleeping.
struct PruningDeadline
    checks::Base.RefValue{Int}
end
function Base.:>=(::Float64, deadline::PruningDeadline)
    deadline.checks[] += 1
    return deadline.checks[] > 1
end

@testset "Weighted fixed-residual pruning boundaries" begin
    let
        model = XCSP3.parse_instance("""
            <instance format="XCSP3" type="WCSP">
              <variables><var id="x">0..0</var><var id="y">0..0</var></variables>
              <constraints ub="1"><intension type="soft">add(1,add(x,y))</intension></constraints>
            </instance>
            """)
        plan = XCSP3._prepare_weighted(model, 2, 16)
        bounds = (; lower=big(0), cutoff=big(1),
            indexes=Dict("x" => 1, "y" => 2),
            ranks=[Dict(0 => 1), Dict(0 => 1)],
            unary=[zeros(BigInt, 1), zeros(BigInt, 1)],
            edges=[(1, 2, ones(BigInt, 1, 1))])
        result = XCSP3._solve_valued(nothing, plan, XCSP3._weighted_value, (<),
            time_ns(), 1, 60; bounds=bounds, maintain=:fdac)
        @test result.status === :infeasible
        @test result.infeasibility_proven
        @test result.visited == 0
        @test result.assignment === nothing
        timed = XCSP3._solve_valued(nothing, plan, XCSP3._weighted_value, (<),
            time_ns(), 1, PruningDeadline(Ref(0)); bounds, maintain=:fdac)
        @test timed.status === :time_limit
        @test !timed.infeasibility_proven && timed.visited == 0
        @test XCSP3._weighted_value(plan, Dict("x" => 0, "y" => 0)) === nothing
    end
end
