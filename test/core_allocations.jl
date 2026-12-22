# Bytes per operation after warmup, Julia 1.13.5 arm64, XCSP3 0.0.3.
# Columns follow CoreWorkloads.operations. Keep a margin for allocator and
# patch version differences. These ceilings detect large regressions only.
const core_bytes = Dict(
    :intension => (13088, 29008, 3376),
    :extension => (14128, 29248, 3056),
    :regular => (16464, 31840, 5632),
    :mdd => (16240, 32480, 7232),
    :all_different => (11248, 24000, 3248),
    :all_equal => (11184, 23888, 2928),
    :ordered => (12960, 25952, 3168),
    :precedence => (13344, 27168, 3456),
    :sum => (14432, 28256, 3152),
    :count => (19264, 35776, 3920),
    :nvalues => (17792, 33552, 3840),
    :cardinality => (19936, 37504, 4304),
    :maximum => (14848, 28368, 3120),
    :minimum => (14848, 28368, 3120),
    :element => (17920, 34368, 3720),
    :channel => (12224, 25264, 3560),
    :no_overlap => (15568, 30432, 4000),
    :cumulative => (18544, 34480, 5824),
    :bin_packing => (14912, 28960, 3856),
    :knapsack => (17792, 33072, 3568),
    :circuit => (11152, 23856, 3400),
    :instantiation => (12944, 26464, 3008),
    :all_different_lists => (18320, 36768, 4688),
    :lex_lists => (20336, 38928, 4448),
    :all_different_matrix => (19568, 38848, 5936),
    :lex_matrix => (20448, 39856, 5312),
    :element_matrix => (27520, 52816, 5544),
    :slide => (22848, 39344, 6152),
    :stretch => (18688, 36768, 3856),
)

function checked_bytes(scenario, ctx)
    @test scenario.verify(ctx, scenario.operation(ctx))
    return minimum((@allocated scenario.operation(ctx)) for _ in 1:3)
end

@testset "Core allocation regression" begin
    @test CoreWorkloads.operations == (:read_xml, :write_xml, :verify_assignment)
    @test Set(keys(core_bytes)) == Set(c.family for c in CoreWorkloads.core_cases())
    for (family, baseline) in core_bytes
        for (op, bytes) in zip(CoreWorkloads.operations, baseline)
            @testset "$family / $op" begin
                scenario = CoreWorkloads.make_case(Dict("family" => family, "operation" => op))
                observed = checked_bytes(scenario, scenario.prepare())
                @test observed <= bytes + max(1024, bytes ÷ 4)
            end
        end
    end
end

function language_bytes(plan, assignment)
    @test satisfies_language_constraint(plan, assignment)
    return minimum((@allocated satisfies_language_constraint(plan, assignment)) for _ in 1:5)
end

@testset "Prepared automata reuse their state" begin
    for case in CoreWorkloads.scaled_cases()
        case.family in (:regular, :mdd) || continue
        plan = prepare_language_constraint(only(parse_instance(case.xml).constraints))
        assignment = Dict("x$(i-1)" => value for (i, value) in enumerate(case.values))
        @test language_bytes(plan, assignment) == 0
    end
    nfa = only(parse_core_constraints("""
        <constraints><regular>
          <list>x y z</list>
          <transitions>(a,0,b)(a,0,c)(b,1,f)(c,0,g)(f,1,f)(g,0,g)</transitions>
          <start>a</start><final>f g</final>
        </regular></constraints>"""))
    plan = prepare_language_constraint(nfa)
    @test language_bytes(plan, Dict("x" => 0, "y" => 1, "z" => 1)) == 0
end

# Measure both predicates independently of preparation.
@testset "Prepared family allocation budgets" begin
    for case in CoreWorkloads.core_cases(), op in CoreWorkloads.prepared_operations
        family = case.family
        @testset "$family / $op" begin
            scenario = CoreWorkloads.make_case(Dict("family" => family, "operation" => op))
            ctx = scenario.prepare()
            @test checked_bytes(scenario, ctx) == 0
            if op === :feasible
                invalid = copy(ctx.assignment)
                invalid["unknown"] = 0
                @test !ctx.plan.feasible(invalid)
                @test scenario.operation(ctx)
            end
        end
    end
end
