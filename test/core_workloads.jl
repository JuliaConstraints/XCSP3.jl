include(joinpath(@__DIR__, "..", "perf", "core.jl"))

@testset "Core performance fixtures" begin
    sections = Set(e.family for e in coverage_registry().entries
        if e.variant === :section && !isnothing(e.core_section) &&
            occursin(r"^[456]\.", e.core_section))
    cases = CoreWorkloads.core_cases()
    @test allunique([c.family for c in cases])
    @test Set(c.family for c in cases) == union(sections, Set([:stretch]))
    for case in cases
        @testset "$(case.family)" begin
            for op in CoreWorkloads.operations
                scenario = CoreWorkloads.make_case(Dict("family" => case.family, "operation" => op))
                ctx = scenario.prepare()
                @test scenario.verify(ctx, scenario.operation(ctx))
            end
        end
    end
end

@testset "Compact scheduling references" begin
    @test XCSP3._has_compact_reference(["x[]", "y[0]"])
    @test XCSP3._has_compact_reference([(1, "x[]"), (2, "y[1]")])
    @test XCSP3._has_compact_reference([("x[0][]", 2)])
    @test !XCSP3._has_compact_reference([(1, "x[0]"), (2, "y[1]")])
    @test !XCSP3._has_compact_reference([(-1, typemax(Int)), (0, 3)])
    @test !XCSP3._has_compact_reference(Int[])
end

@testset "Scaled core workloads" begin
    cases = CoreWorkloads.scaled_cases()
    families = Set(c.family for c in CoreWorkloads.core_cases())
    @test Set(c.family for c in cases) == families
    @test allunique([(c.family, c.variant) for c in cases])
    for family in families
        variants = family in (:extension, :regular, :mdd, :cumulative) ?
            (:n8_sparse, :n8_dense, :n64_sparse, :n64_dense) : (:n8, :n64)
        selected = filter(c -> c.family === family, cases)
        @test Set(c.variant for c in selected) == Set(variants)
        @test allunique([c.xml for c in selected])
    end
    for case in cases
        @testset "$(case.family)/$(case.variant)" begin
            for op in CoreWorkloads.operations
                scenario = CoreWorkloads.make_case(Dict("family" => case.family,
                    "variant" => case.variant, "operation" => op))
                ctx = scenario.prepare()
                @test ctx.xml == case.xml
                @test scenario.verify(ctx, scenario.operation(ctx))
            end
        end
    end
end
