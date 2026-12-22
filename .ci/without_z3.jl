using Pkg
const ROOT = dirname(@__DIR__)
Pkg.activate(; temp=true)
Pkg.develop(path=ROOT)
Pkg.add(PackageSpec(name="TestItemRunner", version="1"))
using Test, TestItemRunner, XCSP3

@testset "XCSP3 without the optional Z3 dependency" begin
    optional = Set(["z3_jll", "MathOptInterface", "JuMP", "ConstraintProgrammingExtensions",
        "CBLS", "LocalSearchSolvers", "HiGHS"])
    @test isempty(intersect(optional, Set(p.name for p in values(Pkg.dependencies()))))
    for ext in (:XCSP3MOIExt, :XCSP3JuMPExt, :XCSP3CPEExt)
        @test isnothing(Base.get_extension(XCSP3, ext))
    end
    include(joinpath(ROOT, "test", "core_variants.jl"))
    @test Base.get_extension(XCSP3, :XCSP3Z3Ext) === nothing
    required = Set([
        "XCSP3 real XML polynomial witnesses use exact Z3 certificates",
        "XCSP3 SMT checks weighted XML optima over infinite domains",
    ])
    found = Set{String}()
    results = TestItemRunner.run_tests(ROOT; filter=item -> begin
        item.name in required || return false
        push!(found, item.name)
        return true
    end)
    @test required == found
    counts = Test.get_test_counts(results)
    @test counts.passes + counts.cumulative_passes > 0
    @test counts.broken + counts.cumulative_broken == 0
    @test Base.get_extension(XCSP3, :XCSP3Z3Ext) === nothing
end
