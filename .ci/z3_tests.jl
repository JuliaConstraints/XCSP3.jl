using Pkg

const ROOT = dirname(@__DIR__)
Pkg.activate(; temp = true)
Pkg.develop(path = ROOT)
Pkg.add([PackageSpec(name = "TestItemRunner", version = "1"), PackageSpec(name = "z3_jll")])

using Test, TestItemRunner, XCSP3, z3_jll

@testset "XCSP3 with Z3" begin
    @test Base.get_extension(XCSP3, :XCSP3Z3Ext) !== nothing
    include(joinpath(ROOT, "test", "core_z3.jl"))
    results = TestItemRunner.run_tests(ROOT)
    counts = Test.get_test_counts(results)
    @test counts.passes + counts.cumulative_passes > 0
    @test counts.broken + counts.cumulative_broken == 0
end
