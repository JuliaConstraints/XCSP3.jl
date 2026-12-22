using Pkg
const ROOT = dirname(@__DIR__)
Pkg.activate(; temp=true)
Pkg.develop(path=ROOT)
Pkg.add([PackageSpec(name=name,version="1") for name in ("MathOptInterface", "JuMP", "HiGHS")])
Pkg.add(["TestItemRunner", "z3_jll"])
using Test
include(joinpath(ROOT, "test", "coverage_evidence.jl"))
@testset "Core profile evidence" begin
    @test CoverageEvidence.HAS_PROJECTIONS
    report = CoverageEvidence.replay()
    @test isempty(filter(report.unresolved) do key
        entry = CoverageEvidence.coverage_entry(key[1], key[2])
        occursin(r"^[456]\.", something(entry.core_section, ""))
    end)
end
