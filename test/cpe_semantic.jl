using Test, XCSP3, ConstraintProgrammingExtensions, MathOptInterface
const CPE = ConstraintProgrammingExtensions
const MOI = MathOptInterface
const MOIB = MOI.Bridges
const MOIU = MOI.Utilities
const XCSP3CPE = Base.get_extension(XCSP3, :XCSP3CPEExt)

@testset "Semantic constraint identities" begin
    all_different = MOI.AllDifferent(3)
    except = CPE.AllDifferentExceptConstants(3, Set([0]))
    cumulative = CPE.CumulativeResource(2)

    @test XCSP3.semantic_id(all_different) == :all_different
    @test XCSP3.semantic_variant(all_different) == :standard
    @test XCSP3.semantic_id(except) == :all_different
    @test XCSP3.semantic_variant(except) == :except_constants
    @test XCSP3.semantic_id(cumulative) == :cumulative
    @test XCSP3.semantic_variant(cumulative) == :fixed_lengths
    @test XCSP3.semantic_version(cumulative) == v"1.0.0"
end
