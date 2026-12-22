using Test, XCSP3, ConstraintProgrammingExtensions, MathOptInterface
const CPE = ConstraintProgrammingExtensions
const MOI = MathOptInterface
const XCSP3CPE = Base.get_extension(XCSP3, :XCSP3CPEExt)

@testset "CPE mixed domains and condition operands" begin
    ext = XCSP3CPE
    @test ext._cpe_domain_values(Any[1, (3,5)]) == [1,3,4,5]
    binder = (; variables=Dict("x"=>MOI.VariableIndex(1)), positions=Dict{String,Int}(), scope=nothing)
    @test ext._cpe_list!(binder, ("x", 2)) == (XCSP3CPE.XCSP3Position(1), 2)
    for (op, target) in ((:in, Set([2,4])), (:notin, [2,4,2]))
        operand = ext._cpe_condition_operand!(binder, op, target)
        @test operand isa XCSP3CPE.XCSP3ValueSet
        @test operand.values == Set([2,4])
    end
    bad = (; semantic=:bin_packing, arguments=(; list=["x"], sizes=[1], mode=:invalid))
    @test_throws "unsupported binPacking mode" ext._cpe_core_arguments!(binder, bad)
    @test_throws "does not support constraint family" ext._cpe_core_arguments!(binder,
        (; semantic=:unknown, arguments=(;)))
end
