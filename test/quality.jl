using XCSP3, Test, Aqua, JET
import z3_jll, ConstraintProgrammingExtensions, JuMP, MathOptInterface, HiGHS

@testset "Code quality (Aqua.jl)" begin
    Aqua.test_all(XCSP3)
end
@testset "Code linting (JET.jl)" begin
    if pkgversion(JET) < v"0.12"
        JET.test_package(XCSP3; target_defined_modules = true)
    else
        JET.test_package(XCSP3; target_modules = (XCSP3,))
    end
end
