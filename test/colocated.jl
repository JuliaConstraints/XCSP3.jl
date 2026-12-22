using XCSP3, Test, TestItemRunner
import z3_jll, ConstraintProgrammingExtensions, JuMP, MathOptInterface, HiGHS

@testset "Colocated package tests" begin
    @run_package_tests
end
