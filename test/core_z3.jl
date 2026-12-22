module CoreZ3Cases
include(joinpath(@__DIR__, "..", "perf", "variant_cases.jl"))
end

import z3_jll

@testset "Core Z3 witnesses" begin
    @test Base.get_extension(XCSP3, :XCSP3Z3Ext) !== nothing
    cases = CoreZ3Cases.variant_cases()
    profiles = (:z3_exact_affine_integer, :z3_exact_nonlinear_integer)
    entries = [e for e in coverage_registry().entries if e.variant !== :section &&
        occursin(r"^[456]\.", something(e.core_section, "")) &&
        any(in(profiles), e.execution_profiles)]
    @test allunique([(e.family, e.variant) for e in entries])
    @test !isempty(entries)
    for entry in entries
        @testset "$(entry.family) / $(entry.variant)" begin
            case = only(c for c in cases if c.family === entry.family && c.variant === entry.variant)
            instance = parse_instance(case.xml)
            @test verify_integer_assignment(instance, case.assignment)

            # A feasible assignment alone does not establish which Z3 profile ran.
            _, model = XCSP3._smt_integer_prepare(instance, 10_000;
                max_grammar_work=100_000, max_table_entries=100_000)
            profile = only(filter(in(profiles), entry.execution_profiles))
            @test model.nonlinear == (profile === :z3_exact_nonlinear_integer)

            result = solve_affine_integer(instance; time_limit_sec=60.0)
            @test result.status === :feasible
            @test !isnothing(result.assignment)
            if !isnothing(result.assignment)
                @test verify_integer_assignment(instance, result.assignment)
                @test verify_affine_integer_solution(instance, result.assignment)
            end
        end
    end
end
