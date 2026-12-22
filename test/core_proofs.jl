include(joinpath(@__DIR__, "..", "perf", "proof_cases.jl"))

@testset "Core infeasibility certificates" begin
    cases = ProofWorkloads.proof_cases()
    declared = [(c.family, c.variant) for c in cases]
    registry = Set((e.family, e.variant) for e in coverage_registry().entries
        if e.variant !== :section && !isnothing(e.core_section) &&
            occursin(r"^[456]\.", e.core_section) && e.proof_only)
    @test allunique(declared)
    @test length(declared) == 16
    @test Set(declared) == registry
    for case in cases
        @testset "$(case.family) / $(case.variant)" begin
            scenario = ProofWorkloads.make_case(Dict("family" => String(case.family),
                "variant" => String(case.variant), "operation" => "verify_certificate"))
            ctx = scenario.prepare()
            @test ctx.proof isa case.proof_type
            @test scenario.verify(ctx, scenario.operation(ctx))
            @test !scenario.verify(ctx, false)
            c = only(ctx.instance.constraints)
            generated = CoreConstraint(c.id, c.semantic, c.arguments, copy(c.attributes))
            @test generated == c
            @test validate_core_constraint(generated)

            # Exhaust the exact finite domains used to generate the XML.
            @test all(!isempty, values(case.domains))
            for row in Iterators.product(values(case.domains)...)
                assignment = Dict(String(name) => value for (name, value) in
                    zip(keys(case.domains), row))
                @test !verify_integer_assignment(ctx.instance, assignment)
            end

            flat = parse_instance(write_instance(ctx.instance; preserve_structure=false))
            @test case.verifier(flat, ctx.proof; time_limit_sec=60)
            # All proof records identify their source constraint in field one.
            # Point the certificate at an absent constraint to test rejection.
            proof = ctx.proof
            @test proof.constraint == 1
            invalid = typeof(proof)(2, (getfield(proof, i) for i in 2:fieldcount(typeof(proof)))...)
            @test !case.verifier(ctx.instance, invalid; time_limit_sec=60)
        end
    end
end
