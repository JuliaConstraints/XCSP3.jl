# The baseline is generated from registry symbols and numeric columns only.
function variant_limits()
    path = joinpath(@__DIR__, "..", "perf", "core_baseline.csv")
    limits = Dict{NTuple{3, Symbol}, Int}()
    for row in Iterators.drop(eachline(path), 1)
        fields = split(row, ',')
        length(fields) == 9 || error("Invalid allocation baseline row")
        key = (Symbol(fields[1]), Symbol(fields[2]), Symbol(fields[3]))
        haskey(limits, key) && error("Duplicate baseline entry $key")
        bytes = max(parse(Int, fields[6]), parse(Int, fields[9]))
        limits[key] = bytes + max(1024, bytes ÷ 4)
    end
    return limits
end

@testset "Variant allocation regression" begin
    remaining = variant_limits()
    for (workloads, cases) in ((VariantWorkloads, VariantWorkloads.variant_cases()),
                               (ProofWorkloads, ProofWorkloads.proof_cases()))
        for case in cases, op in workloads.operations
            key = (case.family, case.variant, op)
            @testset "$key" begin
                params = Dict("family" => case.family, "variant" => case.variant, "operation" => op)
                scenario = workloads.make_case(params)
                @test checked_bytes(scenario, scenario.prepare()) <= pop!(remaining, key)
            end
        end
    end
    @test isempty(remaining)
end
