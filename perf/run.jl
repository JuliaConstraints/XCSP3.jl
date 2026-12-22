using PerfChecker
include("core.jl")
include("variants.jl")
include("proof_cases.jl")
# Optional projection backends load only for these scopes. Set XCSP3_SCOPE
# before loading this file to include the projection workloads.
if Symbol(get(ENV, "XCSP3_SCOPE", "families")) in (:projections, :cpe)
    include("projections.jl")
end

function catalog(families; scope = :families, collectors = [:benchmark, :chairmark, :profile_alloc])
    workloads, cases, source, fixtures = if scope in (:families, :scaled, :prepared)
        inputs = scope === :scaled ? CoreWorkloads.scaled_cases() : CoreWorkloads.core_cases()
        CoreWorkloads, inputs, "core.jl", ["core_cases.jl", "scaled_cases.jl"]
    elseif scope === :proofs
        ProofWorkloads, ProofWorkloads.proof_cases(), "proof_cases.jl", String[]
    elseif scope === :variants
        VariantWorkloads, VariantWorkloads.variant_cases(), "variants.jl", ["variant_cases.jl"]
    elseif scope === :projections || scope === :cpe
        isdefined(@__MODULE__, :ProjectionWorkloads) ||
            throw(ArgumentError("scope $scope requires XCSP3_SCOPE=$scope when loading run.jl"))
        selected = scope === :projections ? ProjectionWorkloads.projection_cases() :
            ProjectionWorkloads.cpe_cases()
        ProjectionWorkloads, selected, "projections.jl", ["variant_cases.jl"]
    else
        throw(ArgumentError("Unknown workload scope $scope"))
    end
    available = Set(c.family for c in cases)
    all(in(available), families) || throw(ArgumentError("Unknown family for $scope"))
    specs = PerfChecker.ScenarioSpec[]
    operations = scope === :prepared ? CoreWorkloads.prepared_operations : workloads.operations
    for case in cases
        family = case.family
        isempty(families) || family in families || continue
        packages = scope in (:projections, :cpe) ? workloads.requirements(case) : ["XCSP3"]
        for op in operations
            params = Dict("family" => String(family), "operation" => String(op))
            id = "$family-$op"
            if hasproperty(case, :variant)
                params["variant"] = String(case.variant)
                id = "$family-$(case.variant)-$op"
            end
            if hasproperty(case, :profile)
                params["profile"] = String(case.profile)
                id = "$family-$(case.variant)-$(case.profile)-$op"
            end
            push!(specs, PerfChecker.ScenarioSpec(id;
                source = joinpath(@__DIR__, source),
                fixtures = [joinpath(@__DIR__, f) for f in fixtures],
                factory = "$(nameof(workloads)).make_case",
                requirements = packages, repeatable = true, parameters = params, collectors))
        end
    end
    isempty(specs) && error("No workloads selected")
    return PerfChecker.ScenarioCatalog(@__DIR__, specs)
end

function shard(selected, index, count)
    specs = selected.scenarios
    1 <= index <= count <= length(specs) ||
        throw(ArgumentError("Expected 1 ≤ shard index ≤ shard count ≤ number of scenarios"))
    return ScenarioCatalog(selected.root, specs[index:count:end])
end

function expected_runs(selected)
    pending = Set{Tuple{String,String}}()
    for spec in selected.scenarios
        isempty(spec.collectors) && error("No collector for $(spec.id)")
        for collector in spec.collectors
            key = (spec.id, string(collector))
            key in pending && error("Duplicate scenario and collector $key")
            push!(pending, key)
        end
    end
    isempty(pending) && error("No runs selected")
    return pending
end

function run_checked(selected; reports = joinpath(@__DIR__, "reports"), samples = 10)
    pending = expected_runs(selected)
    failures = Tuple{String,String}[]
    PerfChecker.foreach_scenario_run(selected; project = @__DIR__, reports, samples) do bundle
        id = bundle.manifest["scenario"]["id"]
        collector = bundle.manifest["scenario_evidence"]["collector"]
        key = (id, collector)
        key in pending || error("Unexpected or duplicate result $key")
        delete!(pending, key)
        println(id, " ", collector, " ", bundle.manifest["qualification"])
        PerfChecker.bundle_passed(bundle) || push!(failures, key)
    end
    isempty(pending) || error("Missing performance results: $pending")
    isempty(failures) || error("Unqualified performance results: $failures")
end

if abspath(PROGRAM_FILE) == @__FILE__
    scope = Symbol(get(ENV, "XCSP3_SCOPE", "families"))
    collectors = Symbol.(split(get(ENV, "XCSP3_COLLECTORS", "benchmark,chairmark,profile_alloc"), ','))
    selected = catalog(Symbol.(ARGS); scope, collectors)
    index = parse(Int, get(ENV, "XCSP3_SHARD_INDEX", "1"))
    count = parse(Int, get(ENV, "XCSP3_SHARD_COUNT", "1"))
    run_checked(shard(selected, index, count))
end
