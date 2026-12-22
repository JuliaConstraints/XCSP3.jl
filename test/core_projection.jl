module CoreProjection
using Test, XCSP3
import HiGHS
import JuMP
import MathOptInterface as MOI
include(joinpath(@__DIR__, "..", "perf", "variant_cases.jl"))

function build(instance, profile)
    if startswith(String(profile), "jump_")
        model = XCSP3.jump_model(instance; profile)
        return JuMP.backend(model), Dict(name=>JuMP.index(v) for (name,v) in model[:decision_variables]),
            model[:xcsp3_profiles]
    end
    lowered = XCSP3.moi_model(instance; profile)
    return lowered.model, lowered.variables, lowered.profiles
end

function check_projection(instance, profile; cost=nothing)
    source, variables, profiles = build(instance, profile)
    @test only(profiles) === profile
    plan = XCSP3.prepare_finite_integer_verifier(instance; max_assignments=100_000)
    @test Set(keys(variables)) == Set(plan.variables)
    optimizer = MOI.instantiate(HiGHS.Optimizer; with_bridge_type=Float64)
    MOI.set(optimizer, MOI.Silent(), true)
    MOI.set(optimizer, MOI.NumberOfThreads(), 1)
    mapping = MOI.copy_to(optimizer, source)
    pins = map(plan.variables) do name
        term = MOI.ScalarAffineTerm(1.0, mapping[variables[name]])
        MOI.add_constraint(optimizer, MOI.ScalarAffineFunction([term], 0.0), MOI.EqualTo(0.0))
    end
    scores = Tuple{Int,Float64}[]
    checked = 0
    for values in Iterators.product(plan.values...)
        assignment = Dict(name=>Int(value) for (name,value) in zip(plan.variables,values))
        for (pin,value) in zip(pins,values)
            MOI.set(optimizer, MOI.ConstraintSet(), pin, MOI.EqualTo(Float64(value)))
        end
        MOI.optimize!(optimizer)
        status = MOI.get(optimizer, MOI.TerminationStatus())
        expected = verify_integer_assignment(instance, assignment)
        @test (assignment, status) == (assignment, expected ? MOI.OPTIMAL : MOI.INFEASIBLE)
        if !isnothing(cost) && status == MOI.OPTIMAL
            push!(scores, (cost(assignment["x"], assignment["y"]), MOI.get(optimizer, MOI.ObjectiveValue())))
        end
        checked += 1
    end
    if !isnothing(cost)
        @test MOI.get(optimizer, MOI.ObjectiveSense()) == MOI.MIN_SENSE
        @test length(scores) == checked
        # The projection can rescale or rank costs while preserving order and ties.
        for (a, u) in scores, (b, v) in scores
            @test a == b ? isapprox(u, v; atol=1e-7) : (a < b) == (u < v)
        end
    end
    return checked
end

function replay(; filter_case=Returns(true), full=true)
    counts = Dict(:jump => 0, :moi => 0)
    assignments = Dict(:jump => 0, :moi => 0)
    @testset "Core formulation projections" begin
        for c in variant_cases()
            e = coverage_entry(c.family, c.variant)
            for profile in e.execution_profiles
                api = Symbol(first(split(String(profile), '_')))
                haskey(counts,api) && filter_case(c,profile) || continue
                @testset "$(c.family) / $(c.variant) / $profile" begin
                    n = check_projection(parse_instance(c.xml), profile)
                    @test n > 0
                    counts[api] += 1
                    assignments[api] += n
                end
            end
        end
        if full
            @test counts == Dict(:jump => 133, :moi => 133)
            @test assignments == Dict(:jump => 3852, :moi => 3852)
        end
    end
end

include("projection_schedule.jl")
include("projection_bounds.jl")
include("projection_logic.jl")
include("projection_api.jl")
# Coverage diagnostics: repeat the same projection workload with --inline=no
# before interpreting zero hits on the headers of _xcsp_comparison_interval,
# _xcsp_ordered_scalars!, _xcsp_scope! (reified) and _xcsp_language_flow!
# (Julia 1.13.5). See test/runtests.jl.
include("projection_comparisons.jl")
include("projection_edges.jl")
include("projection_patterns.jl")
end
