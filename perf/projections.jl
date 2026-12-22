"""
Projection workloads for the optional MOI, JuMP and CPE model builders.

Each scenario measures one isolated model construction with an explicit
profile over the variant fixtures. The witness assignment is validated
before timing in `prepare` and revalidated after construction in `verify`,
which also checks the recorded profile and the decision variable names.
Optional backends load only when this file is included for the projection
scopes; a backend package absent from the worker project marks the scenario
unavailable through its requirements and availability callback.
"""
module ProjectionWorkloads

using XCSP3
include("variant_cases.jl")

# Optional backends load only when the active project provides them. Workers
# check the scenario requirements before including this file, so an absent
# backend reports the scenario as unavailable instead of failing the include.
if Base.find_package("MathOptInterface") !== nothing
    @eval import MathOptInterface
end
if Base.find_package("JuMP") !== nothing
    @eval import JuMP
end
if Base.find_package("ConstraintProgrammingExtensions") !== nothing
    @eval import ConstraintProgrammingExtensions
end

const operations = (:construct,)

"""
    projection_cases()

Return the 266 (variant, profile) couples that the coverage registry
qualifies for MOI and JuMP execution profiles, mirroring
test/core_projection.jl.
"""
function projection_cases()
    cases = @NamedTuple{family::Symbol, variant::Symbol, profile::Symbol, api::Symbol,
        xml::String, assignment::Dict{String, Int}}[]
    for case in variant_cases()
        entry = coverage_entry(case.family, case.variant)
        isnothing(entry) && error("Missing coverage entry for $(case.family)/$(case.variant)")
        for profile in entry.execution_profiles
            api = Symbol(first(split(String(profile), "_")))
            api in (:moi, :jump) || continue
            push!(cases, (; case.family, case.variant, profile, api, case.xml, case.assignment))
        end
    end
    length(cases) == 266 || error("Expected 266 projection couples, found $(length(cases))")
    return cases
end

"""
    cpe_cases()

Return the 90 variant cases constructed with the native CPE builder.
"""
function cpe_cases()
    cases = @NamedTuple{family::Symbol, variant::Symbol, profile::Symbol, api::Symbol,
        xml::String, assignment::Dict{String, Int}}[]
    for case in variant_cases()
        push!(cases, (; case.family, case.variant, profile = :cpe, api = :cpe,
            case.xml, case.assignment))
    end
    length(cases) == 90 || error("Expected 90 CPE cases, found $(length(cases))")
    return cases
end

"Packages the worker project must provide for this case's backend."
function requirements(case)
    case.api === :moi && return ["XCSP3", "MathOptInterface"]
    case.api === :jump && return ["XCSP3", "JuMP", "MathOptInterface"]
    return ["XCSP3", "ConstraintProgrammingExtensions", "MathOptInterface"]
end

function prepare(case)
    instance = parse_instance(case.xml)
    isempty(instance.constraints) && error("Missing constraint in $(case.family)/$(case.variant)")
    verify_integer_assignment(instance, case.assignment) ||
        error("Incorrect witness in $(case.family)/$(case.variant)")
    return (; case.family, case.variant, case.profile, case.api, case.assignment, instance)
end

construct_moi(ctx) = XCSP3.moi_model(ctx.instance; profile = ctx.profile)
construct_jump(ctx) = XCSP3.jump_model(ctx.instance; profile = ctx.profile)
construct_cpe(ctx) = XCSP3.cpe_model(ctx.instance)

function check(ctx, result)
    if ctx.api === :moi
        profiles, variables = result.profiles, result.variables
    elseif ctx.api === :jump
        profiles, variables = result[:xcsp3_profiles], result[:decision_variables]
    else
        result.profile === :cpe || return false
        length(result.constraints) == length(ctx.instance.constraints) || return false
        profiles, variables = [result.profile], result.variables
    end
    length(profiles) == 1 && first(profiles) === ctx.profile || return false
    Set(keys(variables)) == Set(keys(ctx.assignment)) || return false
    return verify_integer_assignment(ctx.instance, ctx.assignment)
end

function make_case(params)
    family, variant = Symbol(params["family"]), Symbol(params["variant"])
    profile = Symbol(params["profile"])
    op = Symbol(params["operation"])
    op === :construct || throw(ArgumentError("Unknown operation $op"))
    api = profile === :cpe ? :cpe : Symbol(first(split(String(profile), "_")))
    api in (:moi, :jump, :cpe) || throw(ArgumentError("Unknown projection profile $profile"))
    cases = api === :cpe ? cpe_cases() : projection_cases()
    case = only(c for c in cases if c.family === family && c.variant === variant &&
        c.profile === profile)
    operation = api === :moi ? construct_moi : api === :jump ? construct_jump : construct_cpe
    extension = api === :moi ? :XCSP3MOIExt : api === :jump ? :XCSP3JuMPExt : :XCSP3CPEExt
    backend = api === :moi ? "MathOptInterface" : api === :jump ? "JuMP and MathOptInterface" :
        "ConstraintProgrammingExtensions and MathOptInterface"
    return (; prepare = () -> prepare(case), operation, verify = check,
        availability = () -> isnothing(Base.get_extension(XCSP3, extension)) ?
            (available = false, reason = "load $backend to enable $extension") :
            (available = true, reason = ""))
end

end
