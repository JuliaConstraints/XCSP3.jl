module VariantWorkloads

using XCSP3
include("variant_cases.jl")

const operations = (:read_xml, :write_xml, :verify_assignment, :construct, :validate)
construct(ctx) = [CoreConstraint(c.id, c.semantic, c.arguments, copy(c.attributes)) for c in ctx.instance.constraints]
validate(ctx) = all(validate_core_constraint, ctx.instance.constraints)
read_xml(ctx) = parse_instance(ctx.xml)
write_xml(ctx) = write_instance(ctx.instance)
verify_assignment(ctx) = verify_integer_assignment(ctx.instance, ctx.assignment)

function prepare(case)
    instance = parse_instance(case.xml)
    isempty(instance.constraints) && error("Missing constraint in $(case.family)/$(case.variant)")
    verify_integer_assignment(instance, case.assignment) ||
        error("Incorrect witness in $(case.family)/$(case.variant)")
    return (; case.xml, case.assignment, instance)
end

function equivalent(ctx, instance)
    return write_instance(instance; preserve_structure=false) ==
        write_instance(ctx.instance; preserve_structure=false) &&
        verify_integer_assignment(instance, ctx.assignment)
end

check(::Val{:construct}, ctx, result) = result == ctx.instance.constraints && all(validate_core_constraint, result)
check(::Val{:validate}, ctx, result) = result === true
check(::Val{:read_xml}, ctx, result) = equivalent(ctx, result)
check(::Val{:write_xml}, ctx, result) = equivalent(ctx, parse_instance(result))
check(::Val{:verify_assignment}, ctx, result) = result === true

function make_case(params)
    family, variant = Symbol(params["family"]), Symbol(params["variant"])
    op = Symbol(params["operation"])
    op in operations || throw(ArgumentError("Unknown operation $op"))
    case = only(c for c in variant_cases() if c.family == family && c.variant == variant)
    return (; prepare = () -> prepare(case), operation = getfield(@__MODULE__, op),
        verify = (ctx, result) -> check(Val(op), ctx, result))
end

end
