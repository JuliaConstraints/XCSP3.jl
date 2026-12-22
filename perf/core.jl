module CoreWorkloads

using XCSP3
include("core_cases.jl")
include("scaled_cases.jl")

const operations = (:read_xml, :write_xml, :verify_assignment)
read_xml(ctx) = parse_instance(ctx.xml)
write_xml(ctx) = write_instance(ctx.instance)
verify_assignment(ctx) = verify_solution(ctx.instance, ctx.solution)

function prepare(case)
    names = ["x$i" for i in 0:(length(case.values) - 1)]
    solution = IntegerSolution(:solution, names, copy(case.values))
    instance = parse_instance(case.xml)
    expected = get((all_different_lists=:all_different, all_different_matrix=:all_different,
        lex_lists=:lex, lex_matrix=:lex, element_matrix=:element), case.family, case.family)
    semantic_id(only(instance.constraints)) == expected || error("Wrong constraint for $(case.family)")
    verify_solution(instance, solution).feasible || error("Invalid witness for $(case.family)")
    return (; case.xml, instance, solution)
end

function equivalent(ctx, instance)
    return write_instance(instance; preserve_structure=false) == write_instance(ctx.instance; preserve_structure=false) &&
        verify_solution(instance, ctx.solution).feasible
end

check(::Val{:read_xml}, ctx, result) = equivalent(ctx, result)
check(::Val{:write_xml}, ctx, result) = equivalent(ctx, parse_instance(result))
check(::Val{:verify_assignment}, ctx, result) = result.feasible

const prepared_operations = (:feasible, :local_check)

function prepare_checker(case)
    instance = parse_instance(case.xml)
    plan = prepare_finite_integer_verifier(instance; max_assignments=10^7)
    relation = only(plan.local_relations())
    assignment = Dict(zip(plan.variables, case.values))
    plan.feasible(assignment) && relation.accepts(assignment) ||
        error("Incorrect prepared witness for $(case.family)")
    return (; plan, relation, assignment)
end

feasible(ctx) = ctx.plan.feasible(ctx.assignment)
local_check(ctx) = ctx.relation.accepts(ctx.assignment)

function make_case(params)
    family = Symbol(params["family"])
    op = Symbol(params["operation"])
    if op in prepared_operations
        haskey(params, "variant") && throw(ArgumentError("Expected a small family witness"))
        witness = only(c for c in core_cases() if c.family === family)
        return (; prepare = () -> prepare_checker(witness), operation = getfield(@__MODULE__, op),
            verify = (_, result) -> result === true)
    end
    op in operations || throw(ArgumentError("Unknown operation $op"))
    case = if haskey(params, "variant")
        variant = Symbol(params["variant"])
        only(c for c in scaled_cases() if c.family === family && c.variant === variant)
    else
        only(c for c in core_cases() if c.family === family)
    end
    return (; prepare = () -> prepare(case), operation = getfield(@__MODULE__, op),
        verify = (ctx, result) -> check(Val(op), ctx, result))
end

end
