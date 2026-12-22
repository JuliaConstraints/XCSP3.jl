_xcsp_scope!(found, item, domains) = nothing

_xcsp_scope!(found, constraint::XCSP3._RelaxedIntegerConstraint, domains) = union!(found, constraint.scope)

function _xcsp_scope!(found, name::AbstractString, domains)
    haskey(domains, name) && push!(found, name)
    return nothing
end

function _xcsp_scope!(found, items::Union{AbstractVector,Tuple,NamedTuple}, domains)
    for item in items
        _xcsp_scope!(found, item, domains)
    end
    return nothing
end

function _xcsp_scope!(found, constraint::XCSP3.CoreConstraint, domains)
    arguments = constraint.arguments
    if constraint.semantic === :grammar
        _xcsp_scope!(found, arguments.list, domains)
    elseif constraint.semantic === :slide
        XCSP3._compiled_slide_windows(arguments) do names, template
            union!(found, _xcsp_window_scope((template,), names, domains))
        end
    elseif constraint.semantic === :seqbin
        _xcsp_scope!(found, arguments.number, domains)
        XCSP3._compiled_seqbin_windows(arguments) do names, hard, soft
            union!(found, _xcsp_window_scope((hard, soft), names, domains))
        end
    elseif constraint.semantic === :sequence && arguments.window > length(arguments.list)
        return nothing
    else
        _xcsp_scope!(found, arguments, domains)
    end
    return nothing
end

function _xcsp_scope!(found, constraint::XCSP3._ReifiedConstraint, domains)
    _xcsp_scope!(found, constraint.variable, domains)
    return _xcsp_scope!(found, constraint.body, domains)
end

_xcsp_scope!(found, node::XCSP3.ExpressionReference, domains) =
    _xcsp_scope!(found, node.name, domains)

_xcsp_scope!(found, node::XCSP3.ExpressionCall, domains) =
    _xcsp_scope!(found, node.operands, domains)

_xcsp_functional_objective(objective::Union{XCSP3.MinimizeObjective,XCSP3.MaximizeObjective}) =
    objective.type === XCSP3.Expression

_xcsp_functional_objective(::XCSP3.GenericObjective) = false

function _xcsp_objective_scope(objective, layouts, domains)
    names = Set{String}()
    if _xcsp_functional_objective(objective)
        _xcsp_scope!(names, XCSP3.parse_expression(objective.expression), domains)
    else
        (; terms, coefficients) = XCSP3._specialized_objective(objective, layouts)
        _xcsp_scope!(names, terms, domains)
        _xcsp_scope!(names, coefficients, domains)
    end
    return sort!(collect(names))
end

function _xcsp_tuple_count(widths, limit)
    count = 1
    for width in widths
        count <= div(limit, width) || return nothing
        count *= width
    end
    return count <= limit ? count : nothing
end

function _xcsp_moi_rows(evaluate, names, values, limit)
    widths = [length(values[name]) for name in names]
    count = _xcsp_tuple_count(widths, limit)
    isnothing(count) && _fail("moi_table_limit", "An XCSP3 lowering exceeds its configured tuple budget.")
    rows = Vector{Int}[]
    costs = Any[]
    assignment = Dict{String,eltype(valtype(typeof(values)))}()
    positions = ones(Int, length(names))
    for _ in 1:count
        for (name, position) in zip(names, positions)
            assignment[name] = values[name][position]
        end
        result = try
            evaluate(assignment)
        catch error
            error isa KeyError && error.key isa AbstractString && !haskey(values, error.key) || rethrow()
            throw(ArgumentError("model references absent integer variable $(error.key)"))
        end
        if result !== false
            push!(rows, copy(positions))
            result === true || push!(costs, result)
        end
        XCSP3._advance_domain_indices!(positions, widths)
    end
    return (; rows, costs, count)
end

function _xcsp_indexed_variables!(model, names, values)
    variables = Dict{String,MOI.VariableIndex}()
    source_variables = Dict{String,MOI.VariableIndex}()
    choices = Dict{String,Vector{MOI.VariableIndex}}()
    exact_limit = big(2)^53
    for name in names
        domain = values[name]
        isempty(domain) && _fail("moi_empty_domain", "An empty XCSP3 domain has no source value.")
        all(value -> abs(big(value)) < exact_limit, domain) ||
            _fail("moi_domain_range", "MOI source values must be exactly representable as Float64.")
        indices = Base.OneTo(length(domain))
        rank = MOI.add_variable(model)
        variable = MOI.add_variable(model)
        variables[name] = rank
        source_variables[name] = variable
        MOI.set(model, MOI.VariableName(), variable, name)
        if length(indices) == 1
            MOI.add_constraint(model, rank, MOI.EqualTo(1.0))
            MOI.add_constraint(model, variable, MOI.EqualTo(Float64(only(domain))))
            choices[name] = MOI.VariableIndex[]
        else
            MOI.add_constraint(model, rank, MOI.Integer())
            MOI.add_constraint(model, rank, MOI.Interval(1.0, Float64(last(indices))))
            choices[name] = _moi_choice!(model, rank, indices)
            MOI.add_constraint(model, variable, MOI.Integer())
            MOI.add_constraint(model, variable,
                MOI.Interval(Float64(first(domain)), Float64(last(domain))))
            terms = [_moi_term(-value, choice) for (value, choice) in zip(domain, choices[name]) if !iszero(value)]
            push!(terms, _moi_term(1, variable))
            _moi_linear!(model, terms, 0, MOI.EqualTo(0.0))
        end
    end
    return (; variables, source_variables, choices)
end

function _xcsp_domain_values(names, domains, budget)
    values = Dict{String,Vector{XCSP3.DomainInteger}}()
    for name in names
        count = sum(XCSP3._domain_cardinality, domains[name])
        count <= budget || _fail("moi_domain_limit", "The XCSP3 domain value budget is exhausted.")
        budget -= Int(count)
        values[name] = [value for entry in domains[name] for value in
            (entry isa Tuple ? (first(entry):last(entry)) : (entry,))]
    end
    return values
end
