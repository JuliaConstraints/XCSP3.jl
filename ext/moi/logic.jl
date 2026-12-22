function _xcsp_clause_affine(constraint, values, choices)
    constraint isa XCSP3.CoreConstraint && constraint.semantic === :clause || return nothing
    coefficients = Dict{String,Int}()
    negated = 0
    for (name, positive) in constraint.arguments.literals
        coefficients[name] = get(coefficients, name, 0) + (positive ? 1 : -1)
        negated += !positive
    end
    affine = _xcsp_affine_terms(coefficients, values, choices)
    isnothing(affine) && return nothing
    return (; affine, lower = 1 - negated)
end

function _xcsp_affine_clause!(model, constraint, values, choices)
    row = _xcsp_clause_affine(constraint, values, choices)
    isnothing(row) && return false
    (; affine, lower) = row
    return _moi_integer_comparison!(model, affine.terms, ">=",
        lower - affine.constant, affine.lower, affine.upper)
end

function _xcsp_window_violation!(model, plan)
    hasproperty(plan, :membership) ||
        return _xcsp_interval_violation!(model, plan.affine, plan.interval, plan.requires_inside)
    (; affine, membership, requires_inside) = plan
    (; terms, lower, upper) = affine
    members, gaps = membership
    isempty(members) && return requires_inside
    isempty(gaps) && return !requires_inside
    inside, outside = (_xcsp_binary!(model) for _ in 1:2)
    _xcsp_successor_row!(model, MOI.EqualTo(1.0), ((inside, outside), 1))
    _xcsp_packing_intervals!(model, terms, lower, upper, members, 0, inside)
    _xcsp_packing_intervals!(model, terms, lower, upper, gaps, 0, outside)
    return requires_inside ? outside : inside
end

function _xcsp_sum_comparison(template, names, values, choices)
    resolve = isnothing(names) ? identity : name -> get(names, name, name)
    row = _xcsp_sum_affine(template, values, choices, resolve; allow_literal_set=true)
    if isnothing(row) && isnothing(names) && template isa XCSP3.CoreConstraint && template.semantic === :sum
        row = _xcsp_sum_views(template, values, choices)
    end
    isnothing(row) && return nothing
    (; affine, operator, target) = row
    affine.upper - affine.lower <= 2^18 || return nothing
    if _xcsp_literal_set_condition(operator, target)
        membership = map((:in, :notin)) do sense
            _xcsp_literal_load_intervals((; operator=sense, target),
                affine.lower, affine.upper, affine.constant)
        end
        return (; affine, membership, requires_inside=operator === :in)
    end
    interval = target isa Tuple ? target : _xcsp_comparison_interval(operator, target)
    return (; affine, interval, requires_inside = operator ∉ (:ne, :notin))
end

function _xcsp_affine_predicate(template, names, values, choices)
    comparison = _xcsp_window_comparison(template, names, values, choices)
    return isnothing(comparison) ? _xcsp_sum_comparison(template, names, values, choices) : comparison
end

function _xcsp_affine_reification!(model, constraint, values, choices, names = nothing)
    constraint isa XCSP3._ReifiedConstraint || return false
    plan = _xcsp_affine_predicate(constraint.body, names, values, choices)
    isnothing(plan) && return false
    name = isnothing(names) ? constraint.variable : get(names, constraint.variable, constraint.variable)
    domain = values[name]
    flag = length(domain) == 1 ? only(domain) == 1 : choices[name][findfirst(==(1), domain)]
    violation = _xcsp_window_violation!(model, plan)
    terms = MOI.ScalarAffineTerm{Float64}[]
    fixed = 0
    for bit in (flag, violation)
        if bit isa Bool
            fixed += bit
        else
            push!(terms, _moi_term(1, bit))
        end
    end
    bound = if constraint.kind === :reifiedBy
        MOI.EqualTo(1.0)
    elseif constraint.kind === :hreifiedFrom
        MOI.LessThan(1.0)
    else
        MOI.GreaterThan(1.0)
    end
    _moi_linear!(model, terms, fixed, bound)
    return true
end
