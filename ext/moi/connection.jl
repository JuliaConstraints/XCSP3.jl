function _xcsp_rank_variable!(model, domain, indicators, ranks)
    variable = MOI.add_variable(model)
    if length(domain) == 1
        MOI.add_constraint(model, variable, MOI.EqualTo(Float64(ranks[only(domain)])))
        return variable
    end
    # Integer backends require explicit finite bounds on auxiliary variables.
    lower, upper = extrema(domain)
    MOI.add_constraint(model, variable, MOI.Integer())
    MOI.add_constraint(model, variable, MOI.Interval(Float64(ranks[lower]), Float64(ranks[upper])))
    terms = [_moi_term(-ranks[value], index) for (value, index) in zip(domain, indicators)]
    push!(terms, _moi_term(1, variable))
    _moi_linear!(model, terms, 0, MOI.EqualTo(0.0))
    return variable
end

function _xcsp_order_ranks!(model, names, values, choices; literals = ())
    alphabet = Set{XCSP3.DomainInteger}(literals)
    for name in names
        union!(alphabet, values[name])
    end
    ranks = Dict(value => rank for (rank, value) in enumerate(sort!(collect(alphabet))))
    variables = Dict{String,MOI.VariableIndex}(name => _xcsp_rank_variable!(model, values[name], choices[name], ranks)
        for name in names)
    return variables, length(ranks), ranks
end

function _xcsp_extremum_view(expression, values, choices, remaining)
    remaining >= 1 || return nothing
    if expression isa Union{AbstractString,XCSP3.ExpressionReference}
        name = expression isa AbstractString ? expression : expression.name
        length(values[name]) <= remaining || return nothing
        return (values[name], choices[name])
    elseif expression isa Integer
        return ((expression,), ())
    elseif expression isa XCSP3.ExpressionLiteral
        return ((expression.value,), ())
    elseif expression.operator in (:add, :sub) && length(expression.operands) == 2
        left, right = expression.operands
        op = expression.operator === :add ? (+) : (-)
        if right isa XCSP3.ExpressionLiteral
            source = _xcsp_extremum_view(left, values, choices, remaining)
            isnothing(source) && return nothing
            return (map(v -> op(big(v), right.value), source[1]), source[2])
        elseif left isa XCSP3.ExpressionLiteral
            source = _xcsp_extremum_view(right, values, choices, remaining)
            isnothing(source) && return nothing
            return (map(v -> op(big(left.value), v), source[1]), source[2])
        end
        return nothing
    elseif expression.operator in (:abs, :neg) && length(expression.operands) == 1
        source = _xcsp_extremum_view(only(expression.operands), values, choices, remaining)
        isnothing(source) && return nothing
        domain, indicators = source
        transform = expression.operator === :abs ? abs : -
        return (map(value -> transform(big(value)), domain), indicators)
    end
    return nothing
end

function _xcsp_affine_extremum!(model, constraint, values, choices, max_domain_values)
    (; list, condition) = constraint.arguments
    (; operator, target) = condition
    literal_set = _xcsp_literal_set_condition(operator, target)
    literal_set || target isa Union{Integer,AbstractString,Tuple{Integer,Integer}} || return false
    target_values = if literal_set
        ()
    elseif target isa AbstractString
        values[target]
    elseif target isa Tuple
        target
    else
        (target,)
    end
    alphabet = Set{XCSP3.DomainInteger}(target_values)
    indexed = constraint.semantic in XCSP3._ARG_EXTREMA
    tie = indexed ? constraint.arguments.rank : :any
    indices = if indexed
        start = big(constraint.arguments.start_index)
        start:(start + length(list) - 1)
    else
        ()
    end
    views = Tuple{Union{AbstractVector,Tuple},Union{AbstractVector,Tuple}}[]
    remaining = max_domain_values - length(target_values) - length(indices)
    for expression in list
        view = _xcsp_extremum_view(expression, values, choices, remaining)
        isnothing(view) && return false
        domain, indicators = view
        push!(views, (domain, indicators))
        union!(alphabet, domain)
        remaining -= length(domain)
    end
    union!(alphabet, indices)
    width = length(alphabet)
    width <= 2^18 || return false
    largest_domain = max(length(target_values), length(indices), maximum(view -> length(first(view)), views))
    # Keep the worst-case affine rank row within the integer solver range.
    big(width) * (largest_domain + 1) <= 500_000_000 || return false
    ranks = Dict(value => rank for (rank, value) in enumerate(sort!(collect(alphabet))))

    sign = constraint.semantic in (:minimum, :minimum_arg) ? 1 : -1
    extremum, selected = _xcsp_extremum_rank!(model, views, ranks, sign, tie)
    result = indexed ? _xcsp_rank_variable!(model, indices, selected, ranks) : extremum
    target_rank = target isa AbstractString ? _xcsp_rank_variable!(model, target_values, choices[target], ranks) : nothing
    _xcsp_rank_condition!(model, result, condition, ranks, target_rank)
    return true
end

function _xcsp_extremum_rank!(model, views, ranks, sign, tie)
    width = length(ranks)
    extremum = MOI.add_constrained_variable(model, MOI.Integer())[1]
    MOI.add_constraint(model, extremum, MOI.Interval(1.0, Float64(width)))
    selected = [MOI.add_constrained_variable(model, MOI.ZeroOne())[1] for _ in views]
    _moi_linear!(model, [_moi_term(1, indicator) for indicator in selected], 0, MOI.EqualTo(1.0))
    order = tie === :last ? reverse(eachindex(views)) : eachindex(views)
    prefix = nothing
    for i in order
        domain, indicators = views[i]
        witness = selected[i]
        rank = _xcsp_rank_variable!(model, domain, indicators, ranks)
        difference = [_moi_term(sign, rank), _moi_term(-sign, extremum)]
        _moi_linear!(model, difference, 0, MOI.GreaterThan(0.0))
        _moi_linear!(model, [difference; _moi_term(width - 1, witness)], 0, MOI.LessThan(Float64(width - 1)))
        if tie !== :any && i != last(order)
            # A position is strictly worse if the witness has not been reached
            # in the traversal. Reverse traversal gives the last tied position.
            reached = MOI.add_constrained_variable(model, MOI.ZeroOne())[1]
            recurrence = [_moi_term(1, reached), _moi_term(-1, witness)]
            isnothing(prefix) || push!(recurrence, _moi_term(-1, prefix))
            _moi_linear!(model, recurrence, 0, MOI.EqualTo(0.0))
            _moi_linear!(model, [difference; _moi_term(1, reached)], 0, MOI.GreaterThan(1.0))
            prefix = reached
        end
    end
    return extremum, selected
end

function _xcsp_rank_condition!(model, result, condition, ranks, target_rank)
    (; operator, target) = condition
    width = length(ranks)
    terms = [_moi_term(1, result)]
    if target isa AbstractString
        push!(terms, _moi_term(-1, target_rank))
        _moi_integer_comparison!(model, terms, getproperty(_SUM_COMPARISONS, operator), 0, 1-width, width-1)
    elseif target isa Tuple
        lo, hi = ranks[first(target)], ranks[last(target)]
        intervals = operator === :in ? ((lo, hi),) : ((nothing, lo - 1), (hi + 1, nothing))
        _xcsp_packing_intervals!(model, terms, 1, width, intervals, 0, nothing)
    elseif target isa XCSP3.ExpressionCall
        selected_ranks = Set(ranks[operand.value] for operand in target.operands if haskey(ranks, operand.value))
        allowed = [rank for rank in 1:width if (rank in selected_ranks) == (operator === :in)]
        _xcsp_affine_membership!(model, terms, allowed, 1:width)
    else
        _moi_integer_comparison!(model, terms, getproperty(_SUM_COMPARISONS, operator), ranks[target], 1, width)
    end
    return nothing
end

const _SuccessorChoice = Union{Nothing,MOI.VariableIndex}

function _xcsp_successor_choices!(model, operand, origin, width, values, choices)
    if operand isa Integer
        domain = (operand,)
        indicators = (nothing,)
    else
        domain = values[operand]
        indicators = length(domain) == 1 ? (nothing,) : choices[operand]
    end
    valid = Tuple{Int,_SuccessorChoice}[]
    for (value, indicator) in zip(domain, indicators)
        position = XCSP3._successor_position(value, origin, width)
        if !iszero(position)
            push!(valid, (position, indicator))
        else
            _xcsp_successor_row!(model, MOI.EqualTo(0.0), ((indicator,), 1))
        end
    end
    return valid
end

function _xcsp_successor_buckets!(model, operand, origin, width, values, choices)
    buckets = [_SuccessorChoice[] for _ in 1:width]
    for (position, indicator) in _xcsp_successor_choices!(model, operand, origin, width, values, choices)
        push!(buckets[position], indicator)
    end
    return buckets
end

function _xcsp_successor_row!(model, set, groups...)
    terms = MOI.ScalarAffineTerm{Float64}[]
    constant = 0
    for (group, coefficient) in groups, indicator in group
        if isnothing(indicator)
            constant += coefficient
        else
            push!(terms, _moi_term(coefficient, indicator))
        end
    end
    _moi_linear!(model, terms, constant, set)
    return nothing
end

function _xcsp_element_match!(model, result, entry, selected, variables, ranks)
    span = length(ranks) - 1
    literal = entry isa Integer
    fixed = literal ? ranks[entry] : 0
    variable = literal ? () : (variables[entry],)
    for sign in (-1, 1)
        limit = length(selected) * span + sign * fixed
        _xcsp_successor_row!(model, MOI.LessThan(Float64(limit)),
            ((result,), sign), (variable, -sign), (selected, span))
    end
    return nothing
end

function _xcsp_element_exclude_match!(model, entry, pending, condition, variables, ranks, values, choices)
    (; operator, target) = condition
    if _xcsp_literal_set_condition(operator, target)
        members = Set(operand.value for operand in target.operands)
        domain = entry isa Integer ? (entry,) : values[entry]
        indicators = length(domain) == 1 ? (nothing,) : choices[entry]
        matches = [indicator for (value, indicator) in zip(domain, indicators)
            if (value in members) == (operator === :in)]
        return _xcsp_successor_row!(model, MOI.LessThan(1.0), ((pending,), 1), (matches, 1))
    end
    width = length(ranks)
    terms = MOI.ScalarAffineTerm{Float64}[]
    fixed = entry isa Integer ? ranks[entry] : 0
    lower, upper = entry isa Integer ? (0, 0) : (1, width)
    entry isa Integer || push!(terms, _moi_term(1, variables[entry]))
    if target isa AbstractString
        push!(terms, _moi_term(-1, variables[target]))
        lower -= width
        upper -= 1
        interval = _xcsp_comparison_interval(operator, 0)
    elseif target isa Tuple
        interval = (ranks[first(target)], ranks[last(target)])
    else
        interval = _xcsp_comparison_interval(operator, ranks[target])
    end
    affine = (; terms, lower, upper, constant=fixed)
    match = _xcsp_interval_violation!(model, affine, interval, operator in (:ne, :notin))
    match === false && return nothing
    indicator = match === true ? nothing : match
    return _xcsp_successor_row!(model, MOI.LessThan(1.0), ((pending, indicator), 1))
end

function _xcsp_element_rank!(model, entries, selections, rank, condition, variables, ranks, values, choices)
    selected = Dict(selections)
    pending = nothing
    positions = rank === :first ? eachindex(entries) : reverse(eachindex(entries))
    for i in positions
        if haskey(selected, i)
            indicator = selected[i]
            isnothing(indicator) && break
            next = MOI.add_constrained_variable(model, MOI.ZeroOne())[1]
            _xcsp_successor_row!(model, MOI.EqualTo(0.0), ((next, indicator), 1), ((pending,), -1))
            pending = next
        end
        _xcsp_element_exclude_match!(model, entries[i], pending, condition, variables, ranks, values, choices)
    end
    return nothing
end

function _xcsp_affine_element!(model, arguments, values, choices, max_domain_values)
    (; entries, indices, starts, condition, matrix) = arguments
    target = condition.target
    literal_set = _xcsp_literal_set_condition(condition.operator, target)
    literal_set || target isa Union{Integer,AbstractString,Tuple{Integer,Integer}} || return false
    names = Set{String}()
    literals = Set{XCSP3.DomainInteger}()
    cells = matrix ? Iterators.flatten(entries) : entries
    (matrix ? big(length(entries)) * length(first(entries)) : length(entries)) <= max_domain_values ||
        return false
    for entry in cells
        entry isa Integer ? push!(literals, entry) : push!(names, entry)
    end
    if target isa AbstractString
        push!(names, target)
    elseif !literal_set
        union!(literals, target isa Tuple ? target : (target,))
    end
    rank_budget = length(literals) + sum(name -> big(length(values[name])), names; init = big(0))
    rank_budget <= min(max_domain_values, 2^18) || return false
    largest_domain = maximum(name -> length(values[name]), names; init = 0)
    rank_budget * (largest_domain + 1) <= 500_000_000 || return false
    variables, width, ranks = _xcsp_order_ranks!(model, sort!(collect(names)), values, choices; literals)
    result = MOI.add_constrained_variable(model, MOI.Integer())[1]
    MOI.add_constraint(model, result, MOI.Interval(1.0, Float64(width)))
    if matrix
        rows = _xcsp_successor_choices!(model, first(indices), first(starts), length(entries), values, choices)
        cols = _xcsp_successor_choices!(model, last(indices), last(starts), length(first(entries)), values, choices)
        for (i, row) in rows, (j, col) in cols
            _xcsp_element_match!(model, result, entries[i][j], (row, col), variables, ranks)
        end
    elseif isempty(indices)
        entries = unique(entries)
        witnesses = [MOI.add_constrained_variable(model, MOI.ZeroOne())[1] for _ in entries]
        _xcsp_successor_row!(model, MOI.EqualTo(1.0), (witnesses, 1))
        for (entry, witness) in zip(entries, witnesses)
            _xcsp_element_match!(model, result, entry, (witness,), variables, ranks)
        end
    else
        selections = _xcsp_successor_choices!(model, only(indices), only(starts), length(entries), values, choices)
        for (i, indicator) in selections
            _xcsp_element_match!(model, result, entries[i], (indicator,), variables, ranks)
        end
        rank = get(arguments, :rank, :any)
        if rank in (:first, :last)
            _xcsp_element_rank!(model, entries, selections, rank, condition, variables, ranks, values, choices)
        end
    end
    target_rank = target isa AbstractString ? variables[target] : nothing
    _xcsp_rank_condition!(model, result, condition, ranks, target_rank)
    return true
end

function _xcsp_channel!(model, arguments, values, choices)
    (; list, other, value, first_index, other_index) = arguments
    second = isnothing(value) ? something(other, list) : (value,)
    for name in Iterators.flatten((list, second))
        haskey(values, name) || throw(ArgumentError("model references absent integer variable $name"))
    end

    if !isnothing(value)
        selected = _xcsp_successor_buckets!(model, value, first_index, length(list), values, choices)
        for (name, selection) in zip(list, selected)
            flags = _xcsp_successor_buckets!(model, name, 0, 2, values, choices)
            _xcsp_successor_row!(model, MOI.EqualTo(0.0), (flags[2], 1), (selection, -1))
        end
        return nothing
    end

    targets = Dict(name => Dict{XCSP3.DomainInteger,_SuccessorChoice}(zip(values[name],
        isempty(choices[name]) ? (nothing,) : choices[name])) for name in unique(second))
    second_index = isnothing(other) ? first_index : other_index
    for (i, name) in enumerate(list)
        source_index = big(first_index) + i - 1
        for (j, selected) in _xcsp_successor_choices!(model, name, second_index, length(second), values, choices)
            matched = get(targets[second[j]], source_index, false)
            right = matched === false ? () : (matched,)
            _xcsp_successor_row!(model, MOI.LessThan(0.0), ((selected,), 1), (right, -1))
        end
    end
    # Distinct source indices must use distinct target positions. With equal
    # list lengths this also establishes the reverse direction of the channel.
    return nothing
end
