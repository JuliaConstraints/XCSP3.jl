function _xcsp_sum_affine(constraint, values, choices, resolve = identity; allow_literal_set=false)
    constraint isa XCSP3.CoreConstraint && constraint.semantic === :sum || return nothing
    (hasproperty(constraint.arguments, :element) ||
     XCSP3._reification(constraint.attributes) !== nothing) && return nothing
    (; list, coeffs, condition) = constraint.arguments
    operator = condition.operator
    membership = (operator in (:in, :notin) && condition.target isa Tuple{Integer,Integer}) ||
        (allow_literal_set && _xcsp_literal_set_condition(operator, condition.target))
    haskey(_SUM_COMPARISONS, operator) || membership || return nothing
    isnothing(coeffs) || all(XCSP3._is_xcsp_integer, coeffs) || return nothing
    coefficients = Dict{String, BigInt}()
    constant = big(0)
    for (index, operand) in enumerate(list)
        coefficient = isnothing(coeffs) ? big(1) : big(coeffs[index])
        operand isa AbstractString && (operand = resolve(operand))
        if operand isa AbstractString && haskey(values, operand)
            coefficients[operand] = get(coefficients, operand, big(0)) + coefficient
        elseif XCSP3._is_xcsp_integer(operand)
            constant += coefficient * operand
        else
            return nothing
        end
    end
    target = condition.target
    target isa AbstractString && (target = resolve(target))
    if target isa AbstractString && haskey(values, target)
        coefficients[target] = get(coefficients, target, big(0)) - 1
        target = 0
    end
    membership || XCSP3._is_xcsp_integer(target) || return nothing
    affine = _xcsp_affine_terms(coefficients, values, choices)
    isnothing(affine) && return nothing
    return (; affine = merge(affine, (; constant = constant + affine.constant)), operator, target)
end

function _xcsp_affine_sum!(model, constraint, values, choices, resolve = identity)
    row = _xcsp_sum_affine(constraint, values, choices, resolve; allow_literal_set=true)
    if isnothing(row) && resolve === identity
        row = _xcsp_sum_views(constraint, values, choices; model)
    end
    isnothing(row) && return false
    (; affine, operator, target) = row
    offset = affine.constant
    if _xcsp_literal_set_condition(operator, target)
        _xcsp_affine_literal_membership!(model, affine.terms, operator, target, affine.lower, affine.upper, offset)
        return true
    end
    if operator === :in
        # Clip in source precision. Both surviving endpoints fit the affine encoding.
        lower = max(affine.lower, big(first(target)) - offset)
        upper = min(affine.upper, big(last(target)) - offset)
        if lower > upper
            return _moi_integer_comparison!(model, affine.terms, "==", affine.lower - 1,
                affine.lower, affine.upper)
        end
        return _moi_integer_comparison!(model, affine.terms, ">=", lower, affine.lower, affine.upper) &&
            _moi_integer_comparison!(model, affine.terms, "<=", upper, affine.lower, affine.upper)
    end
    if operator === :notin
        lo, hi = target
        complement = ((nothing, big(lo) - offset - 1), (big(hi) - offset + 1, nothing))
        _xcsp_packing_intervals!(model, affine.terms, affine.lower, affine.upper, complement, 0, nothing)
        return true
    end
    return _moi_integer_comparison!(model, affine.terms, getproperty(_SUM_COMPARISONS, operator),
        big(target) - offset, affine.lower, affine.upper)
end

function _xcsp_sum_views(constraint, values, choices; model=nothing)
    constraint isa XCSP3.CoreConstraint && constraint.semantic === :sum || return nothing
    (hasproperty(constraint.arguments, :element) ||
     XCSP3._reification(constraint.attributes) !== nothing) && return nothing
    (; list, coeffs, condition) = constraint.arguments
    (; operator, target) = condition
    target isa Union{AbstractString,Integer,Tuple{Integer,Integer}} ||
        _xcsp_literal_set_condition(operator, target) || return nothing
    parts = zip(list, isnothing(coeffs) ? Iterators.repeated(1) : coeffs)
    products = Tuple{MOI.VariableIndex,MOI.VariableIndex,BigInt}[]
    totals = Dict{String,Vector{BigInt}}()
    assignment = Dict(name => first(domain) for (name, domain) in values)
    constant = big(0)
    operand(value::AbstractString) = big(assignment[value])
    operand(value::Integer) = big(value)
    operand(value::XCSP3.IntegerExpression) = XCSP3.evaluate_expression(value, assignment)
    remaining = 100000
    evaluate(term, coefficient) = try
        big(operand(term) * operand(coefficient))
    catch error
        error isa Union{ArgumentError,DivideError,DomainError,InexactError} || rethrow()
        nothing
    end
    function varying_names(operands)
        names = Set{String}()
        _xcsp_scope!(names, operands, values)
        return filter!(name -> length(values[name]) > 1, names)
    end
    function decompose(expression)
        expression isa XCSP3.ExpressionCall || return nothing
        operation, operands = expression.operator, expression.operands
        operation === :add && return [(operand, big(1)) for operand in operands]
        operation === :sub && return ((operands[1], big(1)), (operands[2], big(-1)))
        operation === :neg && return ((only(operands), big(-1)),)
        operation === :mul || return nothing
        active = findall(operand -> !isempty(varying_names(operand)), operands)
        length(active) == 1 || return nothing
        index = only(active)
        factor = big(1)
        for i in eachindex(operands)
            i == index && continue
            value = evaluate(operands[i], 1)
            isnothing(value) && return nothing
            factor *= value
        end
        return ((operands[index], factor),)
    end
    function accumulate!(term, coefficient, factor)
        remaining -= 1
        remaining >= 0 || return false
        names = varying_names((term, coefficient))
        if length(names) > 1
            summands = decompose(term)
            if summands !== nothing
                return all(accumulate!(child, coefficient, factor * weight) for (child, weight) in summands)
            end
            summands = decompose(coefficient)
            if isnothing(summands)
                isnothing(model) && return false
                length(names) == 2 || return false
                a, b = sort!(collect(names))
                length(values[a]) <= div(remaining, length(values[b])) || return false
                remaining -= length(values[a]) * length(values[b])
                for (i, x) in enumerate(values[a]), (j, y) in enumerate(values[b])
                    assignment[a], assignment[b] = x, y
                    value = evaluate(term, coefficient)
                    isnothing(value) && return false
                    weight = factor * value
                    iszero(weight) || push!(products, (choices[a][i], choices[b][j], weight))
                end
                return true
            end
            return all(accumulate!(term, child, factor * weight) for (child, weight) in summands)
        end
        if isempty(names)
            value = evaluate(term, coefficient)
            isnothing(value) && return false
            constant += factor * value
        else
            name = only(names)
            domain = values[name]
            remaining -= length(domain)
            remaining >= 0 || return false
            column = get!(() -> zeros(BigInt, length(domain)), totals, name)
            for (i, value) in enumerate(domain)
                assignment[name] = value
                product = evaluate(term, coefficient)
                isnothing(product) && return false
                column[i] += factor * product
            end
        end
        return true
    end
    all(accumulate!(term, coefficient, big(1)) for (term, coefficient) in parts) || return nothing
    if target isa AbstractString
        domain = values[target]
        column = get!(() -> zeros(BigInt, length(domain)), totals, target)
        column .-= domain
        target = 0
    end
    terms = MOI.ScalarAffineTerm{Float64}[]
    lower = upper = big(0)
    for (name, column) in sort!(collect(totals); by=first)
        origin = first(column)
        constant += origin
        lo, hi = extrema(column)
        lower += lo - origin
        upper += hi - origin
        upper - lower < Int64(2)^53 || return nothing
        append!(terms, (_moi_term(value - origin, indicator)
            for (value, indicator) in zip(column, choices[name]) if value != origin))
    end
    # Linearize products of binary value indicators with their convex hull.
    for (_, _, weight) in products
        lower += min(0, weight)
        upper += max(0, weight)
    end
    upper - lower < Int64(2)^53 || return nothing
    for (a, b, weight) in products
        z = first(MOI.add_constrained_variable(model, MOI.ZeroOne()))
        _moi_linear!(model, [_moi_term(1,z), _moi_term(-1,a)], 0, MOI.LessThan(0.0))
        _moi_linear!(model, [_moi_term(1,z), _moi_term(-1,b)], 0, MOI.LessThan(0.0))
        _moi_linear!(model, [_moi_term(1,z), _moi_term(-1,a), _moi_term(-1,b)], 0, MOI.GreaterThan(-1.0))
        push!(terms, _moi_term(weight,z))
    end
    return (; affine=(; terms, constant, lower, upper), operator, target)
end

function _xcsp_packing_condition(condition, values, choices, coefficients = Dict{String, BigInt}())
    (; operator, target) = condition
    if target isa AbstractString
        coefficients[target] = get(coefficients, target, big(0)) - 1
        target = 0
    end
    affine = _xcsp_affine_terms(coefficients, values, choices)
    isnothing(affine) && return nothing
    if target isa Tuple{Integer,Integer}
        low, high = target
    elseif target isa Integer
        low = high = target
    else
        return nothing
    end
    low, high = big(low) - affine.constant, big(high) - affine.constant
    intervals = if operator === :eq || operator === :in
        ((low, high),)
    elseif operator === :ne || operator === :notin
        ((nothing, low - 1), (high + 1, nothing))
    elseif operator === :le || operator === :lt
        ((nothing, high - (operator === :lt)),)
    else
        ((low + (operator === :gt), nothing),)
    end
    return (; affine, intervals)
end

function _xcsp_any_selected!(model, indicators)
    length(indicators) == 1 && return only(indicators)
    selected = MOI.add_constrained_variable(model, MOI.ZeroOne())[1]
    for indicator in indicators
        _moi_linear!(model, [_moi_term(1, indicator), _moi_term(-1, selected)], 0, MOI.LessThan(0.0))
    end
    terms = [_moi_term(-1, indicator) for indicator in indicators]
    push!(terms, _moi_term(1, selected))
    _moi_linear!(model, terms, 0, MOI.LessThan(0.0))
    return selected
end

function _xcsp_packing_upper!(model, terms, rhs, lower, upper, active)
    upper <= rhs && return nothing
    if lower > rhs
        row = isnothing(active) ? MOI.ScalarAffineTerm{Float64}[] : [_moi_term(1, active)]
        _moi_linear!(model, row, 0, MOI.EqualTo(isnothing(active) ? 1.0 : 0.0))
    else
        row = isnothing(active) ? terms : [terms; _moi_term(upper - rhs, active)]
        limit = isnothing(active) ? rhs : upper
        _moi_linear!(model, row, 0, MOI.LessThan(Float64(limit)))
    end
    return nothing
end

function _xcsp_packing_intervals!(model, terms, lower, upper, intervals, fixed, occupied)
    branches = if length(intervals) == 1
        (occupied,)
    else
        selectors = [MOI.add_constrained_variable(model, MOI.ZeroOne())[1] for _ in intervals]
        selection = MOI.ScalarAffineTerm{Float64}[_moi_term(1, selector) for selector in selectors]
        isnothing(occupied) || push!(selection, _moi_term(-1, occupied))
        _moi_linear!(model, selection, 0, MOI.EqualTo(isnothing(occupied) ? 1.0 : 0.0))
        selectors
    end
    for ((lo, hi), active) in zip(intervals, branches)
        if !isnothing(lo)
            negated = [_moi_term(-term.coefficient, term.variable) for term in terms]
            _xcsp_packing_upper!(model, negated, fixed - lo, -upper, -lower, active)
        end
        isnothing(hi) || _xcsp_packing_upper!(model, terms, hi - fixed, lower, upper, active)
    end
    return nothing
end

function _xcsp_packing_row!(model, entries, row, mandatory)
    fixed = sum((size for (indicator, size) in entries if isnothing(indicator)); init = big(0))
    variable = [(indicator, size) for (indicator, size) in entries if !isnothing(indicator)]
    terms = copy(row.affine.terms)
    append!(terms, (_moi_term(size, indicator) for (indicator, size) in variable if !iszero(size)))
    lower = row.affine.lower + sum((min(size, 0) for (_, size) in variable); init = big(0))
    upper = row.affine.upper + sum((max(size, 0) for (_, size) in variable); init = big(0))
    empty_allowed = any(((lo, hi),) -> (isnothing(lo) || lo <= row.affine.lower) &&
        (isnothing(hi) || row.affine.upper <= hi), row.intervals)
    occupied = if mandatory || empty_allowed || any(entry -> isnothing(first(entry)), entries)
        nothing
    else
        _xcsp_any_selected!(model, unique(first.(variable)))
    end
    return _xcsp_packing_intervals!(model, terms, lower, upper, row.intervals, fixed, occupied)
end

function _xcsp_affine_knapsack!(model, arguments, values, choices)
    (; list, weights, profits, weight_condition, profit_condition) = arguments
    rows = map(((multipliers, condition),) -> begin
        coefficients = Dict{String, BigInt}()
        for (name, multiplier) in zip(list, multipliers)
            coefficients[name] = get(coefficients, name, big(0)) + multiplier
        end
        if _xcsp_literal_set_condition(condition.operator, condition.target)
            affine = _xcsp_affine_terms(coefficients, values, choices)
            isnothing(affine) && return nothing
            intervals = _xcsp_literal_load_intervals(condition, affine.lower, affine.upper, affine.constant)
            return (; affine, intervals)
        end
        _xcsp_packing_condition(condition, values, choices, coefficients)
    end, ((weights, weight_condition), (profits, profit_condition)))
    # Preflight both rows, including the span used for disjunctive bounds.
    all(row -> !isnothing(row) && row.affine.upper - row.affine.lower <= 2^18, rows) || return false
    for row in rows
        (; terms, lower, upper) = row.affine
        _xcsp_packing_intervals!(model, terms, lower, upper, row.intervals, 0, nothing)
    end
    return true
end

function _xcsp_affine_bin_packing!(model, arguments, values, choices)
    (; list, sizes, mode, conditions, start_index) = arguments
    # Keep one unit of violation distinguishable under MIP tolerances, including
    # the coefficient introduced by relaxing a row for an empty bin.
    # Preflight before adding any rows so unsupported cases can use exact tables.
    span = sum(abs ∘ big, sizes)
    span <= 2^18 || return false
    rows = map(c -> _xcsp_load_condition(c, values, choices, big(0), span), conditions)
    all(row -> !isnothing(row) && span + row.affine.upper - row.affine.lower <= 2^18, rows) ||
        return false
    entry_type = Tuple{Union{Nothing, MOI.VariableIndex}, BigInt}
    bins = Dict{XCSP3.DomainInteger, Vector{entry_type}}()
    uniform = mode === :condition
    first_bin = big(start_index)
    for (name, size) in zip(list, sizes)
        domain = values[name]
        indicators = length(domain) == 1 ? (nothing,) : choices[name]
        for (bin, indicator) in zip(domain, indicators)
            if uniform || 0 <= big(bin) - first_bin < length(rows)
                push!(get!(Vector{entry_type}, bins, bin), (indicator, big(size)))
            else
                _xcsp_successor_row!(model, MOI.EqualTo(0.0), ((indicator,), 1))
            end
        end
    end
    mandatory = mode === :conditions && !get(arguments, :occupied_only, false)
    labels = mandatory ? (first_bin + i - 1 for i in eachindex(rows)) : sort!(collect(keys(bins)))
    for bin in labels
        entries = get(Vector{entry_type}, bins, bin)
        row = uniform ? only(rows) : rows[Int(big(bin) - first_bin + 1)]
        _xcsp_packing_row!(model, entries, row, mandatory)
    end
    return true
end

function _xcsp_load_condition(condition, values, choices, min_load, max_load)
    (; operator, target) = condition
    _xcsp_literal_set_condition(operator, target) ||
        return _xcsp_packing_condition(condition, values, choices)
    intervals = _xcsp_literal_load_intervals(condition, min_load, max_load, big(0))
    affine = (; terms=MOI.ScalarAffineTerm{Float64}[], lower=big(0), upper=big(0))
    return (; affine, intervals)
end

function _xcsp_literal_load_intervals(condition, lower, upper, offset)
    members = sort!(unique([big(operand.value) - offset for operand in condition.target.operands
        if lower <= big(operand.value) - offset <= upper]))
    condition.operator === :in && return [(value, value) for value in members]
    gaps = zip([lower; members .+ 1], [members .- 1; upper])
    return [(lo, hi) for (lo, hi) in gaps if lo <= hi]
end

function _xcsp_cumulative_gated_height!(model, height, active, lower, upper)
    active === nothing && return height
    load = MOI.add_constrained_variable(model, MOI.Integer())[1]
    MOI.add_constraint(model, load, MOI.Interval(Float64(min(0, lower)), Float64(max(0, upper))))
    # Force zero when inactive and the original height when active, including signed heights.
    for (sign, bound, difference_bound) in ((1, upper, lower), (-1, lower, upper))
        _moi_linear!(model, [_moi_term(sign, load), _moi_term(-sign * bound, active)],
            0, MOI.LessThan(0.0))
        _moi_linear!(model, [_moi_term(sign, load), _moi_term(-sign, height),
                _moi_term(-sign * difference_bound, active)], 0,
            MOI.LessThan(Float64(-sign * difference_bound)))
    end
    return load
end

function _xcsp_cumulative_selection!(model, left, right)
    (left === nothing || left === right) && return right
    right === nothing && return left
    return _xcsp_logic_gate!(model, :and, (left, right))
end

function _xcsp_cumulative_event_value!(model, entries, previous, lower, upper)
    value = MOI.add_constrained_variable(model, MOI.Integer())[1]
    MOI.add_constraint(model, value, MOI.Interval(Float64(lower), Float64(upper)))
    recurrence = [_moi_term(1, value)]
    isnothing(previous) || push!(recurrence, _moi_term(-1, previous))
    delta = big(0)
    for (selected, difference) in entries
        if isnothing(selected)
            delta += difference
        elseif !iszero(difference)
            push!(recurrence, _moi_term(-difference, selected))
        end
    end
    _moi_linear!(model, recurrence, 0, MOI.EqualTo(Float64(delta)))
    return value
end

function _xcsp_cumulative_profile!(model, events, occupied, row, min_load, max_load, task_count)
    (; terms, lower, upper) = row.affine
    if length(terms) > 1
        operand = MOI.add_constrained_variable(model, MOI.Integer())[1]
        MOI.add_constraint(model, operand, MOI.Interval(Float64(lower), Float64(upper)))
        _moi_linear!(model, [terms; _moi_term(-1, operand)], 0, MOI.EqualTo(0.0))
        terms = [_moi_term(1, operand)]
    end
    occupied === nothing && _xcsp_packing_intervals!(model, terms, lower, upper, row.intervals, 0, nothing)
    load = count = nothing
    for time in sort!(collect(keys(events)))
        load = _xcsp_cumulative_event_value!(model, events[time], load, min_load, max_load)
        active = if occupied === nothing
            nothing
        else
            count = _xcsp_cumulative_event_value!(model, occupied[time], count, 0, task_count)
            flag = _xcsp_binary!(model)
            _xcsp_successor_row!(model, MOI.LessThan(0.0), ((flag,), 1), ((count,), -1))
            _xcsp_successor_row!(model, MOI.LessThan(0.0), ((count,), 1), ((flag,), -task_count))
            flag
        end
        _xcsp_packing_intervals!(model, [terms; _moi_term(1, load)], lower + min_load, upper + max_load,
            row.intervals, 0, active)
    end
    return nothing
end

function _xcsp_affine_cumulative!(model, arguments, values, choices, max_domain_values)
    (; origins, lengths, heights) = arguments
    indexed = hasproperty(arguments, :machines)
    conditions = indexed ? arguments.conditions : (arguments.condition,)
    domain(operand) = operand isa Integer ? (operand,) : values[operand]
    demand_bounds = map(operand -> map(big, extrema(domain(operand))), heights)
    duration_domains = map(domain, lengths)
    machine_sizes = indexed ? map(name -> length(values[name]), arguments.machines) : ones(Int, length(origins))
    widths = [big(length(values[name])) * length(durations) * machines
        for (name, durations, machines) in zip(origins, duration_domains, machine_sizes)]
    sum(widths) <= max_domain_values || return false
    min_load = sum(bounds -> min(first(bounds), 0), demand_bounds)
    max_load = sum(bounds -> max(last(bounds), 0), demand_bounds)
    rows = map(c -> _xcsp_load_condition(c, values, choices, min_load, max_load), conditions)
    span = sum(maximum(abs, bounds) * width for (bounds, width) in zip(demand_bounds, widths))
    all(row -> row !== nothing && span + row.affine.upper - row.affine.lower <= 2^18, rows) || return false

    # Each possible task contributes two events. Times stay in source precision
    # and are used only to order the rows. A recurrence avoids copying all
    # active indicators into every successive load constraint.
    event_type = Tuple{Union{Nothing,MOI.VariableIndex},BigInt}
    events = [Dict{BigInt,Vector{event_type}}() for _ in rows]
    occupied = indexed ? [Dict{BigInt,Vector{event_type}}() for _ in rows] : nothing
    indicators(name, domain) = length(domain) == 1 ? (nothing,) : choices[name]
    heights_by_name = Dict{String,MOI.VariableIndex}()
    for (task, (name, operand, durations, demand_name, bounds)) in
            enumerate(zip(origins, lengths, duration_domains, heights, demand_bounds))
        min_height, max_height = bounds
        starts = values[name]
        start_choices = indicators(name, starts)
        duration_choices = indicators(operand, durations)
        ends = if hasproperty(arguments, :ends)
            stop = arguments.ends[task]
            Dict(zip(values[stop], indicators(stop, values[stop])))
        else
            nothing
        end
        machines = if indexed
            machine_name = arguments.machines[task]
            choices_for_task = Tuple{Int,Union{Nothing,MOI.VariableIndex}}[]
            for (machine, selected) in zip(values[machine_name], indicators(machine_name, values[machine_name]))
                index = big(machine) - arguments.start_index + 1
                if 1 <= index <= length(rows)
                    push!(choices_for_task, (Int(index), selected))
                else
                    _xcsp_successor_row!(model, MOI.EqualTo(0.0), ((selected,), 1))
                end
            end
            choices_for_task
        else
            ((1, nothing),)
        end
        for (start, begins) in zip(starts, start_choices), (duration, extends) in zip(durations, duration_choices)
            name == operand && start != duration && continue
            first_time, end_time = max(big(0), start), big(start) + duration
            impossible = duration < 0 || (ends !== nothing && !haskey(ends, end_time))
            finish = impossible || ends === nothing ? nothing : ends[end_time]
            contributes = first_time < end_time && (indexed || !iszero(min_height) || !iszero(max_height))
            impossible || finish !== nothing || contributes || continue
            selected = _xcsp_cumulative_selection!(model, begins, extends)
            if impossible
                _xcsp_successor_row!(model, MOI.EqualTo(0.0), ((selected,), 1))
                continue
            end
            if finish !== nothing
                _xcsp_successor_row!(model, MOI.LessThan(0.0), ((selected,), 1), ((finish,), -1))
            end
            contributes || continue
            for (machine, assigned) in machines
                scheduled = _xcsp_cumulative_selection!(model, selected, assigned)
                indicator, coefficient = if min_height == max_height
                    scheduled, min_height
                else
                    height = get!(heights_by_name, demand_name) do
                        variable = MOI.add_constrained_variable(model, MOI.Integer())[1]
                        MOI.add_constraint(model, variable, MOI.Interval(Float64(min_height), Float64(max_height)))
                        terms = [_moi_term(value, bit) for (value, bit) in zip(values[demand_name], choices[demand_name])]
                        _moi_linear!(model, [terms; _moi_term(-1, variable)], 0, MOI.EqualTo(0.0))
                        variable
                    end
                    _xcsp_cumulative_gated_height!(model, height, scheduled, min_height, max_height), big(1)
                end
                push!(get!(Vector{event_type}, events[machine], first_time), (indicator, coefficient))
                push!(get!(Vector{event_type}, events[machine], end_time), (indicator, -coefficient))
                if indexed
                    push!(get!(Vector{event_type}, occupied[machine], first_time), (scheduled, big(1)))
                    push!(get!(Vector{event_type}, occupied[machine], end_time), (scheduled, big(-1)))
                end
            end
        end
    end
    for (i, row) in enumerate(rows)
        profile_occupancy = indexed ? occupied[i] : nothing
        _xcsp_cumulative_profile!(model, events[i], profile_occupancy, row, min_load, max_load, length(origins))
    end
    return true
end

function _xcsp_precedence_prefix(list, domains)
    prefix = XCSP3.DomainInteger[]
    for (lo, hi) in XCSP3._precedence_domain_union(list, domains)
        # A domain union with no least element has no nonempty finite prefix.
        isnothing(lo) && break
        remaining = length(list) - length(prefix)
        count = isnothing(hi) ? remaining : Int(min(remaining, hi - lo + 1))
        append!(prefix, lo:(lo + count - 1))
        length(prefix) == length(list) && break
    end
    return prefix
end

function _xcsp_no_overlap_separation(start, width, other, values, choices)
    coefficients = Dict(start => big(1))
    coefficients[other] = get(coefficients, other, big(0)) - 1
    bound = if width isa Integer
        -big(width)
    else
        coefficients[width] = get(coefficients, width, big(0)) + 1
        big(0)
    end
    affine = _xcsp_affine_terms(coefficients, values, choices)
    isnothing(affine) && return nothing
    return (; affine.terms, affine.lower, affine.upper, rhs = bound - affine.constant)
end

function _xcsp_affine_no_overlap!(model, arguments, values, choices, max_domain_values)
    (; origins, lengths, zero_ignored) = arguments
    boxed = first(origins) isa Tuple
    starts = boxed ? origins : [(start,) for start in origins]
    widths = boxed ? lengths : [(width,) for width in lengths]
    rank = length(first(starts))
    big(length(starts)) * (length(starts) - 1) * rank <= max_domain_values || return false

    negative = Union{Nothing,MOI.VariableIndex}[]
    empty_tasks = falses(length(widths))
    zero_bits = [MOI.VariableIndex[] for _ in widths]
    for (task, dimensions) in enumerate(widths), width in dimensions
        domain = width isa Integer ? (width,) : values[width]
        indicators = length(domain) == 1 ? (nothing,) : choices[width]
        for (extent, bit) in zip(domain, indicators)
            if extent < 0
                push!(negative, bit)
            elseif zero_ignored && iszero(extent)
                if bit === nothing
                    empty_tasks[task] = true
                else
                    push!(zero_bits[task], bit)
                end
            end
        end
    end

    # Preflight all possible orders before posting rows so wide domains can use the table fallback.
    pairs = NamedTuple[]
    for i in eachindex(starts), j in i+1:length(starts)
        (empty_tasks[i] || empty_tasks[j]) && continue
        options = NamedTuple[]
        separated = false
        for axis in 1:rank, (left, right) in ((i, j), (j, i))
            order = _xcsp_no_overlap_separation(starts[left][axis], widths[left][axis],
                starts[right][axis], values, choices)
            isnothing(order) && return false
            if order.upper <= order.rhs
                separated = true
                break
            end
            order.lower > order.rhs && continue
            order.upper - order.lower <= 2^18 || return false
            push!(options, order)
        end
        separated || push!(pairs, (; options, zero = unique!([zero_bits[i]; zero_bits[j]])))
    end
    for bit in unique!(negative)
        _xcsp_successor_row!(model, MOI.EqualTo(0.0), ((bit,), 1))
    end
    for (; options, zero) in pairs
        length(options) == 1 && isempty(zero) && begin
            (; terms, rhs, lower, upper) = only(options)
            _xcsp_packing_upper!(model, terms, rhs, lower, upper, nothing)
            continue
        end
        witnesses = copy(zero)
        for (; terms, rhs, lower, upper) in options
            flag = _xcsp_binary!(model)
            _xcsp_packing_upper!(model, terms, rhs, lower, upper, flag)
            push!(witnesses, flag)
        end
        _xcsp_successor_row!(model, MOI.GreaterThan(1.0), (witnesses, 1))
    end
    return true
end
