function _xcsp_affine_precedence!(model, arguments, values, choices, domains)
    (; list, covered) = arguments
    implicit = isnothing(arguments.values)
    tracked = implicit ? _xcsp_precedence_prefix(list, domains) : arguments.values
    ranks = Dict(value => rank for (rank, value) in enumerate(tracked))
    seen = Union{Bool,MOI.VariableIndex}[false for _ in tracked]
    tracked_prefix = length(tracked) - !covered
    for name in list
        domain = values[name]
        indicators = length(domain) == 1 ? (nothing,) : choices[name]
        for (value, indicator) in zip(domain, indicators)
            rank = get(ranks, value, 0)
            # Implicit precedence excludes values beyond the longest prefix
            # possible in this list. Explicit precedence ignores untracked values.
            rank == 0 && !implicit && continue
            rank == 1 && continue
            predecessor = rank == 0 ? false : seen[rank - 1]
            if predecessor === false
                _xcsp_successor_row!(model, MOI.EqualTo(0.0), ((indicator,), 1))
            elseif predecessor !== true
                _xcsp_successor_row!(model, MOI.LessThan(0.0), ((indicator,), 1), ((predecessor,), -1))
            end
        end
        # Record this position only after testing every alternative against
        # preceding positions. A single position cannot witness its own predecessor.
        for (value, indicator) in zip(domain, indicators)
            rank = get(ranks, value, 0)
            1 <= rank <= tracked_prefix || continue
            previous = seen[rank]
            if isnothing(indicator)
                seen[rank] = true
            elseif previous === false
                seen[rank] = indicator
            elseif previous !== true && previous != indicator
                seen[rank] = _xcsp_any_selected!(model, (previous, indicator))
            end
        end
    end
    if covered
        last_seen = last(seen)
        if last_seen === false
            _moi_linear!(model, MOI.ScalarAffineTerm{Float64}[], 0, MOI.EqualTo(1.0))
        elseif last_seen !== true
            _xcsp_successor_row!(model, MOI.EqualTo(1.0), ((last_seen,), 1))
        end
    end
    return nothing
end

function _xcsp_cardinality_occurrence!(model, terms, fixed_count, occurs, width, values, choices)
    if occurs isa AbstractString
        haskey(values, occurs) || throw(ArgumentError("model references absent integer variable $occurs"))
        domain = values[occurs]
        if length(domain) > 1
            for (value, indicator) in zip(domain, choices[occurs])
                if 0 <= value <= width
                    iszero(value) || push!(terms, _moi_term(-value, indicator))
                else
                    MOI.add_constraint(model, indicator, MOI.EqualTo(0.0))
                end
            end
            return _moi_linear!(model, terms, fixed_count, MOI.EqualTo(0.0))
        end
        occurs = only(domain)
    end
    lower, upper = occurs isa Tuple ? occurs : (occurs, occurs)
    lower, upper = max(0, lower), min(width, upper)
    if lower > upper
        return _moi_linear!(model, MOI.ScalarAffineTerm{Float64}[], 0, MOI.EqualTo(1.0))
    elseif lower == upper
        return _moi_linear!(model, terms, fixed_count, MOI.EqualTo(Float64(lower)))
    end
    return _moi_linear!(model, terms, fixed_count, MOI.Interval(Float64(lower), Float64(upper)))
end

function _xcsp_cardinality_observed!(model, counts, domain, indicators, width, absent)
    count = _xcsp_bounded_integer!(model, width)
    bound = Float64(width)
    for (value, selector) in zip(domain, indicators)
        fixed, terms = get(counts, value, absent)
        difference = [terms; _moi_term(-1, count)]
        # The tracked value's indicator selects its histogram entry.
        _moi_linear!(model, [difference; _moi_term(width, selector)], fixed, MOI.LessThan(bound))
        _moi_linear!(model, [difference; _moi_term(-width, selector)], fixed, MOI.GreaterThan(-bound))
    end
    return count
end

function _xcsp_affine_cardinality!(model, arguments, values, choices)
    scope = [expression.name for expression in arguments.list]
    width = length(scope)
    big(width) * length(arguments.values) <= 2^18 || return false
    counts = _xcsp_multiplicity_differences(scope, (), values, choices)
    absent = (0, MOI.ScalarAffineTerm{Float64}[])
    fixed_values = Set{XCSP3.DomainInteger}()
    selectors = Dict{XCSP3.DomainInteger,Vector{MOI.VariableIndex}}()
    for (tracked, occurrence) in zip(arguments.values, arguments.occurs)
        if tracked isa Integer || length(values[tracked]) == 1
            value = tracked isa Integer ? tracked : only(values[tracked])
            push!(fixed_values, value)
            fixed, terms = get(counts, value, absent)
            _xcsp_cardinality_occurrence!(model, copy(terms), fixed, occurrence, width, values, choices)
        else
            count = _xcsp_cardinality_observed!(model, counts, values[tracked], choices[tracked], width, absent)
            if arguments.closed
                for (value, selector) in zip(values[tracked], choices[tracked])
                    push!(get!(Vector{MOI.VariableIndex}, selectors, value), selector)
                end
            end
            _xcsp_cardinality_occurrence!(model, [_moi_term(1, count)], 0, occurrence, width, values, choices)
        end
    end
    if arguments.closed
        # A value can occur only when at least one tracked position selects it.
        for (value, (fixed, terms)) in counts
            value in fixed_values && continue
            active = get(selectors, value, ())
            row = [terms; [_moi_term(-width, selector) for selector in active]]
            _moi_linear!(model, row, fixed, MOI.LessThan(0.0))
        end
    end
    if all(value -> value isa AbstractString, arguments.values) &&
            all(occurrence -> occurrence isa AbstractString, arguments.occurs)
        _xcsp_distinct_values!(model, arguments.values, (), values, choices)
    end
    if get(arguments, :increasing, false)
        _xcsp_ordered_scalars!(model, (list=scope, lengths=nothing, operator=:le), values, choices)
    end
    return true
end

function _xcsp_set_memberships!(model, collection, values, choices)
    names = unique(collection)
    all(name -> haskey(values, name), names) ||
        throw(ArgumentError("XCSP3 set comparisons require declared integer variables"))
    return _xcsp_value_memberships!(model, ((values[name], choices[name]) for name in names), ())
end

function _xcsp_value_memberships!(model, views, excluded)
    candidates = Dict{XCSP3.DomainInteger,Vector{MOI.VariableIndex}}()
    members = Dict{XCSP3.DomainInteger,Union{Bool,MOI.VariableIndex}}()
    for (domain, indicators) in views
        if all(==(first(domain)), domain)
            value = first(domain)
            value in excluded || (members[value] = true)
        else
            for (value, indicator) in zip(domain, indicators)
                value in excluded && continue
                push!(get!(Vector{MOI.VariableIndex}, candidates, value), indicator)
            end
        end
    end
    for value in sort!(collect(keys(candidates)))
        haskey(members, value) && continue
        indicators = unique!(candidates[value])
        if length(indicators) == 1
            members[value] = only(indicators)
            continue
        end
        member = MOI.add_constrained_variable(model, MOI.ZeroOne())[1]
        for indicator in indicators
            _moi_linear!(model, [_moi_term(1, indicator), _moi_term(-1, member)], 0, MOI.LessThan(0.0))
        end
        terms = [_moi_term(-1, indicator) for indicator in indicators]
        push!(terms, _moi_term(1, member))
        _moi_linear!(model, terms, 0, MOI.LessThan(0.0))
        members[value] = member
    end
    return members
end

function _xcsp_counting_row(condition, values, choices)
    if _xcsp_literal_set_condition(condition.operator, condition.target)
        affine = (; terms=MOI.ScalarAffineTerm{Float64}[], lower=big(0), upper=big(0))
        return (; affine, intervals=nothing)
    end
    return _xcsp_packing_condition(condition, values, choices)
end

function _xcsp_apply_counting_row!(model, terms, row, condition, width, fixed)
    lower, upper = row.affine.lower, row.affine.upper + width - fixed
    if isnothing(row.intervals)
        _xcsp_affine_literal_membership!(model, terms, condition.operator, condition.target, lower, upper, fixed)
    else
        _xcsp_packing_intervals!(model, terms, lower, upper, row.intervals, fixed, nothing)
    end
    return nothing
end

function _xcsp_affine_nvalues!(model, arguments, values, choices, max_domain_values)
    if hasproperty(arguments, :collections)
        return _xcsp_affine_collection_nvalues!(model, arguments, values, choices, max_domain_values)
    end
    hasproperty(arguments, :list) || return false
    (; list, condition, except) = arguments
    row = _xcsp_counting_row(condition, values, choices)
    isnothing(row) && return false
    width = length(list)
    row.affine.upper - row.affine.lower + width <= 2^18 || return false
    views = Tuple{Union{AbstractVector,Tuple},Union{AbstractVector,Tuple}}[]
    remaining = max_domain_values
    for expression in unique(list)
        view = _xcsp_extremum_view(expression, values, choices, remaining)
        isnothing(view) && return false
        push!(views, view)
        remaining -= length(first(view))
    end
    excluded = isnothing(except) ? () : Set(except)
    memberships = _xcsp_value_memberships!(model, views, excluded)
    terms = copy(row.affine.terms)
    fixed = 0
    for value in sort!(collect(keys(memberships)))
        member = memberships[value]
        if member === true
            fixed += 1
        else
            push!(terms, _moi_term(1, member))
        end
    end
    _xcsp_apply_counting_row!(model, terms, row, condition, width, fixed)
    if get(arguments, :increasing, false)
        ordered = (list=[expression.name for expression in list], lengths=nothing, operator=:le)
        _xcsp_ordered_scalars!(model, ordered, values, choices)
    end
    return true
end

function _xcsp_collections_differ!(model, left, right, bound)
    bits = MOI.VariableIndex[]
    absent = (0, MOI.ScalarAffineTerm{Float64}[])
    for key in sort!(collect(union(keys(left), keys(right))))
        (; fixed, terms) = _xcsp_count_difference(get(left, key, absent), get(right, key, absent))
        if isempty(terms)
            iszero(fixed) || return true
            continue
        end
        affine = (; constant = fixed, terms, lower = -bound - fixed, upper = bound - fixed)
        difference = _xcsp_interval_violation!(model, affine, (0, 0), true)
        push!(bits, difference)
    end
    isempty(bits) && return false
    return _xcsp_any_selected!(model, bits)
end

function _xcsp_affine_collection_nvalues!(model, arguments, values, choices, max_domain_values)
    (; kind, collections, except, condition) = arguments
    row = _xcsp_packing_condition(condition, values, choices)
    isnothing(row) && return false
    count = length(collections)
    row.affine.upper - row.affine.lower + count <= 2^18 || return false
    exceptions = isnothing(except) ? () : except
    names = sort!(unique!(reduce(vcat, collections)))
    sum(name -> length(values[name]), names; init = 0) <= max_domain_values || return false
    alphabet = Set{XCSP3.DomainInteger}(Iterators.flatten(exceptions))
    for name in names
        union!(alphabet, values[name])
    end
    tuple = kind === :list
    fields = tuple ? length(first(collections)) : length(alphabet)
    comparisons = big(count) * (count - 1 + 2big(length(exceptions))) ÷ 2
    fields * comparisons <= max_domain_values || return false
    bound = tuple ? length(alphabet) : kind === :set ? 1 : length(first(collections))
    bound <= 2^18 || return false

    empty_terms = MOI.ScalarAffineTerm{Float64}[]
    if tuple
        ranks, _, codes = _xcsp_order_ranks!(model, names, values, choices; literals = Iterators.flatten(exceptions))
        observed = [[(0, [_moi_term(1, ranks[name])]) for name in collection] for collection in collections]
        excluded = [[(codes[value], empty_terms) for value in exception] for exception in exceptions]
    else
        observed = kind === :set ? [_xcsp_set_counts!(model, collection, values, choices) for collection in collections] :
            [_xcsp_multiplicity_differences(collection, (), values, choices) for collection in collections]
        excluded = [Dict(value => (multiplicity, empty_terms) for (value, multiplicity) in
            _xcsp_collection_exception_counts(exception, kind)) for exception in exceptions]
    end

    terms = copy(row.affine.terms)
    fixed = 0
    for (i, collection) in enumerate(observed)
        comparisons = Iterators.flatten((excluded, @view observed[1:i-1]))
        differences = [_xcsp_collections_differ!(model, collection, other, bound) for other in comparisons]
        any(bit -> bit === false, differences) && continue
        bits = MOI.VariableIndex[bit for bit in differences if bit !== true]
        if isempty(bits)
            fixed += 1
        else
            first_occurrence = length(bits) == 1 ? only(bits) : _xcsp_logic_gate!(model, :and, bits)
            push!(terms, _moi_term(1, first_occurrence))
        end
    end
    _xcsp_packing_intervals!(model, terms, row.affine.lower, row.affine.upper + count - fixed,
        row.intervals, fixed, nothing)
    return true
end

function _xcsp_count_position!(model, terms, view, memberships, multiplicity)
    domain, indicators = view
    if all(==(first(domain)), domain)
        member = get(memberships, first(domain), false)
        member isa Bool && return member ? multiplicity : 0
        push!(terms, _moi_term(multiplicity, member))
        return 0
    end
    selected = [get(memberships, value, false) for value in domain]
    if all(member -> member isa Bool, selected)
        append!(terms, (_moi_term(multiplicity, indicator)
            for (indicator, member) in zip(indicators, selected) if member === true))
        return 0
    end

    hit = MOI.add_constrained_variable(model, MOI.ZeroOne())[1]
    for (indicator, member) in zip(indicators, selected)
        # If this domain indicator is selected, the hit equals the target membership.
        if member === true || member == indicator
            _moi_linear!(model, [_moi_term(1, hit), _moi_term(-1, indicator)], 0, MOI.GreaterThan(0.0))
        elseif member === false
            _moi_linear!(model, [_moi_term(1, hit), _moi_term(1, indicator)], 0, MOI.LessThan(1.0))
        else
            difference = [_moi_term(1, hit), _moi_term(-1, member)]
            _moi_linear!(model, [difference; _moi_term(1, indicator)], 0, MOI.LessThan(1.0))
            _moi_linear!(model, [difference; _moi_term(-1, indicator)], 0, MOI.GreaterThan(-1.0))
        end
    end
    push!(terms, _moi_term(multiplicity, hit))
    return 0
end

function _xcsp_affine_count!(model, arguments, values, choices, max_domain_values)
    hasproperty(arguments, :list) && hasproperty(arguments, :values) || return false
    row = _xcsp_counting_row(arguments.condition, values, choices)
    isnothing(row) && return false
    width = length(arguments.list)
    row.affine.upper - row.affine.lower + width <= 2^18 || return false
    weights = Dict{eltype(arguments.list),Int}()
    for expression in arguments.list
        weights[expression] = get(weights, expression, 0) + 1
    end
    remaining = max_domain_values
    positions = Tuple{Tuple{Union{AbstractVector,Tuple},Union{AbstractVector,Tuple}},Int}[]
    for expression in unique(arguments.list)
        view = _xcsp_extremum_view(expression, values, choices, remaining)
        isnothing(view) && return false
        remaining -= length(first(view))
        push!(positions, (view, weights[expression]))
    end
    targets = unique(arguments.values)
    memberships = _xcsp_value_memberships!(model,
        (value isa Integer ? ((value,), ()) : (values[value], choices[value]) for value in targets), ())
    terms = copy(row.affine.terms)
    fixed = 0
    for (view, multiplicity) in positions
        fixed += _xcsp_count_position!(model, terms, view, memberships, multiplicity)
    end
    _xcsp_apply_counting_row!(model, terms, row, arguments.condition, width, fixed)
    return true
end
