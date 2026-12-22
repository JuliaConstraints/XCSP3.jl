function _xcsp_fix_instantiation!(model, arguments, variables, values)
    for (name, value) in zip(arguments.list, arguments.values)
        isnothing(value) && continue
        haskey(values, name) || throw(ArgumentError("model references absent integer variable $name"))
        domain = values[name]
        rank = findfirst(==(value), domain)
        if isnothing(rank)
            _moi_linear!(model, MOI.ScalarAffineTerm{Float64}[], 0, MOI.EqualTo(1.0))
        elseif length(domain) > 1
            _moi_linear!(model, [_moi_term(1, variables[name])], 0, MOI.EqualTo(Float64(rank)))
        end
    end
    return nothing
end

function _xcsp_window_scope(templates, names, domains)
    scope = Set{String}()
    local_domains = XCSP3._SlideLookup(domains, names)
    for template in templates
        _xcsp_scope!(scope, template, local_domains)
    end
    return sort!(unique!([get(names, name, name) for name in scope]))
end

function _xcsp_interval_violation!(model, affine, interval, requires_inside)
    lo, hi = interval
    lo = isnothing(lo) ? affine.lower : max(affine.lower, lo - affine.constant)
    hi = isnothing(hi) ? affine.upper : min(affine.upper, hi - affine.constant)
    lo > hi && return requires_inside
    lo == affine.lower && hi == affine.upper && return !requires_inside
    inside, outside = (MOI.add_constrained_variable(model, MOI.ZeroOne())[1] for _ in 1:2)
    _moi_linear!(model, [_moi_term(1, inside), _moi_term(1, outside)], 0, MOI.EqualTo(1.0))
    complement = filter(((lower, upper),) -> (isnothing(lower) || lower <= affine.upper) &&
        (isnothing(upper) || affine.lower <= upper), ((nothing, lo - 1), (hi + 1, nothing)))
    _xcsp_packing_intervals!(model, affine.terms, affine.lower, affine.upper, ((lo, hi),), 0, inside)
    _xcsp_packing_intervals!(model, affine.terms, affine.lower, affine.upper, complement, 0, outside)
    return requires_inside ? outside : inside
end

function _xcsp_comparison_interval(operator, target)
    value = big(target)
    return operator === :lt ? (nothing, value - 1) :
           operator === :le ? (nothing, value) :
           operator === :gt ? (value + 1, nothing) :
           operator === :ge ? (value, nothing) : (value, value)
end

function _xcsp_window_comparison(template, names, values, choices)
    template isa XCSP3.CoreConstraint && template.semantic === :intension &&
        hasproperty(template.arguments, :expression) && isnothing(XCSP3._reification(template.attributes)) ||
        return nothing
    expression = template.arguments.expression
    expression isa XCSP3.ExpressionCall && haskey(_SUM_COMPARISONS, expression.operator) &&
        length(expression.operands) == 2 || return nothing
    operator = expression.operator
    left, right = expression.operands
    if left isa XCSP3.ExpressionCall && left.operator === :dist && right isa XCSP3.ExpressionLiteral
        operator in (:lt, :le, :gt, :ge) || return nothing
        limit = big(right.value) - (operator in (:lt, :ge))
        interval = (-limit, limit)
        requires_inside = operator in (:lt, :le)
        left, right = left.operands
    else
        interval = _xcsp_comparison_interval(operator, 0)
        requires_inside = operator !== :ne
    end
    coefficients = Dict{String, BigInt}()
    constant = big(0)
    for (operand, sign) in ((left, 1), (right, -1))
        if operand isa XCSP3.ExpressionReference
            name = isnothing(names) ? operand.name : get(names, operand.name, operand.name)
            coefficients[name] = get(coefficients, name, big(0)) + sign
        elseif operand isa XCSP3.ExpressionLiteral
            constant += sign * big(operand.value)
        else
            found = Set{String}()
            local_values = isnothing(names) ? values : XCSP3._SlideLookup(values, names)
            _xcsp_scope!(found, operand, local_values)
            references = sort!(collect(found))
            slots = Dict(name => i for (i, name) in enumerate(references))
            term = XCSP3._smt_integer_affine_or_nothing(XCSP3._integer_affine_operand(operand), slots)
            term !== nothing && isinteger(term.constant) && all(isinteger, Base.values(term.terms)) ||
                return nothing
            constant += sign * BigInt(term.constant)
            for (index, weight) in term.terms
                reference = references[index]
                name = isnothing(names) ? reference : get(names, reference, reference)
                coefficients[name] = get(coefficients, name, big(0)) + sign * BigInt(weight)
            end
        end
    end
    affine = _xcsp_affine_terms(coefficients, values, choices)
    (isnothing(affine) || affine.upper - affine.lower > 2^18) && return nothing
    affine = merge(affine, (; constant = affine.constant + constant))
    return (; affine, interval, requires_inside)
end

_xcsp_literal_set_condition(operator, target) = operator in (:in, :notin) &&
    target isa XCSP3.ExpressionCall && target.operator === :set &&
    all(operand -> operand isa XCSP3.ExpressionLiteral, target.operands)

function _xcsp_affine_membership!(model, terms, allowed, domain)
    length(allowed) == length(domain) && return nothing
    if isempty(allowed)
        _moi_linear!(model, MOI.ScalarAffineTerm{Float64}[], 0, MOI.EqualTo(1.0))
    elseif length(allowed) == 1
        _moi_linear!(model, terms, 0, MOI.EqualTo(Float64(only(allowed))))
    else
        selectors = [MOI.add_constrained_variable(model, MOI.ZeroOne())[1] for _ in allowed]
        _moi_linear!(model, [_moi_term(1, variable) for variable in selectors], 0, MOI.EqualTo(1.0))
        append!(terms, (_moi_term(-count, variable) for (count, variable) in zip(allowed, selectors)))
        _moi_linear!(model, terms, 0, MOI.EqualTo(0.0))
    end
    return nothing
end

function _xcsp_affine_literal_membership!(model, terms, operator, target, lower, upper, offset)
    members = sort!(unique([big(operand.value) - offset for operand in target.operands
        if lower <= big(operand.value) - offset <= upper]))
    if operator === :in
        _xcsp_affine_membership!(model, terms, members, lower:upper)
    else
        for value in members
            _moi_integer_comparison!(model, terms, "!=", value, lower, upper)
        end
    end
    return nothing
end

function _xcsp_greater_rank_witness!(model, a, b, ranks, span, bounds)
    a == b && return false
    low_a, high_a = bounds[a]
    low_b, high_b = bounds[b]
    low_a > high_b && return true
    high_a <= low_b && return false
    witness = MOI.add_constrained_variable(model, MOI.ZeroOne())[1]
    # Ranks are in 1:span. Selecting this coordinate forces rank(a) > rank(b).
    terms = [_moi_term(1, ranks[a]), _moi_term(-1, ranks[b]), _moi_term(-span, witness)]
    _moi_linear!(model, terms, 0, MOI.GreaterThan(Float64(1 - span)))
    return witness
end

function _xcsp_tuple_exception_witnesses!(model, row, exceptions, values, choices)
    witnesses = MOI.ScalarAffineTerm{Float64}[]
    for tuple in exceptions
        indicators = MOI.VariableIndex[]
        possible = true
        for (name, value) in zip(row, tuple)
            domain = values[name]
            i = findfirst(==(value), domain)
            if isnothing(i)
                possible = false
                break
            end
            length(domain) == 1 || push!(indicators, choices[name][i])
        end
        possible || continue
        isempty(indicators) && return nothing
        witness = MOI.add_constrained_variable(model, MOI.ZeroOne())[1]
        for indicator in unique!(indicators)
            _moi_linear!(model, [_moi_term(1, witness), _moi_term(-1, indicator)], 0, MOI.LessThan(0.0))
        end
        push!(witnesses, _moi_term(1, witness))
    end
    return witnesses
end

function _xcsp_distinct_tuple_pair!(model, left, right, exceptions, ranks, span, bounds)
    witnesses = copy(exceptions)
    for (a, b) in zip(left, right), (greater, smaller) in ((a, b), (b, a))
        witness = _xcsp_greater_rank_witness!(model, greater, smaller, ranks, span, bounds)
        witness === true && return nothing
        witness === false || push!(witnesses, _moi_term(1, witness))
    end
    _moi_linear!(model, witnesses, 0, MOI.GreaterThan(1.0))
    return nothing
end

function _xcsp_distinct_tuples!(model, rows, except, values, choices)
    names = sort!(unique!(reduce(vcat, rows)))
    ranks, span = _xcsp_order_ranks!(model, names, values, choices)
    bounds = Dict(name => extrema(values[name]) for name in names)
    exceptions = isnothing(except) ? () : except
    exempt = [_xcsp_tuple_exception_witnesses!(model, row, exceptions, values, choices) for row in rows]
    for i in eachindex(rows), j in i+1:length(rows)
        # If both rows are equal, either row alone determines whether they are exempt.
        (isnothing(exempt[i]) || isnothing(exempt[j])) && continue
        _xcsp_distinct_tuple_pair!(model, rows[i], rows[j], exempt[i], ranks, span, bounds)
    end
    return nothing
end

function _xcsp_distinct_values!(model, group, excluded, values, choices)
    buckets = Dict{XCSP3.DomainInteger,Tuple{Int,Vector{MOI.ScalarAffineTerm{Float64}}}}()
    for name in group
        domain = values[name]
        fixed = length(domain) == 1
        for (i, value) in pairs(domain)
            value in excluded && continue
            count, terms = get!(buckets, value) do
                (0, MOI.ScalarAffineTerm{Float64}[])
            end
            if fixed
                buckets[value] = (count + 1, terms)
            else
                push!(terms, _moi_term(1, choices[name][i]))
            end
        end
    end
    for value in sort!(collect(keys(buckets)))
        fixed, terms = buckets[value]
        fixed + length(terms) <= 1 && continue
        _moi_linear!(model, terms, fixed, MOI.LessThan(1.0))
    end
    return nothing
end

function _xcsp_convex_all_different!(model, list, values, choices, max_domain_values)
    names = unique(list)
    sum(name -> length(values[name]), names; init = 0) <= max_domain_values || return false
    alphabet = sort!(collect(Set{XCSP3.DomainInteger}(Iterators.flatten(values[name] for name in names))))
    width = length(list)
    starts = [alphabet[i] for i in 1:(length(alphabet) - width + 1)
        if big(alphabet[i + width - 1]) - alphabet[i] == width - 1]
    if isempty(starts)
        _moi_linear!(model, MOI.ScalarAffineTerm{Float64}[], 0, MOI.EqualTo(1.0))
        return true
    end
    ranks = Dict(value => rank for (rank, value) in enumerate(alphabet))
    selectors = MOI.VariableIndex[]
    if length(starts) > 1
        append!(selectors, (_xcsp_binary!(model) for _ in starts))
        _moi_linear!(model, [_moi_term(1, bit) for bit in selectors], 0, MOI.EqualTo(1.0))
    end
    start = _xcsp_rank_variable!(model, starts, selectors, ranks)
    for name in names
        rank = _xcsp_rank_variable!(model, values[name], choices[name], ranks)
        difference = [_moi_term(1, rank), _moi_term(-1, start)]
        _moi_linear!(model, difference, 0, MOI.Interval(0.0, Float64(width - 1)))
    end
    _xcsp_distinct_values!(model, list, (), values, choices)
    return true
end

function _xcsp_symmetric_all_different!(model, arguments, values, choices)
    (; list, start_index, restriction) = arguments
    channel = (; list, other = nothing, value = nothing, first_index = start_index, other_index = start_index)
    _xcsp_channel!(model, channel, values, choices)
    if restriction === :symmetric_irreflexive
        for (i, name) in enumerate(list)
            self = big(start_index) + i - 1
            domain = values[name]
            rank = searchsortedfirst(domain, self)
            rank <= length(domain) && domain[rank] == self || continue
            indicator = length(domain) == 1 ? nothing : choices[name][rank]
            _xcsp_successor_row!(model, MOI.EqualTo(0.0), ((indicator,), 1))
        end
    end
    return true
end

function _xcsp_affine_all_different!(model, constraint, values, choices, max_domain_values)
    constraint isa XCSP3.CoreConstraint && constraint.semantic === :all_different || return false
    arguments = constraint.arguments
    if hasproperty(arguments, :restriction)
        if arguments.restriction === :convex
            return _xcsp_convex_all_different!(model, arguments.list, values, choices, max_domain_values)
        end
        return _xcsp_symmetric_all_different!(model, arguments, values, choices)
    end
    if hasproperty(arguments, :lists)
        _xcsp_distinct_tuples!(model, arguments.lists, arguments.except, values, choices)
        return true
    elseif hasproperty(arguments, :collections)
        if arguments.kind === :list
            _xcsp_distinct_tuples!(model, arguments.collections, arguments.except, values, choices)
        else
            _xcsp_distinct_unordered_collections!(model, arguments, values, choices)
        end
        return true
    end
    hasproperty(arguments, :matrix) && !hasproperty(arguments, :expressions) || return false
    matrix = arguments.matrix
    groups = isnothing(matrix) ? (arguments.list,) : Iterators.flatten((matrix, XCSP3._comparison_columns(matrix)))
    excluded = isnothing(arguments.except) ? () : Set(arguments.except)
    for group in groups
        _xcsp_distinct_values!(model, group, excluded, values, choices)
    end
    return true
end

function _xcsp_equal_unless_exempt!(model, terms, fixed, exemptions, bound)
    if isempty(exemptions)
        _moi_linear!(model, terms, fixed, MOI.EqualTo(0.0))
    else
        upper = [terms; [_moi_term(-bound, term.variable) for term in exemptions]]
        lower = [terms; [_moi_term(bound, term.variable) for term in exemptions]]
        _moi_linear!(model, upper, fixed, MOI.LessThan(0.0))
        _moi_linear!(model, lower, fixed, MOI.GreaterThan(0.0))
    end
    return nothing
end

function _xcsp_equal_tuples!(model, rows, exceptions, values, choices)
    names = sort!(unique!(reduce(vcat, rows)))
    ranks, span = _xcsp_order_ranks!(model, names, values, choices)
    representative = [_xcsp_bounded_integer!(model, span) for _ in first(rows)]
    for row in rows
        exemptions = _xcsp_tuple_exception_witnesses!(model, row, exceptions, values, choices)
        isnothing(exemptions) && continue
        for (name, variable) in zip(row, representative)
            terms = [_moi_term(1, ranks[name]), _moi_term(-1, variable)]
            _xcsp_equal_unless_exempt!(model, terms, 0, exemptions, span)
        end
    end
    return nothing
end

function _xcsp_set_counts!(model, row, values, choices)
    return Dict(value => (Int(member === true), member === true ? MOI.ScalarAffineTerm{Float64}[] :
        [_moi_term(1, member)]) for (value, member) in _xcsp_set_memberships!(model, row, values, choices))
end

function _xcsp_collection_exception_counts(exception, kind)
    result = Dict{XCSP3.DomainInteger,Int}()
    for value in exception
        result[value] = kind === :set ? 1 : get(result, value, 0) + 1
    end
    return result
end

function _xcsp_collection_exception_witnesses!(model, counts, exceptions, bound)
    witnesses = MOI.ScalarAffineTerm{Float64}[]
    for exception in exceptions
        all(haskey(counts, value) for value in keys(exception)) || continue
        conditions = Tuple{Int,Vector{MOI.ScalarAffineTerm{Float64}}}[]
        possible = true
        for value in sort!(collect(keys(counts)))
            fixed, terms = counts[value]
            target = get(exception, value, 0)
            # These are nonnegative participation terms, possibly repeated in a multiset.
            maximum_count = fixed + sum(term -> term.coefficient, terms; init = 0.0)
            if !(fixed <= target <= maximum_count)
                possible = false
                break
            end
            isempty(terms) || push!(conditions, (fixed - target, terms))
        end
        possible || continue
        isempty(conditions) && return nothing
        witness = MOI.add_constrained_variable(model, MOI.ZeroOne())[1]
        for (fixed, terms) in conditions
            _moi_linear!(model, [terms; _moi_term(bound, witness)], fixed, MOI.LessThan(Float64(bound)))
            _moi_linear!(model, [terms; _moi_term(-bound, witness)], fixed, MOI.GreaterThan(-Float64(bound)))
        end
        push!(witnesses, _moi_term(1, witness))
    end
    return witnesses
end

function _xcsp_unordered_collection_counts!(model, arguments, values, choices)
    (; kind, collections, except) = arguments
    exceptions = isnothing(except) ? () : [_xcsp_collection_exception_counts(row, kind) for row in except]
    bound = kind === :set ? 1 : length(first(collections))
    counts = kind === :set ? [_xcsp_set_counts!(model, row, values, choices) for row in collections] :
        [_xcsp_multiplicity_differences(row, (), values, choices) for row in collections]
    exemptions = [_xcsp_collection_exception_witnesses!(model, row, exceptions, bound) for row in counts]
    return counts, exemptions, bound
end

function _xcsp_equal_unordered_collections!(model, arguments, values, choices)
    counts, exemptions, bound = _xcsp_unordered_collection_counts!(model, arguments, values, choices)
    alphabet = sort!(unique!(collect(Iterators.flatten(keys.(counts)))))
    representative = [_xcsp_bounded_integer!(model, bound) for _ in alphabet]
    absent = (0, MOI.ScalarAffineTerm{Float64}[])
    for (row, exempt) in zip(counts, exemptions)
        isnothing(exempt) && continue
        for (value, variable) in zip(alphabet, representative)
            fixed, terms = get(row, value, absent)
            _xcsp_equal_unless_exempt!(model, [terms; _moi_term(-1, variable)], fixed, exempt, bound)
        end
    end
    return nothing
end

function _xcsp_count_difference(left, right)
    fixed = first(left) - first(right)
    coefficients = Dict{MOI.VariableIndex,Float64}()
    for (terms, sign) in ((last(left), 1), (last(right), -1)), term in terms
        coefficients[term.variable] = get(coefficients, term.variable, 0.0) + sign * term.coefficient
    end
    terms = [_moi_term(coefficients[index], index)
        for index in sort!(collect(keys(coefficients)); by = index -> index.value)
        if !iszero(coefficients[index])]
    lower = fixed + sum(term -> min(0.0, term.coefficient), terms; init = 0.0)
    upper = fixed + sum(term -> max(0.0, term.coefficient), terms; init = 0.0)
    return (; fixed, terms, lower, upper)
end

function _xcsp_distinct_unordered_pair!(model, left, right, exemptions, multiset)
    witnesses = copy(exemptions)
    absent = (0, MOI.ScalarAffineTerm{Float64}[])
    alphabet = multiset ? collect(keys(left)) : collect(union(keys(left), keys(right)))
    for value in sort!(alphabet)
        difference = _xcsp_count_difference(get(left, value, absent), get(right, value, absent))
        # With equal total multiplicities, a difference has a positive coordinate.
        directions = multiset ? (1,) : (1, -1)
        for sign in directions
            lower, upper = sign == 1 ? (difference.lower, difference.upper) : (-difference.upper, -difference.lower)
            lower >= 1 && return nothing
            upper < 1 && continue
            witness = MOI.add_constrained_variable(model, MOI.ZeroOne())[1]
            terms = [_moi_term(sign * term.coefficient, term.variable) for term in difference.terms]
            push!(terms, _moi_term(lower - 1, witness))
            _moi_linear!(model, terms, sign * difference.fixed, MOI.GreaterThan(lower))
            push!(witnesses, _moi_term(1, witness))
        end
    end
    _moi_linear!(model, witnesses, 0, MOI.GreaterThan(1.0))
    return nothing
end

function _xcsp_distinct_unordered_collections!(model, arguments, values, choices)
    counts, exemptions, _ = _xcsp_unordered_collection_counts!(model, arguments, values, choices)
    multiset = arguments.kind === :mset
    for i in eachindex(counts), j in i+1:length(counts)
        (isnothing(exemptions[i]) || isnothing(exemptions[j])) && continue
        # An equal pair needs to match only one row's exception to be discarded.
        _xcsp_distinct_unordered_pair!(model, counts[i], counts[j], exemptions[i], multiset)
    end
    return nothing
end

function _xcsp_affine_all_equal!(model, constraint, values, choices)
    constraint isa XCSP3.CoreConstraint && constraint.semantic === :all_equal || return false
    arguments = constraint.arguments
    if hasproperty(arguments, :collections)
        if arguments.kind === :list
            exceptions = isnothing(arguments.except) ? () : arguments.except
            _xcsp_equal_tuples!(model, arguments.collections, exceptions, values, choices)
        else
            _xcsp_equal_unordered_collections!(model, arguments, values, choices)
        end
        return true
    end
    hasproperty(arguments, :list) && !hasproperty(arguments, :expressions) || return false
    rows = [[name] for name in unique(arguments.list)]
    exceptions = isnothing(arguments.except) ? () : [(value,) for value in arguments.except]
    _xcsp_equal_tuples!(model, rows, exceptions, values, choices)
    return true
end

function _xcsp_lex_pair!(model, left, right, variables, codes, strict)
    span = length(codes)
    prefix = nothing
    for (position, (a, b)) in enumerate(zip(left, right))
        terms = MOI.ScalarAffineTerm{Float64}[]
        fixed = 0
        if a != b
            for (operand, sign) in ((a, 1), (b, -1))
                if operand isa Integer
                    fixed += sign * codes[operand]
                else
                    push!(terms, _moi_term(sign, variables[operand]))
                end
            end
        end
        # A true prefix means no earlier position has decided the order.
        upper = copy(terms)
        if isnothing(prefix)
            prefix_constant = span
        else
            prefix_constant = 0
            push!(upper, _moi_term(span, prefix))
        end
        if position == length(left)
            _moi_linear!(model, upper, fixed + prefix_constant, MOI.LessThan(Float64(span - Int(strict))))
            return nothing
        end
        next_prefix = MOI.add_constrained_variable(model, MOI.ZeroOne())[1]
        if !isnothing(prefix)
            _moi_linear!(model, [_moi_term(1, next_prefix), _moi_term(-1, prefix)], 0, MOI.LessThan(0.0))
        end
        # An active position either breaks the tie strictly or carries equality forward.
        push!(upper, _moi_term(-1, next_prefix))
        _moi_linear!(model, upper, fixed + prefix_constant, MOI.LessThan(Float64(span - 1)))
        push!(terms, _moi_term(1 - span, next_prefix))
        _moi_linear!(model, terms, fixed, MOI.GreaterThan(Float64(1 - span)))
        prefix = next_prefix
    end
    return nothing
end

function _xcsp_lex_collections!(model, arguments, values, choices)
    matrix = hasproperty(arguments, :matrix)
    rows = matrix ? arguments.matrix : arguments.lists
    names = Set{String}()
    literals = Set{XCSP3.DomainInteger}()
    for row in rows, operand in row
        operand isa Integer ? push!(literals, operand) : push!(names, operand)
    end
    variables, _, codes = _xcsp_order_ranks!(model, sort!(collect(names)), values, choices; literals)
    strict = arguments.operator in (:lt, :gt)
    descending = arguments.operator in (:gt, :ge)
    columns = matrix ? collect(XCSP3._comparison_columns(rows)) : ()
    for chain in (rows, columns), (left, right) in zip(chain, Iterators.drop(chain, 1))
        a, b = descending ? (right, left) : (left, right)
        _xcsp_lex_pair!(model, a, b, variables, codes, strict)
    end
    return nothing
end

function _xcsp_bounded_integer!(model, upper)
    variable = MOI.add_constrained_variable(model, MOI.Integer())[1]
    MOI.add_constraint(model, variable, MOI.Interval(0.0, Float64(upper)))
    return variable
end

const _XCSP_ORDERED_RADIX = 256

function _xcsp_ordered_digits!(model, groups, rhs, width)
    radix = _XCSP_ORDERED_RADIX
    carry = nothing
    # Sum the nonnegative offsets and a nonnegative slack one digit at a time.
    # Closing the most significant digit without a carry rules out overflow.
    while width > 0
        terms = MOI.ScalarAffineTerm{Float64}[]
        for (indicators, offsets) in groups, i in eachindex(indicators)
            offsets[i], digit = divrem(offsets[i], radix)
            iszero(digit) || push!(terms, _moi_term(digit, indicators[i]))
        end
        push!(terms, _moi_term(1, _xcsp_bounded_integer!(model, radix - 1)))
        isnothing(carry) || push!(terms, _moi_term(1, carry))
        width = div(width, radix)
        if width > 0
            carry = _xcsp_bounded_integer!(model, length(groups))
            push!(terms, _moi_term(-radix, carry))
        end
        rhs, digit = divrem(rhs, radix)
        _moi_linear!(model, terms, 0, MOI.EqualTo(Float64(digit)))
    end
    return nothing
end

function _xcsp_ordered_scalar_pair!(model, left, right, length_operand, operator, values, choices)
    sign = operator in (:lt, :le) ? 1 : -1
    rhs = big(operator in (:lt, :gt) ? -1 : 0)
    weights = Dict{String,Int}()
    for (operand, coefficient) in ((left, sign), (length_operand, sign), (right, -sign))
        if operand isa Integer
            rhs -= coefficient * big(operand)
        else
            weights[operand] = get(weights, operand, 0) + coefficient
        end
    end
    groups = Tuple{Vector{MOI.VariableIndex},Vector{BigInt}}[]
    width = big(0)
    for name in sort!(collect(keys(weights)))
        coefficient = weights[name]
        iszero(coefficient) && continue
        domain = values[name]
        low, high = extrema(domain)
        origin = coefficient * big(coefficient > 0 ? low : high)
        rhs -= origin
        if length(domain) > 1
            offsets = [coefficient * big(value) - origin for value in domain]
            push!(groups, (choices[name], offsets))
            width += abs(coefficient) * (big(high) - low)
        end
    end
    if rhs < 0
        _moi_linear!(model, MOI.ScalarAffineTerm{Float64}[], 0, MOI.EqualTo(1.0))
    elseif rhs < width
        if width < _XCSP_ORDERED_RADIX
            terms = [_moi_term(offset, indicator) for (indicators, offsets) in groups
                for (indicator, offset) in zip(indicators, offsets) if !iszero(offset)]
            _moi_linear!(model, terms, 0, MOI.LessThan(Float64(rhs)))
        else
            _xcsp_ordered_digits!(model, groups, rhs, width)
        end
    end
    return nothing
end

function _xcsp_ordered_scalars!(model, arguments, values, choices)
    (; list, lengths, operator) = arguments
    for i in 1:(length(list) - 1)
        length_operand = isnothing(lengths) ? 0 : lengths[i]
        _xcsp_ordered_scalar_pair!(model, list[i], list[i+1], length_operand, operator, values, choices)
    end
    return nothing
end

function _xcsp_multiplicity_differences(left, right, values, choices)
    weights = Dict{String,Int}()
    for (row, sign) in ((left, 1), (right, -1)), name in row
        weights[name] = get(weights, name, 0) + sign
    end
    differences = Dict{XCSP3.DomainInteger,Tuple{Int,Vector{MOI.ScalarAffineTerm{Float64}}}}()
    for name in sort!(collect(keys(weights)))
        domain = values[name]
        weight = weights[name]
        iszero(weight) && continue
        if length(domain) == 1
            value = only(domain)
            fixed, terms = get!(differences, value) do
                (0, MOI.ScalarAffineTerm{Float64}[])
            end
            differences[value] = (fixed + weight, terms)
        else
            for (value, indicator) in zip(domain, choices[name])
                _, terms = get!(differences, value) do
                    (0, MOI.ScalarAffineTerm{Float64}[])
                end
                push!(terms, _moi_term(weight, indicator))
            end
        end
    end
    return differences
end
