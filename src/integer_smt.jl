const _AFFINE_INTEGER_COST = _POLYNOMIAL_COST
const _AFFINE_BOOLEAN_OPERATORS = (and = "and", or = "or", not = "not", xor = "xor",
    iff = "=", imp = "=>", if_then = "=>", if_then_else = "ite")

_smt_integer(value::Integer) = value < 0 ? "(- $(abs(big(value))))" : string(value)
_smt_integer_absolute(value) =
    "(let ((absolute_value $value)) (ite (< absolute_value 0) (- absolute_value) absolute_value))"

_smt_integer_affine(expression, slots, symbols) = _smt_integer_affine(_affine_real(expression, slots), symbols)

function _smt_integer_affine(affine::_RealAffine, symbols)
    terms = String[]
    for (column, coefficient) in sort!(collect(affine.terms); by = first)
        weight = _smt_integer(BigInt(coefficient))
        push!(terms, coefficient == 1 ? symbols[column] : "(* $weight $(symbols[column]))")
    end
    if isempty(terms) || !iszero(affine.constant)
        push!(terms, _smt_integer(BigInt(affine.constant)))
    end
    return length(terms) == 1 ? only(terms) : _polynomial_application("+", terms)
end

_smt_integer_affine_shape(expression) = true
_smt_integer_affine_shape(expression::_RealCall) =
    expression.operator in (:add, :sub, :neg, :mul) && all(_smt_integer_affine_shape, expression.arguments)

_smt_integer_boolean_call(operator) =
    operator in keys(_REAL_OPPOSITE) || operator === :in || haskey(_AFFINE_BOOLEAN_OPERATORS, operator)

function _smt_integer_predicate(expression::_RealCall, scalar, domains, check_time)
    check_time()
    operator, operands = expression.operator, expression.arguments
    if operator in keys(_REAL_OPPOSITE)
        return _polynomial_compare(operator, scalar.(operands))
    elseif operator === :in
        value, members = operands
        members isa _RealCall && members.operator === :set ||
            throw(ArgumentError("affine integer membership requires an integer set"))
        return _smt_integer_set(scalar(value), (scalar(member) for member in members.arguments))
    end
    boolean = operator === :if ? "ite" : get(_AFFINE_BOOLEAN_OPERATORS, operator, nothing)
    isnothing(boolean) && throw(ArgumentError("unsupported XCSP3 affine integer predicate $operator"))
    return _polynomial_application(boolean,
        [_smt_integer_predicate(operand, scalar, domains, check_time) for operand in operands])
end

function _smt_integer_predicate(value::_RealNumber, _, _, _)
    value in (0, 1) || throw(ArgumentError("XCSP3 operator requires a 0/1 operand"))
    return isone(value) ? "true" : "false"
end

function _smt_integer_predicate(name::String, scalar, domains, _)
    all(_smt_integer_intervals(domains[name])) do (lower, upper)
        !isnothing(lower) && !isnothing(upper) && 0 <= lower <= upper <= 1
    end || throw(ArgumentError("XCSP3 Boolean variable $name requires a domain contained in 0..1"))
    return "(= $(scalar(name)) 1)"
end

function _smt_integer_affine_or_nothing(expression, slots)
    _smt_integer_affine_shape(expression) || return nothing
    try
        return _affine_real(expression, slots)
    catch error
        error isa _NonAffineReal || rethrow()
        return nothing
    end
end

function _smt_integer_product(operands, slots, nonlinear, render)
    factor = big(1)
    varying = String[]
    for operand in operands
        affine = _smt_integer_affine_or_nothing(operand, slots)
        if !isnothing(affine) && isempty(affine.terms)
            factor *= BigInt(affine.constant)
        else
            push!(varying, render(operand))
        end
    end
    nonlinear[] |= length(varying) > 1
    if isempty(varying) || !isone(factor)
        pushfirst!(varying, _smt_integer(factor))
    end
    return length(varying) == 1 ? only(varying) : _polynomial_application("*", varying)
end

function _smt_integer_power(operator, operands, slots, domains, nonlinear, render)
    value = render(first(operands))
    exponent = 2
    if operator === :pow
        power = last(operands)
        affine = _smt_integer_affine_or_nothing(power, slots)
        isnothing(affine) && throw(ArgumentError("XCSP3 integer SMT powers require an affine exponent"))
        lower, upper = _smt_integer_affine_bounds(affine, _smt_integer_referenced_domains(power, slots, domains))
        !isnothing(lower) && !isnothing(upper) && 0 <= lower <= upper <= typemax(Int32) ||
            throw(ArgumentError("XCSP3 integer SMT powers require a proven nonnegative 32-bit exponent range"))
        exponent = Int(upper)
        if lower != upper
            nonlinear[] |= exponent > 1
            return _smt_integer_variable_power(value, render(power), exponent)
        end
    end
    nonlinear[] |= exponent > 1
    return iszero(exponent) ? "1" : _polynomial_power(value, exponent)
end

function _smt_integer_variable_power(value, exponent, upper)
    width = ndigits(upper; base = 2)
    factors = map(1:width) do i
        bit = i == 1 ? "power_exponent" : "(div power_exponent $(1 << (i - 1)))"
        "(ite (= (mod $bit 2) 1) power_$i 1)"
    end
    body = length(factors) == 1 ? only(factors) : _polynomial_application("*", factors)
    for i in width:-1:2
        body = "(let ((power_$i (* power_$(i - 1) power_$(i - 1)))) $body)"
    end
    return "(let ((power_exponent $exponent) (power_1 $value)) $body)"
end

function _smt_integer_referenced_domains(expression, slots, domains)
    names = _polynomial_references!(Set{String}(), expression)
    return Dict(slots[name] => domains[name] for name in names)
end

function _smt_integer_nonzero(affine, domains)
    if length(affine.terms) == 1
        slot, coefficient = only(affine.terms)
        root = -affine.constant / coefficient
        isinteger(root) || return true
        return !any(_smt_integer_intervals(domains[slot])) do (lower, upper)
            (isnothing(lower) || lower <= root) && (isnothing(upper) || root <= upper)
        end
    end
    lower, upper = _smt_integer_affine_bounds(affine, domains)
    return (!isnothing(lower) && lower > 0) || (!isnothing(upper) && upper < 0)
end

function _smt_integer_affine_bounds(affine, domains)
    lower = upper = affine.constant
    for (slot, coefficient) in affine.terms
        lo, hi = _integer_hull(domains[slot])
        minimum, maximum = coefficient > 0 ? (lo, hi) : (hi, lo)
        lower = isnothing(lower) || isnothing(minimum) ? nothing : lower + coefficient * minimum
        upper = isnothing(upper) || isnothing(maximum) ? nothing : upper + coefficient * maximum
    end
    return lower, upper
end

function _smt_signed_remainder(positive_divisor)
    return "(ite (< dividend 0) (- (mod (- dividend) $positive_divisor)) (mod dividend $positive_divisor))"
end

function _smt_integer_division(operator, operands, slots, domains, nonlinear, render)
    numerator, divisor = operands
    _smt_integer_affine_shape(divisor) || throw(ArgumentError("XCSP3 integer division requires an affine divisor"))
    affine = _affine_real(divisor, slots)
    dividend = render(numerator)
    if !isempty(affine.terms)
        divisor_domains = _smt_integer_referenced_domains(divisor, slots, domains)
        _smt_integer_nonzero(affine, divisor_domains) ||
            throw(ArgumentError("XCSP3 integer division requires domains that certify a nonzero divisor"))
        nonlinear[] = true
        bound = _smt_integer_absolute("divisor")
        magnitude = "(div $(_smt_integer_absolute("dividend")) $bound)"
        quotient = "(ite (xor (< dividend 0) (< divisor 0)) (- $magnitude) $magnitude)"
        result = operator === :div ? quotient : _smt_signed_remainder(bound)
        return "(let ((dividend $dividend) (divisor $(render(divisor)))) $result)"
    end
    iszero(affine.constant) && throw(ArgumentError("XCSP3 integer division requires a nonzero divisor"))
    divisor = BigInt(affine.constant)
    positive_divisor = _smt_integer(abs(divisor))
    absolute = "(ite (< dividend 0) (- dividend) dividend)"
    magnitude = "(div $absolute $positive_divisor)"
    compare_sign = divisor > 0 ? "<" : ">"
    quotient = "(ite ($compare_sign dividend 0) (- $magnitude) $magnitude)"
    result = operator === :div ? quotient : "(- dividend (* $(_smt_integer(divisor)) $quotient))"
    return "(let ((dividend $dividend)) $result)"
end

function _smt_integer_term(expression, slots, symbols, domains, nonlinear, check_time)
    check_time()
    affine = _smt_integer_affine_or_nothing(expression, slots)
    isnothing(affine) || return _smt_integer_affine(affine, symbols)
    operator, operands = expression.operator, expression.arguments
    render(operand) = _smt_integer_term(operand, slots, symbols, domains, nonlinear, check_time)
    predicate(operand) = _smt_integer_predicate(operand, render, domains, check_time)
    if operator === :if
        condition, positive, negative = operands
        return "(ite $(predicate(condition)) $(render(positive)) $(render(negative)))"
    elseif _smt_integer_boolean_call(operator)
        return "(ite $(predicate(expression)) 1 0)"
    elseif operator in (:abs, :dist)
        value = operator === :abs ? render(only(operands)) : _polynomial_application("-", render.(operands))
        return _smt_integer_absolute(value)
    elseif operator in (:min, :max)
        return _smt_integer_extremum_value(print, render.(operands), operator === :min, check_time)
    elseif operator in (:add, :sub, :neg)
        return _polynomial_application(operator === :add ? "+" : "-", render.(operands))
    elseif operator === :mul
        return _smt_integer_product(operands, slots, nonlinear, render)
    elseif operator in (:pow, :sqr)
        return _smt_integer_power(operator, operands, slots, domains, nonlinear, render)
    elseif operator in (:div, :mod)
        return _smt_integer_division(operator, operands, slots, domains, nonlinear, render)
    end
    throw(ArgumentError("unsupported XCSP3 integer SMT operator $operator"))
end

function _smt_integer_interval(symbol, lower, upper)
    limits = String[]
    isnothing(lower) || push!(limits, "(<= $(_smt_integer(lower)) $symbol)")
    isnothing(upper) || push!(limits, "(<= $symbol $(_smt_integer(upper)))")
    return _polynomial_connective("and", limits)
end

_smt_integer_intervals(domain::Domain) = (_domain_bounds(part) for part in domain)
_smt_integer_intervals(domain::_UnboundedSolutionDomain) = domain.intervals
_smt_integer_set(symbol, members) =
    _polynomial_connective("or", ["(= $symbol $member)" for member in members])
_smt_integer_polarity(predicate, positive) = positive ? predicate : "(not $predicate)"
_smt_integer_total(terms) =
    isempty(terms) ? "0" : length(terms) == 1 ? only(terms) : _polynomial_application("+", terms)

_smt_table_cell(::Nothing, symbol, columns) = "true"
_smt_table_cell(cell::Integer, symbol, columns) = "(= $symbol $(_smt_integer(cell)))"
_smt_table_cell(cell::Tuple, symbol, columns) = _smt_integer_interval(symbol, cell...)
_smt_table_cell(cell::AbstractVector, symbol, columns) = _smt_integer_set(symbol, (_smt_integer(value) for value in cell))

function _smt_table_cell(cell::_HybridMembership, symbol, columns)
    return _smt_integer_polarity(_smt_table_cell(cell.set, symbol, columns), !cell.complement)
end

function _smt_table_cell(cell::_HybridRelation, symbol, columns)
    offset = _smt_integer(cell.offset)
    if iszero(cell.reference)
        right = offset
    else
        left = columns[cell.reference]
        other = cell.second_reference
        right = if !iszero(other)
            operation = other > 0 ? "+" : "-"
            "($operation $left $(columns[abs(other)]))"
        elseif !iszero(cell.offset)
            "(+ $left $offset)"
        else
            left
        end
    end
    return _polynomial_compare(cell.operator, [symbol, right])
end

function _smt_integer_table(arguments, scalar)
    columns = scalar.(arguments.list)
    alternatives = if length(columns) == 1 && !hasproperty(arguments, :hybrid)
        [_smt_table_cell(entry, only(columns), columns) for entry in arguments.entries]
    else
        [_polynomial_connective("and", [_smt_table_cell(cell, symbol, columns) for (cell, symbol) in zip(row, columns)])
            for row in arguments.entries]
    end
    return _smt_integer_polarity(_polynomial_connective("or", alternatives), arguments.positive)
end

function _smt_integer_condition(symbol, condition, scalar)
    (; operator, target) = condition
    if operator in (:in, :notin)
        inside = if target isa Tuple
            _smt_integer_interval(symbol, target...)
        else
            _smt_integer_set(symbol, (scalar(value) for value in target.operands))
        end
        return _smt_integer_polarity(inside, operator === :in)
    end
    return _polynomial_compare(operator, [symbol, scalar(target)])
end

function _smt_integer_weighted_terms(terms, coefficients)
    operands = _integer_affine_operand.(terms)
    if !isnothing(coefficients)
        operands = [_RealCall(:mul, [operand, _integer_affine_operand(coefficient)])
            for (operand, coefficient) in zip(operands, coefficients)]
    end
    return operands
end

function _smt_integer_sum(terms, coefficients, render)
    operands = _smt_integer_weighted_terms(terms, coefficients)
    return render(length(operands) == 1 ? only(operands) : _RealCall(:add, operands))
end

function _smt_integer_distinct_or_equal(values, except, equal)
    operator = equal ? "=" : "distinct"
    isempty(except) && return length(values) < 2 ? "true" : _polynomial_application(operator, values)
    exceptions = [_smt_integer_set(value, except) for value in values]
    return _polynomial_connective("and", ["(or $(exceptions[i]) $(exceptions[j]) ($operator $(values[i]) $(values[j])))"
        for i in eachindex(values) for j in (i+1):length(values)])
end

function _smt_integer_tuple_distinct(rows, exceptions)
    equal(left, right) = _polynomial_connective("and", ["(= $a $b)" for (a, b) in zip(left, right)])
    excluded = [_polynomial_connective("or", [equal(row, exception) for exception in exceptions]) for row in rows]
    return _polynomial_connective("and", ["(or $(excluded[i]) $(excluded[j]) (not $(equal(rows[i], rows[j]))))"
        for i in eachindex(rows) for j in (i+1):length(rows)])
end

function _smt_integer_lex(operator, left, right)
    minimize = operator in (:le, :lt)
    predicate = operator in (:le, :ge) ? "true" : "false"
    for (a, b) in Iterators.reverse(zip(left, right))
        strict = _smt_integer_better(minimize, a, b)
        predicate = "(or $strict (and (= $a $b) $predicate))"
    end
    return predicate
end

_smt_integer_subset(left, right) =
    _polynomial_connective("and", [_smt_integer_set(value, right) for value in left])

function _smt_integer_collection_equal(kind, left, right, check_time)
    check_time()
    if kind === :list
        return _polynomial_connective("and", ["(= $a $b)" for (a, b) in zip(left, right)])
    elseif kind === :set
        return "(and $(_smt_integer_subset(left, right)) $(_smt_integer_subset(right, left)))"
    end
    # Multiset rows have equal width, so matching every left multiplicity is sufficient.
    return _polynomial_connective("and",
        ["(= $(_smt_integer_count(left, (value,), check_time)) $(_smt_integer_count(right, (value,), check_time)))"
            for value in unique(left)])
end

function _smt_integer_collection_distance(kind, left, right, check_time)
    if kind === :list
        return _smt_integer_total(["(ite (= $a $b) 0 1)" for (a, b) in zip(left, right)])
    elseif kind === :set
        differences = String[]
        for a in left, b in right
            check_time()
            push!(differences, _smt_integer_absolute("(- $a $b)"))
        end
        return _smt_integer_extremum_value(print, differences, true, check_time)
    end
    candidates = unique([left; right])
    terms = map(eachindex(candidates)) do i
        value = candidates[i]
        seen = _smt_integer_set(value, @view(candidates[1:i-1]))
        balance = "(- $(_smt_integer_count(left, (value,), check_time)) $(_smt_integer_count(right, (value,), check_time)))"
        "(ite $seen 0 $(_smt_integer_absolute(balance)))"
    end
    return _smt_integer_total(terms)
end

function _smt_integer_collection_order(kind, operator, left, right, check_time)
    strict = operator in (:subset, :supset)
    if kind === :mset
        return strict ? "false" : _smt_integer_collection_equal(kind, left, right, check_time)
    end
    operator in (:supseq, :supset) && ((left, right) = (right, left))
    forward = _smt_integer_subset(left, right)
    return strict ? "(and $forward (not $(_smt_integer_subset(right, left))))" : forward
end

function _smt_integer_collection_incomparable(kind, left, right, check_time)
    if kind === :list
        lower = _polynomial_connective("or", ["(< $a $b)" for (a, b) in zip(left, right)])
        higher = _polynomial_connective("or", ["(> $a $b)" for (a, b) in zip(left, right)])
        return "(and $lower $higher)"
    elseif kind === :set
        return "(and (not $(_smt_integer_subset(left, right))) (not $(_smt_integer_subset(right, left))))"
    end
    return "(not $(_smt_integer_collection_equal(kind, left, right, check_time)))"
end

function _smt_integer_collection_exclusions(kind, rows, exceptions, scalar, check_time)
    exceptions = [scalar.(row) for row in something(exceptions, ())]
    return [_polynomial_connective("or", [_smt_integer_collection_equal(kind, row, exception, check_time)
        for exception in exceptions]) for row in rows]
end

function _smt_integer_lifted_comparison(semantic, arguments, scalar, check_time)
    kind = arguments.kind
    rows = [scalar.(row) for row in (semantic === :all_incomparable ? arguments.lists : arguments.collections)]
    if semantic === :ordered
        return _polynomial_connective("and", [_smt_integer_collection_order(kind, arguments.operator, a, b, check_time)
            for (a, b) in zip(rows, Iterators.drop(rows, 1))])
    end
    excluded = _smt_integer_collection_exclusions(kind, rows, get(arguments, :except, nothing), scalar, check_time)
    rules = String[]
    for i in eachindex(rows), j in i+1:length(rows)
        check_time()
        left, right = rows[i], rows[j]
        rule = if semantic === :all_distant
            distance = _smt_integer_collection_distance(kind, left, right, check_time)
            _smt_integer_condition(distance, arguments.condition, scalar)
        elseif semantic === :all_incomparable
            _smt_integer_collection_incomparable(kind, left, right, check_time)
        else
            equal = _smt_integer_collection_equal(kind, left, right, check_time)
            predicate = _smt_integer_polarity(equal, semantic === :all_equal)
            "(or $(excluded[i]) $(excluded[j]) $predicate)"
        end
        push!(rules, rule)
    end
    return _polynomial_connective("and", rules)
end

function _smt_integer_restricted_distinct(arguments, scalar, check_time)
    values = scalar.(arguments.list)
    if arguments.restriction === :convex
        lower = _smt_integer_extremum_value(print, values, true, check_time)
        upper = _smt_integer_extremum_value(print, values, false, check_time)
        distinct = _smt_integer_distinct_or_equal(values, (), false)
        return "(and $distinct (= (- $upper $lower) $(length(values)-1)))"
    end
    start = big(arguments.start_index)
    labels = _smt_integer.(start:start+length(values)-1)
    rules = [_smt_integer_interval(value, start, start+length(values)-1) for value in values]
    irreflexive = arguments.restriction === :symmetric_irreflexive
    for i in eachindex(values), j in eachindex(values)
        check_time()
        i == j && !irreflexive && continue
        assigned = "(= $(values[i]) $(labels[j]))"
        rule = i == j ? "(not $assigned)" : "(=> $assigned (= $(values[j]) $(labels[i])))"
        push!(rules, rule)
    end
    return _polynomial_connective("and", rules)
end

function _smt_integer_comparison(semantic, arguments, scalar, check_time)
    if hasproperty(arguments, :collections) || semantic === :all_incomparable
        return _smt_integer_lifted_comparison(semantic, arguments, scalar, check_time)
    elseif hasproperty(arguments, :restriction)
        return _smt_integer_restricted_distinct(arguments, scalar, check_time)
    end
    matrix = get(arguments, :matrix, nothing)
    if semantic in (:all_different, :all_equal)
        exceptions = something(arguments.except, ())
        if !isnothing(matrix)
            rows = [scalar.(row) for row in matrix]
            excluded = map(scalar, exceptions)
            predicate(row) = _smt_integer_distinct_or_equal(row, excluded, false)
            return _polynomial_connective("and", [map(predicate, rows); map(predicate, _comparison_columns(rows))])
        elseif hasproperty(arguments, :lists)
            return _smt_integer_tuple_distinct([scalar.(row) for row in arguments.lists],
                [map(scalar, exception) for exception in exceptions])
        end
        entries = hasproperty(arguments, :expressions) ? arguments.expressions : arguments.list
        return _smt_integer_distinct_or_equal(scalar.(entries), map(scalar, exceptions), semantic === :all_equal)
    elseif semantic === :all_distant
        values = map(arguments.list) do operand
            check_time()
            scalar(operand)
        end
        rules = String[]
        condition = _smt_integer_condition("xcsp3_distance", arguments.condition, scalar)
        for i in eachindex(values), j in i+1:length(values)
            check_time()
            delta = "(- $(values[i]) $(values[j]))"
            distance = "(let ((delta $delta)) (ite (>= delta 0) delta (- delta)))"
            push!(rules, "(let ((xcsp3_distance $distance)) $condition)")
        end
        return _polynomial_connective("and", rules)
    elseif !isnothing(matrix) || hasproperty(arguments, :lists)
        rows = [scalar.(row) for row in something(matrix, get(arguments, :lists, nothing))]
        adjacent(values) = [_smt_integer_lex(arguments.operator, a, b)
            for (a, b) in zip(values, Iterators.drop(values, 1))]
        comparisons = adjacent(rows)
        isnothing(matrix) || append!(comparisons, adjacent(collect(_comparison_columns(rows))))
        return _polynomial_connective("and", comparisons)
    end
    values = scalar.(arguments.list)
    ends = isnothing(arguments.lengths) ? values :
        ["(+ $value $(scalar(length)))" for (value, length) in zip(values, arguments.lengths)]
    return _polynomial_connective("and", [_polynomial_compare(arguments.operator, [end_value, following])
        for (end_value, following) in zip(ends, Iterators.drop(values, 1))])
end

function _smt_integer_count(assigned, tracked, check_time)
    terms = map(assigned) do value
        check_time()
        "(ite $(_smt_integer_set(value, tracked)) 1 0)"
    end
    return _smt_integer_total(terms)
end

function _smt_integer_nvalues(assigned, excluded, increasing, check_time)
    terms = String[]
    for (index, value) in enumerate(assigned)
        check_time()
        first_candidate = increasing ? max(1, index - 1) : 1
        first_occurrence = "(not $(_smt_integer_set(value, @view assigned[first_candidate:index-1])))"
        counted = isempty(excluded) ? first_occurrence :
            "(and $first_occurrence (not $(_smt_integer_set(value, excluded))))"
        push!(terms, "(ite $counted 1 0)")
    end
    return _smt_integer_total(terms)
end

function _smt_integer_cardinality(assigned, arguments, scalar, check_time)
    tracked = map(scalar, arguments.values)
    conditions = String[]
    if all(_is_scalar_reference, arguments.values) && all(_is_scalar_reference, arguments.occurs)
        push!(conditions, _smt_integer_distinct_or_equal(tracked, (), false))
    end
    for (value, occurrence) in zip(tracked, arguments.occurs)
        check_time()
        count = _smt_integer_count(assigned, (value,), check_time)
        rule = occurrence isa Tuple ? _smt_integer_interval(count, occurrence...) :
            "(= $count $(scalar(occurrence)))"
        push!(conditions, rule)
    end
    if arguments.closed
        for value in assigned
            check_time()
            push!(conditions, _smt_integer_set(value, tracked))
        end
    end
    return _polynomial_connective("and", conditions)
end

function _smt_integer_counting(semantic, arguments, scalar, check_time)
    if hasproperty(arguments, :collections)
        (; kind, collections, except, condition) = arguments
        rows = [scalar.(row) for row in collections]
        excluded = _smt_integer_collection_exclusions(kind, rows, except, scalar, check_time)
        first_occurrences = map(eachindex(rows)) do i
            matches = [excluded[i]; [_smt_integer_collection_equal(kind, rows[i], rows[j], check_time)
                for j in 1:i-1]]
            "(ite $(_polynomial_connective("or", matches)) 0 1)"
        end
        return _smt_integer_condition(_smt_integer_total(first_occurrences), condition, scalar)
    end
    if semantic === :cardinality && hasproperty(arguments, :matrix)
        return _polynomial_connective("and", [
            _smt_integer_cardinality(scalar.(scope), (; arguments.values, occurs, closed = false), scalar, check_time)
            for (scope, occurs) in _cardinality_matrix_lines(arguments)])
    end
    assigned = scalar.(arguments.list)
    increasing = get(arguments, :increasing, false)
    predicate = if semantic === :cardinality
        _smt_integer_cardinality(assigned, arguments, scalar, check_time)
    else
        total = semantic === :count ? _smt_integer_count(assigned, map(scalar, arguments.values), check_time) :
            _smt_integer_nvalues(assigned, map(scalar, something(arguments.except, ())), increasing, check_time)
        _smt_integer_condition(total, arguments.condition, scalar)
    end
    increasing || return predicate
    order = ["(<= $left $right)" for (left, right) in zip(assigned, Iterators.drop(assigned, 1))]
    return _polynomial_connective("and", [order; predicate])
end

function _smt_integer_no_overlap(arguments, scalar, check_time)
    coordinates(value) = value isa Tuple ? map(scalar, value) : (scalar(value),)
    starts = coordinates.(arguments.origins)
    widths = coordinates.(arguments.lengths)
    rules = ["(<= 0 $width)" for sides in widths for width in sides]
    zero_widths = [_polynomial_connective("or", ["(= $width 0)" for width in sides]) for sides in widths]
    for i in eachindex(starts), j in 1:i-1
        check_time()
        alternatives = String[]
        if arguments.zero_ignored
            append!(alternatives, (zero_widths[i], zero_widths[j]))
        end
        for (a, width_a, b, width_b) in zip(starts[i], widths[i], starts[j], widths[j])
            push!(alternatives, "(<= (+ $a $width_a) $b)", "(<= (+ $b $width_b) $a)")
        end
        push!(rules, _polynomial_connective("or", alternatives))
    end
    return _polynomial_connective("and", rules)
end

function _smt_integer_cumulative_profile!(rules, lower, stops, heights, selected, condition, scalar, check_time)
    single_resource = isnothing(selected)
    single_resource && push!(rules, _smt_integer_condition("0", condition, scalar))
    # Loads can only change at a clipped start or a stop. Evaluating additional
    # times from empty jobs or other resources preserves the same conditions.
    for time in Iterators.flatten((lower, stops))
        check_time()
        active = String[]
        for (index, (start, stop)) in enumerate(zip(lower, stops))
            check_time()
            interval = "(and (<= $start $time) (< $time $stop))"
            push!(active, single_resource ? interval : "(and $(selected[index]) $interval)")
        end
        load = _smt_integer_total(["(ite $job $height 0)" for (job, height) in zip(active, heights)])
        valid = _smt_integer_condition(load, condition, scalar)
        push!(rules, single_resource ? valid : "(=> $(_polynomial_connective("or", active)) $valid)")
    end
    return rules
end

function _smt_integer_cumulative(arguments, scalar, check_time)
    origins = map(scalar, arguments.origins)
    lengths = map(scalar, arguments.lengths)
    heights = map(scalar, arguments.heights)
    # Optional axes are extracted once and narrowed explicitly; every loop below
    # walks concrete vectors, so no generator or broadcast ever sees a `nothing` axis.
    length(origins) == length(lengths) == length(heights) ||
        throw(DimensionMismatch("XCSP3 cumulative requires one length and one height per origin"))
    lower = ["(ite (<= 0 $origin) $origin 0)" for origin in origins]
    stops = String[]
    sizehint!(stops, length(origins))
    for index in eachindex(origins)
        push!(stops, "(+ $(origins[index]) $(lengths[index]))")
    end
    rules = ["(<= 0 $length)" for length in lengths]
    ends = get(arguments, :ends, nothing)
    if !isnothing(ends)
        length(ends) == length(stops) ||
            throw(DimensionMismatch("XCSP3 cumulative requires one named end per task"))
        for index in eachindex(stops)
            push!(rules, "(= $(stops[index]) $(scalar(ends[index])))")
        end
    elseif hasproperty(arguments, :ends)
        throw(ArgumentError("XCSP3 cumulative ends must be a list of task ends"))
    end
    machines = get(arguments, :machines, nothing)
    if !isnothing(machines)
        conditions = get(arguments, :conditions, nothing)
        isnothing(conditions) &&
            throw(ArgumentError("XCSP3 cumulative requires one condition per indexed resource"))
        isempty(conditions) &&
            throw(ArgumentError("XCSP3 cumulative requires at least one indexed resource condition"))
        start_index = get(arguments, :start_index, 0)
        symbols = scalar.(machines)
        indices = [big(start_index) + i - 1 for i in eachindex(conditions)]
        for symbol in symbols
            push!(rules, _smt_integer_interval(symbol, first(indices), last(indices)))
        end
        for position in eachindex(indices)
            selected = ["(= $symbol $(_smt_integer(indices[position])))" for symbol in symbols]
            _smt_integer_cumulative_profile!(rules, lower, stops, heights, selected,
                conditions[position], scalar, check_time)
        end
    elseif hasproperty(arguments, :machines)
        throw(ArgumentError("XCSP3 cumulative machines must be a list of machine variables"))
    else
        condition = get(arguments, :condition, nothing)
        isnothing(condition) &&
            throw(ArgumentError("XCSP3 cumulative requires a resource condition"))
        _smt_integer_cumulative_profile!(rules, lower, stops, heights, nothing, condition, scalar, check_time)
    end
    return _polynomial_connective("and", rules)
end

@testitem "XCSP3 SMT cumulative builds typed rules for every argument shape" tags=[:integer_smt] begin
    using XCSP3
    begin
        scalar(value) = "s($value)"
        check_time() = nothing
        condition = (operator = :le, target = "cap")
        base = (; origins = ["a", "b"], lengths = [1, 2], heights = ["h1", "h2"])
        single = XCSP3._smt_integer_cumulative(merge(base, (; condition)), scalar, check_time)
        @test occursin("(+ s(a) s(1))", single)
        @test occursin("(+ s(b) s(2))", single)
        @test occursin("(<= 0 s(1))", single)
        @test occursin("(<= 0 s(2))", single)
        with_ends = XCSP3._smt_integer_cumulative(merge(base, (; condition, ends = ["e1", "e2"])), scalar, check_time)
        @test occursin("(= (+ s(a) s(1)) s(e1))", with_ends)
        @test occursin("(= (+ s(b) s(2)) s(e2))", with_ends)
        indexed = XCSP3._smt_integer_cumulative(merge(base, (;
            machines = ["m1", "m2"], conditions = [condition, condition], start_index = -1)), scalar, check_time)
        @test occursin("(<= (- 1) s(m1))", indexed)
        @test occursin("(<= s(m2) 0)", indexed)
        @test occursin("(= s(m1) (- 1))", indexed)
        @test occursin("(= s(m2) 0)", indexed)
        indexed_ends = XCSP3._smt_integer_cumulative(merge(base, (;
            machines = ["m1", "m2"], conditions = [condition, condition], start_index = -1,
            ends = ["e1", "e2"])), scalar, check_time)
        @test occursin("(= (+ s(a) s(1)) s(e1))", indexed_ends)
        @test occursin("(= s(m2) 0)", indexed_ends)
        @test_throws DimensionMismatch XCSP3._smt_integer_cumulative(
            (; origins = ["a", "b"], lengths = [1], heights = ["h1", "h2"], condition), scalar, check_time)
        @test_throws DimensionMismatch XCSP3._smt_integer_cumulative(
            (; origins = ["a", "b"], lengths = [1, 2], heights = ["h1"], condition), scalar, check_time)
        @test_throws DimensionMismatch XCSP3._smt_integer_cumulative(
            merge(base, (; condition, ends = ["e1"])), scalar, check_time)
        @test_throws ArgumentError XCSP3._smt_integer_cumulative(
            merge(base, (; machines = ["m1", "m2"])), scalar, check_time)
        @test_throws ArgumentError XCSP3._smt_integer_cumulative(
            merge(base, (; machines = ["m1", "m2"], conditions = [])), scalar, check_time)
        @test_throws ArgumentError XCSP3._smt_integer_cumulative(base, scalar, check_time)
        @test_throws ArgumentError XCSP3._smt_integer_cumulative(
            merge(base, (; condition, ends = nothing)), scalar, check_time)
        @test_throws ArgumentError XCSP3._smt_integer_cumulative(
            merge(base, (; machines = nothing, condition)), scalar, check_time)
    end
end

function _smt_integer_bin_load(bin, bins, sizes, check_time)
    terms = String[]
    for (assigned, size) in zip(bins, sizes)
        check_time()
        push!(terms, "(ite (= $bin $assigned) $size 0)")
    end
    return _smt_integer_total(terms)
end

function _smt_integer_bin_packing(arguments, scalar, check_time; size_scalar=_smt_integer)
    bins = scalar.(arguments.list)
    sizes = size_scalar.(arguments.sizes)
    rules = String[]
    if arguments.mode === :condition
        condition = only(arguments.conditions)
        for bin in bins
            load = _smt_integer_bin_load(bin, bins, sizes, check_time)
            push!(rules, _smt_integer_condition(load, condition, scalar))
        end
    else
        first_bin = big(arguments.start_index)
        last_bin = first_bin + length(arguments.conditions) - 1
        append!(rules, [_smt_integer_interval(bin, first_bin, last_bin) for bin in bins])
        for (index, condition) in zip(first_bin:last_bin, arguments.conditions)
            bin = _smt_integer(index)
            load = _smt_integer_bin_load(bin, bins, sizes, check_time)
            valid = _smt_integer_condition(load, condition, scalar)
            if arguments.mode in (:limits, :loads)
                valid = "(=> $(_smt_integer_set(bin, bins)) $valid)"
            end
            push!(rules, valid)
        end
    end
    return _polynomial_connective("and", rules)
end

function _smt_integer_extremum_value(write_body, values, minimize, check_time)
    comparison = minimize ? "<" : ">"
    name(index) = "extremum_$index"
    return sprint() do io
        print(io, "(let ((", name(1), " ", first(values), ")) ")
        for index in 2:length(values)
            check_time()
            previous, value = name(index - 1), values[index]
            print(io, "(let ((", name(index), " (ite ($comparison $value $previous) $value $previous))) ")
        end
        write_body(io, name(length(values)))
        print(io, repeat(")", length(values)))
    end
end

function _smt_integer_extremum(semantic, arguments, scalar, check_time)
    values = scalar.(arguments.list)
    smaller = semantic in (:minimum, :minimum_arg)
    return _smt_integer_extremum_value(values, smaller, check_time) do io, best
        if semantic in _ARG_EXTREMA
            order = arguments.rank === :last ? reverse(eachindex(values)) : eachindex(values)
            any_rank = arguments.rank === :any
            print(io, any_rank ? "(or " : "")
            for index in order
                check_time()
                selected = "(= $(values[index]) $best)"
                offset = _smt_integer(big(arguments.start_index) + index - 1)
                condition = _smt_integer_condition(offset, arguments.condition, scalar)
                print(io, any_rank ? "(and $selected $condition) " : "(ite $selected $condition ")
            end
            print(io, any_rank ? ")" : "false" * repeat(")", length(values)))
        else
            print(io, _smt_integer_condition(best, arguments.condition, scalar))
        end
    end
end

function _smt_integer_element(arguments, scalar, check_time)
    (; entries, starts, condition) = arguments
    indices = scalar.(arguments.indices)
    if isempty(indices)
        return _smt_integer_set(scalar(condition.target), (scalar(entry) for entry in entries))
    end

    function alternatives(values, index, start)
        choices = String[]
        for (position, value) in enumerate(values)
            check_time()
            offset = _smt_integer(big(start) + position - 1)
            rule = _smt_integer_condition(scalar(value), condition, scalar)
            push!(choices, "(and (= $index $offset) $rule)")
        end
        return _polynomial_connective("or", choices)
    end
    if arguments.matrix
        row_index, column_index = indices
        row_start, column_start = starts
        rows = String[]
        for (position, row) in enumerate(entries)
            offset = _smt_integer(big(row_start) + position - 1)
            columns = alternatives(row, column_index, column_start)
            push!(rows, "(and (= $row_index $offset) $columns)")
        end
        return _polynomial_connective("or", rows)
    end
    return alternatives(entries, only(indices), only(starts))
end

function _smt_integer_channel(arguments, scalar, check_time)
    values = scalar.(arguments.list)
    first_index = big(arguments.first_index)
    rules = String[]
    if !isnothing(arguments.value)
        selected = scalar(arguments.value)
        push!(rules, _smt_integer_interval(selected, first_index, first_index + length(values) - 1))
        for (position, value) in enumerate(values)
            check_time()
            index = _smt_integer(first_index + position - 1)
            push!(rules, "(= $value (ite (= $selected $index) 1 0))")
        end
    else
        inverse = isnothing(arguments.other) ? values : scalar.(arguments.other)
        inverse_start = isnothing(arguments.other) ? first_index : big(arguments.other_index)
        for (position, value) in enumerate(values)
            index = _smt_integer(first_index + position - 1)
            choices = String[]
            for (other_position, other) in enumerate(inverse)
                check_time()
                other_index = _smt_integer(inverse_start + other_position - 1)
                push!(choices, "(and (= $value $other_index) (= $other $index))")
            end
            push!(rules, _polynomial_connective("or", choices))
        end
    end
    return _polynomial_connective("and", rules)
end

function _smt_integer_precedence_prefix(list, domains, check_time)
    prefix = BigInt[]
    for (lower, upper) in _precedence_domain_union(list, domains)
        isnothing(lower) && break
        remaining = length(list) - length(prefix)
        last_value = lower + remaining - 1
        isnothing(upper) || (last_value = min(upper, last_value))
        for value in lower:last_value
            check_time()
            push!(prefix, value)
        end
        length(prefix) == length(list) && break
    end
    return prefix
end

function _smt_integer_precedence(arguments, scalar, domains, check_time; numeral=_smt_integer)
    assigned = scalar.(arguments.list)
    implicit = isnothing(arguments.values)
    members = implicit ? _smt_integer_precedence_prefix(arguments.list, domains, check_time) : arguments.values
    isempty(members) && return "false"
    values = numeral.(members)
    missing = length(assigned) + 1
    rules = String[]
    if implicit
        for value in assigned
            check_time()
            push!(rules, _smt_integer_set(value, values))
        end
    end
    bindings = String[]
    first_index(index) = "precedence_$index"
    for (index, member) in enumerate(values)
        check_time()
        first_occurrence = sprint() do io
            for (position, value) in enumerate(assigned)
                check_time()
                print(io, "(ite (= $value $member) $position ")
            end
            print(io, missing, repeat(")", length(assigned)))
        end
        current = first_index(index)
        push!(bindings, "($current $first_occurrence)")
        if index > 1
            previous = first_index(index - 1)
            push!(rules, "(or (= $current $missing) (< $previous $current))")
        end
    end
    if arguments.covered
        push!(rules, "(< $(first_index(length(values))) $missing)")
    end
    return "(let ($(join(bindings, ' '))) $(_polynomial_connective("and", rules)))"
end

function _smt_integer_language(prepared, scalar, check_time; numeral=_smt_integer)
    transitions = sort!(collect(prepared.outgoing); by = first)
    active = Dict(prepared.start => "true")
    return sprint() do io
        layers = 0
        for variable in prepared.variables
            symbol = scalar(variable)
            incoming = Dict{String,Vector{String}}()
            for ((source, label), destinations) in transitions
                check_time()
                reached = get(active, source, nothing)
                isnothing(reached) && continue
                edge = "(and $reached (= $symbol $(numeral(label))))"
                for destination in destinations
                    push!(get!(Vector{String}, incoming, destination), edge)
                end
            end
            empty!(active)
            isempty(incoming) && break
            layers += 1
            print(io, "(let (")
            for (index, destination) in enumerate(sort!(collect(keys(incoming))))
                check_time()
                name = "language_$(layers)_$index"
                active[destination] = name
                print(io, "($name $(_polynomial_connective("or", incoming[destination])))")
            end
            print(io, ") ")
        end
        accepted = [active[state] for state in sort!(collect(prepared.accepting)) if haskey(active, state)]
        print(io, _polynomial_connective("or", accepted), repeat(")", layers))
    end
end

function _smt_integer_grammar_productions(arguments, check_time; terminal_type=DomainInteger)
    prepared = arguments.prepared
    nullable = copy(prepared.nullable)
    terminals = Dict{String,Vector{terminal_type}}()
    symbol_type = Union{String,terminal_type}
    binary = Dict{String,Vector{Tuple{symbol_type,symbol_type}}}()
    units = Dict{String,Vector{String}}()
    names = Set([arguments.start])

    function unit!(head, symbol)
        if symbol isa String
            push!(names, symbol)
            push!(get!(Vector{String}, units, head), symbol)
        else
            push!(get!(Vector{terminal_type}, terminals, head), symbol)
        end
    end

    for (rule, (head, body)) in enumerate(zip(prepared.heads, prepared.bodies))
        check_time()
        push!(names, head)
        isempty(body) && continue
        right = last(body)
        if length(body) == 1
            unit!(head, right)
            continue
        end
        for position in (length(body)-1):-1:1
            check_time()
            # Auxiliary names cannot occur in the source grammar.
            left = body[position]
            joint = position == 1 ? head : "#$rule.$position"
            push!(names, joint)
            left isa String && push!(names, left)
            right isa String && push!(names, right)
            push!(get!(Vector{Tuple{symbol_type,symbol_type}}, binary, joint), (left, right))
            left in nullable && unit!(joint, right)
            right in nullable && unit!(joint, left)
            left in nullable && right in nullable && push!(nullable, joint)
            right = joint
        end
    end

    ordered = sort!(collect(names))
    closure = Dict{String,Vector{String}}()
    # Unary rules and nullable binary siblings can derive the same nonempty span.
    for head in ordered
        agenda = [head]
        seen = Set(agenda)
        for name in agenda
            check_time()
            for target in get(units, name, ())
                target in seen && continue
                push!(seen, target)
                push!(agenda, target)
            end
        end
        closure[head] = agenda
    end
    return (; names = ordered, terminals, binary, closure)
end

function _smt_integer_general_grammar(arguments, word, check_time)
    words = String[]
    _visit_general_grammar_words(arguments.prepared, arguments.start, length(word); check_time) do terminals
        push!(words, _polynomial_connective("and",
            ["(= $symbol $(_smt_integer(value)))" for (symbol, value) in zip(word, terminals)]))
        return false
    end
    return _polynomial_connective("or", words)
end

function _smt_integer_grammar(arguments, scalar, check_time; terminal_type=DomainInteger, numeral=_smt_integer)
    word = scalar.(arguments.list)
    hasproperty(arguments.prepared, :rules) && return _smt_integer_general_grammar(arguments, word, check_time)
    grammar = _smt_integer_grammar_productions(arguments, check_time; terminal_type)
    chart = Dict{Tuple{String,Int,Int},String}()
    function matches(symbol, start, stop)
        symbol isa String && return get(chart, (symbol, start, stop), nothing)
        return start == stop ? "(= $(word[start]) $(numeral(symbol)))" : nothing
    end

    return sprint() do io
        layers = 0
        for width in eachindex(word)
            # Binary productions here consume two nonempty subspans. The
            # second set of bindings closes over rules that consume no input.
            raw = empty(chart)
            starts = 1:(length(word) - width + 1)
            bindings = String[]
            for start in starts, (index, head) in enumerate(grammar.names)
                check_time()
                stop = start + width - 1
                choices = String[]
                if width == 1
                    for terminal in get(grammar.terminals, head, ())
                        push!(choices, matches(terminal, start, stop))
                    end
                end
                for (left, right) in get(grammar.binary, head, ()), cut in start:stop-1
                    check_time()
                    prefix = matches(left, start, cut)
                    isnothing(prefix) && continue
                    suffix = matches(right, cut + 1, stop)
                    isnothing(suffix) && continue
                    push!(choices, "(and $prefix $suffix)")
                end
                isempty(choices) && continue
                name = "grammar_raw_$(width)_$(start)_$index"
                raw[(head, start, stop)] = name
                push!(bindings, "($name $(_polynomial_connective("or", choices)))")
            end
            isempty(bindings) && continue
            print(io, "(let (", join(bindings, ' '), ") ")
            empty!(bindings)
            for start in starts, (index, head) in enumerate(grammar.names)
                check_time()
                stop = start + width - 1
                derived = String[]
                for unit in grammar.closure[head]
                    name = get(raw, (unit, start, stop), nothing)
                    isnothing(name) || push!(derived, name)
                end
                isempty(derived) && continue
                name = "grammar_span_$(width)_$(start)_$index"
                chart[(head, start, stop)] = name
                push!(bindings, "($name $(_polynomial_connective("or", derived)))")
            end
            print(io, "(let (", join(bindings, ' '), ") ")
            layers += 2
        end
        print(io, get(chart, (arguments.start, 1, length(word)), "false"), repeat(")", layers))
    end
end

function _smt_integer_circuit(arguments, scalar, check_time)
    successors = scalar.(arguments.list)
    first_index = big(arguments.start_index)
    last_index = first_index + length(successors) - 1
    nodes = _smt_integer.(first_index:last_index)
    active = ["(distinct $node $successor)" for (node, successor) in zip(nodes, successors)]
    count = _smt_integer_total(["(ite $used 1 0)" for used in active])
    rules = [_smt_integer_interval(successor, first_index, last_index) for successor in successors]
    push!(rules, _polynomial_application("distinct", successors), "(<= 2 $count)")
    isnothing(arguments.size) || push!(rules, "(= $(scalar(arguments.size)) $count)")

    # Follow the orbit of the first active node. Each step is determined by
    # the assigned successors, including inside a negated or reified circuit.
    step(index) = "circuit_step_$index"
    return sprint() do io
        print(io, "(let ((", step(1), " ")
        for (node, used) in zip(nodes, active)
            check_time()
            print(io, "(ite $used $node ")
        end
        print(io, first(nodes), repeat(")", length(nodes)), ")) ")
        for index in 2:length(nodes)
            previous = step(index - 1)
            print(io, "(let ((", step(index), " ")
            for (node, successor) in zip(nodes, successors)
                check_time()
                print(io, "(ite (= $previous $node) $successor ")
            end
            print(io, last(successors), repeat(")", length(nodes)), ")) ")
        end
        visited = step.(eachindex(nodes))
        for (node, used) in zip(nodes, active)
            check_time()
            push!(rules, "(=> $used $(_smt_integer_set(node, visited)))")
        end
        print(io, _polynomial_connective("and", rules), repeat(")", length(nodes)))
    end
end

function _smt_integer_balance(arguments, assigned, scalar, check_time)
    rules = String[]
    if !isnothing(arguments.values)
        allowed = _smt_integer.(arguments.values)
        for value in assigned
            check_time()
            push!(rules, _smt_integer_set(value, allowed))
        end
    end
    counts = ["balance_$index" for index in eachindex(assigned)]
    bindings = ["($count $(_smt_integer_count(assigned, (value,), check_time)))"
        for (count, value) in zip(counts, assigned)]
    smallest = _smt_integer_extremum_value(print, counts, true, check_time)
    largest = _smt_integer_extremum_value(print, counts, false, check_time)
    statistic = "(- $largest $smallest)"
    push!(rules, _smt_integer_condition(statistic, arguments.condition, scalar))
    return "(let ($(join(bindings, ' '))) $(_polynomial_connective("and", rules)))"
end

function _smt_integer_dispersion(semantic, arguments, scalar, nonlinear, check_time)
    assigned = scalar.(arguments.list)
    semantic === :balance && return _smt_integer_balance(arguments, assigned, scalar, check_time)
    total = _smt_integer_total(assigned)
    rules = String[]
    if !isnothing(arguments.total)
        push!(rules, "(= dispersion_total $(scalar(arguments.total)))")
    end
    terms = String[]
    if semantic === :spread
        nonlinear[] = true
        # Sum of squared pairwise differences equals n*sum(x_i^2) - sum(x_i)^2.
        for i in eachindex(assigned), j in 1:i-1
            check_time()
            difference = "(- $(assigned[i]) $(assigned[j]))"
            push!(terms, "(let ((spread_difference $difference)) (* spread_difference spread_difference))")
        end
    else
        for value in assigned
            check_time()
            push!(terms, _smt_integer_absolute("(- (* $(length(assigned)) $value) dispersion_total)"))
        end
    end
    push!(rules, _smt_integer_condition(_smt_integer_total(terms), arguments.condition, scalar))
    return "(let ((dispersion_total $total)) $(_polynomial_connective("and", rules)))"
end

function _smt_integer_sum_cost_lookup(symbol, entries, fallback, check_time)
    terms = String[]
    iszero(fallback) || push!(terms, _smt_integer(fallback))
    for (value, cost) in entries
        check_time()
        difference = big(cost) - fallback
        iszero(difference) && continue
        push!(terms, "(ite (= $symbol $(_smt_integer(value))) $(_smt_integer(difference)) 0)")
    end
    return _smt_integer_total(terms)
end

function _smt_integer_sum_costs(arguments, scalar, domains, check_time)
    assigned = scalar.(arguments.list)
    fallback = big(something(arguments.default, 0))
    shared = sort!(collect(get(arguments.index, "*", ())); by = first)
    terms = String[]
    for (position, (name, symbol)) in enumerate(zip(arguments.list, assigned))
        check_time()
        entries = if arguments.form === :costMatrix
            values = Iterators.flatten(lower:upper for (lower, upper) in _smt_integer_intervals(domains[name]))
            zip(values, arguments.matrix[position])
        else
            specific = sort!(collect(get(arguments.index, name, ())); by = first)
            Iterators.flatten((specific, shared))
        end
        cost = _smt_integer_sum_cost_lookup(symbol, entries, fallback, check_time)
        if arguments.distinct
            seen = _smt_integer_set(symbol, @view assigned[1:position-1])
            cost = "(ite $seen 0 $cost)"
        end
        push!(terms, cost)
    end
    condition = _smt_integer_condition(_smt_integer_total(terms), arguments.condition, scalar)
    get(arguments, :all_different, false) || return condition
    return "(and $(_polynomial_application("distinct", assigned)) $condition)"
end

function _smt_integer_flow(arguments, scalar, nonlinear, check_time;
        capacity_predicate=(amount, capacity) -> _smt_integer_interval(amount, capacity...))
    (; list, balance, arcs, capacities, weights, condition) = arguments
    nodes = _flow_nodes(arcs)
    outgoing = Dict(node => String[] for node in nodes)
    amounts = scalar.(list)
    rules = String[]
    for (index, (tail, head)) in enumerate(arcs)
        check_time()
        amount = amounts[index]
        if tail != head
            push!(outgoing[tail], amount)
            push!(outgoing[head], "(- $amount)")
        end
        if !isnothing(capacities)
            push!(rules, capacity_predicate(amount, capacities[index]))
        end
    end
    for (node, required) in zip(nodes, balance)
        check_time()
        push!(rules, "(= $(_smt_integer_total(outgoing[node])) $(scalar(required)))")
    end
    if !isnothing(weights)
        nonlinear[] |= any(_is_scalar_reference, weights)
        costs = ["(* $amount $(scalar(weight)))" for (amount, weight) in zip(amounts, weights)]
        push!(rules, _smt_integer_condition(_smt_integer_total(costs), condition, scalar))
    end
    return _polynomial_connective("and", rules)
end

function _smt_integer_permutation(arguments, scalar, check_time)
    before = scalar.(arguments.first_list)
    after = scalar.(arguments.second_list)
    rules = String[]
    if isnothing(arguments.mapping)
        for value in before
            left = _smt_integer_count(before, (value,), check_time)
            right = _smt_integer_count(after, (value,), check_time)
            push!(rules, "(= $left $right)")
        end
    else
        mapping = scalar.(arguments.mapping)
        push!(rules, _polynomial_application("distinct", mapping))
        first_index = big(arguments.start_index)
        positions = _smt_integer.(first_index:first_index+length(after)-1)
        for (value, selected) in zip(before, mapping)
            options = String[]
            for (index, other) in zip(positions, after)
                check_time()
                push!(options, "(and (= $selected $index) (= $value $other))")
            end
            push!(rules, _polynomial_connective("or", options))
        end
    end
    if arguments.increasing
        for (previous, next) in zip(after, Iterators.drop(after, 1))
            check_time()
            push!(rules, "(<= $previous $next)")
        end
    end
    return _polynomial_connective("and", rules)
end

function _smt_integer_sequence(arguments, scalar, check_time)
    arguments.window > length(arguments.list) && return "true"
    members = _smt_integer.(sort!(collect(arguments.values)))
    width = Int(arguments.window)
    prefix(index) = iszero(index) ? "0" : "sequence_$index"
    return sprint() do io
        rules = String[]
        for (index, variable) in enumerate(arguments.list)
            check_time()
            tracked = _smt_integer_set(scalar(variable), members)
            print(io, "(let ((", prefix(index), " (+ ", prefix(index - 1), " (ite $tracked 1 0)))) ")
            if index >= width
                count = "(- $(prefix(index)) $(prefix(index - width)))"
                push!(rules, _smt_integer_condition(count, arguments.condition, scalar))
            end
        end
        print(io, _polynomial_connective("and", rules), repeat(")", length(arguments.list)))
    end
end

function _smt_integer_stretch_width(value, width, values, bounds, check_time)
    choices = String[]
    for (candidate, (lower, upper)) in zip(values, bounds)
        check_time()
        push!(choices, "(and (= $value $candidate) $(_smt_integer_interval(width, lower, upper)))")
    end
    return _polynomial_connective("or", choices)
end

function _smt_integer_stretch(arguments, scalar, check_time; numeral=_smt_integer)
    positions = scalar.(arguments.list)
    values = numeral.(arguments.values)
    patterns = isnothing(arguments.patterns) ? nothing :
        [(numeral(a), numeral(b)) for (a, b) in arguments.patterns]
    width(index) = "stretch_$index"
    return sprint() do io
        rules = String[]
        print(io, "(let ((", width(1), " 1)) ")
        for index in 2:length(positions)
            check_time()
            before, after = positions[index - 1], positions[index]
            previous = width(index - 1)
            same = "(= $before $after)"
            print(io, "(let ((", width(index), " (ite $same (+ $previous 1) 1))) ")
            valid = _smt_integer_stretch_width(before, previous, values, arguments.widths, check_time)
            if !isnothing(patterns)
                transitions = String[]
                for (from, to) in patterns
                    check_time()
                    push!(transitions, "(and (= $before $from) (= $after $to))")
                end
                valid = "(and $valid $(_polynomial_connective("or", transitions)))"
            end
            push!(rules, "(or $same $valid)")
        end
        push!(rules, _smt_integer_stretch_width(last(positions), width(length(positions)),
            values, arguments.widths, check_time))
        print(io, _polynomial_connective("and", rules), repeat(")", length(positions)))
    end
end

function _smt_integer_reachability(write_body, nodes, successors, check_time)
    reachable = [i == j ? "true" : "(= $successor $node)"
        for (i, successor) in enumerate(successors), (j, node) in enumerate(nodes)]
    return sprint() do io
        for via in eachindex(nodes)
            next = copy(reachable)
            print(io, "(let (")
            for i in eachindex(nodes), j in eachindex(nodes)
                check_time()
                (i == via || j == via) && continue
                name = "reachable_$(via)_$(i)_$j"
                print(io, "($name (or $(reachable[i,j]) (and $(reachable[i,via]) $(reachable[via,j]))))")
                next[i,j] = name
            end
            print(io, ") ")
            reachable = next
        end
        write_body(io, reachable)
        print(io, repeat(")", length(nodes)))
    end
end

function _smt_integer_reaches(choices, destinations)
    return _polynomial_connective("or",
        ["(and $reached $destination)" for (reached, destination) in zip(choices, destinations)])
end

function _smt_integer_rooted_successors!(rules, semantic, arguments, nodes, active, reachable, scalar, check_time)
    terminal = scalar(arguments.terminal)
    endpoints = ["(= $terminal $node)" for node in nodes]
    fixed = ["(not $used)" for used in active]
    push!(rules, _smt_integer_reaches(endpoints, fixed))
    if !isnothing(arguments.size)
        size = _smt_integer_total(["(ite $used 1 0)" for used in active])
        push!(rules, "(= $(scalar(arguments.size)) (+ 1 $size))")
    end
    if semantic === :path
        start = scalar(arguments.start)
        paths = String[]
        for (i, node) in enumerate(nodes)
            check_time()
            visits = ["(=> $(active[j]) $(reachable[i,j]))" for j in eachindex(nodes)]
            arrives = _smt_integer_reaches(@view(reachable[i,:]), endpoints)
            push!(paths, _polynomial_connective("and", ["(= $start $node)"; arrives; visits]))
        end
        push!(rules, _polynomial_connective("or", paths))
    else
        for (i, used) in enumerate(active)
            check_time()
            arrives = _smt_integer_reaches(@view(reachable[i,:]), endpoints)
            push!(rules, "(=> $used $arrives)")
        end
    end
    return rules
end

function _smt_integer_counted_successors!(rules, semantic, arguments, nodes, successors, active, reachable, scalar, check_time)
    representatives = String[]
    if semantic === :n_circuits
        push!(rules, _polynomial_application("distinct", successors))
        for i in eachindex(nodes)
            check_time()
            earlier = _polynomial_connective("or", @view reachable[i,1:i-1])
            first_on_cycle = "(not $earlier)"
            push!(representatives, arguments.count_loops ? first_on_cycle : "(and $(active[i]) $first_on_cycle)")
        end
    else
        fixed = ["(not $used)" for used in active]
        for (i, node) in enumerate(nodes)
            check_time()
            # Incoming arcs from other nodes exclude an isolated self-loop.
            enters = ["(= $successor $node)" for (j, successor) in enumerate(successors) if i != j]
            if semantic === :n_paths
                indegree = _smt_integer_total(["(ite $arc 1 0)" for arc in enters])
                push!(rules, "(<= $indegree 1)")
            end
            arrives = _smt_integer_reaches(@view(reachable[i,:]), fixed)
            push!(rules, arrives)
            occupied = _polynomial_connective("or", enters)
            push!(representatives, arguments.count_loops ? fixed[i] : "(and $(fixed[i]) $occupied)")
        end
    end
    count = _smt_integer_total(["(ite $member 1 0)" for member in representatives])
    push!(rules, _smt_integer_condition(count, arguments.condition, scalar))
    return rules
end

function _smt_integer_successors(semantic, arguments, scalar, check_time)
    successors = scalar.(arguments.list)
    first_index = big(arguments.start_index)
    last_index = first_index + length(successors) - 1
    nodes = _smt_integer.(first_index:last_index)
    active = ["(distinct $node $successor)" for (node, successor) in zip(nodes, successors)]
    rules = [_smt_integer_interval(successor, first_index, last_index) for successor in successors]
    return _smt_integer_reachability(nodes, successors, check_time) do io, reachable
        if semantic in _ROOTED_SUCCESSOR_CONSTRAINTS
            _smt_integer_rooted_successors!(rules, semantic, arguments, nodes, active, reachable, scalar, check_time)
        else
            _smt_integer_counted_successors!(rules, semantic, arguments, nodes, successors, active, reachable, scalar, check_time)
        end
        print(io, _polynomial_connective("and", rules))
    end
end

function _smt_integer_constraint(constraint::CoreConstraint, slots, symbols, domains, nonlinear, check_time)
    check_time()
    (; semantic, arguments) = constraint
    render(expression) = _smt_integer_term(expression, slots, symbols, domains, nonlinear, check_time)
    scalar(expression) = render(_integer_affine_operand(expression))
    if semantic === :intension && hasproperty(arguments, :expression)
        return _smt_integer_predicate(_integer_affine_operand(arguments.expression), render, domains, check_time)
    elseif semantic === :sum
        total = _smt_integer_sum(arguments.list, arguments.coeffs, render)
        return _smt_integer_condition(total, arguments.condition, scalar)
    elseif semantic === :extension && hasproperty(arguments, :entries)
        return _smt_integer_table(arguments, scalar)
    elseif semantic in (:all_different, :all_equal, :all_distant, :ordered, :lex, :all_incomparable)
        return _smt_integer_comparison(semantic, arguments, scalar, check_time)
    elseif semantic in (:count, :nvalues, :cardinality)
        return _smt_integer_counting(semantic, arguments, scalar, check_time)
    elseif semantic in _DISPERSION_CONSTRAINTS && hasproperty(arguments, :list)
        return _smt_integer_dispersion(semantic, arguments, scalar, nonlinear, check_time)
    elseif semantic === :sum_costs && hasproperty(arguments, :index)
        return _smt_integer_sum_costs(arguments, scalar, domains, check_time)
    elseif semantic === :flow && hasproperty(arguments, :arcs)
        return _smt_integer_flow(arguments, scalar, nonlinear, check_time)
    elseif semantic === :permutation && hasproperty(arguments, :first_list)
        return _smt_integer_permutation(arguments, scalar, check_time)
    elseif semantic === :sequence && hasproperty(arguments, :window)
        return _smt_integer_sequence(arguments, scalar, check_time)
    elseif semantic === :stretch && hasproperty(arguments, :widths)
        return _smt_integer_stretch(arguments, scalar, check_time)
    elseif semantic === :no_overlap && hasproperty(arguments, :origins)
        return _smt_integer_no_overlap(arguments, scalar, check_time)
    elseif semantic === :cumulative && hasproperty(arguments, :origins)
        return _smt_integer_cumulative(arguments, scalar, check_time)
    elseif semantic === :bin_packing && hasproperty(arguments, :sizes)
        return _smt_integer_bin_packing(arguments, scalar, check_time)
    elseif semantic === :knapsack && hasproperty(arguments, :weights)
        weight = _smt_integer_sum(arguments.list, arguments.weights, render)
        profit = _smt_integer_sum(arguments.list, arguments.profits, render)
        return _polynomial_connective("and", [
            _smt_integer_condition(weight, arguments.weight_condition, scalar),
            _smt_integer_condition(profit, arguments.profit_condition, scalar)])
    elseif semantic in (:minimum, :maximum, _ARG_EXTREMA...) && hasproperty(arguments, :list)
        return _smt_integer_extremum(semantic, arguments, scalar, check_time)
    elseif semantic === :element && hasproperty(arguments, :entries)
        return _smt_integer_element(arguments, scalar, check_time)
    elseif semantic === :channel && hasproperty(arguments, :first_index)
        return _smt_integer_channel(arguments, scalar, check_time)
    elseif semantic === :precedence && hasproperty(arguments, :values)
        return _smt_integer_precedence(arguments, scalar, domains, check_time)
    elseif semantic in (:regular, :mdd) && hasproperty(arguments, :prepared)
        return _smt_integer_language(arguments.prepared, scalar, check_time)
    elseif semantic === :grammar && hasproperty(arguments, :prepared)
        return _smt_integer_grammar(arguments, scalar, check_time)
    elseif semantic === :circuit && hasproperty(arguments, :start_index)
        return _smt_integer_circuit(arguments, scalar, check_time)
    elseif semantic in (_ROOTED_SUCCESSOR_CONSTRAINTS..., _COUNTED_SUCCESSOR_CONSTRAINTS...) &&
            hasproperty(arguments, :start_index)
        return _smt_integer_successors(semantic, arguments, scalar, check_time)
    elseif semantic === :clause
        return _polynomial_connective("or", ["(= $(scalar(name)) $(Int(positive)))"
            for (name, positive) in arguments.literals])
    elseif semantic === :instantiation
        return _polynomial_connective("and", ["(= $(scalar(name)) $(scalar(value)))"
            for (name, value) in zip(arguments.list, arguments.values) if !isnothing(value)])
    elseif semantic === :slide
        windows = _smt_integer_slide_windows(arguments, slots, symbols, domains, nonlinear, check_time)
        return _polynomial_connective("and", windows)
    elseif semantic === :seqbin
        required = String[]
        violations = String[]
        _compiled_seqbin_windows(arguments) do names, hard, soft
            local_slots = _SlideLookup(slots, names)
            local_domains = isnothing(domains) ? nothing : _SlideLookup(domains, names)
            push!(required, _smt_integer_constraint(hard, local_slots, symbols, local_domains, nonlinear, check_time))
            satisfied = _smt_integer_constraint(soft, local_slots, symbols, local_domains, nonlinear, check_time)
            push!(violations, "(ite $satisfied 0 1)")
        end
        total = _smt_integer_total(violations)
        push!(required, "(= $total $(scalar(arguments.number)))")
        return _polynomial_connective("and", required)
    elseif hasproperty(arguments, :children) && haskey(_AFFINE_BOOLEAN_OPERATORS, semantic)
        return _polynomial_application(getproperty(_AFFINE_BOOLEAN_OPERATORS, semantic),
            [_smt_integer_constraint(child, slots, symbols, domains, nonlinear, check_time) for child in arguments.children])
    end
    throw(ArgumentError("unsupported XCSP3 affine integer constraint $semantic"))
end

function _smt_integer_slide_windows(arguments, slots, symbols, domains, nonlinear, check_time)
    windows = String[]
    _compiled_slide_windows(arguments) do names, template
        local_domains = isnothing(domains) ? nothing : _SlideLookup(domains, names)
        push!(windows, _smt_integer_constraint(template, _SlideLookup(slots, names), symbols,
            local_domains, nonlinear, check_time))
    end
    return windows
end

function _smt_integer_constraint(constraint::_ReifiedConstraint, slots, symbols, domains, nonlinear, check_time)
    symbol = _smt_integer_affine(constraint.variable, slots, symbols)
    flag = "(= $symbol 1)"
    body = _smt_integer_constraint(constraint.body, slots, symbols, domains, nonlinear, check_time)
    constraint.kind === :reifiedBy && return "(= $flag $body)"
    constraint.kind === :hreifiedFrom && return "(=> $flag $body)"
    return "(=> $body $flag)"
end

function _smt_integer_table_cost(entries, fallback, check_time)
    terms = String[_smt_integer(fallback)]
    for (applies, cost) in entries
        check_time()
        delta = big(cost) - fallback
        iszero(delta) || push!(terms, "(ite $applies $(_smt_integer(delta)) 0)")
    end
    return _smt_integer_total(terms)
end

function _smt_integer_table(table::_ValuedUnary, scalar, score, check_time)
    name = scalar(table.name)
    entries = ((_smt_integer_interval(name, lower, upper), score(cost))
        for (lower, upper, cost, _) in table.intervals)
    return _smt_integer_table_cost(entries, score(table.fallback), check_time)
end

function _smt_integer_table(table::_ValuedTuples, scalar, score, check_time)
    scope = scalar.(table.scope)
    entries = ((_polynomial_connective("and", ["(= $symbol $(_smt_integer(value)))"
            for (symbol, value) in zip(scope, values)]), score(cost))
        for (values, (cost, _)) in sort!(collect(table.entries); by = first))
    return _smt_integer_table_cost(entries, score(table.fallback), check_time)
end

_smt_integer_cost(table::Union{_ValuedUnary,_ValuedTuples}, scalar, _, check_time) =
    _smt_integer_table(table, scalar, identity, check_time)

_smt_integer_cost(cost::_WeightedIntension, scalar, _, _) = scalar(cost.expression)
_smt_integer_cost(cost::_WeightedPenalty, _, predicate, _) =
    "(ite $(predicate(cost.constraint)) 0 $(_smt_integer(cost.penalty)))"

function _smt_integer_cost(cost::_WeightedConjunction, _, predicate, check_time)
    terms = map(cost.constraints) do constraint
        check_time()
        "(ite $(predicate(constraint)) 0 1)"
    end
    return _smt_integer_total(terms)
end

function _smt_integer_cost(cost::_WeightedAllDifferent, scalar, _, check_time)
    values = scalar.(cost.scope)
    if cost.by_variable
        distinct_count = _smt_integer_nvalues(values, (), false, check_time)
        return "(- $(length(values)) $distinct_count)"
    end
    duplicates = String[]
    for i in eachindex(values), j in 1:i-1
        check_time()
        push!(duplicates, "(ite (= $(values[i]) $(values[j])) 1 0)")
    end
    return _smt_integer_total(duplicates)
end

function _smt_integer_cost(cost::_WeightedPermutation, scalar, _, check_time)
    left, right = scalar.(cost.left), scalar.(cost.right)
    deficits = String[]
    for (index, value) in enumerate(left)
        check_time()
        seen = _smt_integer_set(value, @view left[1:index-1])
        lcount = _smt_integer_count(left, (value,), check_time)
        rcount = _smt_integer_count(right, (value,), check_time)
        balance = "xcsp3_balance"
        push!(deficits, "(ite $seen 0 (let (($balance (- $lcount $rcount))) (ite (> $balance 0) $balance 0)))")
    end
    return _smt_integer_total(deficits)
end

_smt_integer_cost(_, _, _, _) = throw(ArgumentError("unsupported cost measure in the XCSP3 integer SMT profile"))

function _smt_integer_term_cost(cost, slots, symbols, domains, nonlinear, check_time)
    check_time()
    scalar(expression) = _smt_integer_term(_integer_affine_operand(expression), slots, symbols, domains, nonlinear, check_time)
    predicate(body) = _smt_integer_constraint(body, slots, symbols, domains, nonlinear, check_time)
    return (; value = _smt_integer_cost(cost, scalar, predicate, check_time), admissible = nothing)
end

function _smt_integer_term_cost(cost::_WeightedSlide, slots, symbols, domains, nonlinear, check_time)
    windows = _smt_integer_slide_windows(cost.arguments, slots, symbols, domains, nonlinear, check_time)
    return (; value = _smt_integer_total(["(ite $window 0 1)" for window in windows]), admissible = nothing)
end

function _smt_integer_insertion_lengths(outgoing, check_time)
    return map(eachindex(outgoing)) do initial
        check_time()
        distances = Dict(initial => 0)
        pending = Int[initial]
        index = 1
        while index <= length(pending)
            source = pending[index]
            index += 1
            for (_, destination) in outgoing[source]
                check_time()
                haskey(distances, destination) && continue
                distances[destination] = distances[source] + 1
                push!(pending, destination)
            end
        end
        return [state => distances[state] for state in pending]
    end
end

_smt_integer_path_minimum(paths, check_time) =
    length(paths) == 1 ? only(paths) : _smt_integer_extremum_value(print, paths, true, check_time)

function _smt_integer_term_cost(cost::_WeightedRegular, slots, symbols, domains, nonlinear, check_time)
    scalar(expression) = _smt_integer_term(_integer_affine_operand(expression), slots, symbols, domains, nonlinear, check_time)
    states = eachindex(cost.outgoing)
    insertions = cost.edit ? _smt_integer_insertion_lengths(cost.outgoing, check_time) : nothing
    reachable = isnothing(insertions) ? Dict(cost.initial => "0") :
        Dict(state => string(distance) for (state, distance) in insertions[cost.initial])
    admissible = nothing
    value = sprint() do io
        layers = 0
        function bind_layer(paths)
            active = Dict{Int,String}()
            all(isempty, paths) && return active
            layers += 1
            print(io, "(let (")
            for (state, candidates) in enumerate(paths)
                check_time()
                isempty(candidates) && continue
                name = "distance_$(layers)_$state"
                active[state] = name
                print(io, "($name $(_smt_integer_path_minimum(candidates, check_time)))")
            end
            print(io, ") ")
            return active
        end
        for variable in cost.scope
            isempty(reachable) && break
            symbol = scalar(variable)
            paths = [String[] for _ in states]
            for (source, previous) in reachable
                check_time()
                cost.edit && push!(paths[source], "(+ $previous 1)")
                for (label, destination) in cost.outgoing[source]
                    check_time()
                    push!(paths[destination], "(+ $previous (ite (= $symbol $(_smt_integer(label))) 0 1))")
                end
            end
            reachable = bind_layer(paths)
            if cost.edit
                # Insertions consume no source symbols, so close each layer under shortest insertion paths.
                closure = [String[] for _ in states]
                for (source, previous) in reachable, (destination, distance) in insertions[source]
                    check_time()
                    push!(closure[destination], iszero(distance) ? previous : "(+ $previous $distance)")
                end
                reachable = bind_layer(closure)
            end
        end
        accepted = [reachable[state] for state in sort!(collect(cost.accepting)) if haskey(reachable, state)]
        admissible = isempty(accepted) ? "false" : nothing
        print(io, isempty(accepted) ? "0" : _smt_integer_path_minimum(accepted, check_time), repeat(")", layers))
    end
    return (; value, admissible)
end

_smt_integer_excess(left, right) = "(let ((excess (- $left $right))) (ite (> excess 0) excess 0))"

function _smt_integer_cardinality_limits(bounds, tracked, value, width, check_time)
    lower, upper = ["0"], [string(width)]
    for (other, (lo, hi)) in zip(tracked, bounds)
        check_time()
        push!(lower, "(ite (= $value $other) $lo 0)")
        push!(upper, "(ite (= $value $other) $hi $width)")
    end
    return _smt_integer_extremum_value(print, lower, false, check_time),
        _smt_integer_extremum_value(print, upper, true, check_time)
end

function _smt_integer_term_cost(cost::_WeightedCardinality, slots, symbols, domains, nonlinear, check_time)
    scalar(expression) = _smt_integer_term(_integer_affine_operand(expression), slots, symbols, domains, nonlinear, check_time)
    (; list, values, occurs, closed) = cost.arguments
    assigned, tracked = scalar.(list), scalar.(values)
    width = length(assigned)
    bounds = map(occurs) do occurrence
        occurrence isa Tuple && return _smt_integer.(occurrence)
        bound = scalar(occurrence)
        return bound, bound
    end
    checks, overflow, underflow = String[], String[], String[]
    lowers, uppers = String[], String[]
    if all(_is_scalar_reference, values) && all(_is_scalar_reference, occurs)
        push!(checks, _smt_integer_distinct_or_equal(tracked, (), false))
    end
    outside = closed ? "(- $width $(_smt_integer_count(assigned, tracked, check_time)))" : "0"
    for (index, value) in enumerate(tracked)
        check_time()
        observed = _smt_integer_count(assigned, (value,), check_time)
        if cost.by_value
            lower, upper = bounds[index]
            push!(overflow, _smt_integer_excess(observed, upper))
            push!(underflow, _smt_integer_excess(lower, observed))
        else
            seen = _smt_integer_set(value, @view tracked[1:index-1])
            lower, upper = _smt_integer_cardinality_limits(bounds, tracked, value, width, check_time)
            push!(checks, "(or $seen (<= $lower $upper))")
            push!(lowers, "(ite $seen 0 $lower)")
            push!(uppers, "(ite $seen 0 $upper)")
            push!(overflow, "(ite $seen 0 $(_smt_integer_excess(observed, upper)))")
            push!(underflow, "(ite $seen 0 $(_smt_integer_excess(lower, observed)))")
        end
    end
    excess = _smt_integer_total([outside; overflow])
    deficit = _smt_integer_total(underflow)
    if cost.by_value
        value = "(+ $excess $deficit)"
    else
        push!(checks, "(<= $(_smt_integer_total(lowers)) $width)")
        closed && push!(checks, "(<= $width $(_smt_integer_total(uppers)))")
        value = _smt_integer_extremum_value(print, (excess, deficit), false, check_time)
    end
    return (; value, admissible = isempty(checks) ? nothing : _polynomial_connective("and", checks))
end

function _smt_integer_constraint(constraint::_RelaxedIntegerConstraint, slots, symbols, domains, nonlinear, check_time)
    scalar(expression) = _smt_integer_term(_integer_affine_operand(expression), slots, symbols, domains, nonlinear, check_time)
    (; value, admissible) = _smt_integer_term_cost(constraint.term.evaluate, slots, symbols, domains, nonlinear, check_time)
    condition = _smt_integer_condition(value, constraint.term.condition, scalar)
    return isnothing(admissible) ? condition : "(and $admissible $condition)"
end

_smt_integer_constraint(constraint, _, _, _, _, _) =
    throw(ArgumentError("unsupported XCSP3 affine integer constraint $(typeof(constraint))"))

function _smt_integer_formulation(plan, constraints, check_time)
    symbols = ["xcsp3_i_$index" for index in eachindex(plan.names)]
    slots = Dict(name => index for (index, name) in enumerate(plan.names))
    nonlinear = Ref(false)
    render(expression) = _smt_integer_term(expression, slots, symbols, plan.domains, nonlinear, check_time)
    scalar(expression) = render(_integer_affine_operand(expression))
    assertions = map(zip(plan.names, symbols)) do (name, symbol)
        check_time()
        _polynomial_connective("or", [_smt_integer_interval(symbol, lower, upper)
            for (lower, upper) in _smt_integer_intervals(plan.domains[name])])
    end
    predicate(constraint) = _smt_integer_constraint(constraint, slots, symbols, plan.domains, nonlinear, check_time)
    term_cost(term) = _smt_integer_term_cost(term, slots, symbols, plan.domains, nonlinear, check_time)
    append!(assertions, map(predicate, constraints))
    return (; slots, symbols, assertions, nonlinear, render, scalar, term_cost)
end

function _smt_integer_model(instance, plan, check_time)
    (; symbols, assertions, nonlinear, render, scalar) = _smt_integer_formulation(plan, plan.constraints, check_time)
    objectives = String[]
    directions = Bool[]
    groups = UnitRange{Int}[]
    has_lex = false
    layouts = _solution_array_layouts(instance)
    for objective_source in something(instance.objectives, ())
        check_time()
        minimize = _objective_minimizes(objective_source)
        start = length(objectives) + 1
        if objective_source isa Union{MinimizeObjective,MaximizeObjective} && objective_source.type == Expression
            push!(objectives, scalar(parse_expression(objective_source.expression)))
        else
            (; kind, terms, coefficients) = _specialized_objective(objective_source, layouts)
            if kind === Sum
                push!(objectives, _smt_integer_sum(terms, coefficients, render))
            else
                values = render.(_smt_integer_weighted_terms(terms, coefficients))
                if kind === Lex
                    has_lex = true
                    append!(objectives, values)
                elseif kind === NValues
                    push!(objectives, _smt_integer_nvalues(values, (), false, check_time))
                elseif kind in (Minimum, Maximum)
                    extreme = _smt_integer_extremum_value(print, values, kind === Minimum, check_time)
                    push!(objectives, extreme)
                else
                    throw(ArgumentError("unsupported specialized affine integer objective $kind"))
                end
            end
        end
        push!(groups, start:length(objectives))
        append!(directions, fill(minimize, length(last(groups))))
    end
    costs = length(objectives) == 1 ? [_AFFINE_INTEGER_COST] : ["xcsp3_cost_$index" for index in eachindex(objectives)]
    return (; names = plan.names, symbols, assertions, objectives, directions, costs, groups, has_lex,
        nonlinear = nonlinear[],
        combination = plan.objectives.combination)
end

function _smt_weighted_model(plan, check_time)
    (; symbols, assertions, nonlinear, term_cost) = _smt_integer_formulation(plan, plan.hard, check_time)
    terms = String[_smt_integer(plan.lower)]
    for term in plan.terms
        check_time()
        (; value, admissible) = term_cost(term.evaluate)
        isnothing(admissible) || push!(assertions, admissible)
        term.evaluate isa _WeightedIntension && push!(assertions, "(>= $value 0)")
        push!(terms, value)
    end
    total = _smt_integer_total(terms)
    isnothing(plan.upper) || push!(assertions, "(< $total $(_smt_integer(plan.upper)))")
    return (; names = plan.names, symbols, assertions, objectives = [total], directions = [true],
        costs = [_AFFINE_INTEGER_COST], groups = [1:1], has_lex = false, nonlinear = nonlinear[],
        combination = :scalar)
end

function _smt_distributed_model(plan, check_time)
    if plan.weighted
        hard = filter(constraint -> !(constraint isa _WeightedTerm), plan.constraints)
        terms = filter(constraint -> constraint isa _WeightedTerm, plan.constraints)
        return _smt_weighted_model((; plan..., hard, terms), check_time)
    end
    (; symbols, assertions, nonlinear) = _smt_integer_formulation(plan, plan.constraints, check_time)
    return (; names = plan.names, symbols, assertions, nonlinear = nonlinear[],
        objectives = String[], costs = String[], combination = :scalar)
end

_smt_fuzzy_constant(::_RealNumber) = true
_smt_fuzzy_constant(::String) = false
_smt_fuzzy_constant(call::_RealCall) = all(_smt_fuzzy_constant, call.arguments)

_smt_fuzzy_rescale((value, denominator), scale) =
    scale == denominator ? value : "(* $(_smt_integer(div(scale, denominator))) $value)"

function _smt_fuzzy_align(parts)
    scale = foldl(lcm, last.(parts); init = big(1))
    return [_smt_fuzzy_rescale(part, scale) for part in parts], scale
end

function _smt_fuzzy_require!(checks, local_checks, when)
    isempty(local_checks) || push!(checks, "(=> $when $(_polynomial_connective("and", local_checks)))")
    return nothing
end

_smt_fuzzy_fractional_comparison(expression) = false
function _smt_fuzzy_fractional_comparison(expression::_RealCall)
    (; operator, arguments) = expression
    operator === :fdiv && !_smt_fuzzy_constant(last(arguments)) && return true
    if operator === :pow
        _smt_fuzzy_constant(last(arguments)) || return true
        degree = _smt_fuzzy_defined_value(last(arguments), Dict{String,Int}())
        return !isnothing(degree) && (degree < 0 ||
            _smt_fuzzy_fractional_comparison(first(arguments)))
    end
    if operator in (:sqrt, :nroot)
        return _smt_fuzzy_fractional_comparison(first(arguments))
    end
    operator === :if && return any(_smt_fuzzy_fractional_comparison, @view arguments[2:end])
    return operator in (:fdiv, :add, :sub, :neg, :mul, :abs, :sqr, :min, :max) &&
        any(_smt_fuzzy_fractional_comparison, arguments)
end

function _smt_fuzzy_fraction_binding(term, checks, auxiliary)
    name = "xcsp3_fraction_$(length(auxiliary)+1)"
    push!(auxiliary, name)
    push!(checks, "(= $name $term)")
    return name
end

function _smt_fuzzy_select_fraction(condition, yes, no, checks, auxiliary)
    return map(yes, no) do when_true, when_false
        _smt_fuzzy_fraction_binding("(ite $condition $when_true $when_false)", checks, auxiliary)
    end
end

Base.@nospecializeinfer function _smt_fuzzy_fraction(@nospecialize(expression), @nospecialize(render),
    @nospecialize(predicate), @nospecialize(finite_values), nonlinear, checks, auxiliary,
    @nospecialize(check_time))::Tuple{String,String}
    check_time()
    if !_smt_fuzzy_fractional_comparison(expression)
        value, scale = render(expression, checks)
        return value, _smt_integer(scale)
    end
    (; operator, arguments) = expression
    if operator === :if
        condition, positive, negative = arguments
        when = predicate(condition, checks)
        yes, no = map(((positive, when), (negative, "(not $when)"))) do (branch, guard)
            branch_checks = String[]
            value = _smt_fuzzy_fraction(branch, render, predicate, finite_values, nonlinear, branch_checks, auxiliary, check_time)
            _smt_fuzzy_require!(checks, branch_checks, guard)
            return value
        end
        return _smt_fuzzy_select_fraction(when, yes, no, checks, auxiliary)
    end
    fraction(argument) = _smt_fuzzy_fraction(argument, render, predicate, finite_values, nonlinear, checks, auxiliary, check_time)
    if operator in (:sqrt, :nroot, :pow)
        base = fraction(first(arguments))
        operator === :sqrt && return _smt_fuzzy_root(base, 2, auxiliary, nonlinear, checks)
        control = last(arguments)
        if _smt_fuzzy_constant(control)
            degree = _smt_fuzzy_constant_value(control, checks)
            return _smt_fuzzy_fraction_radical(operator, base, degree, nonlinear, checks, auxiliary)
        end
        value, scale = render(control, checks)
        choices = finite_values(control)
        targets = [_smt_integer(BigInt(degree * scale)) for degree in choices]
        push!(checks, _smt_integer_set(value, targets))
        parts = map(zip(choices, targets)) do (degree, target)
            check_time()
            local_checks = String[]
            part = _smt_fuzzy_fraction_radical(operator, base, degree, nonlinear, local_checks, auxiliary)
            _smt_fuzzy_require!(checks, local_checks, "(= $value $target)")
            return part
        end
        top = _smt_fuzzy_select_operand(value, targets, first.(parts), "0", check_time)
        bottom = _smt_fuzzy_select_operand(value, targets, last.(parts), "1", check_time)
        return _smt_fuzzy_fraction_binding(top, checks, auxiliary),
            _smt_fuzzy_fraction_binding(bottom, checks, auxiliary)
    end
    fractions = fraction.(arguments)
    if operator === :fdiv
        (top, bottom), (divisor, divisor_scale) = fractions
        push!(checks, "(not (= $divisor 0))")
        signed_top = "(ite (< $divisor 0) (- $top) $top)"
        numerator = "(* $signed_top $divisor_scale)"
        denominator = "(* $bottom $(_smt_integer_absolute(divisor)))"
    elseif operator in (:min, :max)
        order = operator === :min ? :le : :ge
        return foldl(fractions) do left, right
            check_time()
            when = _smt_fuzzy_compare_fraction(order, left, right)
            return _smt_fuzzy_select_fraction(when, left, right, checks, auxiliary)
        end
    elseif operator === :mul
        numerator = _polynomial_application("*", first.(fractions))
        denominator = _polynomial_application("*", last.(fractions))
    elseif operator in (:add, :sub)
        numerator, denominator = first(fractions)
        sign = operator === :add ? "+" : "-"
        for (top, bottom) in Iterators.drop(fractions, 1)
            check_time()
            combined = "($sign (* $numerator $bottom) (* $top $denominator))"
            numerator = _smt_fuzzy_fraction_binding(combined, checks, auxiliary)
            denominator = _smt_fuzzy_fraction_binding("(* $denominator $bottom)", checks, auxiliary)
        end
        return numerator, denominator
    else
        top, bottom = only(fractions)
        operator === :abs && return _smt_integer_absolute(top), bottom
        operator === :neg && return "(- $top)", bottom
        numerator, denominator = "(* $top $top)", "(* $bottom $bottom)"
    end
    return _smt_fuzzy_fraction_binding(numerator, checks, auxiliary),
        _smt_fuzzy_fraction_binding(denominator, checks, auxiliary)
end

function _smt_fuzzy_fraction_radical(operator, base, degree, nonlinear, checks, auxiliary)
    if operator === :nroot
        if !isinteger(degree) || degree <= 0
            push!(checks, "false")
            return "0", "1"
        end
        return _smt_fuzzy_root(base, numerator(degree), auxiliary, nonlinear, checks)
    end
    exponent = numerator(degree)
    abs(exponent) <= typemax(Int32) ||
        throw(ArgumentError("XCSP3 fuzzy SMT requires a signed 32-bit power numerator"))
    top, bottom = _smt_fuzzy_root(base, denominator(degree), auxiliary, nonlinear, checks)
    iszero(exponent) && return "1", "1"
    if exponent < 0
        positive_top = _smt_fuzzy_fraction_binding(_smt_integer_absolute(top), checks, auxiliary)
        push!(checks, "(< 0 $positive_top)")
        power = _polynomial_power(bottom, Int(-exponent))
        top = isodd(exponent) ? "(ite (< $top 0) (- $power) $power)" : power
        bottom = _polynomial_power(positive_top, Int(-exponent))
    else
        top = _polynomial_power(top, Int(exponent))
        bottom = _polynomial_power(bottom, Int(exponent))
    end
    return _smt_fuzzy_fraction_binding(top, checks, auxiliary),
        _smt_fuzzy_fraction_binding(bottom, checks, auxiliary)
end

function _smt_fuzzy_compare_fraction(operator, (left, left_scale), (right, right_scale))
    return _polynomial_compare(operator, ["(* $left $right_scale)", "(* $right $left_scale)"])
end

function _smt_fuzzy_fraction_predicate(operator, arguments, render, predicate, finite_values, nonlinear, checks, auxiliary, check_time)
    comparisons = String[]
    left = _smt_fuzzy_fraction(first(arguments), render, predicate, finite_values, nonlinear, checks, auxiliary, check_time)
    for argument in Iterators.drop(arguments, 1)
        local_checks = String[]
        right = _smt_fuzzy_fraction(argument, render, predicate, finite_values, nonlinear, local_checks, auxiliary, check_time)
        _smt_fuzzy_require!(checks, local_checks, _polynomial_connective("and", comparisons))
        push!(comparisons, _smt_fuzzy_compare_fraction(operator, left, right))
        left = right
    end
    return _polynomial_connective("and", comparisons)
end

function _smt_fuzzy_predicate(condition, render, scalar, domains, finite_values, nonlinear, checks, auxiliary, check_time)
    check_time()
    condition isa String && return _smt_integer_predicate(condition, scalar, domains, check_time)
    (; operator, arguments) = condition
    if operator in keys(_REAL_OPPOSITE)
        if any(_smt_fuzzy_fractional_comparison, arguments)
            nonlinear[] = true
            predicate(condition, local_checks) =
                _smt_fuzzy_predicate(condition, render, scalar, domains, finite_values, nonlinear, local_checks, auxiliary, check_time)
            return _smt_fuzzy_fraction_predicate(operator, arguments, render, predicate, finite_values, nonlinear, checks, auxiliary, check_time)
        end
        if operator === :eq && length(arguments) > 2
            parts = Tuple{String,BigInt}[]
            for argument in arguments
                local_checks = String[]
                part = render(argument, local_checks)
                if length(parts) < 2
                    append!(checks, local_checks)
                elseif !isempty(local_checks)
                    prefix, _ = _smt_fuzzy_align(parts)
                    _smt_fuzzy_require!(checks, local_checks, _polynomial_compare(:eq, prefix))
                end
                push!(parts, part)
            end
            values, _ = _smt_fuzzy_align(parts)
            return _polynomial_compare(operator, values)
        end
        values, _ = _smt_fuzzy_align([render(argument, checks) for argument in arguments])
        return _polynomial_compare(operator, values)
    end
    children = String[]
    for argument in arguments
        local_checks = String[]
        child = _smt_fuzzy_predicate(argument, render, scalar, domains, finite_values, nonlinear, local_checks, auxiliary, check_time)
        if isempty(children) || operator in (:not, :xor)
            append!(checks, local_checks)
        elseif operator === :or
            _smt_fuzzy_require!(checks, local_checks, "(not $(_polynomial_connective("or", children)))")
        elseif operator === :iff
            prefix_equal = length(children) == 1 ? "true" : _polynomial_application("=", children)
            _smt_fuzzy_require!(checks, local_checks, prefix_equal)
        else
            _smt_fuzzy_require!(checks, local_checks, _polynomial_connective("and", children))
        end
        push!(children, child)
    end
    return _polynomial_application(getproperty(_AFFINE_BOOLEAN_OPERATORS, operator), children)
end

_smt_fuzzy_references!(refs, expression::_RealNumber) = nothing
_smt_fuzzy_references!(refs, expression::String) = push!(refs, expression)
_smt_fuzzy_references!(refs, expression::_RealCall) =
    foreach(argument -> _smt_fuzzy_references!(refs, argument), expression.arguments)

_smt_fuzzy_needs_interval(::_RealNumber, _) = false
_smt_fuzzy_needs_interval(name::String, domains) = !(domains[name] isa Domain)

function _smt_fuzzy_needs_interval(expression::_RealCall, domains)
    (; operator, arguments) = expression
    # Branch predicates and remainder dividends already have finite-value rules.
    operator === :fmod && return _smt_fuzzy_needs_interval(last(arguments), domains)
    first_value = operator === :if ? 2 : 1
    return any(index -> _smt_fuzzy_needs_interval(arguments[index], domains), first_value:length(arguments))
end

_smt_fuzzy_interval(value::_RealNumber, _, _) = (value, value)
_smt_fuzzy_interval(name::String, domains, _) =
    map(bound -> isnothing(bound) ? nothing : _RealNumber(bound), _integer_hull(domains[name]))

function _smt_fuzzy_extreme_bound(extreme, bounds, require_all)
    defined = filter(!isnothing, bounds)
    return isempty(defined) || (require_all && length(defined) != length(bounds)) ? nothing : extreme(defined)
end

_smt_fuzzy_bound_sum(bounds) = any(isnothing, bounds) ? nothing : sum(bounds)
_smt_fuzzy_scale_bound(value, factor) = isnothing(value) ? nothing : value * factor

function _smt_fuzzy_product_interval((left_lo, left_hi), (right_lo, right_hi))
    infinity = _RealNumber(1, 0)
    left = (something(left_lo, -infinity), something(left_hi, infinity))
    right = (something(right_lo, -infinity), something(right_hi, infinity))
    # Infinity describes an unbounded endpoint. A zero factor still gives zero.
    lo, hi = extrema(iszero(a) || iszero(b) ? zero(_RealNumber) : a * b for a in left for b in right)
    return isfinite(lo) ? lo : nothing, isfinite(hi) ? hi : nothing
end

Base.@nospecializeinfer function _smt_fuzzy_interval(expression::_RealCall, domains, @nospecialize(check_time))
    check_time()
    (; operator, arguments) = expression
    if _smt_fuzzy_constant(expression)
        value = _smt_fuzzy_defined_value(expression, Dict{String,Int}())
        return value, value
    elseif operator === :if
        yes = _smt_fuzzy_interval(arguments[2], domains, check_time)
        no = _smt_fuzzy_interval(arguments[3], domains, check_time)
        return _smt_fuzzy_extreme_bound(minimum, (first(yes), first(no)), true),
            _smt_fuzzy_extreme_bound(maximum, (last(yes), last(no)), true)
    elseif operator === :mul
        bounds = (_smt_fuzzy_interval(argument, domains, check_time) for argument in arguments)
        return foldl(_smt_fuzzy_product_interval, bounds)
    elseif operator in (:min, :max, :add, :sub, :neg, :abs, :sqr)
        bounds = [_smt_fuzzy_interval(argument, domains, check_time) for argument in arguments]
        lower, upper = first.(bounds), last.(bounds)
        if operator in (:min, :max)
            extreme = operator === :min ? minimum : maximum
            return _smt_fuzzy_extreme_bound(extreme, lower, operator === :min),
                _smt_fuzzy_extreme_bound(extreme, upper, operator === :max)
        elseif operator === :add
            return _smt_fuzzy_bound_sum(lower), _smt_fuzzy_bound_sum(upper)
        elseif operator === :sub
            return _smt_fuzzy_bound_sum((lower[1], _smt_fuzzy_scale_bound(upper[2], -1))),
                _smt_fuzzy_bound_sum((upper[1], _smt_fuzzy_scale_bound(lower[2], -1)))
        elseif operator === :neg
            return _smt_fuzzy_scale_bound(only(upper), -1), _smt_fuzzy_scale_bound(only(lower), -1)
        end
        lo, hi = only(bounds)
        least = !isnothing(lo) && lo > 0 ? lo : !isnothing(hi) && hi < 0 ? -hi : zero(_RealNumber)
        greatest = isnothing(lo) || isnothing(hi) ? nothing : max(abs(lo), abs(hi))
        return operator === :sqr ? (least^2, isnothing(greatest) ? nothing : greatest^2) : (least, greatest)
    elseif operator === :fdiv && _smt_fuzzy_constant(last(arguments))
        divisor = _smt_fuzzy_defined_value(last(arguments), Dict{String,Int}())
        if !isnothing(divisor) && !iszero(divisor)
            lo, hi = _smt_fuzzy_interval(first(arguments), domains, check_time)
            divisor < 0 && ((lo, hi) = (hi, lo))
            return _smt_fuzzy_scale_bound(lo, inv(divisor)), _smt_fuzzy_scale_bound(hi, inv(divisor))
        end
    end
    return nothing, nothing
end

function _smt_fuzzy_interval_values(lower, upper, scale, rows_left, check_time)
    lo, hi = ceil(BigInt, lower * scale), floor(BigInt, upper * scale)
    _valued_table_charge!(rows_left, max(big(0), hi - lo + 1))
    return _RealNumber[(check_time(); index // scale) for index in lo:hi]
end

struct _NonFiniteFuzzyOperand <: Exception end

Base.@nospecializeinfer function _smt_fuzzy_finite_values(@nospecialize(expression),
    domains, rows_left, scales, @nospecialize(check_time))::Vector{_RealNumber}
    check_time()
    if expression isa _RealCall && haskey(scales.quotients, expression)
        return _RealNumber[scales.quotients[expression]]
    end
    refs = Set{String}()
    _smt_fuzzy_references!(refs, expression)
    names = sort!(collect(refs))
    if any(name -> !(domains[name] isa Domain), names)
        expression isa _RealCall || throw(_NonFiniteFuzzyOperand())
        if expression.operator === :if
            # The predicate selects a branch and need not have a finite domain itself.
            yes = _smt_fuzzy_finite_values(expression.arguments[2], domains, rows_left, scales, check_time)
            no = _smt_fuzzy_finite_values(expression.arguments[3], domains, rows_left, scales, check_time)
            return sort!(union(yes, no))
        elseif expression.operator === :fmod
            divisor = last(expression.arguments)
            divisors = _smt_fuzzy_finite_values(divisor, domains, rows_left, scales, check_time)
            return _smt_fuzzy_residue_values(scales.residues[expression], divisors, rows_left, check_time)
        elseif expression.operator in (:min, :max) && _smt_fuzzy_needs_interval(expression, domains)
            lower, upper = _smt_fuzzy_interval(expression, domains, check_time)
            if !isnothing(lower) && !isnothing(upper)
                return _smt_fuzzy_interval_values(lower, upper, scales.extrema[expression], rows_left, check_time)
            end
        end
        arguments = [_smt_fuzzy_finite_values(argument, domains, rows_left, scales, check_time)
            for argument in expression.arguments]
        _valued_table_charge!(rows_left, prod(big(length(values)) for values in arguments))
        values = Set{_RealNumber}()
        assignment = Dict{String,Int}()
        for operands in Iterators.product(arguments...)
            check_time()
            ground = _RealCall(expression.operator, collect(operands))
            value = _smt_fuzzy_defined_value(ground, assignment)
            isnothing(value) || push!(values, value)
        end
        return sort!(collect(values))
    end
    space = big(1)
    for name in names
        check_time()
        domain = domains[name]
        space *= sum(_domain_cardinality, domain)
    end
    _valued_table_charge!(rows_left, space)
    assignment = Dict{String,DomainInteger}(name => first(_domain_bounds(first(domains[name]))) for name in names)
    positions = ones(Int, length(names))
    values = Set{_RealNumber}()
    while true
        check_time()
        value = _smt_fuzzy_defined_value(expression, assignment)
        isnothing(value) || push!(values, value)
        _advance_search!(assignment, names, domains, positions) || break
    end
    return sort!(collect(values))
end

function _smt_fuzzy_residue_values(dividend_scale, divisors, rows_left, check_time)
    values = Set{_RealNumber}()
    for divisor in divisors
        check_time()
        iszero(divisor) && continue
        scale = lcm(dividend_scale, denominator(divisor))
        magnitude = abs(BigInt(divisor * scale))
        # Every remainder is a difference between a dividend lattice point and a divisor multiple.
        step = gcd(div(scale, dividend_scale), magnitude)
        width = div(magnitude, step) - 1
        _valued_table_charge!(rows_left, 2width + 1)
        for index in -width:width
            check_time()
            push!(values, (index * step) // scale)
        end
    end
    return sort!(collect(values))
end

function _smt_fuzzy_defined_value(expression, assignment)
    try
        return _fuzzy_number(expression, assignment)
    catch error
        error isa ArgumentError || rethrow()
        return nothing
    end
end

Base.@nospecializeinfer function _smt_fuzzy_alternatives(@nospecialize(branch),
    (control, control_scale), choices, checks, @nospecialize(check_time))::Tuple{String,BigInt}
    targets = [_smt_integer(BigInt(choice * control_scale)) for choice in choices]
    push!(checks, _smt_integer_set(control, targets))
    parts = map(zip(choices, targets)) do (choice, target)
        check_time()
        local_checks = String[]
        result = branch(choice, local_checks)
        if !isempty(local_checks)
            _smt_fuzzy_require!(checks, local_checks, "(= $control $target)")
        end
        return result
    end
    values, scale = _smt_fuzzy_align(parts)
    return _smt_fuzzy_select_operand(control, targets, values, "0", check_time), scale
end

function _smt_fuzzy_select_operand(control, targets, values, fallback, check_time)
    return sprint() do io
        print(io, "(let ((selected_operand ", control, ")) ")
        for (target, value) in zip(targets, values)
            check_time()
            print(io, "(ite (= selected_operand $target) $value ")
        end
        print(io, fallback, repeat(")", length(targets) + 1))
    end
end

function _smt_fuzzy_divide((value, scale), divisor)
    factor = _smt_integer(sign(numerator(divisor)) * denominator(divisor))
    return "(* $factor $value)", scale * abs(numerator(divisor))
end

function _smt_fuzzy_root((value, scale), degree, auxiliary, nonlinear, checks)
    0 < degree <= typemax(Int32) || throw(ArgumentError("XCSP3 fuzzy SMT requires a positive 32-bit root degree"))
    degree == 1 && return value, scale
    # For every assignment, a rational root's reduced denominator divides the input scale.
    root = "xcsp3_root_$(length(auxiliary)+1)"
    push!(auxiliary, root)
    nonlinear[] = true
    scale_term = scale isa String ? scale : _smt_integer(scale)
    weight = scale_term == "1" ? "1" : _polynomial_power(scale_term, Int(degree)-1)
    push!(checks, "(= $(_polynomial_power(root, Int(degree))) (* $weight $value))")
    iseven(degree) && push!(checks, "(<= 0 $root)")
    return root, scale
end

function _smt_fuzzy_negative_power(base, degree, base_values, checks, check_time)
    values = Dict{_RealNumber,_RealNumber}()
    for candidate in base_values
        check_time()
        value = try
            _fuzzy_power(candidate, degree)
        catch error
            error isa ArgumentError || rethrow()
            continue
        end
        values[candidate] = value
    end
    choices = sort!(collect(keys(values)))
    return _smt_fuzzy_alternatives(base, choices, checks, check_time) do candidate, _
        value = values[candidate]
        return _smt_integer(numerator(value)), denominator(value)
    end
end

Base.@nospecializeinfer function _smt_fuzzy_radical(operator, base, degree, auxiliary, nonlinear, checks,
    @nospecialize(finite_bases), @nospecialize(check_time))::Tuple{String,BigInt}
    if operator === :pow
        exponent = numerator(degree)
        abs(exponent) <= typemax(Int32) ||
            throw(ArgumentError("XCSP3 fuzzy SMT requires a signed 32-bit power numerator"))
        exponent < 0 && return _smt_fuzzy_negative_power(base, degree, finite_bases(), checks, check_time)
        value, scale = _smt_fuzzy_root(base, denominator(degree), auxiliary, nonlinear, checks)
        nonlinear[] |= exponent > 1
        return iszero(exponent) ? ("1", big(1)) : (_polynomial_power(value, Int(exponent)), scale^Int(exponent))
    end
    if !isinteger(degree) || degree <= 0
        push!(checks, "false")
        return "0", big(1)
    end
    return _smt_fuzzy_root(base, numerator(degree), auxiliary, nonlinear, checks)
end

function _smt_fuzzy_constant_value(expression, checks)
    value = _smt_fuzzy_defined_value(expression, Dict{String,Int}())
    if isnothing(value)
        push!(checks, "false")
        return zero(_RealNumber)
    end
    return value
end

function _smt_fuzzy_affine_form(expression, slots)
    _smt_integer_affine_shape(expression) || return nothing
    try
        return _affine_real(expression, slots)
    catch error
        error isa _NonAffineReal || rethrow()
        return nothing
    end
end

function _smt_fuzzy_affine_quotient(numerator_expression, divisor, slots)
    isnothing(divisor) && return nothing
    numerator = _smt_fuzzy_affine_form(numerator_expression, slots)
    isnothing(numerator) && return nothing
    index, coefficient = first(divisor.terms)
    ratio = get(numerator.terms, index, zero(_RealNumber)) / coefficient
    scaled = _real_scale(divisor, ratio)
    return numerator.constant == scaled.constant && numerator.terms == scaled.terms ? ratio : nothing
end

# The expression tree is data. Avoid inferring a new recursive compiler for every caller closure.
Base.@nospecializeinfer function _smt_fuzzy_expression(@nospecialize(expression), @nospecialize(scalar),
    domains, nonlinear, checks, rows_left, auxiliary, scales, @nospecialize(check_time))::Tuple{String,BigInt}
    check_time()
    expression isa String && return scalar(expression), big(1)
    if _smt_fuzzy_constant(expression)
        constant = _smt_fuzzy_constant_value(expression, checks)
        return _smt_integer(numerator(constant)), denominator(constant)
    end
    render(value, local_checks) =
        _smt_fuzzy_expression(value, scalar, domains, nonlinear, local_checks, rows_left, auxiliary,
            scales, check_time)
    current(value) = render(value, checks)
    (; operator, arguments) = expression
    if operator === :if
        condition, positive, negative = arguments
        finite_values(control) = _smt_fuzzy_finite_values(control, domains, rows_left, scales, check_time)
        predicate = _smt_fuzzy_predicate(condition, render, scalar, domains, finite_values, nonlinear, checks, auxiliary, check_time)
        branches = map(((positive, predicate), (negative, "(not $predicate)"))) do (branch, when)
            branch_checks = String[]
            result = render(branch, branch_checks)
            _smt_fuzzy_require!(checks, branch_checks, when)
            return result
        end
        (yes, no), scale = _smt_fuzzy_align(branches)
        return "(ite $predicate $yes $no)", scale
    elseif operator in (:sqrt, :nroot, :pow)
        base_expression = first(arguments)
        base = current(base_expression)
        operator === :sqrt && return _smt_fuzzy_root(base, 2, auxiliary, nonlinear, checks)
        stored_bases = Ref{Union{Nothing,Vector{_RealNumber}}}(nothing)
        function finite_bases()
            values = stored_bases[]
            if isnothing(values)
                values = _smt_fuzzy_finite_values(base_expression, domains, rows_left, scales, check_time)
                stored_bases[] = values
            end
            return values
        end
        exponent = last(arguments)
        if _smt_fuzzy_constant(exponent)
            literal = _smt_fuzzy_constant_value(exponent, checks)
            return _smt_fuzzy_radical(operator, base, literal, auxiliary, nonlinear, checks, finite_bases, check_time)
        end
        term = current(exponent)
        choices = _smt_fuzzy_finite_values(exponent, domains, rows_left, scales, check_time)
        operator === :nroot && filter!(value -> isinteger(value) && value > 0, choices)
        return _smt_fuzzy_alternatives(term, choices, checks, check_time) do degree, local_checks
            _smt_fuzzy_radical(operator, base, degree, auxiliary, nonlinear, local_checks, finite_bases, check_time)
        end
    elseif operator in (:fdiv, :fmod)
        left, right = arguments
        numerator_term = current(left)
        constant = _smt_fuzzy_constant(right)
        divisor_form = constant ? nothing : _smt_fuzzy_affine_form(right, scales.slots)
        if constant || (!isnothing(divisor_form) && isempty(divisor_form.terms))
            divisor = constant ? _smt_fuzzy_constant_value(right, checks) : divisor_form.constant
            if iszero(divisor)
                push!(checks, "false")
                if operator === :fmod
                    scales.residues[expression] = last(numerator_term)
                else
                    scales.quotients[expression] = zero(_RealNumber)
                end
                return "0", big(1)
            end
            operator === :fdiv && return _smt_fuzzy_divide(numerator_term, divisor)
            scales.residues[expression] = last(numerator_term)
            scale = lcm(last(numerator_term), denominator(divisor))
            value = _smt_fuzzy_rescale(numerator_term, scale)
            bound = _smt_integer(abs(BigInt(divisor * scale)))
            return "(let ((dividend $value)) $(_smt_signed_remainder(bound)))", scale
        end
        divisor_term = current(right)
        if operator === :fdiv
            ratio = if first(numerator_term) == first(divisor_term)
                last(divisor_term) // last(numerator_term)
            else
                _smt_fuzzy_affine_quotient(left, divisor_form, scales.slots)
            end
            if !isnothing(ratio)
                push!(checks, "(not (= $(first(divisor_term)) 0))")
                scales.quotients[expression] = ratio
                return _smt_integer(numerator(ratio)), denominator(ratio)
            end
            divisors = filter!(!iszero, _smt_fuzzy_finite_values(right, domains, rows_left, scales, check_time))
            return _smt_fuzzy_alternatives(divisor_term, divisors, checks, check_time) do divisor, _
                _smt_fuzzy_divide(numerator_term, divisor)
            end
        end
        scales.residues[expression] = last(numerator_term)
        (value, bound_term), scale = _smt_fuzzy_align((numerator_term, divisor_term))
        bound = _smt_integer_absolute(bound_term)
        push!(checks, "(not (= $bound_term 0))")
        nonlinear[] = true
        remainder = _smt_signed_remainder(bound)
        return "(let ((dividend $value)) $remainder)", scale
    elseif operator in (:mul, :sqr)
        parts = current.(arguments)
        if operator === :sqr
            value, scale = only(parts)
            nonlinear[] = true
            return _polynomial_power(value, 2), scale^2
        end
        nonlinear[] |= count(argument -> !_smt_fuzzy_constant(argument), arguments) > 1
        return _polynomial_application("*", first.(parts)), prod(last, parts)
    elseif operator in (:abs, :neg, :add, :sub, :min, :max)
        values, scale = _smt_fuzzy_align(current.(arguments))
        operator === :abs && return _smt_integer_absolute(only(values)), scale
        if operator in (:min, :max)
            scales.extrema[expression] = scale
            return _smt_integer_extremum_value(print, values, operator === :min, check_time), scale
        end
        return _polynomial_application(operator === :add ? "+" : "-", values), scale
    end
    throw(ArgumentError("unsupported XCSP3 fuzzy SMT operator $operator with variable operands"))
end

function _smt_fuzzy_table(table, degrees, scalar, check_time)
    scale = denominator(table.fallback)
    for degree in degrees
        check_time()
        scale = lcm(scale, denominator(degree))
    end
    return _smt_integer_table(table, scalar, degree -> BigInt(degree * scale), check_time), scale
end

_smt_fuzzy_term(table::_ValuedUnary, scalar, _, _, _, _, _, _, check_time) =
    _smt_fuzzy_table(table, (degree for (_, _, degree, _) in table.intervals), scalar, check_time)
_smt_fuzzy_term(table::_ValuedTuples, scalar, _, _, _, _, _, _, check_time) =
    _smt_fuzzy_table(table, (degree for (degree, _) in values(table.entries)), scalar, check_time)
_smt_fuzzy_term(term::_FuzzyIntension, scalar, domains, nonlinear, checks, rows_left, auxiliary, scales,
    check_time) = _smt_fuzzy_expression(term.expression, scalar, domains, nonlinear, checks, rows_left,
        auxiliary, scales, check_time)

function _smt_fuzzy_formulation(plan, check_time)
    (; slots, symbols, assertions, nonlinear, scalar) = _smt_integer_formulation(plan, (), check_time)
    rows_left = Ref(plan.table_entries_remaining)
    auxiliary = String[]
    scales = (; slots, residues = IdDict{_RealCall,BigInt}(), extrema = IdDict{_RealCall,BigInt}(),
        quotients = IdDict{_RealCall,_RealNumber}())
    return (; symbols, assertions, nonlinear, scalar, rows_left, auxiliary, scales)
end

function _smt_fuzzy_model(plan, check_time)
    (; symbols, assertions, nonlinear, scalar, rows_left, auxiliary, scales) = _smt_fuzzy_formulation(plan, check_time)
    parts = [_smt_fuzzy_term(term, scalar, plan.domains, nonlinear, assertions, rows_left, auxiliary,
            scales, check_time)
        for term in plan.terms]
    values, objective_scale = _smt_fuzzy_align(parts)
    upper = _smt_integer(objective_scale)
    for (value, term) in zip(values, plan.terms)
        check_time()
        term isa _FuzzyIntension && push!(assertions, "(and (<= 0 $value) (<= $value $upper))")
    end
    minimum_degree = isempty(values) ? upper : _smt_integer_extremum_value(print, values, true, check_time)
    return (; names = plan.names, symbols, auxiliary, assertions, objectives = [minimum_degree], directions = [false],
        costs = [_AFFINE_INTEGER_COST], groups = [1:1], has_lex = false, nonlinear = nonlinear[],
        combination = :scalar, objective_scale)
end

function _smt_fuzzy_fraction_model(plan, check_time)
    (; symbols, assertions, nonlinear, scalar, rows_left, auxiliary, scales) = _smt_fuzzy_formulation(plan, check_time)
    render(expression, checks) = _smt_fuzzy_expression(expression, scalar, plan.domains, nonlinear,
        checks, rows_left, auxiliary, scales, check_time)
    finite_values(control) = _smt_fuzzy_finite_values(control, plan.domains, rows_left, scales, check_time)
    predicate(condition, checks) = _smt_fuzzy_predicate(condition, render, scalar, plan.domains,
        finite_values, nonlinear, checks, auxiliary, check_time)
    fractions = Tuple{String,String}[]
    for term in plan.terms
        check_time()
        parts = if term isa _FuzzyIntension && _smt_fuzzy_fractional_comparison(term.expression)
            nonlinear[] = true
            _smt_fuzzy_fraction(term.expression, render, predicate, finite_values, nonlinear, assertions, auxiliary, check_time)
        else
            value, scale = _smt_fuzzy_term(term, scalar, plan.domains, nonlinear, assertions, rows_left,
                auxiliary, scales, check_time)
            (value, _smt_integer(scale))
        end
        if term isa _FuzzyIntension
            top, bottom = parts
            push!(assertions, "(and (<= 0 $top) (<= $top $bottom))")
        end
        push!(fractions, parts)
    end
    return (; names = plan.names, symbols, auxiliary, assertions, nonlinear = nonlinear[],
        objectives = (), costs = (), combination = :scalar, fractions)
end

function _smt_fuzzy_threshold(model, degree, check_time)
    isempty(model.fractions) && return degree < 1 ? "true" : "false"
    threshold = (_smt_integer(numerator(degree)), _smt_integer(denominator(degree)))
    return _polynomial_connective("and", [(check_time(); _smt_fuzzy_compare_fraction(:gt, parts, threshold))
        for parts in model.fractions])
end

function _smt_fuzzy_prepare_model(plan, check_time)
    try
        return _smt_fuzzy_model(plan, check_time)
    catch error
        error isa _NonFiniteFuzzyOperand && any(term -> term isa _FuzzyIntension &&
            _smt_fuzzy_fractional_comparison(term.expression), plan.terms) || rethrow()
        return _smt_fuzzy_fraction_model(plan, check_time)
    end
end

@testitem "XCSP3 SMT certifies the implicit global weighted cost" tags=[:integer_smt, :weighted] begin
    using XCSP3
    begin
        import z3_jll
        n = big(typemax(Int)) + 3
        source = """
            <instance format="XCSP3" type="WCSP"><variables>
              <var id="x">-infinity..+infinity</var>
            </variables><constraints lb="3" ub="7">
              <intension>ge(x,$n)</intension>
              <intension type="soft">dist(x,$(n+2))</intension>
              <intension type="soft" violationCost="4">ge(x,$(n+2))</intension>
              <extension type="soft" defaultCost="7"><list>x</list>
                <tuples cost="2">$(n+2)..+infinity</tuples>
              </extension>
            </constraints></instance>
            """
        model = parse_instance(source)
        leaf(tag, text; attrs=Dict{String,String}()) = CoreElement(tag, attrs, text, CoreElement[])
        node(tag, attrs, children) = CoreElement(tag, attrs, "", children)
        function authored(bound)
            variable = GenericVariable("x", :integer,
                leaf("var", "-infinity..+infinity"; attrs=Dict("id" => "x")))
            metadata = node("instance", Dict{String,String}(),
                [node("constraints", Dict("lb" => "3", "ub" => bound), CoreElement[])])
            soft = Dict("type" => "soft")
            fixed = merge(soft, Dict("violationCost" => "4"))
            table = merge(soft, Dict("defaultCost" => "7"))
            return Instance(; type="WCSP", variables=[variable],
                constraints=[
                    IntensionConstraint("bound", "ge(x,$n)"),
                    CoreConstraint(nothing, :intension, (; element=leaf("intension", "dist(x,$(n+2))"; attrs=soft)), soft),
                    CoreConstraint(nothing, :intension, (; element=leaf("intension", "ge(x,$(n+2))"; attrs=fixed)), fixed),
                    CoreConstraint(nothing, :extension, (; element=node("extension", table,
                        [leaf("list", "x"), leaf("tuples", "$(n+2)..+infinity"; attrs=Dict("cost" => "2"))])), table),
                ],
                annotations=Dict{String,Any}("source" => metadata))
        end
        generated = authored("7")
        generated_xml = write_instance(generated; preserve_structure=false)
        @test occursin("<constraints lb=\"3\" ub=\"7\">", generated_xml)
        @test occursin("<tuples cost=\"2\">$(n+2)..+infinity</tuples>", generated_xml)
        expected = Dict("x" => n+2)
        for instance in (model, parse_instance(write_instance(model; preserve_structure = false)),
                parse_instance_json(write_instance_json(model)), generated, parse_instance(generated_xml),
                parse_instance_json(write_instance_json(generated; preserve_structure=false)))
            result = solve_affine_integer(instance; time_limit_sec = 60)
            @test result.optimality_proven && result.objective_value == result.objective_bound == 5
            @test result.assignment == expected && verify_weighted_solution(instance, expected, 5)
            @test verify_affine_integer_solution(instance, expected; objective_value = 5,
                require_optimality = true, time_limit_sec = 60)
            witness = IntegerSolution(:optimum, ["x"], [n+2]; cost=5)
            @test validate_solution(witness; instance)
            @test verify_solution(instance, parse_solution(write_solution(witness); instance);
                smt_optimality=true, time_limit_sec=60) ==
                (; feasible=true, objective_value=5, cost_matches=true, optimality=:proven)
        end
        @test_throws ArgumentError solve_affine_integer(authored("invalid"); time_limit_sec=60)
        @test !verify_affine_integer_solution(model, Dict("x" => n+3);
            require_optimality = true, time_limit_sec = 60)
        @test !verify_affine_integer_solution(model, Dict("x" => n+4))
        @test !verify_affine_integer_solution(model, expected; objective_value = 4)
        @test_throws ArgumentError solve_affine_integer(model; max_table_entries = 0, time_limit_sec = 60)
        impossible = parse_instance(replace(source, "ub=\"7\"" => "ub=\"5\""))
        @test solve_affine_integer(impossible; time_limit_sec = 60).infeasibility_proven
        @test !verify_affine_integer_solution(impossible, expected)
        no_upper = parse_instance(replace(source, "ub=\"7\"" => "ub=\"+infinity\""))
        @test solve_affine_integer(no_upper; time_limit_sec = 60).objective_value == 5
    end
end

function _smt_integer_prepare(instance, max_variables; max_grammar_work, max_table_entries,
    check_time = Returns(nothing))
    check_time()
    domain_type = _integer_witness_domain_type(instance)
    try
        if instance.type == "WCSP"
            plan = _prepare_weighted(instance, max_variables, max_table_entries; domain_type)
            return plan, _smt_weighted_model(plan, check_time)
        elseif instance.type == "FCSP"
            plan = _prepare_fuzzy(instance, max_variables, max_table_entries; domain_type)
            return plan, _smt_fuzzy_prepare_model(plan, check_time)
        elseif instance.type in ("DisCSP", "DisWCSP")
            _has_symbolic_variables(instance) && throw(ArgumentError("XCSP3 distributed SMT requires integer variables"))
            plan = _prepare_distributed(instance, max_variables, max_table_entries, 0; domain_type, check_time)
            return plan, _smt_distributed_model(plan, check_time)
        end
        plan = _prepare_integer_search(instance, max_variables; max_grammar_work, domain_type)
        return plan, _smt_integer_model(instance, plan, check_time)
    catch error
        error isa _NonFiniteFuzzyOperand &&
            throw(ArgumentError("XCSP3 fuzzy SMT requires a finitely valued controlling operand"))
        error isa _NonAffineReal || rethrow()
        throw(ArgumentError(error.message))
    end
end

struct _SMTPreparationTimeout <: Exception end

_smt_integer_deadline(started, seconds) =
    () -> ((time_ns() - started) / 1e9 < seconds || throw(_SMTPreparationTimeout()))

_smt_integer_symbols(model) = Iterators.flatten((model.symbols, get(model, :auxiliary, ())))

function _smt_integer_script(model)
    script = join("(declare-const $symbol Int)\n" for symbol in _smt_integer_symbols(model)) *
        join("(assert $assertion)\n" for assertion in model.assertions)
    return script * join("(declare-const $cost Int)\n(assert (= $cost $objective))\n"
        for (cost, objective) in zip(model.costs, model.objectives))
end

_smt_integer_better(minimize, lhs, rhs) = "($(minimize ? "<" : ">") $lhs $rhs)"

function _smt_integer_priority(directions, candidates, thresholds)
    predicate = "false"
    for (minimize, lhs, rhs) in Iterators.reverse(zip(directions, candidates, thresholds))
        better = _smt_integer_better(minimize, lhs, rhs)
        predicate = "(or $better (and (= $lhs $rhs) $predicate))"
    end
    return predicate
end

function _smt_integer_dominance(model, candidates, thresholds)
    strict = String[]
    weak = String[]
    for group in model.groups
        left, right = view(candidates, group), view(thresholds, group)
        better = _smt_integer_priority(view(model.directions, group), left, right)
        equal = _polynomial_connective("and", ["(= $a $b)" for (a, b) in zip(left, right)])
        push!(strict, better)
        push!(weak, "(or $better $equal)")
    end
    return _polynomial_connective("and", [weak; _polynomial_connective("or", strict)])
end

function _smt_integer_objective_scores(model, cost)
    isnothing(cost) && return BigInt[]
    hasproperty(model, :objective_scale) && return [BigInt(cost * model.objective_scale)]
    groups = model.combination === :scalar ? (cost,) : cost
    return BigInt[component for group in groups for component in (group isa Tuple ? group : (group,))]
end

function _smt_integer_improvement(model, cost)
    thresholds = _smt_integer.(_smt_integer_objective_scores(model, cost))
    model.combination === :pareto && return _smt_integer_dominance(model, model.costs, thresholds)
    return _smt_integer_priority(model.directions, model.costs, thresholds)
end

function _smt_integer_improvement_query(model, cost)
    improvement = _smt_integer_improvement(model, cost)
    return _smt_integer_script(model) * "(assert $improvement)\n"
end

function _prove_smt_weighted_optimum(plan, cost, max_steps, time_limit_sec)
    prepare(check_time) = (plan, _smt_weighted_model(plan, check_time))
    return _prove_smt_scalar_integer_optimum(prepare, cost, max_steps, time_limit_sec)
end

function _prove_smt_cop_optimum(instance, assignment, cost, max_steps, time_limit_sec; max_grammar_work)
    function prepare(check_time)
        check_time()
        plan = _prepare_integer_search(instance, 10000; max_grammar_work,
            domain_type = _integer_witness_domain_type(instance))
        required = Set{String}()
        objective = only(instance.objectives)
        layouts = _solution_array_layouts(instance)
        terms = if objective isa Union{MinimizeObjective,MaximizeObjective} && objective.type == Expression
            (parse_expression(objective.expression),)
        else
            (; terms, coefficients) = _specialized_objective(objective, layouts)
            (terms, coefficients)
        end
        for source in (plan.constraints, terms)
            _quantified_scope!(required, source, plan.domains, identity)
        end
        for name in plan.names
            if name in required && !haskey(assignment, name)
                throw(ArgumentError("solution is missing a required value for $name"))
            end
        end
        return plan, _smt_integer_model(instance, plan, check_time)
    end
    return _prove_smt_scalar_integer_optimum(prepare, cost, max_steps, time_limit_sec)
end

function _prove_smt_scalar_integer_optimum(prepare, cost, max_steps, time_limit_sec)
    (iszero(time_limit_sec) || iszero(max_steps)) && return :budget_exceeded
    started = time_ns()
    plan, model = try
        prepare(_smt_integer_deadline(started, time_limit_sec))
    catch error
        error isa _SMTPreparationTimeout && return :budget_exceeded
        error isa _NonAffineReal && throw(ArgumentError(error.message))
        rethrow()
    end
    symbols = [model.symbols; model.costs]
    response = _smt_integer_run(_smt_integer_improvement_query(model, cost), started, time_limit_sec, max_steps;
        symbols, model.nonlinear)
    if response.status === :feasible
        values = _polynomial_values(_polynomial_sexpression(response.values), symbols)
        witness = _smt_integer_witness(plan, model, values)
        improves = only(model.directions) ? witness.cost < cost : witness.cost > cost
        improves || error("the affine integer solver returned a non-improving XCSP3 assignment")
        return :refuted
    end
    response.status === :infeasible && return :proven
    return response.status in (:resource_limit, :time_limit) ? :budget_exceeded : :unverified
end

function _affine_integer_query end
function _with_affine_integer_query end

function _smt_integer_milliseconds(started, seconds)
    remaining = seconds - (time_ns() - started) / 1e9
    remaining > 0 || return 0
    return max(1, floor(Int, min(1000 * remaining, typemax(Int32))))
end

function _smt_integer_run(script, started, seconds, max_steps; symbols = String[], mode = :decision,
    quantified = false, nonlinear = false, cost = _AFFINE_INTEGER_COST)
    milliseconds = _smt_integer_milliseconds(started, seconds)
    iszero(milliseconds) && return (; status = :time_limit, values = nothing)
    applicable(_affine_integer_query, script, symbols, milliseconds, max_steps, mode) ||
        throw(ArgumentError("load z3_jll to use the XCSP3 affine integer profile"))
    return _affine_integer_query(script, symbols, milliseconds, max_steps, mode; quantified, nonlinear, cost)
end

function _smt_integer_result(model, status, witness = nothing; steps_proven = 0, upper_bound = nothing)
    cost = isnothing(witness) ? nothing : witness.cost
    result = (; status, assignment = isnothing(witness) ? nothing : witness.assignment,
        objective_value = cost, objective_bound = status === :optimal ? cost : upper_bound,
        optimality_proven = status in (:optimal, :pareto_optimal), infeasibility_proven = status === :infeasible,
        unbounded_proven = status === :unbounded)
    if get(model, :has_lex, false) && model.combination !== :pareto
        result = (; result..., lexicographic_blocks = length(model.objectives),
            lexicographic_blocks_proven = steps_proven)
    end
    model.combination === :scalar && return result
    priorities_proven = count(group -> last(group) <= steps_proven, get(model, :groups, ()))
    return (; result..., objective_combination = model.combination, priorities_proven,
        pareto_proven = status === :pareto_optimal, pareto_empty_proven = status === :no_pareto_optimum)
end

function _smt_fuzzy_source_degree(plan, assignment)
    _valid_valued_assignment(plan, assignment) || return nothing
    try
        return _fuzzy_value(plan, assignment)
    catch error
        error isa ArgumentError || rethrow()
        return nothing
    end
end

function _smt_integer_source_witness(plan, model, assignment)
    if hasproperty(model, :objective_scale)
        cost = _smt_fuzzy_source_degree(plan, assignment)
        return isnothing(cost) ? nothing : (; cost)
    end
    _valid_valued_assignment(plan, assignment) || return nothing
    if hasproperty(plan, :factors)
        value = _distributed_value(plan, assignment)
        return isnothing(value) ? nothing : (; cost = plan.weighted ? value : nothing)
    elseif hasproperty(plan, :terms)
        cost = _weighted_value(plan, assignment)
        return isnothing(cost) ? nothing : (; cost)
    end
    _integer_constraints_hold(plan, assignment) || return nothing
    return (; cost = isempty(model.objectives) ? nothing : plan.objectives.evaluate(assignment))
end

function _verify_smt_fuzzy_solution(instance, assignment, objective_value, require_optimality, started,
    time_limit_sec, max_steps, max_variables, max_table_entries)
    plan = _prepare_fuzzy(instance, max_variables, max_table_entries;
        domain_type = _integer_witness_domain_type(instance))
    degree = _smt_fuzzy_source_degree(plan, assignment)
    isnothing(degree) && return false
    if !isnothing(objective_value)
        (objective_value isa Rational || _is_xcsp_integer(objective_value)) && degree == objective_value || return false
    end
    require_optimality || return true
    return _smt_fuzzy_improvement(plan, degree, started, time_limit_sec, max_steps).status === :infeasible
end

function _smt_fuzzy_improvement(plan, degree, started, time_limit_sec, max_steps; extract_witness = false)
    iszero(max_steps) && return (; status = :resource_limit, cost = nothing)
    check_time = _smt_integer_deadline(started, time_limit_sec)
    model, query = try
        model = _smt_fuzzy_prepare_model(plan, check_time)
        improvement = hasproperty(model, :fractions) ? _smt_fuzzy_threshold(model, degree, check_time) :
            _smt_integer_improvement(model, degree)
        (model, _smt_integer_script(model) * "(assert $improvement)\n")
    catch error
        error isa _NonFiniteFuzzyOperand &&
            throw(ArgumentError("XCSP3 fuzzy SMT requires a finitely valued controlling operand"))
        error isa _SMTPreparationTimeout || rethrow()
        return (; status = :time_limit, cost = nothing)
    end
    fractions = hasproperty(model, :fractions)
    symbols = if !extract_witness
        String[]
    elseif fractions
        model.symbols
    else
        [model.symbols; model.costs]
    end
    evidence = _smt_integer_run(query, started, time_limit_sec, max_steps; symbols, model.nonlinear)
    if extract_witness && evidence.status === :feasible
        witness = if fractions
            _smt_fuzzy_fraction_witness(plan, model, evidence)
        else
            values = _polynomial_values(_polynomial_sexpression(evidence.values), symbols)
            _smt_integer_witness(plan, model, values)
        end
        return (; status = evidence.status, cost = witness.cost)
    end
    return (; status = evidence.status, cost = nothing)
end

function _prove_smt_fuzzy_optimum(plan, degree, max_steps, time_limit_sec)
    iszero(time_limit_sec) && return :budget_exceeded
    evidence = _smt_fuzzy_improvement(plan, degree, time_ns(), time_limit_sec, max_steps; extract_witness = true)
    if evidence.status === :feasible
        evidence.cost > degree || error("the affine integer solver returned a non-improving XCSP3 fuzzy assignment")
        return :refuted
    end
    evidence.status === :infeasible && return :proven
    return evidence.status in (:resource_limit, :time_limit) ? :budget_exceeded : :unverified
end

function _smt_fuzzy_fraction_witness(plan, model, evidence)
    values = _polynomial_values(_polynomial_sexpression(evidence.values), model.symbols)
    assignment = Dict{String,DomainInteger}(name => value for (name, value) in zip(model.names, values))
    degree = _smt_fuzzy_source_degree(plan, assignment)
    isnothing(degree) && error("the affine integer solver returned an invalid XCSP3 fuzzy assignment")
    return (; assignment, cost = degree)
end

function _smt_fuzzy_optimize_fractions(plan, model, script, run, check_time)
    evidence = run(script; symbols = model.symbols)
    evidence.status === :feasible || return _smt_integer_result(model, evidence.status)
    incumbent = _smt_fuzzy_fraction_witness(plan, model, evidence)
    upper = one(_RealNumber)
    strict_steps = 0
    while incumbent.cost < upper
        # The strict query can prove optimality. A midpoint query can halve the
        # remaining interval even when the next better witness is very close.
        probe_midpoint = strict_steps == 2
        cutoff = probe_midpoint ? (incumbent.cost + upper) / 2 : incumbent.cost
        improvement = try
            _smt_fuzzy_threshold(model, cutoff, check_time)
        catch error
            error isa _SMTPreparationTimeout || rethrow()
            return _smt_integer_result(model, :time_limit, incumbent; upper_bound = upper < 1 ? upper : nothing)
        end
        evidence = run(script * "(assert $improvement)\n"; symbols = model.symbols)
        if evidence.status === :infeasible
            upper = cutoff
        elseif evidence.status === :feasible
            incumbent = _smt_fuzzy_fraction_witness(plan, model, evidence)
            cutoff < incumbent.cost <= upper ||
                error("the affine integer solver returned an invalid XCSP3 fuzzy improvement")
        elseif probe_midpoint && evidence.status in (:resource_limit, :unknown)
            # A midpoint is optional. Leave the bound alone and try the exact incumbent.
        else
            return _smt_integer_result(model, evidence.status, incumbent; upper_bound = upper < 1 ? upper : nothing)
        end
        strict_steps = probe_midpoint ? 0 : strict_steps + 1
    end
    return _smt_integer_result(model, :optimal, incumbent)
end

function _smt_integer_witness(plan, model, values)
    assignment = Dict{String,DomainInteger}(name => BigInt(value) for (name, value) in zip(model.names, values))
    source = _smt_integer_source_witness(plan, model, assignment)
    isnothing(source) && error("the affine integer solver returned an invalid XCSP3 assignment")
    scores = BigInt.(values[(length(model.names) + 1):end])
    cost = source.cost
    isequal(scores, _smt_integer_objective_scores(model, cost)) ||
        error("the affine integer solver returned an inconsistent XCSP3 cost")
    return (; assignment, cost, scores)
end

function _smt_integer_optimization_response(model, index, response)
    data = _polynomial_sexpression("($response)")
    length(data) == 2 && first(data) isa Vector || error("invalid affine integer optimization response")
    objectives = first(data)
    length(objectives) == 2 && first(objectives) == "objectives" ||
        error("invalid affine integer objective response")
    bound = last(objectives)
    bound isa Vector && length(bound) == 2 && first(bound) == model.costs[index] ||
        error("unexpected affine integer objective identifier")
    values = _polynomial_values(last(data), [model.symbols; model.costs])
    return (; values, unbounded = _polynomial_bound(last(bound)) === :unbounded)
end

function _smt_integer_unbounded(model, index, known_priorities, run)
    binders = join(("($symbol Int)" for symbol in _smt_integer_symbols(model)), ' ')
    isempty(binders) && return :unknown
    improvement = _smt_integer_better(model.directions[index], model.objectives[index], "xcsp3_bound")
    predicate = _polynomial_connective("and", [model.assertions; known_priorities; improvement])
    script = "(assert (not (forall ((xcsp3_bound Int)) (exists ($binders) $predicate))))\n"
    result = run(script; quantified = true)
    return result.status === :infeasible ? :unbounded : result.status === :feasible ? :unknown : result.status
end

function _smt_integer_optimize(plan, model, script, run)
    witness = nothing
    known_priorities = String[]
    for index in eachindex(model.objectives)
        cost = model.costs[index]
        mode = model.directions[index] ? :minimize : :maximize
        response = run(script; symbols = [model.symbols; model.costs], mode, cost)
        steps_proven = index - 1
        if response.status !== :feasible
            status = !isnothing(witness) && response.status === :infeasible ? :unknown : response.status
            return _smt_integer_result(model, status, witness; steps_proven)
        end
        proposal = _smt_integer_optimization_response(model, index, response.values)
        witness = _smt_integer_witness(plan, model, proposal.values)
        if proposal.unbounded
            status = _smt_integer_unbounded(model, index, known_priorities, run)
            return _smt_integer_result(model, status, witness; steps_proven)
        end
        value = _smt_integer(witness.scores[index])
        improvement = _smt_integer_better(model.directions[index], cost, value)
        better = run(script * "(assert $improvement)\n")
        if better.status !== :infeasible
            status = better.status === :feasible ? :unknown : better.status
            return _smt_integer_result(model, status, witness; steps_proven)
        end
        push!(known_priorities, "(= $(model.objectives[index]) $value)")
        script *= "(assert (= $cost $value))\n"
    end
    return _smt_integer_result(model, :optimal, witness; steps_proven = length(model.objectives))
end

function _smt_integer_pareto(plan, model, script, run)
    symbols = [model.symbols; model.costs]
    alternative = ["xcsp3_alt_$index" for index in eachindex(model.symbols)]
    bindings = join(("($symbol $other)" for (symbol, other) in zip(model.symbols, alternative)), ' ')
    binders = join(("($other Int)" for other in alternative), ' ')
    dominates = _smt_integer_dominance(model, model.objectives, model.costs)
    predicate = _polynomial_connective("and", [model.assertions; dominates])
    exclusion = isempty(alternative) ? "(not $predicate)" :
        "(not (exists ($binders) (let ($bindings) $predicate)))"
    response = run(script * "(assert $exclusion)\n"; symbols, quantified = true)
    if response.status === :feasible
        values = _polynomial_values(_polynomial_sexpression(response.values), symbols)
        witness = _smt_integer_witness(plan, model, values)
        dominates_witness = _smt_integer_improvement(model, witness.cost)
        certificate = run(script * "(assert $dominates_witness)\n")
        status = certificate.status === :infeasible ? :pareto_optimal :
            certificate.status === :feasible ? :unknown : certificate.status
        return _smt_integer_result(model, status, witness)
    elseif response.status === :infeasible
        feasible = run(script; symbols)
        feasible.status === :feasible || return _smt_integer_result(model, feasible.status)
        values = _polynomial_values(_polynomial_sexpression(feasible.values), symbols)
        return _smt_integer_result(model, :no_pareto_optimum, _smt_integer_witness(plan, model, values))
    end
    return _smt_integer_result(model, response.status)
end

"""
    solve_affine_integer(instance; max_variables=10000, max_steps=100000,
        max_grammar_work=100000, max_table_entries=100000, time_limit_sec=1.0)

Use the optional Z3 extension to solve integer CSPs, COPs and supported
WCSPs, FCSPs, DisCSPs and DisWCSPs with finite or infinite domain intervals.
Distributed results include agent states and directed routes from the source
topology. The FCSP profile
maximizes the exact rational minimum membership degree. When supported fractional
terms have no shared scale, it repeatedly tests strict improvements. Limits can
return a verified incumbent without an optimality proof. A failed midpoint
probe certifies a separate upper bound. The WCSP profile minimizes
the sum of admissible nonnegative contributions plus the declared lower
offset, under the exclusive upper bound. The step limit applies to each query.
The grammar work budget applies to each rewrite traversal. The deadline
is shared by preparation and queries. Verify every feasible assignment
and cost directly against the XCSP3 instance. Scalar and lexicographic
optimization certify finite optima and can prove an objective unbounded.
Pareto optimization certifies a nondominated witness or detects a feasible
model whose Pareto set is empty.
"""
function solve_affine_integer(instance::Instance; max_variables::Integer = 10000,
    max_steps::Integer = 100000, max_grammar_work::Integer = _DEFAULT_GRAMMAR_WORK,
    max_table_entries::Integer = 100000, time_limit_sec::Real = 1.0)
    started = time_ns()
    _validate_valued_search_limits(max_steps, time_limit_sec)
    _validate_grammar_work(max_grammar_work)
    plan, model = try
        _smt_integer_prepare(instance, max_variables; max_grammar_work, max_table_entries,
            check_time = _smt_integer_deadline(started, time_limit_sec))
    catch error
        status = if error isa _SMTPreparationTimeout
            :time_limit
        elseif error isa _GrammarWorkLimit
            :resource_limit
        else
            rethrow()
        end
        return _smt_integer_result((; combination = _objective_combination(instance)), status)
    end
    script = _smt_integer_script(model)
    run(source; kwargs...) =
        _smt_integer_run(source, started, time_limit_sec, max_steps; model.nonlinear, kwargs...)
    result = if hasproperty(model, :fractions)
        _smt_fuzzy_optimize_fractions(plan, model, script, run, _smt_integer_deadline(started, time_limit_sec))
    elseif model.combination === :pareto
        _smt_integer_pareto(plan, model, script, run)
    elseif !isempty(model.objectives)
        optimize(query) = _smt_integer_optimize(plan, model, script, query)
        if instance.type == "COP" && model.combination === :scalar && !model.has_lex &&
                length(model.objectives) == 1 && !model.nonlinear && max_steps > 0 &&
                _integer_witness_domain_type(instance) === Domain &&
                applicable(_with_affine_integer_query, optimize, started, time_limit_sec, max_steps)
            _with_affine_integer_query(optimize, started, time_limit_sec, max_steps)
        else
            optimize(run)
        end
    else
        evidence = run(script; symbols = model.symbols)
        witness = if evidence.status === :feasible
            values = isempty(model.symbols) ? BigInt[] :
                _polynomial_values(_polynomial_sexpression(evidence.values), model.symbols)
            _smt_integer_witness(plan, model, values)
        end
        _smt_integer_result(model, evidence.status, witness)
    end
    hasproperty(plan, :factors) || return result
    states = isnothing(result.assignment) ? nothing : _distributed_states(plan, result.assignment)
    return (; result..., states, factors = plan.factors)
end

"""
    verify_affine_integer_solution(instance, assignment; objective_value=nothing,
        require_optimality=false, max_variables=10000, max_steps=100000,
        max_grammar_work=100000, max_table_entries=100000, time_limit_sec=1.0)

Check an affine integer assignment and its optional exact cost or vector. With
`require_optimality=true`, use the optional Z3 extension to rule out every
strictly better or dominating source assignment over the declared domains.
For FCSP, verify the assignment directly and, when necessary, compare exact
fractional degrees to the witness threshold without a shared integer scale.
"""
function verify_affine_integer_solution(instance::Instance, assignment::AbstractDict;
    objective_value = nothing, require_optimality::Bool = false, max_variables::Integer = 10000,
    max_steps::Integer = 100000, max_grammar_work::Integer = _DEFAULT_GRAMMAR_WORK,
    max_table_entries::Integer = 100000, time_limit_sec::Real = 1.0)
    started = time_ns()
    _validate_valued_search_limits(max_steps, time_limit_sec)
    _validate_grammar_work(max_grammar_work)
    if instance.type == "FCSP"
        return _verify_smt_fuzzy_solution(instance, assignment, objective_value, require_optimality, started,
            time_limit_sec, max_steps, max_variables, max_table_entries)
    end
    check_time = require_optimality ? _smt_integer_deadline(started, time_limit_sec) : Returns(nothing)
    plan, model = try
        _smt_integer_prepare(instance, max_variables; max_grammar_work, max_table_entries, check_time)
    catch error
        error isa Union{_SMTPreparationTimeout,_GrammarWorkLimit} || rethrow()
        return false
    end
    source = _smt_integer_source_witness(plan, model, assignment)
    isnothing(source) && return false
    cost = source.cost
    isnothing(objective_value) || _integer_cost_matches(cost, objective_value) || return false
    require_optimality || return true
    isnothing(cost) && return false
    query = _smt_integer_improvement_query(model, cost)
    return _smt_integer_run(query, started, time_limit_sec, max_steps; model.nonlinear).status === :infeasible
end

@testitem "XCSP3 finite scalar SMT resets the optimization query before its proof" tags=[:integer_smt] begin
    using XCSP3
    begin
        import z3_jll
        source = """
            <instance format="XCSP3" type="COP">
              <variables><var id="x">0..2</var><var id="y">0..2</var><var id="z">0..2</var></variables>
              <constraints><allDifferent>x y z</allDifferent></constraints>
              <objectives><minimize type="sum"><list>x y z</list><coeffs>1 2 3</coeffs></minimize></objectives>
            </instance>
            """
        instance = parse_instance(source)
        expected = Dict("x" => 2, "y" => 1, "z" => 0)
        optimum = solve_affine_integer(instance; time_limit_sec = 60)
        @test optimum.status === :optimal && optimum.optimality_proven
        @test optimum.objective_bound == optimum.objective_value == 4 && optimum.assignment == expected
        # Include first-call compilation in the same budget as the solver on CI.
        @test verify_integer_assignment(instance, optimum.assignment;
            objective_value = 4, require_optimality = true, time_limit_sec = 60)
        impossible = parse_instance(replace(source, "0..2" => "0..1"))
        rejected = solve_affine_integer(impossible; time_limit_sec = 60)
        @test rejected.status === :infeasible && rejected.infeasibility_proven && isnothing(rejected.assignment)
        @test solve_affine_integer(instance; time_limit_sec = 60, max_steps = 0).status === :resource_limit
        @test solve_affine_integer(instance; time_limit_sec = 0).status === :time_limit

        interrupted = XCSP3._with_affine_integer_query(time_ns(), 0.1, 100000) do run
            sleep(0.15)
            run("(assert false)\n")
        end
        @test interrupted.status === :time_limit && isnothing(interrupted.values)
        @test_throws ErrorException XCSP3._with_affine_integer_query(time_ns(), 60, 100000) do run
            @test run("(assert false)\n").status === :infeasible
            error("failed transaction")
        end
        @test solve_affine_integer(instance; time_limit_sec = 60).assignment == expected
    end
end

@testitem "XCSP3 SMT certifies affine integer problems with infinite domains" tags=[:integer_smt] begin
    using XCSP3
    begin
        import z3_jll
        source = """
            <instance format="XCSP3" type="COP"><variables>
              <var id="x">-infinity..-2 4..+infinity</var><var id="z">-infinity..+infinity</var>
              <var id="flag">1</var></variables>
              <constraints>
                <sum><list>x z</list><coeffs>2 -1</coeffs><condition>(eq,0)</condition></sum>
                <intension reifiedBy="flag">or(lt(z,-2),ge(z,3))</intension>
                <intension>ge(x,0)</intension>
              </constraints>
              <objectives><minimize>z</minimize></objectives></instance>
            """
        model = parse_instance(source)
        variables = XCSP3.AbstractVariable[GenericVariable(name, :integer,
            CoreElement("var", Dict("id"=>name), bounds, CoreElement[]))
            for (name, bounds) in (("x", "-infinity..-2 4..+infinity"), ("z", "-infinity..+infinity"))]
        push!(variables, XCSP3.IntegerVariable("flag", [1]))
        linear = CoreConstraint(nothing, :sum,
            (; list=["x", "z"], coeffs=[2, -1], condition=(operator=:eq, target=0)))
        guard = CoreConstraint(IntensionConstraint(nothing, "ge(x,0)"))
        authored = Instance(; type="COP", variables, constraints=AbstractConstraint[linear, model.constraints[2], guard],
            objectives=[MinimizeObjective("cost", "z")])
        xml = write_instance(authored; preserve_structure=false)
        @test occursin("-infinity..-2 4..+infinity", xml)
        @test validate_core_constraint(linear) && validate_core_constraint(guard)
        expected = Dict("x" => 4, "z" => 8, "flag" => 1)
        witness = IntegerSolution(:optimum, ["x", "z", "flag"], [4, 8, 1]; cost=8)
        limit = 60
        for instance in (model, authored, parse_instance(xml), parse_instance_json(write_instance_json(authored)))
            optimum = solve_affine_integer(instance; time_limit_sec = limit)
            @test optimum.optimality_proven && optimum.objective_bound == optimum.objective_value == 8
            @test optimum.assignment == expected && verify_integer_assignment(instance, optimum.assignment)
            @test validate_solution(witness; instance)
            parsed = parse_solution(write_solution(witness); instance)
            @test parsed == witness && solution_assignment(parsed) == expected
            @test verify_solution(instance, parsed; smt_optimality=true, time_limit_sec=limit) ==
                (; feasible=true, objective_value=8, cost_matches=true, optimality=:proven)
        end
        @test verify_affine_integer_solution(model, expected; objective_value = 8,
            require_optimality = true, time_limit_sec = limit)
        @test !verify_affine_integer_solution(model, Dict("x" => 5, "z" => 10, "flag" => 1);
            require_optimality = true, time_limit_sec = limit)
        @test !verify_affine_integer_solution(model, expected; objective_value = 9, time_limit_sec = limit)
        @test !verify_affine_integer_solution(model, expected; require_optimality = true,
            max_steps = 0, time_limit_sec = limit)
        declared_unbounded = Instance(; type="COP", variables, constraints=authored.constraints,
            objectives=[MaximizeObjective("cost", "z")])
        objective_xml = write_instance(declared_unbounded; preserve_structure=false)
        @test occursin("<maximize id=\"cost\">z</maximize>", objective_xml)
        unbounded = parse_instance(objective_xml)
        result = solve_affine_integer(unbounded; time_limit_sec = limit)
        @test result.unbounded_proven && !result.optimality_proven && isnothing(result.objective_bound)
        @test verify_integer_assignment(unbounded, result.assignment; objective_value = result.objective_value)
        @test verify_integer_assignment(declared_unbounded, result.assignment; objective_value=result.objective_value)
        @test !verify_integer_assignment(declared_unbounded, result.assignment;
            objective_value=result.objective_value, require_optimality=true, time_limit_sec=limit)

        impossible = parse_instance(replace(source, "ge(x,0)" => "eq(mul(2,x),1)"))
        @test solve_affine_integer(impossible; time_limit_sec = limit).infeasibility_proven
        csp = parse_instance(replace(source, "type=\"COP\"" => "type=\"CSP\"",
            "<objectives><minimize>z</minimize></objectives>" => ""))
        @test solve_affine_integer(csp; time_limit_sec = limit).status === :feasible
        @test solve_affine_integer(model; time_limit_sec = limit, max_steps = 0).status === :resource_limit
        @test solve_affine_integer(model; time_limit_sec = 0).status === :time_limit
        nonlinear = parse_instance(replace(write_instance(csp), "ge(x,0)" => "ge(mul(x,z),0)"))
        @test solve_affine_integer(nonlinear; time_limit_sec = limit).status === :feasible
    end
end

@testitem "XCSP3 constructs and certifies shifted unbounded integer arrays" tags=[:integer_smt, :generation] begin
    using XCSP3
    begin
        import z3_jll
        lower = big(typemax(Int)) + 37
        attributes = Dict("id"=>"s", "size"=>"[2]", "startIndex"=>"3")
        array = GenericVariable("s", :integer,
            CoreElement("array", attributes, "$lower..+infinity", CoreElement[]))
        order = CoreConstraint(nothing, :intension,
            (; expression=parse_expression("ge(s[4],add(s[3],2))"), wrapped=false))
        model = Instance(; type="COP", variables=[array], constraints=[order],
            objectives=[MinimizeObjective("cost", "add(s[3],s[4])")])
        xml = write_instance(model; preserve_structure=false)
        @test occursin("$lower..+infinity", xml) && occursin("startIndex=\"3\"", xml)
        parsed = parse_instance(xml)
        @test write_instance(parsed; preserve_structure=false) == xml
        expected = Dict("s[3]"=>lower, "s[4]"=>lower+2)
        for candidate in (model, parsed, parse_instance_json(write_instance_json(parsed)))
            result = solve_affine_integer(candidate; time_limit_sec=60)
            @test result.optimality_proven && result.assignment == expected
            @test result.objective_value == result.objective_bound == 2lower+2
            @test verify_affine_integer_solution(candidate, expected; objective_value=2lower+2,
                require_optimality=true, time_limit_sec=60)
            @test !verify_integer_assignment(candidate, Dict("s[3]"=>lower-1, "s[4]"=>lower+1))
            @test !verify_integer_assignment(candidate, Dict("s[3]"=>lower, "s[4]"=>lower+1))
        end
        infeasible = parse_instance(replace(xml, "</constraints>" =>
            "<intension>lt(s[3],$lower)</intension></constraints>"))
        @test solve_affine_integer(infeasible; time_limit_sec=60).infeasibility_proven
    end
end

@testitem "XCSP3 SMT certifies lexicographic and Pareto objectives over infinite domains" tags=[:integer_smt] begin
    using XCSP3
    begin
        import z3_jll
        function problem(combination, first, second, constraints)
            return parse_instance("""
                <instance format="XCSP3" type="COP"><variables>
                  <var id="x">-infinity..+infinity</var><var id="y">-infinity..+infinity</var>
                  </variables><constraints>$constraints</constraints>
                  <objectives combination="$combination">$first$second</objectives></instance>
                """)
        end
        limit = 60
        min_x = "<minimize>x</minimize>"
        min_y = "<minimize>y</minimize>"
        max_y = "<maximize>y</maximize>"
        nonnegative = "<intension>ge(x,0)</intension><intension>ge(y,x)</intension>"
        diagonal = "<intension>eq(x,y)</intension>"
        origin = Dict("x" => 0, "y" => 0)
        lex = problem("lexico", min_x, min_y, nonnegative)
        for instance in (lex, parse_instance_json(write_instance_json(lex)))
            optimum = solve_affine_integer(instance; time_limit_sec = limit)
            @test optimum.optimality_proven && optimum.objective_combination === :lexico
            @test optimum.priorities_proven == 2 && optimum.assignment == origin
            @test optimum.objective_value == optimum.objective_bound == [0, 0]
            @test verify_affine_integer_solution(instance, origin; objective_value = [0, 0],
                require_optimality = true, time_limit_sec = limit)
        end
        unbounded = solve_affine_integer(problem("lexico", min_x, max_y, nonnegative); time_limit_sec = limit)
        @test unbounded.unbounded_proven && unbounded.priorities_proven == 1
        @test unbounded.assignment["x"] == 0 && !unbounded.optimality_proven

        tradeoff = problem("pareto", min_x, max_y, diagonal)
        witness = solve_affine_integer(tradeoff; time_limit_sec = limit)
        @test witness.status === :pareto_optimal && witness.pareto_proven && isnothing(witness.objective_bound)
        @test verify_affine_integer_solution(tradeoff, witness.assignment; objective_value = witness.objective_value,
            require_optimality = true, time_limit_sec = limit)
        @test solve_affine_integer(problem("lexico", min_x, max_y, diagonal);
            time_limit_sec = limit).unbounded_proven

        bounded_tradeoff = problem("pareto", min_x, min_y, diagonal * "<intension>ge(x,0)</intension>")
        @test solve_affine_integer(bounded_tradeoff; time_limit_sec = limit).assignment == origin
        @test !verify_affine_integer_solution(bounded_tradeoff, Dict("x" => 1, "y" => 1);
            require_optimality = true, time_limit_sec = limit)
        empty = solve_affine_integer(problem("pareto", min_x, min_y, diagonal); time_limit_sec = limit)
        @test empty.status === :no_pareto_optimum && empty.pareto_empty_proven
        @test !empty.infeasibility_proven && !empty.optimality_proven && !isnothing(empty.assignment)
        impossible = problem("pareto", min_x, min_y, "<intension>eq(mul(2,x),1)</intension>")
        @test solve_affine_integer(impossible; time_limit_sec = limit).infeasibility_proven
        @test solve_affine_integer(tradeoff; max_steps = 0, time_limit_sec = limit).status === :resource_limit
    end
end

@testitem "XCSP3 SMT verifies integer extension tables on infinite domains" tags=[:integer_smt] begin
    using XCSP3
    begin
        import z3_jll
        for (family, variant) in ((:extension, :interval_and_compressed_cells_on_infinite_domains),
                (:hybrid_extension, :integer_relations_on_infinite_domains))
            entry = coverage_entry(family, variant)
            @test entry.verify_assignment && :z3_exact_affine_integer in entry.execution_profiles
        end
        n = big(typemax(Int)) + 7
        source = """
            <instance format="XCSP3" type="COP">
              <variables>
                <var id="x">-infinity..+infinity</var><var id="y">-infinity..+infinity</var>
                <var id="z">-infinity..+infinity</var><var id="b">1</var>
              </variables><constraints>
                <extension><list>x</list><supports>-infinity..-3 $n..+infinity</supports></extension>
                <extension><list>x</list><conflicts>-infinity..-3</conflicts></extension>
                <extension><list>x y</list><supports>({$n,$(n+1)},*)</supports></extension>
                <extension reifiedBy="b"><list>x y</list><conflicts>($n,*)</conflicts></extension>
                <extension type="hybrid-2"><list>x y z</list><supports>(*,%0+2,%1-%0)</supports></extension>
                <extension type="hybrid-1"><list>x y z</list><conflicts>(≥$(n+1),∁$(n+2)..+infinity,*)</conflicts></extension>
                <intension>in(z,set(1,2))</intension>
              </constraints><objectives><minimize>y</minimize></objectives>
            </instance>
            """
        original = parse_instance(source)
        expected = Dict("x" => n+1, "y" => n+3, "z" => 2, "b" => 1)
        ordinary = [
            CoreConstraint(nothing, :extension, (; list=["x"], positive=true,
                entries=[(nothing, -3), (n, nothing)])),
            CoreConstraint(nothing, :extension, (; list=["x"], positive=false, entries=[(nothing, -3)])),
            CoreConstraint(nothing, :extension, (; list=["x", "y"], positive=true, entries=[([n, n+1], nothing)])),
            CoreConstraint(nothing, :extension, (; list=["x", "y"], positive=false, entries=[(n, nothing)]),
                Dict("reifiedBy"=>"b")),
        ]
        relation = XCSP3._HybridRelation
        member = XCSP3._HybridMembership
        hybrid = [
            CoreConstraint(nothing, :extension, (; list=["x", "y", "z"], positive=true, hybrid=2,
                entries=[(nothing, relation(:eq, 1, 0, 2), relation(:eq, 2, -1, 0))]),
                Dict("type"=>"hybrid-2")),
            CoreConstraint(nothing, :extension, (; list=["x", "y", "z"], positive=false, hybrid=1,
                entries=[(relation(:ge, 0, 0, n+1), member(true, (n+2, nothing)), nothing)]),
                Dict("type"=>"hybrid-1")),
        ]
        @test all(validate_core_constraint, [ordinary; hybrid])
        authored = Instance(; type="COP", variables=original.variables,
            constraints=[ordinary; hybrid; last(original.constraints)], objectives=original.objectives)
        xml_replay = parse_instance(write_instance(authored; preserve_structure=false))
        @test all(validate_core_constraint, xml_replay.constraints[1:6])
        @test write_instance(xml_replay; preserve_structure=false) ==
            write_instance(original; preserve_structure=false)
        for model in (authored, xml_replay,
                parse_instance_json(write_instance_json(authored)))
            result = solve_affine_integer(model; time_limit_sec = 60)
            @test result.optimality_proven && result.assignment == expected
            @test result.objective_value == n+3
            @test verify_affine_integer_solution(model, result.assignment; require_optimality = true, time_limit_sec = 60)
        end
        impossible = parse_instance(replace(source, "∁$(n+2)..+infinity" => "∁$(n+4)..+infinity"))
        @test solve_affine_integer(impossible; time_limit_sec = 60).infeasibility_proven
        for (tag, status) in (("supports", :infeasible), ("conflicts", :feasible))
            model = parse_instance("""
                <instance format="XCSP3" type="CSP">
                  <variables><var id="x">-infinity..+infinity</var></variables>
                  <constraints><extension><list>x</list><$tag></$tag></extension></constraints>
                </instance>
                """)
            @test solve_affine_integer(model; time_limit_sec = 60).status === status
        end
    end
end

@testitem "XCSP3 SMT certifies table windows and violation counts on infinite domains" tags=[:integer_smt] begin
    using XCSP3
    begin
        import z3_jll
        for (family, variant) in ((:slide, :hybrid_integer_windows_on_infinite_domains),
                (:seqbin, :integer_violation_count_on_infinite_domains))
            entry = coverage_entry(family, variant)
            @test entry.verify_assignment && :z3_exact_affine_integer in entry.execution_profiles
        end
        n = big(typemax(Int)) + 7
        source = """
            <instance format="XCSP3" type="COP">
              <variables>
                <array id="x" size="[3]" startIndex="3">$n..+infinity</array>
                <var id="k">0..+infinity</var>
              </variables><constraints>
                <slide><list>x[]</list>
                  <extension type="hybrid-2"><list>%0 %1</list><supports>(*,%0)(*,%0+1)</supports></extension>
                </slide>
                <seqbin><list>x[]</list>
                  <intension>le(%0,%1)</intension>
                  <intension violable="true">lt(%0,%1)</intension><number>k</number>
                </seqbin>
                <intension>eq(k,1)</intension>
              </constraints><objectives><minimize>add(x[3],x[4],x[5])</minimize></objectives>
            </instance>
            """
        original = parse_instance(source)
        expected = Dict("x[3]" => n, "x[4]" => n, "x[5]" => n+1, "k" => 1)
        leaf(tag, value; attributes=Dict{String,String}()) = CoreElement(tag, attributes, value, CoreElement[])
        element = CoreElement("seqbin", Dict{String,String}(), "",
            [leaf("list", "x[]"), leaf("intension", "le(%0,%1)"),
                leaf("intension", "lt(%0,%1)"; attributes=Dict("violable"=>"true")), leaf("number", "k")])
        rule = CoreConstraint(nothing, :seqbin, (; element))
        @test validate_core_constraint(rule)
        extension = CoreElement("extension", Dict("type"=>"hybrid-2"), "",
            [leaf("list", "%0 %1"), leaf("supports", "(*,%0)(*,%0+1)")])
        slide_element = CoreElement("slide", Dict{String,String}(), "", [leaf("list", "x[]"), extension])
        slide_rule = CoreConstraint(nothing, :slide, (; element=slide_element))
        @test validate_core_constraint(slide_rule)
        constraints = copy(original.constraints)
        index = only(findall(constraint -> constraint.semantic === :seqbin, constraints))
        slide_index = only(findall(constraint -> constraint.semantic === :slide, constraints))
        constraints[index] = rule
        constraints[slide_index] = slide_rule
        authored = Instance(; type="COP", variables=original.variables, constraints, objectives=original.objectives)
        xml_replay = parse_instance(write_instance(authored; preserve_structure=false))
        @test validate_core_constraint(xml_replay.constraints[index])
        @test validate_core_constraint(xml_replay.constraints[slide_index])
        for model in (original, xml_replay,
                parse_instance_json(write_instance_json(original)))
            result = solve_affine_integer(model; time_limit_sec = 60)
            @test result.optimality_proven && result.assignment == expected
            @test result.objective_value == result.objective_bound == 3n+1
            @test verify_affine_integer_solution(model, result.assignment; require_optimality = true, time_limit_sec = 60)
        end
        circular = parse_instance(replace(source, "<slide>" => "<slide circular=\"true\">"))
        @test solve_affine_integer(circular; time_limit_sec = 60).infeasibility_proven
        @test !verify_integer_assignment(original, merge(expected, Dict("x[5]" => n)))
        @test !verify_integer_assignment(original, merge(expected, Dict("x[5]" => n+2)))
    end
end

@testitem "XCSP3 scalar allDistant checks its deadline during SMT pair expansion" tags=[:integer_smt] begin
    using XCSP3
    xml = """<constraints><allDistant><list>a b c d</list>
        <condition>(notin,set(0,1,3))</condition></allDistant></constraints>"""
    rule = only(parse_core_constraints(xml))
    checks = Ref(0)
    check_time() = (checks[] += 1)
    formula = XCSP3._smt_integer_comparison(rule.semantic, rule.arguments, string, check_time)
    @test checks[] == 10
    @test length(findall("(- a b)", formula)) == 1
    checks[] = 0
    expired() = (checks[] += 1) < 6 || error("deadline")
    @test_throws ErrorException XCSP3._smt_integer_comparison(rule.semantic, rule.arguments, string, expired)
    @test checks[] == 6
end

@testitem "XCSP3 SMT certifies global integer comparisons and clauses on infinite domains" tags=[:integer_smt] begin
    using XCSP3
    begin
        import z3_jll
        for (family, variant) in ((:all_different, :matrix_and_tuple_lists_on_infinite_domains),
                (:all_equal, :scalar_exceptions_on_infinite_domains),
                (:ordered, :scalar_lengths_and_tuple_order_on_infinite_domains),
                (:lex, :integer_matrix_on_infinite_domains),
                (:all_distant, :scalar_interval_on_infinite_domains),
                (:clause, :boolean_clause_with_infinite_integer_domains))
            entry = coverage_entry(family, variant)
            @test entry.verify_assignment && :z3_exact_affine_integer in entry.execution_profiles
        end
        n = big(typemax(Int)) + 11
        source = """
            <instance format="XCSP3" type="COP"><variables>
              <var id="x">$n..+infinity</var><var id="y">$n..+infinity</var>
              <var id="z">$n..+infinity</var><var id="w">$n..+infinity</var>
              <var id="d">1</var><var id="b">0..1</var>
              </variables><constraints>
              <allDifferent><matrix>(x,y)(z,w)</matrix></allDifferent>
              <allDifferent><list>x y</list><list>z w</list></allDifferent>
              <allEqual><list>x y</list><except>$(n+1)</except></allEqual>
              <ordered><list>x y z w</list><lengths>d 1 1</lengths><operator>le</operator></ordered>
              <ordered><list>x y</list><list>z w</list><operator>lt</operator></ordered>
              <lex><matrix>(x,y)(z,w)</matrix><operator>lt</operator></lex>
              <allDistant><list>y z</list><condition>(in,1..2)</condition></allDistant>
              <clause>b</clause>
              </constraints><objectives><minimize>add(x,y,z,w)</minimize></objectives>
            </instance>
            """
        instance = parse_instance(source)
        expected = Dict("x" => n, "y" => n+1, "z" => n+2, "w" => n+3, "d" => 1, "b" => 1)
        matrix = [("x", "y"), ("z", "w")]
        lists = [["x", "y"], ["z", "w"]]
        matrix_distinct = CoreConstraint(nothing, :all_different,
            (; list=String[], matrix, except=nothing))
        tuple_distinct = CoreConstraint(nothing, :all_different,
            (; list=String[], matrix=nothing, lists, except=nothing))
        equality = CoreConstraint(nothing, :all_equal, (; list=["x", "y"], matrix=nothing, except=[n+1]))
        scalar = CoreConstraint(nothing, :ordered,
            (; list=["x", "y", "z", "w"], lengths=["d", 1, 1], operator=:le))
        tuple_order = CoreConstraint(nothing, :ordered, (; lists, operator=:lt))
        lex = CoreConstraint(nothing, :lex, (; matrix, operator=:lt))
        clause = CoreConstraint(nothing, :clause, (; literals=[("b", true)], inline=true))
        distant = only(filter(rule -> rule.semantic === :all_distant, instance.constraints))
        constraints = [matrix_distinct, tuple_distinct, equality, scalar, tuple_order, lex, distant, clause]
        @test all(validate_core_constraint, constraints)
        authored = Instance(; type="COP", variables=instance.variables, constraints, objectives=instance.objectives)
        xml_replay = parse_instance(write_instance(authored; preserve_structure=false))
        @test write_instance(xml_replay; preserve_structure=false) == write_instance(instance; preserve_structure=false)
        for model in (authored, xml_replay, parse_instance_json(write_instance_json(authored)))
            result = solve_affine_integer(model; time_limit_sec = 60)
            @test result.optimality_proven && result.assignment == expected && result.objective_value == 4n+6
            @test verify_affine_integer_solution(model, expected; objective_value = 4n+6,
                require_optimality = true, time_limit_sec = 60)
        end
        impossible = parse_instance(replace(source, "(in,1..2)" => "(eq,0)"))
        @test solve_affine_integer(impossible; time_limit_sec = 60).infeasibility_proven
        for model in (instance, impossible)
            limited = solve_affine_integer(model; max_steps=0, time_limit_sec=60)
            @test limited.status === :resource_limit && isnothing(limited.objective_bound)
            @test !limited.optimality_proven && !limited.infeasibility_proven
        end
    end
end

@testitem "XCSP3 SMT certifies affine counts and cardinalities on infinite domains" tags=[:integer_smt] begin
    using XCSP3
    begin
        import z3_jll
        n = big(typemax(Int)) + 17
        for (family, variant) in ((:count, :affine_views_and_variable_values_on_infinite_domains),
                (:nvalues, :increasing_scalar_exceptions_on_infinite_domains),
                (:cardinality, :closed_variable_occurrences_on_infinite_domains),
                (:cardinality, :matrix_occurrences_on_infinite_domains))
            entry = coverage_entry(family, variant)
            @test entry.verify_assignment && :z3_exact_affine_integer in entry.execution_profiles
        end
        source = """
            <instance format="XCSP3" type="COP"><variables>
              <array id="x" size="[3]" startIndex="3">$n..+infinity</array>
              <var id="a">$n</var><var id="b">$(n+1)</var>
              <var id="k">0..+infinity</var><var id="t">1</var>
              </variables><constraints>
                <cardinality><list restriction="increasing">x[]</list>
                  <values closed="true">a b</values><occurs>k t</occurs>
                </cardinality>
                <count><list>add(x[3],1) x[5]</list><values>b</values>
                  <condition>(eq,k)</condition>
                </count>
                <nValues><list restriction="increasing">x[]</list>
                  <except>$n</except><condition>(in,1..2)</condition>
                </nValues>
              </constraints><objectives><minimize>add(x[3],x[4],x[5])</minimize></objectives>
            </instance>
            """
        original = parse_instance(source)
        expected = Dict("x[3]" => n, "x[4]" => n, "x[5]" => n+1, "a" => n, "b" => n+1, "k" => 2, "t" => 1)
        scope = [parse_expression("x[$i]") for i in 3:5]
        cardinality = CoreConstraint(nothing, :cardinality,
            (; list=scope, values=["a", "b"], occurs=["k", "t"], closed=true, increasing=true))
        counted = CoreConstraint(nothing, :count,
            (; list=parse_expression.(["add(x[3],1)", "x[5]"]), values=["b"], condition=(operator=:eq, target="k")))
        function authored_counting(condition)
            nvalues = CoreConstraint(nothing, :nvalues, (; list=scope, except=[n], increasing=true, condition))
            constraints = [cardinality, counted, nvalues]
            return Instance(; type="COP", variables=original.variables, constraints, objectives=original.objectives)
        end
        authored = authored_counting((; operator=:in, target=(1, 2)))
        @test all(validate_core_constraint, authored.constraints)
        xml = write_instance(authored; preserve_structure=false)
        @test xml == write_instance(original; preserve_structure=false)
        @test occursin("<list restriction=\"increasing\">x[3] x[4] x[5]</list>", xml)
        @test occursin("<except>$n</except>", xml)
        for replay in (authored, parse_instance(xml), parse_instance_json(write_instance_json(authored)))
            result = solve_affine_integer(replay; time_limit_sec=60)
            @test result.optimality_proven && result.assignment == expected
            @test verify_affine_integer_solution(replay, expected; objective_value=3n+1)
        end
        @test_throws ArgumentError solve_affine_integer(authored_counting((; operator=:eq, target="missing")); time_limit_sec=60)
        for model in (original, parse_instance(write_instance(original; preserve_structure = false)),
                parse_instance_json(write_instance_json(original)))
            result = solve_affine_integer(model; time_limit_sec = 60)
            @test result.optimality_proven && result.assignment == expected
            @test result.objective_value == result.objective_bound == 3n+1
            @test verify_affine_integer_solution(model, expected; objective_value = 3n+1,
                require_optimality = true, time_limit_sec = 60)
        end
        impossible = parse_instance(replace(source, "<condition>(in,1..2)</condition>" => "<condition>(eq,0)</condition>"))
        @test solve_affine_integer(impossible; time_limit_sec = 60).infeasibility_proven
        @test solve_affine_integer(original; time_limit_sec = 0).status === :time_limit
        @test !verify_affine_integer_solution(original, expected; require_optimality = true, time_limit_sec = 0)

        matrix_reference = parse_instance("""
            <instance format="XCSP3" type="COP">
              <variables><array id="m" size="[2][2]">$n..+infinity</array></variables>
              <constraints><cardinality><matrix>m[][]</matrix><values>$n $(n+1)</values>
                <rowOccurs>(1,1)(1,1)</rowOccurs><colOccurs>(1,1)(1,1)</colOccurs>
              </cardinality></constraints>
              <objectives><minimize>m[0][0]</minimize></objectives>
            </instance>
            """)
        matrix_rule = CoreConstraint(nothing, :cardinality,
            (; matrix=[("m[0][0]", "m[0][1]"), ("m[1][0]", "m[1][1]")],
                values=[n, n+1], rows=[(1, 1), (1, 1)], columns=[(1, 1), (1, 1)]))
        @test validate_core_constraint(matrix_rule)
        matrix = Instance(; type="COP", matrix_reference.variables, matrix_reference.objectives, constraints=[matrix_rule])
        matrix_xml = write_instance(matrix; preserve_structure=false)
        @test matrix_xml == write_instance(matrix_reference; preserve_structure=false)
        parsed_matrix = parse_instance(matrix_xml)
        replay = parse_instance_json(write_instance_json(parsed_matrix; preserve_structure=false))
        matrix_result = solve_affine_integer(replay; time_limit_sec = 60)
        @test matrix_result.optimality_proven && matrix_result.objective_value == n
        @test matrix_result.assignment == Dict("m[0][0]" => n, "m[0][1]" => n+1, "m[1][0]" => n+1, "m[1][1]" => n)
        @test verify_affine_integer_solution(matrix, matrix_result.assignment;
            require_optimality = true, time_limit_sec = 60)
        @test !verify_integer_assignment(matrix,
            Dict("m[0][0]" => n, "m[0][1]" => n+1, "m[1][0]" => n, "m[1][1]" => n+1))
    end
end

@testitem "XCSP3 SMT certifies integer scheduling on infinite domains" tags=[:integer_smt] begin
    using XCSP3
    begin
        import z3_jll
        executed = Set{Tuple{Symbol,Symbol}}()
        n = big(typemax(Int)) + 19
        for (family, variants) in (
                (:no_overlap, (:mixed_integer_task_widths, :mixed_integer_box_widths, :zero_not_ignored)),
                (:cumulative, (:integer_tasks, :explicit_ends, :indexed_machines)))
            for variant in variants
                entry = coverage_entry(family, variant)
                @test entry.verify_assignment && :z3_exact_affine_integer in entry.execution_profiles
            end
        end
        packing = """
            <instance format="XCSP3" type="COP"><variables>
              <var id="x">$n..+infinity</var><var id="y">$n..+infinity</var>
              <var id="p">$n..+infinity</var><var id="d">2</var><var id="u">0</var>
              </variables><constraints>
                <intension>eq(p,add(x,1))</intension><intension>lt(x,y)</intension>
                <noOverlap><origins>x y p</origins><lengths>d 3 0</lengths></noOverlap>
                <noOverlap zeroIgnored="false">
                  <origins>(u,x)(u,y)</origins><lengths>(2,d)(2,3)</lengths>
                </noOverlap>
              </constraints><objectives><minimize>add(x,y)</minimize></objectives>
            </instance>
            """
        original = parse_instance(packing)
        expected = Dict("x" => n, "y" => n+2, "p" => n+1, "d" => 2, "u" => 0)
        for model in (original, parse_instance(write_instance(original; preserve_structure = false)),
                parse_instance_json(write_instance_json(original)))
            result = solve_affine_integer(model; time_limit_sec = 60)
            @test result.optimality_proven && result.assignment == expected && result.objective_value == result.objective_bound == 2n+2
            @test verify_affine_integer_solution(model, expected; require_optimality = true, time_limit_sec = 60)
        end
        strict = parse_instance(replace(packing, "<noOverlap>" => "<noOverlap zeroIgnored=\"false\">"))
        @test solve_affine_integer(strict; time_limit_sec = 60).infeasibility_proven
        positive_strict = parse_instance(replace(packing,
            "<noOverlap>" => "<noOverlap zeroIgnored=\"false\">", "eq(p,add(x,1))" => "eq(p,add(y,3))"))
        strict_result = solve_affine_integer(positive_strict; time_limit_sec=60)
        @test strict_result.optimality_proven && strict_result.objective_value == 2n+2
        @test strict_result.assignment["p"] == n+5
        @test verify_affine_integer_solution(positive_strict, strict_result.assignment;
            require_optimality=true, time_limit_sec=60)
        push!(executed, (:no_overlap, :zero_not_ignored))
        constant_widths = parse_instance(replace(packing, "<lengths>d 3 0" => "<lengths>2 3 0",
            "<lengths>(2,d)(2,3)" => "<lengths>(2,2)(2,3)"))
        constant_result = solve_affine_integer(constant_widths; time_limit_sec=60)
        @test constant_result.optimality_proven && constant_result.assignment == expected
        @test verify_affine_integer_solution(constant_widths, expected; require_optimality=true, time_limit_sec=60)
        push!(executed, (:no_overlap, :integer_tasks), (:no_overlap, :integer_boxes))
        negative_duration = parse_instance(replace(packing, "<lengths>d 3 0" => "<lengths>d 3 -1"))
        @test solve_affine_integer(negative_duration; time_limit_sec = 60).infeasibility_proven

        cumulative = """
            <instance format="XCSP3" type="COP"><variables>
              <var id="x">$n..+infinity</var><var id="y">$n..+infinity</var>
              <var id="ex">$n..+infinity</var><var id="ey">$n..+infinity</var><var id="p">-2</var>
              </variables><constraints>
                <intension>eq(y,add(x,1))</intension>
                <cumulative><origins>x y p</origins><lengths>2 3 2</lengths>
                  <heights>-2 2 100</heights><condition>(le,2)</condition>
                </cumulative>
                <cumulative><origins>x y</origins><lengths>2 3</lengths><ends>ex ey</ends>
                  <heights>-2 2</heights><condition>(in,-2..2)</condition>
                </cumulative>
              </constraints><objectives><minimize>x</minimize></objectives>
            </instance>
            """
        expected = Dict("x" => n, "y" => n+1, "ex" => n+2, "ey" => n+4, "p" => -2)
        source = parse_instance(cumulative)
        model = parse_instance_json(write_instance_json(source; preserve_structure=false))
        profile = solve_affine_integer(model; time_limit_sec = 60)
        @test profile.optimality_proven && profile.assignment == expected && profile.objective_value == n
        @test verify_affine_integer_solution(source, expected; require_optimality = true, time_limit_sec = 60)
        overload_at_end = parse_instance(replace(cumulative, "(le,2)" => "(le,1)"))
        @test solve_affine_integer(overload_at_end; time_limit_sec = 60).infeasibility_proven
        clipped_job = parse_instance(replace(cumulative, "<lengths>2 3 2" => "<lengths>2 3 3"))
        @test solve_affine_integer(clipped_job; time_limit_sec = 60).infeasibility_proven
        push!(executed, (:cumulative, :integer_tasks), (:cumulative, :explicit_ends))

        machines = """
            <instance format="XCSP3" type="COP"><variables>
              <var id="x">$n..+infinity</var><var id="y">$n..+infinity</var>
              <var id="a">-infinity..+infinity</var><var id="b">-infinity..+infinity</var>
              </variables><constraints>
                <cumulative><origins>x y</origins><lengths>1 2</lengths><heights>2 3</heights>
                  <machines>a b</machines><conditions startIndex="-3">(eq,2)(eq,3)</conditions>
                </cumulative>
              </constraints><objectives><minimize>add(x,y)</minimize></objectives>
            </instance>
            """
        source = parse_instance(machines)
        model = parse_instance_json(write_instance_json(source; preserve_structure=false))
        expected = Dict("x" => n, "y" => n, "a" => -3, "b" => -2)
        allocation = solve_affine_integer(model; time_limit_sec = 60)
        @test allocation.optimality_proven && allocation.assignment == expected && allocation.objective_value == 2n
        @test verify_affine_integer_solution(source, expected; require_optimality = true, time_limit_sec = 60)
        invalid_index = parse_instance(replace(machines, "<var id=\"a\">-infinity..+infinity" => "<var id=\"a\">-4"))
        @test solve_affine_integer(invalid_index; time_limit_sec = 60).infeasibility_proven
        push!(executed, (:cumulative, :indexed_machines))
        cases = ((:no_overlap, :zero_not_ignored), (:no_overlap, :integer_tasks), (:no_overlap, :integer_boxes),
            (:cumulative, :integer_tasks), (:cumulative, :explicit_ends), (:cumulative, :indexed_machines))
        @test executed == Set((family, variant) for (family, variant) in cases
            if :z3_exact_affine_integer in coverage_entry(family, variant).execution_profiles)
    end
end

@testitem "XCSP3 SMT certifies integer packing on infinite domains" tags=[:integer_smt] begin
    using XCSP3
    begin
        import z3_jll
        executed = Set{Tuple{Symbol,Symbol}}()
        n = big(typemax(Int)) + 23
        for (family, variant) in ((:bin_packing, :uniform_condition), (:bin_packing, :indexed_conditions),
                (:bin_packing, :limits), (:bin_packing, :loads), (:knapsack, :integer_quantities))
            entry = coverage_entry(family, variant)
            @test entry.verify_assignment && :z3_exact_affine_integer in entry.execution_profiles
        end
        uniform = """
            <instance format="XCSP3" type="COP"><variables>
              <var id="x">$n..+infinity</var><var id="y">$n..+infinity</var>
              <var id="k">$n</var></variables><constraints>
                <intension>le(x,y)</intension>
                <binPacking><list>x y</list><sizes>$n $n</sizes><condition>(eq,k)</condition></binPacking>
              </constraints><objectives><minimize>add(x,y)</minimize></objectives></instance>
            """
        original = parse_instance(uniform)
        expected = Dict("x" => n, "y" => n+1, "k" => n)
        for model in (original, parse_instance(write_instance(original; preserve_structure = false)),
                parse_instance_json(write_instance_json(original)))
            result = solve_affine_integer(model; time_limit_sec = 60)
            @test result.optimality_proven && result.assignment == expected && result.objective_value == 2n+1
            @test verify_affine_integer_solution(model, expected; require_optimality = true, time_limit_sec = 60)
        end
        impossible = parse_instance(replace(uniform, "le(x,y)" => "eq(x,y)"))
        @test solve_affine_integer(impossible; time_limit_sec = 60).infeasibility_proven
        push!(executed, (:bin_packing, :uniform_condition))

        indexed = replace(uniform, "<condition>(eq,k)</condition>" =>
            "<conditions startIndex=\"$n\">(eq,$(2n))(eq,0)</conditions>")
        indexed_model = parse_instance(indexed)
        indexed_result = solve_affine_integer(indexed_model; time_limit_sec = 60)
        @test indexed_result.optimality_proven && indexed_result.assignment == Dict("x" => n, "y" => n, "k" => n)
        @test verify_affine_integer_solution(indexed_model, indexed_result.assignment;
            require_optimality = true, time_limit_sec = 60)
        empty_condition = parse_instance(replace(indexed, "(eq,0)" => "(ge,1)"))
        @test solve_affine_integer(empty_condition; time_limit_sec = 60).infeasibility_proven
        push!(executed, (:bin_packing, :indexed_conditions))

        for variant in (:loads, :limits)
            listed = replace(uniform, "$n..+infinity" => "-infinity..+infinity",
                "<condition>(eq,k)</condition>" => "<$variant>$(2n) -1</$variant>")
            source = parse_instance(listed)
            model = parse_instance_json(write_instance_json(source; preserve_structure=false))
            packed = solve_affine_integer(model; time_limit_sec=60)
            @test packed.optimality_proven && packed.assignment == Dict("x" => 0, "y" => 0, "k" => n)
            @test verify_affine_integer_solution(source, packed.assignment; require_optimality=true, time_limit_sec=60)
            out_of_range = parse_instance(replace(listed, "le(x,y)" => "eq(x,2)"))
            @test solve_affine_integer(out_of_range; time_limit_sec=60).infeasibility_proven
            push!(executed, (:bin_packing, variant))
        end

        knapsack = """
            <instance format="XCSP3" type="COP"><variables>
              <var id="x">$n..+infinity</var><var id="y">0..+infinity</var>
              <var id="k">$(2n+2)</var></variables><constraints>
                <knapsack><list>x y</list><weights>2 1</weights><condition>(eq,k)</condition>
                  <profits>1 -1</profits><condition>(in,set($(n-2),$(n+1)))</condition></knapsack>
              </constraints><objectives><maximize>x</maximize></objectives></instance>
            """
        bag = parse_instance(knapsack)
        optimum = solve_affine_integer(bag; time_limit_sec = 60)
        @test optimum.optimality_proven && optimum.assignment == Dict("x" => n+1, "y" => 0, "k" => 2n+2)
        @test optimum.objective_value == optimum.objective_bound == n+1
        @test verify_affine_integer_solution(bag, optimum.assignment; require_optimality = true, time_limit_sec = 60)
        impossible_profit = parse_instance(replace(knapsack, "(in,set($(n-2),$(n+1)))" => "(eq,$n)"))
        @test solve_affine_integer(impossible_profit; time_limit_sec = 60).infeasibility_proven
        push!(executed, (:knapsack, :integer_quantities))
        cases = ((:bin_packing, :uniform_condition), (:bin_packing, :indexed_conditions),
            (:bin_packing, :loads), (:bin_packing, :limits), (:knapsack, :integer_quantities))
        @test executed == Set((family, variant) for (family, variant) in cases
            if :z3_exact_affine_integer in coverage_entry(family, variant).execution_profiles)
    end
end

@testitem "XCSP3 SMT certifies affine extrema and element on infinite domains" tags=[:integer_smt] begin
    using XCSP3
    begin
        import z3_jll
        n = big(typemax(Int)) + 29
        for (family, variant) in ((:minimum, :integer_views), (:maximum, :integer_views),
                (:minimum_arg, :first), (:minimum_arg, :last), (:maximum_arg, :any),
                (:element, :member), (:element, :shifted_integer_list), (:element, :shifted_integer_matrix))
            entry = coverage_entry(family, variant)
            @test entry.verify_assignment && :z3_exact_affine_integer in entry.execution_profiles
        end
        source = """
            <instance format="XCSP3" type="COP"><variables>
              <var id="x">$n..+infinity</var><var id="y">$n..+infinity</var>
              <var id="i">-infinity..+infinity</var><var id="j">-infinity..+infinity</var>
              <var id="r">$n..+infinity</var><var id="k">$(n+2)</var>
              </variables><constraints>
                <minimum><list>add(x,1) y</list><condition>(eq,$(n+1))</condition></minimum>
                <maximum><list>x add(y,1)</list><condition>(eq,k)</condition></maximum>
                <minimumArg rank="first"><list startIndex="$n">x y x</list>
                  <condition>(eq,$n)</condition></minimumArg>
                <minimumArg rank="last"><list startIndex="$n">x y x</list>
                  <condition>(eq,k)</condition></minimumArg>
                <maximumArg><list startIndex="-2">y x y</list><condition>(eq,0)</condition></maximumArg>
                <element><list>x y</list><value>$(n+1)</value></element>
                <element><list startIndex="-2">y x</list><index>i</index>
                  <condition>(eq,$n)</condition></element>
                <element><list>5 k</list><index>j</index><value>k</value></element>
                <element><matrix startRowIndex="$n" startColIndex="0">(x,y)(k,x)</matrix>
                  <index>r j</index><condition>(eq,y)</condition></element>
              </constraints><objectives><minimize>add(x,y,r)</minimize></objectives></instance>
            """
        original = parse_instance(source)
        expected = Dict("x" => n, "y" => n+1, "i" => -1, "j" => 1, "r" => n, "k" => n+2)
        for model in (original, parse_instance(write_instance(original; preserve_structure = false)),
                parse_instance_json(write_instance_json(original)))
            result = solve_affine_integer(model; time_limit_sec = 60)
            @test result.optimality_proven && result.assignment == expected && result.objective_value == 3n+1
            @test verify_affine_integer_solution(model, expected; require_optimality = true, time_limit_sec = 60)
        end
        membership = replace(source,
            "<condition>(eq,$n)</condition>" => "<condition>(in,set($n,$(n+20)))</condition>",
            "<condition>(eq,y)</condition>" => "<condition>(notin,set($n,$(n+2)))</condition>")
        member = parse_instance(membership)
        replay = parse_instance_json(write_instance_json(member; preserve_structure=false))
        solved = solve_affine_integer(replay; time_limit_sec=60)
        @test solved.optimality_proven && solved.objective_value == 3n+1 && solved.assignment == expected
        @test verify_affine_integer_solution(member, solved.assignment; require_optimality=true, time_limit_sec=60)
        impossible_member = parse_instance(replace(membership, "(in,set($n,$(n+20)))" =>
            "(in,set($(n+20)))"))
        @test solve_affine_integer(impossible_member; time_limit_sec=60).infeasibility_proven
        for substitution in (
                "<minimumArg rank=\"first\">" => "<minimumArg rank=\"last\">",
                "<maximumArg>" => "<maximumArg rank=\"first\">",
                "startColIndex=\"0\"" => "startColIndex=\"2\"",
                "<value>$(n+1)</value>" => "<value>$(n+2)</value>")
            impossible = parse_instance(replace(source, substitution))
            @test solve_affine_integer(impossible; time_limit_sec = 60).infeasibility_proven
        end
    end
end

@testitem "XCSP3 SMT certifies channel and precedence on infinite domains" tags=[:integer_smt] begin
    using XCSP3
    begin
        import z3_jll
        n = big(typemax(Int)) + 31
        for (family, variant) in ((:channel, :shifted_involution), (:channel, :shifted_inverse),
                (:channel, :shifted_boolean_selection), (:precedence, :covered),
                (:precedence, :unbounded_implicit_order))
            entry = coverage_entry(family, variant)
            @test entry.verify_assignment && :z3_exact_affine_integer in entry.execution_profiles
        end
        channel = """
            <instance format="XCSP3" type="COP"><variables>
              <var id="x">$n..+infinity</var><var id="y">$n..+infinity</var>
              <var id="a">-infinity..+infinity</var><var id="b">-infinity..+infinity</var>
              <var id="c">100..+infinity</var><var id="u">-infinity..+infinity</var>
              <var id="v">-infinity..+infinity</var></variables><constraints>
                <intension>gt(x,y)</intension>
                <channel><list startIndex="$n">x y</list></channel>
                <channel><list startIndex="-2">x y</list><list startIndex="$n">a b c</list></channel>
                <channel><list startIndex="$n">u v</list><value>y</value></channel>
              </constraints><objectives><minimize>add(x,y,c)</minimize></objectives></instance>
            """
        original = parse_instance(channel)
        function declare(list, first_index; other=nothing, value=nothing, other_index=0)
            return CoreConstraint(nothing, :channel,
                (; list, other, value, first_index, other_index, inline=false))
        end
        channels = [declare(["x", "y"], n),
            declare(["x", "y"], -2; other=["a", "b", "c"], other_index=n),
            declare(["u", "v"], n; value="y")]
        @test all(validate_core_constraint, channels)
        authored = Instance(; type="COP", original.variables, original.objectives,
            constraints=AbstractConstraint[first(original.constraints), channels...])
        channel_xml = write_instance(authored; preserve_structure=false)
        @test occursin("startIndex=\"$n\"", channel_xml)
        expected = Dict("x" => n+1, "y" => n, "a" => -1, "b" => -2, "c" => 100, "u" => 1, "v" => 0)
        for model in (original, authored, parse_instance(channel_xml), parse_instance_json(write_instance_json(authored)))
            optimum = solve_affine_integer(model; time_limit_sec = 60)
            @test optimum.optimality_proven && optimum.assignment == expected && optimum.objective_value == 2n+101
            @test verify_affine_integer_solution(model, expected; require_optimality = true, time_limit_sec = 60)
        end
        impossible_channel = parse_instance(replace(channel, "gt(x,y)" => "eq(x,$(n+2))"))
        @test solve_affine_integer(impossible_channel; time_limit_sec = 60).infeasibility_proven

        precedence = """
            <instance format="XCSP3" type="COP"><variables>
              <var id="x">$n</var><var id="y">$(n+10)..+infinity</var>
              <var id="z">$(n+10)..+infinity</var></variables><constraints>
                <intension>lt(y,z)</intension>
                <precedence>x y z</precedence>
                <precedence><list>x y z</list><values covered="true">$n $(n+10) $(n+11)</values></precedence>
                <slide><list>x y z</list><precedence><list>%0 %1</list></precedence></slide>
              </constraints><objectives><minimize>add(x,y,z)</minimize></objectives></instance>
            """
        model = parse_instance(precedence)
        expected = Dict("x" => n, "y" => n+10, "z" => n+11)
        replay = parse_instance_json(write_instance_json(model; preserve_structure=false))
        ordered = solve_affine_integer(replay; time_limit_sec = 60)
        @test ordered.optimality_proven && ordered.assignment == expected && ordered.objective_value == 3n+21
        @test verify_affine_integer_solution(model, expected; require_optimality = true, time_limit_sec = 60)
        @test !verify_integer_assignment(model, merge(expected, Dict("z" => n+12)))
        for substitution in (">$n</var>" => ">-infinity..$n</var>",
                "$(n+10) $(n+11)</values>" => "$(n+10) $(n+12)</values>",
                "<values covered=\"true\">$n $(n+10) $(n+11)" => "<values>$n $(n+11) $(n+10)")
            impossible = parse_instance(replace(precedence, substitution))
            @test solve_affine_integer(impossible; time_limit_sec = 60).infeasibility_proven
        end
        window_only = replace(precedence, "<precedence>x y z</precedence>" => "",
            "<precedence><list>x y z</list><values covered=\"true\">$n $(n+10) $(n+11)</values></precedence>" => "",
            "lt(y,z)" => "eq(z,$(n+12))")
        @test solve_affine_integer(parse_instance(window_only); time_limit_sec = 60).infeasibility_proven

        executed = Set{Symbol}()
        cases = (
            (:explicit, "<list>x y z</list><values>$(n+1) $(n+2)</values>"),
            (:covered, "<list>x y z</list><values covered=\"true\">$(n+1) $(n+2)</values>"),
            (:implicit, "<list>x y z</list>"),
            (:inline_implicit, "x y z"),
        )
        for (variant, body) in cases
            xml = """
                <instance format="XCSP3" type="COP">
                  <variables><var id="x">$n</var><var id="y">$(n+1)..+infinity</var>
                    <var id="z">$(n+1)..+infinity</var></variables>
                  <constraints><intension>lt(y,z)</intension><precedence>$body</precedence></constraints>
                  <objectives><minimize>add(y,z)</minimize></objectives>
                </instance>
                """
            reference = parse_instance(xml)
            source = if variant === :implicit
                rule = CoreConstraint(nothing, :precedence,
                    (; list=["x", "y", "z"], values=nothing, covered=false, inline=false))
                @test validate_core_constraint(rule)
                Instance(; type="COP", reference.variables, reference.objectives,
                    constraints=[first(reference.constraints), rule])
            else
                reference
            end
            normalized = write_instance(source; preserve_structure=false)
            parsed = parse_instance(normalized)
            @test parsed.constraints == reference.constraints
            roundtrip = parse_instance_json(write_instance_json(parsed; preserve_structure=false))
            result = solve_affine_integer(roundtrip; time_limit_sec=60)
            @test result.optimality_proven && result.objective_value == 2n+3
            @test result.assignment == Dict("x" => n, "y" => n+1, "z" => n+2)
            @test verify_affine_integer_solution(source, result.assignment; require_optimality=true, time_limit_sec=60)
            wrong = Dict("x" => n, "y" => n+2, "z" => n+3)
            @test !verify_integer_assignment(source, wrong)
            impossible = parse_instance(replace(xml, "lt(y,z)" => "and(eq(y,$(n+2)),eq(z,$(n+3)))"))
            @test solve_affine_integer(impossible; time_limit_sec=60).infeasibility_proven
            push!(executed, variant)
            variant === :implicit && push!(executed, :unbounded_implicit_order)
        end
        variants = (first.(cases)..., :unbounded_implicit_order)
        @test executed == Set(variant for variant in variants
            if :z3_exact_affine_integer in coverage_entry(:precedence, variant).execution_profiles)
    end
end

@testitem "XCSP3 SMT certifies language and circuit constraints on infinite domains" tags=[:integer_smt] begin
    using XCSP3
    begin
        import z3_jll
        n = big(typemax(Int)) + 37
        for (family, variant) in ((:regular, :deterministic), (:regular, :nondeterministic),
                (:mdd, :layered_integer), (:circuit, :shifted_variable_size))
            entry = coverage_entry(family, variant)
            @test entry.verify_assignment && :z3_exact_affine_integer in entry.execution_profiles
        end
        language = """
            <instance format="XCSP3" type="COP"><variables>
              <var id="x">$n..+infinity</var><var id="y">$n..+infinity</var>
              <var id="flag">1</var></variables><constraints>
                <regular><list>x y</list>
                  <transitions>(s,$n,a)(s,$n,b)(a,$(n+1),t)(b,$(n+2),t)</transitions>
                  <start>s</start><final>t</final>
                </regular>
                <not><regular><list>x y</list><transitions>(s,$n,a)(a,$(n+1),t)</transitions>
                  <start>s</start><final>t</final></regular>
                </not>
                <mdd reifiedBy="flag"><list>x y</list>
                  <transitions>(s,$n,a)(s,$n,b)(a,$(n+1),t)(b,$(n+2),t)</transitions>
                </mdd>
              </constraints><objectives><minimize>y</minimize></objectives></instance>
            """
        original = parse_instance(language)
        expected = Dict("x" => n, "y" => n+2, "flag" => 1)
        for model in (original, parse_instance(write_instance(original; preserve_structure = false)),
                parse_instance_json(write_instance_json(original)))
            optimum = solve_affine_integer(model; time_limit_sec = 60)
            @test optimum.optimality_proven && optimum.assignment == expected && optimum.objective_value == n+2
            @test verify_affine_integer_solution(model, expected; require_optimality = true, time_limit_sec = 60)
        end
        rejected_word = parse_instance(replace(language, "<var id=\"flag\">1" => "<var id=\"flag\">0"))
        @test solve_affine_integer(rejected_word; time_limit_sec = 60).infeasibility_proven
        @test !verify_integer_assignment(original, merge(expected, Dict("y" => n+1)))
        dead_layer = parse_instance(replace(language,
            "(s,$n,a)(a,$(n+1),t)" => "(s,$n,t)(u,$(n+1),t)"))
        result = solve_affine_integer(dead_layer; time_limit_sec = 60)
        @test result.optimality_proven && result.objective_value == n+1

        circuit = """
            <instance format="XCSP3" type="COP"><variables>
              <array id="s" size="[4]">$n..+infinity</array>
              <var id="k">0..+infinity</var><var id="flag">1</var>
              </variables><constraints>
                <intension>eq(s[0],$(n+1))</intension><intension>eq(s[1],$n)</intension>
                <circuit reifiedBy="flag"><list startIndex="$n">s[]</list><size>k</size></circuit>
              </constraints><objectives><minimize>add(k,s[2],s[3])</minimize></objectives></instance>
            """
        model = parse_instance(circuit)
        expected = Dict("s[0]" => n+1, "s[1]" => n, "s[2]" => n+2, "s[3]" => n+3, "k" => 2, "flag" => 1)
        replay = parse_instance_json(write_instance_json(model; preserve_structure=false))
        cycle = solve_affine_integer(replay; time_limit_sec = 60)
        @test cycle.optimality_proven && cycle.assignment == expected && cycle.objective_value == 2n+7
        @test verify_affine_integer_solution(model, expected; require_optimality = true, time_limit_sec = 60)
        two_cycles = replace(circuit, "</constraints>" => "<intension>eq(s[2],$(n+3))</intension>" *
            "<intension>eq(s[3],$(n+2))</intension><intension>eq(k,4)</intension></constraints>")
        rejected_cycle = parse_instance(two_cycles)
        @test solve_affine_integer(rejected_cycle; time_limit_sec = 60).infeasibility_proven
        @test !verify_integer_assignment(model, merge(expected, Dict("s[2]" => n+3, "s[3]" => n+2, "k" => 4)))
        negated = parse_instance(replace(two_cycles, "<var id=\"flag\">1" => "<var id=\"flag\">0"))
        outside = solve_affine_integer(negated; time_limit_sec = 60)
        @test outside.optimality_proven && outside.objective_value == 2n+9
        @test verify_affine_integer_solution(negated, outside.assignment; require_optimality = true, time_limit_sec = 60)

        variants = (:inline_list, :list, :constant_size, :variable_size, :shifted_list,
            :shifted_constant_size, :shifted_variable_size)
        executed = Set{Symbol}()
        for variant in variants
            start = variant in (:shifted_list, :shifted_constant_size, :shifted_variable_size) ? n : 0
            attribute = iszero(start) ? "" : " startIndex=\"$start\""
            body = variant === :inline_list ? "s[]" : "<list$attribute>s[]</list>"
            variable_size = variant in (:variable_size, :shifted_variable_size)
            if variable_size
                body *= "<size>k</size>"
            elseif variant in (:constant_size, :shifted_constant_size)
                body *= "<size>2</size>"
            end
            objective = variable_size ? "k" : "add(s[2],s[3])"
            source = parse_instance("""
                <instance format="XCSP3" type="COP">
                  <variables><array id="s" size="[4]">$start..+infinity</array><var id="k">0..+infinity</var></variables>
                  <constraints>
                    <intension>eq(s[0],$(start+1))</intension><intension>eq(s[1],$start)</intension>
                    <circuit>$body</circuit>
                  </constraints><objectives><minimize>$objective</minimize></objectives>
                </instance>
                """)
            local model = parse_instance_json(write_instance_json(source; preserve_structure=false))
            proof = solve_affine_integer(model; time_limit_sec=60)
            @test proof.optimality_proven && proof.objective_value == (variable_size ? 2 : 2start+5)
            @test verify_affine_integer_solution(source, proof.assignment; require_optimality=true, time_limit_sec=60)
            invalid = merge(proof.assignment, Dict("s[2]" => start+3, "s[3]" => start+2))
            @test !verify_integer_assignment(source, invalid)
            push!(executed, variant)
        end
        @test executed == Set(variant for variant in variants
            if :z3_exact_affine_integer in coverage_entry(:circuit, variant).execution_profiles)
    end
end

@testitem "XCSP3 SMT certifies specialized objective groups on infinite domains" tags=[:integer_smt] begin
    using XCSP3
    begin
        import z3_jll
        n = big(typemax(Int)) + 41
        for (family, variant) in ((:specialized_objective, :minimum), (:specialized_objective, :maximum),
                (:specialized_objective, :nvalues), (:specialized_objective, :lex),
                (:cop, :affine_lexicographic_infinite_domains), (:cop, :affine_pareto_infinite_domains))
            entry = coverage_entry(family, variant)
            @test entry.verify_assignment && :z3_exact_affine_integer in entry.execution_profiles
        end
        function instance_xml(objectives; combination = "", constraint = "eq(add(x,y),$(2n+2))")
            return """
                <instance format="XCSP3" type="COP"><variables>
                  <var id="x">$n..+infinity</var><var id="y">$n..+infinity</var>
                  <var id="z">0</var>
                  </variables><constraints><intension>$constraint</intension></constraints>
                  <objectives$combination>$objectives</objectives>
                </instance>
                """
        end
        for (objective, expected) in (
                ("<minimize type=\"minimum\"><list>x y</list><coeffs>2 2</coeffs></minimize>", 2n),
                ("<minimize type=\"maximum\">x y</minimize>", n+1),
                ("<minimize type=\"nValues\">x y</minimize>", 1),
                ("<maximize type=\"nValues\">x y</maximize>", 2))
            model = parse_instance(instance_xml(objective))
            optimum = solve_affine_integer(model; time_limit_sec = 60)
            @test optimum.optimality_proven && optimum.objective_value == optimum.objective_bound == expected
            @test verify_affine_integer_solution(model, optimum.assignment; objective_value = expected,
                require_optimality = true, time_limit_sec = 60)
        end
        weighted = "<minimize type=\"lex\"><list>x y</list><coeffs>-1 1</coeffs></minimize>"
        original = parse_instance(instance_xml(weighted))
        expected = (-(n+2), n)
        for model in (original, parse_instance(write_instance(original; preserve_structure = false)),
                parse_instance_json(write_instance_json(original)))
            optimum = solve_affine_integer(model; time_limit_sec = 60)
            @test optimum.optimality_proven && optimum.objective_value == optimum.objective_bound == expected
            @test optimum.lexicographic_blocks == optimum.lexicographic_blocks_proven == 2
            @test verify_affine_integer_solution(model, optimum.assignment; objective_value = expected,
                require_optimality = true, time_limit_sec = 60)
        end
        @test !verify_affine_integer_solution(original, Dict("x" => n+2, "y" => n, "z" => 0);
            objective_value = collect(expected), time_limit_sec = 60)

        element(tag, value=""; attributes=Dict{String,String}(), children=CoreElement[]) =
            CoreElement(tag, attributes, value, children)
        function authored_vector(mode, head)
            variables = element("variables"; children=[element("var", bounds; attributes=Dict("id"=>name))
                for (name, bounds) in (("x","$n..+infinity"), ("y","$n..+infinity"), ("z","0"))])
            constraints = element("constraints"; children=[element("intension", "eq(add(x,y),$(2n+2))")])
            objectives = element("objectives"; attributes=Dict("combination"=>mode),
                children=[head, element("minimize", "z")])
            root = element("instance"; attributes=Dict("type"=>"COP", "format"=>"XCSP3"),
                children=[variables, constraints, objectives])
            model = parse_instance(write_instance(root))
            @test XCSP3._objective_combination(model) === Symbol(mode)
            return model
        end
        nested = authored_vector("lexico", element("minimize"; attributes=Dict("type"=>"lex"),
            children=[element("list", "x y"), element("coeffs", "-1 1")]))
        nested_replay = parse_instance_json(write_instance_json(nested; preserve_structure=false))
        priorities = solve_affine_integer(nested_replay; time_limit_sec = 60)
        @test priorities.optimality_proven && priorities.objective_value == [expected, 0]
        @test priorities.priorities_proven == 2 && priorities.lexicographic_blocks_proven == 3
        @test verify_affine_integer_solution(nested, priorities.assignment; objective_value = [expected, 0],
            require_optimality = true, time_limit_sec = 60)

        pareto = authored_vector("pareto", element("minimize", "x y"; attributes=Dict("type"=>"lex")))
        pareto_replay = parse_instance_json(write_instance_json(pareto; preserve_structure=false))
        front = solve_affine_integer(pareto_replay; time_limit_sec = 60)
        @test front.pareto_proven && front.objective_value == [(n,n+2), 0]
        @test verify_affine_integer_solution(pareto, front.assignment; require_optimality = true, time_limit_sec = 60)
        @test !verify_affine_integer_solution(pareto, Dict("x" => n+1, "y" => n+1, "z" => 0);
            require_optimality = true, time_limit_sec = 60)

        open_model = parse_instance(instance_xml("<maximize type=\"lex\">x y</maximize>"; constraint = "eq(x,$n)"))
        unbounded = solve_affine_integer(open_model; time_limit_sec = 60)
        @test unbounded.unbounded_proven && !unbounded.optimality_proven && isnothing(unbounded.objective_bound)
        @test unbounded.lexicographic_blocks == 2 && unbounded.lexicographic_blocks_proven == 1
        @test unbounded.objective_value[1] == n
    end
end

@testitem "XCSP3 SMT certifies piecewise integer expressions on infinite domains" tags=[:integer_smt] begin
    using XCSP3
    begin
        import z3_jll
        n = big(typemax(Int)) + 43
        for family in (:intension, :functional_objective)
            entry = coverage_entry(family, :piecewise_linear_integer)
            @test entry.verify_assignment && :z3_exact_affine_integer in entry.execution_profiles
        end
        source = """
            <instance format="XCSP3" type="COP"><variables>
              <var id="x">$n..+infinity</var><var id="y">-infinity..+infinity</var>
              <var id="b">0..1</var></variables><constraints>
                <intension>ge(max(min(add(x,1),$(n+4)),$(n+2)),$(n+3))</intension>
                <intension>eq(div(y,3),-2)</intension><intension>eq(mod(y,3),-1)</intension>
                <intension>eq(div(abs(y),-3),-2)</intension><intension>eq(mod(abs(y),-3),1)</intension>
                <intension>eq(if(b,mul(2,abs(y)),3),14)</intension>
                <intension>if(b,in(eq(y,-7),set(1)),0)</intension>
                <minimum><list>abs(y) max(x,0)</list><condition>(eq,7)</condition></minimum>
                <sum><list>abs(y) min(x,$(n+10))</list><coeffs>2 1</coeffs>
                  <condition>(ge,$(n+16))</condition>
                </sum>
              </constraints><objectives><minimize>add(x,dist(y,-4),if(and(b,eq(mod(y,3),-1)),0,20))</minimize>
              </objectives></instance>
            """
        original = parse_instance(source)
        expected = Dict("x" => n+2, "y" => -7, "b" => 1)
        for model in (original, parse_instance(write_instance(original; preserve_structure = false)),
                parse_instance_json(write_instance_json(original)))
            optimum = solve_affine_integer(model; time_limit_sec = 60)
            @test optimum.optimality_proven && optimum.assignment == expected && optimum.objective_value == n+5
            @test verify_affine_integer_solution(model, expected; objective_value = n+5,
                require_optimality = true, time_limit_sec = 60)
        end
        infeasible = parse_instance(replace(source, "eq(mod(y,3),-1)" => "eq(mod(y,3),1)"))
        @test solve_affine_integer(infeasible; time_limit_sec = 60).infeasibility_proven
        for substitution in ("div(y,3)" => "div(y,0)", "div(y,3)" => "div(y,y)",
                "mul(2,abs(y))" => "pow(x,y)", "<var id=\"b\">0..1" => "<var id=\"b\">0..2")
            unsupported = parse_instance(replace(source, substitution))
            @test_throws ArgumentError solve_affine_integer(unsupported; time_limit_sec = 60)
        end

        absolute_cost = """
            <instance format="XCSP3" type="COP"><variables>
              <var id="x">-infinity..-$(n+1) $n..+infinity</var>
              </variables><constraints/><objectives><minimize>abs(x)</minimize></objectives></instance>
            """
        absolute_model = parse_instance(absolute_cost)
        nearest = solve_affine_integer(absolute_model; time_limit_sec = 60)
        @test nearest.optimality_proven && nearest.assignment == Dict("x" => n) && nearest.objective_value == n
        @test !verify_affine_integer_solution(absolute_model, Dict("x" => -(n+1));
            require_optimality = true, time_limit_sec = 60)
        unbounded = parse_instance(replace(absolute_cost, "minimize" => "maximize"))
        @test solve_affine_integer(unbounded; time_limit_sec = 60).unbounded_proven
    end
end

@testitem "XCSP3 SMT certifies integer dispersion on infinite domains" tags=[:integer_smt] begin
    using XCSP3
    begin
        import z3_jll
        function native_dispersion(reference, replacements)
            constraints = copy(reference.constraints)
            for (index, family, arguments) in replacements
                constraint = XCSP3.CoreConstraint(nothing, family, arguments)
                @test XCSP3.validate_core_constraint(constraint)
                constraints[index] = constraint
            end
            model = XCSP3.Instance(; type="COP", reference.variables, constraints, reference.objectives)
            xml = write_instance(model; preserve_structure=false)
            @test xml == write_instance(reference; preserve_structure=false)
            @test parse_instance(xml).constraints == reference.constraints
            return model
        end
        n = big(typemax(Int)) + 47
        for (family, profile) in ((:balance, :z3_exact_affine_integer),
                (:deviation, :z3_exact_affine_integer), (:spread, :z3_exact_nonlinear_integer))
            entry = coverage_entry(family, :integer_dispersion_on_infinite_domains)
            @test entry.verify_assignment && profile in entry.execution_profiles
        end
        balance_source = """
            <instance format="XCSP3" type="COP"><variables>
              <array id="x" size="[3]">$n..+infinity</array>
              </variables><constraints>
                <ordered><list>x[]</list><operator>le</operator></ordered>
                <balance><list>x[]</list><condition>(eq,1)</condition></balance>
                <balance><list>x[]</list><values>$n $(n+1) $(n+2)</values><condition>(eq,1)</condition></balance>
              </constraints><objectives><minimize>add(mul(4,x[0]),mul(2,x[1]),x[2])</minimize></objectives>
            </instance>
            """
        balance_reference = parse_instance(balance_source)
        balance_list = ["x[0]", "x[1]", "x[2]"]
        balance_condition = XCSP3._counting_condition("(eq,1)")
        original = native_dispersion(balance_reference, (
            (2, :balance, (; list=balance_list, condition=balance_condition, values=nothing)),
            (3, :balance, (; list=balance_list, condition=balance_condition, values=[n, n+1, n+2])),
        ))
        expected = Dict("x[0]" => n, "x[1]" => n, "x[2]" => n+1)
        for model in (original, parse_instance(write_instance(original; preserve_structure = false)),
                parse_instance_json(write_instance_json(original)))
            result = solve_affine_integer(model; time_limit_sec = 60)
            @test result.optimality_proven && result.assignment == expected
            @test result.objective_value == result.objective_bound == 7n+1
            @test verify_affine_integer_solution(model, expected; require_optimality = true, time_limit_sec = 60)
        end
        no_balance = parse_instance(replace(balance_source, "<values>$n $(n+1) $(n+2)" => "<values>$n"))
        @test solve_affine_integer(no_balance; time_limit_sec = 60).infeasibility_proven

        deviation_source = """
            <instance format="XCSP3" type="COP"><variables>
              <var id="x">$n..+infinity</var><var id="y">$n..+infinity</var><var id="s">$(2n+3)</var>
              </variables><constraints>
                <intension>le(x,y)</intension>
                <deviation><list>x y</list><condition>(in,6..6)</condition></deviation>
                <deviation><list>x y</list><total>s</total><condition>(eq,6)</condition></deviation>
              </constraints><objectives><minimize>y</minimize></objectives></instance>
            """
        deviation_list = ["x", "y"]
        deviation_model = native_dispersion(parse_instance(deviation_source), (
            (2, :deviation, (; list=deviation_list, condition=XCSP3._counting_condition("(in,6..6)"), total=nothing)),
            (3, :deviation, (; list=deviation_list, condition=XCSP3._counting_condition("(eq,6)"), total="s")),
        ))
        deviation_result = solve_affine_integer(deviation_model; time_limit_sec = 60)
        @test deviation_result.optimality_proven &&
            deviation_result.assignment == Dict("x" => n, "y" => n+3, "s" => 2n+3)
        @test deviation_result.objective_value == deviation_result.objective_bound == n+3
        @test verify_affine_integer_solution(deviation_model, deviation_result.assignment;
            require_optimality = true, time_limit_sec = 60)
        wrong_total = parse_instance(replace(deviation_source, ">$(2n+3)</var>" => ">$(2n+4)</var>"))
        @test solve_affine_integer(wrong_total; time_limit_sec = 60).infeasibility_proven

        spread_source = """
            <instance format="XCSP3" type="COP"><variables>
              <var id="x">$n</var><var id="y">$n..+infinity</var><var id="s">-infinity..+infinity</var>
              </variables><constraints>
                <spread><list>x y</list><total>s</total><condition>(eq,9)</condition></spread>
              </constraints><objectives><minimize>s</minimize></objectives></instance>
            """
        spread_model = native_dispersion(parse_instance(spread_source), (
            (1, :spread, (; list=["x", "y"], condition=XCSP3._counting_condition("(eq,9)"), total="s")),
        ))
        spread_result = solve_affine_integer(spread_model; time_limit_sec = 60)
        @test spread_result.optimality_proven && spread_result.objective_value == spread_result.objective_bound == 2n+3
        @test spread_result.assignment == Dict("x" => n, "y" => n+3, "s" => 2n+3)
        @test verify_affine_integer_solution(spread_model, spread_result.assignment;
            require_optimality = true, time_limit_sec = 60)
        impossible_spread = parse_instance(replace(spread_source, "(eq,9)" => "(lt,0)", "<total>s</total>" => ""))
        @test solve_affine_integer(impossible_spread; time_limit_sec = 60).infeasibility_proven
        limited = solve_affine_integer(spread_model; time_limit_sec = 60, max_steps = 0)
        @test limited.status === :resource_limit && !limited.optimality_proven
    end
end

@testitem "XCSP3 SMT certifies flow and sumCosts on infinite domains" tags=[:integer_smt] begin
    using XCSP3
    begin
        import z3_jll
        n = big(typemax(Int)) + 53
        for variant in (:unbounded_default_cost, :integer_literals, :integer_distinct_values, :integer_matrix)
            entry = coverage_entry(:sum_costs, variant)
            @test entry.verify_assignment && :z3_exact_affine_integer in entry.execution_profiles
        end
        literal_source = """
            <instance format="XCSP3" type="COP"><variables>
              <var id="x">$n..+infinity</var><var id="y">$n..+infinity</var>
              </variables><constraints>
                <sumCosts defaultCost="10"><list restriction="allDifferent">x y</list>
                  <literals cost="2">(x,$n)</literals><literals cost="3">(*,$(n+1))</literals>
                  <condition>(eq,12)</condition>
                </sumCosts>
              </constraints><objectives><minimize>add(x,y)</minimize></objectives></instance>
            """
        original = parse_instance(literal_source)
        expected = Dict("x" => n, "y" => n+2)
        for model in (original, parse_instance(write_instance(original; preserve_structure = false)),
                parse_instance_json(write_instance_json(original)))
            result = solve_affine_integer(model; time_limit_sec = 60)
            @test result.optimality_proven && result.assignment == expected
            @test result.objective_value == result.objective_bound == 2n+2
            @test verify_affine_integer_solution(model, expected; objective_value = 2n+2,
                require_optimality = true, time_limit_sec = 60)
            @test !verify_integer_assignment(model, Dict("x" => n, "y" => n+1))
            @test verify_integer_assignment(model, Dict("x" => n, "y" => n+3))
            @test !verify_affine_integer_solution(model, Dict("x" => n, "y" => n+3);
                require_optimality = true, time_limit_sec = 60)
        end
        impossible_cost = parse_instance(replace(literal_source, "(eq,12)" => "(eq,11)"))
        @test solve_affine_integer(impossible_cost; time_limit_sec = 60).infeasibility_proven
        without_default = parse_instance(replace(literal_source, " defaultCost=\"10\"" => ""))
        @test_throws ArgumentError solve_affine_integer(without_default; time_limit_sec = 60)

        distinct_source = replace(literal_source,
            "<list restriction=\"allDifferent\">x y</list>" => "<set>x y</set>",
            "<literals cost=\"2\">(x,$n)</literals><literals cost=\"3\">(*,$(n+1))</literals>" =>
                "<values cost=\"-1\">$n</values><values cost=\"3\">$(n+1)</values>",
            "(eq,12)" => "(eq,3)")
        set_model = parse_instance(distinct_source)
        distinct_result = solve_affine_integer(set_model; time_limit_sec = 60)
        @test distinct_result.optimality_proven && distinct_result.assignment == Dict("x" => n+1, "y" => n+1)
        @test verify_affine_integer_solution(set_model, distinct_result.assignment;
            require_optimality = true, time_limit_sec = 60)

        matrix_source = replace(literal_source, "$n..+infinity" => "$n $(n+2)..$(n+3)",
            " defaultCost=\"10\"" => "",
            "<literals cost=\"2\">(x,$n)</literals><literals cost=\"3\">(*,$(n+1))</literals>" =>
                "<costMatrix>(5,-1,2)(1,0,7)</costMatrix>", "(eq,12)" => "(eq,0)")
        matrix_model = parse_instance(matrix_source)
        matrix_result = solve_affine_integer(matrix_model; time_limit_sec = 60)
        @test matrix_result.optimality_proven && matrix_result.assignment == Dict("x" => n+2, "y" => n)
        @test verify_affine_integer_solution(matrix_model, matrix_result.assignment;
            require_optimality = true, time_limit_sec = 60)

        flow_source = """
            <instance format="XCSP3" type="COP"><variables>
              <array id="f" size="[3]">$n..+infinity</array>
              <var id="loop">-infinity..+infinity</var>
              </variables><constraints>
                <flow><list>f[] loop</list><balance>2 -1 -1</balance><arcs>(2,0)(0,1)(1,2)(0,0)</arcs>
                  <capacities>$n..+infinity -infinity..+infinity $n..+infinity -infinity..-1</capacities>
                  <weights>1 -2 3 0</weights><condition>(eq,$(2n+1))</condition>
                </flow>
              </constraints><objectives><maximize>loop</maximize></objectives></instance>
            """
        flow_model = parse_instance(flow_source)
        routed = solve_affine_integer(flow_model; time_limit_sec = 60)
        @test routed.optimality_proven && routed.objective_value == -1
        @test routed.assignment == Dict("f[0]" => n+1, "f[1]" => n+3, "f[2]" => n+2, "loop" => -1)
        @test verify_affine_integer_solution(flow_model, routed.assignment; require_optimality = true, time_limit_sec = 60)
        broken_balance = parse_instance(replace(flow_source, "<balance>2 -1 -1" => "<balance>2 -1 0"))
        @test solve_affine_integer(broken_balance; time_limit_sec = 60).infeasibility_proven

        variable_weight_source = replace(flow_source, "</variables>" =>
            "<var id=\"a\">1</var><var id=\"b\">-2</var><var id=\"w\">2..+infinity</var>" *
            "<var id=\"d\">0</var><var id=\"p\">2</var><var id=\"q\">-1</var></variables>",
            "<balance>2 -1 -1" => "<balance>p q q", "<weights>1 -2 3 0" => "<weights>a b w d",
            "<capacities>$n..+infinity" => "<capacities>$(n+1)..$(n+1)")
        variable_weight_model = parse_instance(variable_weight_source)
        charged = solve_affine_integer(variable_weight_model; time_limit_sec = 60)
        @test charged.optimality_proven && charged.assignment["w"] == 3 && charged.objective_bound == -1
        @test verify_affine_integer_solution(variable_weight_model, charged.assignment;
            require_optimality = true, time_limit_sec = 60)
    end
end

@testitem "XCSP3 SMT certifies permutations and runs on infinite domains" tags=[:integer_smt] begin
    using XCSP3
    begin
        import z3_jll
        n = big(typemax(Int)) + 59
        offset = -n
        mapped_constraint = """
            <permutation><list>a b a</list><list startIndex="$offset" restriction="increasing">y[]</list>
              <mapping>m[]</mapping></permutation>
            """
        permutation_source = """
            <instance format="XCSP3" type="COP"><variables>
              <var id="a">$(n+1)</var><var id="b">$n</var>
              <array id="y" size="[3]">$n..+infinity</array>
              <array id="m" size="[3]">-infinity..+infinity</array>
              </variables><constraints>
                <permutation><list>a b a</list><list>y[]</list></permutation>
                $mapped_constraint
                <intension>le(m[0],m[2])</intension>
              </constraints><objectives><minimize>add(y[0],y[1],y[2])</minimize></objectives></instance>
            """
        original = parse_instance(permutation_source)
        expected = Dict("a" => n+1, "b" => n, "y[0]" => n, "y[1]" => n+1, "y[2]" => n+1,
            "m[0]" => offset+1, "m[1]" => offset, "m[2]" => offset+2)
        for model in (original, parse_instance(write_instance(original; preserve_structure = false)),
                parse_instance_json(write_instance_json(original)))
            result = solve_affine_integer(model; time_limit_sec = 60)
            @test result.optimality_proven && result.assignment == expected && result.objective_value == 3n+2
            @test verify_affine_integer_solution(model, expected; require_optimality = true, time_limit_sec = 60)
        end
        duplicate_position = parse_instance(replace(permutation_source, "le(m[0],m[2])" => "eq(m[0],m[2])"))
        @test solve_affine_integer(duplicate_position; time_limit_sec = 60).infeasibility_proven
        wrong_multiplicity = parse_instance(replace(permutation_source,
            mapped_constraint => "<intension>eq(y[2],a)</intension>",
            "le(m[0],m[2])" => "and(eq(y[0],b),eq(y[1],b))"))
        @test length(wrong_multiplicity.constraints) == 3
        @test semantic_id(wrong_multiplicity.constraints[2]) === :intension
        @test solve_affine_integer(wrong_multiplicity; time_limit_sec = 60).infeasibility_proven

        sequence_source = """
            <instance format="XCSP3" type="COP"><variables>
              <array id="x" size="[4]">$n..+infinity</array><var id="k">1</var>
              </variables><constraints>
                <sequence><list window="2">x[]</list><values>$n $n</values><condition>(eq,k)</condition></sequence>
                <sequence><list window="$n">x[]</list><values>$n</values><condition>(lt,0)</condition></sequence>
              </constraints><objectives><minimize>add(mul(4,x[0]),x[1],x[2],x[3])</minimize></objectives></instance>
            """
        sequence_model = parse_instance(sequence_source)
        alternating = solve_affine_integer(sequence_model; time_limit_sec = 60)
        @test alternating.optimality_proven &&
            alternating.assignment == Dict("x[0]" => n, "x[1]" => n+1, "x[2]" => n, "x[3]" => n+1, "k" => 1)
        @test alternating.objective_value == 7n+2
        @test verify_affine_integer_solution(sequence_model, alternating.assignment;
            require_optimality = true, time_limit_sec = 60)
        impossible_window = parse_instance(replace(sequence_source, "window=\"$n\"" => "window=\"3\""))
        @test solve_affine_integer(impossible_window; time_limit_sec = 60).infeasibility_proven

        stretch_source = replace(sequence_source,
            "<sequence><list window=\"2\">x[]</list><values>$n $n</values><condition>(eq,k)</condition></sequence>" =>
                "<stretch><list>x[]</list><values>$n $(n+1)</values><widths>2..2 2..2</widths>" *
                "<patterns>($n,$(n+1))</patterns></stretch><intension>eq(x[0],$n)</intension>",
            "window=\"$n\">x[]</list><values>$n</values><condition>(lt,0)" =>
                "window=\"3\">x[]</list><values>$n</values><condition>(in,set(1,2))")
        stretch_model = parse_instance(stretch_source)
        runs = solve_affine_integer(stretch_model; time_limit_sec = 60)
        @test runs.optimality_proven &&
            runs.assignment == Dict("x[0]" => n, "x[1]" => n, "x[2]" => n+1, "x[3]" => n+1, "k" => 1)
        @test verify_affine_integer_solution(stretch_model, runs.assignment; require_optimality = true, time_limit_sec = 60)
        for substitution in ("($n,$(n+1))" => "($(n+1),$n)", "2..2 2..2" => "2..2 3..3")
            impossible_run = parse_instance(replace(stretch_source, substitution))
            @test solve_affine_integer(impossible_run; time_limit_sec = 60).infeasibility_proven
        end
    end
end

@testitem "XCSP3 SMT certifies successor paths and components on infinite domains" tags=[:integer_smt] begin
    using XCSP3
    begin
        import z3_jll
        executed = Set{Tuple{Symbol,Symbol}}()
        n = big(typemax(Int)) + 61
        rooted_source = """
            <instance format="XCSP3" type="COP"><variables>
              <array id="x" size="[4]">$n..+infinity</array>
              <var id="s">$n</var><var id="t">$(n+3)</var><var id="k">0..+infinity</var>
              </variables><constraints>
                <intension>eq(x[0],$(n+1))</intension><intension>eq(x[1],$(n+2))</intension>
                <path><list startIndex="$n">x[]</list><start>s</start><final>t</final><size>k</size></path>
                <tree><list startIndex="$n">x[]</list><root>t</root><size>k</size></tree>
              </constraints><objectives><minimize>k</minimize></objectives></instance>
            """
        original = parse_instance(rooted_source)
        expected = Dict("x[0]" => n+1, "x[1]" => n+2, "x[2]" => n+3, "x[3]" => n+3, "s" => n, "t" => n+3, "k" => 4)
        for model in (original, parse_instance(write_instance(original; preserve_structure = false)),
                parse_instance_json(write_instance_json(original)))
            result = solve_affine_integer(model; time_limit_sec = 60)
            @test result.optimality_proven && result.assignment == expected && result.objective_value == 4
            @test verify_affine_integer_solution(model, expected; require_optimality = true, time_limit_sec = 60)
        end
        wrong_endpoint = parse_instance(replace(rooted_source, "<final>t</final>" => "<final>$(n+4)</final>"))
        @test solve_affine_integer(wrong_endpoint; time_limit_sec = 60).infeasibility_proven
        zero_edges = parse_instance(replace(rooted_source,
            "eq(x[0],$(n+1))" => "eq(x[0],$n)", "eq(x[1],$(n+2))" => "eq(x[1],$(n+1))",
            "<start>s</start>" => "<start>t</start>"))
        singleton = solve_affine_integer(zero_edges; time_limit_sec = 60)
        @test singleton.optimality_proven && singleton.objective_value == 1
        @test verify_affine_integer_solution(zero_edges, singleton.assignment; require_optimality = true, time_limit_sec = 60)

        rooted_variants = (:integer_successors, :variable_endpoints, :constant_size, :variable_size, :shifted_indices)
        for family in (:path, :tree), variant in rooted_variants
            start = variant === :shifted_indices ? n : 0
            start_attribute = iszero(start) ? "" : " startIndex=\"$start\""
            end_vertex = start + 3
            variable_endpoints = variant === :variable_endpoints
            source_vertex = variable_endpoints ? "s" : string(start)
            target_vertex = variable_endpoints ? "t" : string(end_vertex)
            endpoints = family === :path ? "<start>$source_vertex</start><final>$target_vertex</final>" :
                "<root>$target_vertex</root>"
            size = variant === :constant_size ? "<size>4</size>" : variant === :variable_size ? "<size>k</size>" : ""
            objective = variant === :variable_size ? "k" : "x[0]"
            source = parse_instance("""
                <instance format="XCSP3" type="COP">
                  <variables><array id="x" size="[4]">$start..+infinity</array>
                    <var id="s">$start..$(start+1)</var><var id="t">$(start+2)..$end_vertex</var>
                    <var id="k">0..+infinity</var></variables>
                  <constraints>
                    <instantiation><list>x[]</list><values>$(start+1) $(start+2) $end_vertex $end_vertex</values></instantiation>
                    <$family><list$start_attribute>x[]</list>$endpoints$size</$family>
                  </constraints><objectives><minimize>$objective</minimize></objectives>
                </instance>
                """)
            model = parse_instance_json(write_instance_json(source; preserve_structure=false))
            solved = solve_affine_integer(model; time_limit_sec=60)
            @test solved.optimality_proven && solved.objective_value == (variant === :variable_size ? 4 : start+1)
            @test verify_affine_integer_solution(source, solved.assignment; require_optimality=true, time_limit_sec=60)
            push!(executed, (family, variant))
        end

        function component_model(tag, successors; count_loops = true, negated = false)
            constraint = """
                <$tag countLoops="$count_loops"><list startIndex="$n">x[]</list>
                  <condition>(eq,k)</condition></$tag>
                """
            negated && (constraint = "<not>$constraint</not>")
            return parse_instance("""
                <instance format="XCSP3" type="COP"><variables>
                  <array id="x" size="[4]">$n..+infinity</array><var id="k">0..+infinity</var>
                  </variables><constraints>
                    <instantiation><list>x[]</list><values>$(join(n .+ successors, ' '))</values></instantiation>
                    $constraint
                  </constraints><objectives><minimize>k</minimize></objectives></instance>
                """)
        end
        for (tag, family, successors, with_loops, without_loops) in (
                ("nPaths", :n_paths, [1,2,2,3], 2, 1),
                ("nTrees", :n_trees, [2,2,2,3], 2, 1),
                ("nCircuits", :n_circuits, [1,0,2,3], 3, 1),
                ("nCircuits", :n_circuits, [1,0,3,2], 2, 2))
            for (count_loops, component_count) in ((true, with_loops), (false, without_loops))
                model = component_model(tag, successors; count_loops)
                certified = solve_affine_integer(model; time_limit_sec = 60)
                @test certified.optimality_proven && certified.objective_value == component_count
                @test verify_affine_integer_solution(model, certified.assignment;
                    require_optimality = true, time_limit_sec = 60)
                push!(executed, (family, :integer_successors), (family, :count_condition))
                count_loops || push!(executed, (family, :excluding_isolated_loops))
            end
        end
        branching = component_model("nPaths", [2,2,2,3])
        cyclic_tree = component_model("nTrees", [1,0,2,3])
        trailing_circuit = component_model("nCircuits", [1,0,1,3])
        for impossible in (branching, cyclic_tree, trailing_circuit)
            @test solve_affine_integer(impossible; time_limit_sec = 60).infeasibility_proven
        end
        negated = component_model("nTrees", [1,0,2,3]; negated = true)
        negated_result = solve_affine_integer(negated; time_limit_sec = 60)
        @test negated_result.optimality_proven && negated_result.objective_value == 0
        @test verify_affine_integer_solution(negated, negated_result.assignment;
            require_optimality = true, time_limit_sec = 60)
        cases = [(family, variant) for family in (:path, :tree) for variant in rooted_variants]
        append!(cases, ((family, variant) for family in (:n_paths, :n_trees, :n_circuits)
            for variant in (:integer_successors, :count_condition, :excluding_isolated_loops)))
        @test executed == Set((family, variant) for (family, variant) in cases
            if :z3_exact_affine_integer in coverage_entry(family, variant).execution_profiles)
    end
end

@testitem "XCSP3 SMT certifies recursive integer grammars on infinite domains" tags=[:integer_smt] begin
    using XCSP3
    begin
        import z3_jll
        n = big(typemax(Int)) + 67
        entry = coverage_entry(:grammar, :integer_context_free)
        @test entry.verify_assignment && :z3_exact_affine_integer in entry.execution_profiles
        source = """
            <instance format="XCSP3" type="COP"><variables>
              <array id="x" size="[4]">$n..+infinity</array>
              </variables><constraints>
                <grammar><list>x[]</list><terminal>$n $(n+1)</terminal>
                  <rules>(S,S S)(S,$n S $(n+1))(S,E)(E,E)(E,)</rules><start>S</start>
                </grammar>
                <not><grammar><list>x[]</list><terminal>$n $(n+1)</terminal>
                  <rules>(T,$n $n $(n+1) $(n+1))</rules><start>T</start>
                </grammar></not>
              </constraints><objectives><minimize>x[1]</minimize></objectives></instance>
            """
        original = parse_instance(source)
        expected = Dict("x[0]" => n, "x[1]" => n+1, "x[2]" => n, "x[3]" => n+1)
        for model in (original, parse_instance(write_instance(original; preserve_structure = false)),
                parse_instance_json(write_instance_json(original)))
            result = solve_affine_integer(model; time_limit_sec = 60)
            @test result.optimality_proven && result.assignment == expected && result.objective_value == n+1
            @test verify_affine_integer_solution(model, expected; require_optimality = true, time_limit_sec = 60)
        end
        impossible = parse_instance(replace(source, "(T,$n $n $(n+1) $(n+1))" =>
            "(T,$n $n $(n+1) $(n+1))(T,$n $(n+1) $n $(n+1))"))
        @test solve_affine_integer(impossible; time_limit_sec = 60).infeasibility_proven

        function short_grammar(rules)
            return parse_instance("""
                <instance format="XCSP3" type="COP"><variables>
                  <array id="x" size="[2]">$n..+infinity</array>
                  </variables><constraints><grammar><list>x[]</list><terminal>$n $(n+1)</terminal>
                    <rules>$rules</rules><start>S</start></grammar>
                  </constraints><objectives><minimize>x[0]</minimize></objectives></instance>
                """)
        end
        nullable = short_grammar("(S,E A E B E)(A,$(n+1))(B,$n)(E,F)(F,E)(F,)")
        word = solve_affine_integer(nullable; time_limit_sec = 60)
        @test word.optimality_proven && word.assignment == Dict("x[0]" => n+1, "x[1]" => n)
        @test verify_affine_integer_solution(nullable, word.assignment; require_optimality = true, time_limit_sec = 60)
        for rules in ("(S,E)(E,S)(E,)", "(T,$n $(n+1))", "(S,A B)(A,$n)")
            @test solve_affine_integer(short_grammar(rules); time_limit_sec = 60).infeasibility_proven
        end
        @test solve_affine_integer(nullable; time_limit_sec = 0).status === :time_limit
    end
end

@testitem "XCSP3 SMT certifies general integer grammars within a rewrite budget" tags=[:integer_smt] begin
    using XCSP3
    begin
        import z3_jll
        n = big(typemax(Int)) + 71
        entry = coverage_entry(:grammar, :integer_general_productions)
        @test entry.verify_assignment && :z3_exact_affine_integer in entry.execution_profiles
        function grammar_model(rules; negated = false)
            constraint = """
                <grammar><list>x y</list><terminal>$n $(n+1)</terminal>
                  <rules>$rules</rules><start>S</start></grammar>
                """
            negated && (constraint = "<not>$constraint</not>")
            return parse_instance("""
                <instance format="XCSP3" type="COP"><variables>
                  <var id="x">$n..+infinity</var><var id="y">$n..+infinity</var>
                  </variables><constraints>$constraint</constraints>
                  <objectives><minimize>add(mul(2,x),y)</minimize></objectives></instance>
                """)
        end
        branching = "(S,A B)(A B,$n $(n+1))(A B,$(n+1) $n)"
        source = grammar_model(branching)
        best = Dict("x" => n, "y" => n+1)
        for model in (source, parse_instance(write_instance(source; preserve_structure = false)),
                parse_instance_json(write_instance_json(source)))
            result = solve_affine_integer(model; time_limit_sec = 60, max_grammar_work = 1000)
            @test result.optimality_proven && result.assignment == best && result.objective_value == 3n+1
            @test verify_affine_integer_solution(model, best; require_optimality = true,
                time_limit_sec = 60, max_grammar_work = 1000)
        end
        alternative = Dict("x" => n+1, "y" => n)
        @test verify_affine_integer_solution(source, alternative; time_limit_sec = 60)
        @test !verify_affine_integer_solution(source, alternative; require_optimality = true, time_limit_sec = 60)

        contracting = grammar_model("(S,A B B)(A B,B)(B B,$n $(n+1))")
        shrunk = solve_affine_integer(contracting; time_limit_sec = 60)
        @test shrunk.optimality_proven && shrunk.assignment == best
        @test verify_affine_integer_solution(contracting, best; require_optimality = true, time_limit_sec = 60)
        empty_language = grammar_model("(S,A B)(A B,B A)(B A,A B)")
        @test solve_affine_integer(empty_language; time_limit_sec = 60).infeasibility_proven
        complement = grammar_model(branching; negated = true)
        excluded = solve_affine_integer(complement; time_limit_sec = 60)
        @test excluded.optimality_proven && excluded.assignment == Dict("x" => n, "y" => n)
        @test verify_affine_integer_solution(complement, excluded.assignment;
            require_optimality = true, time_limit_sec = 60)

        unending = "(S,A)(A,A A)(A A,A)(A A,$n $(n+1))"
        for model in (source, complement, grammar_model(unending), grammar_model(unending; negated = true))
            budget = model === source || model === complement ? 0 : 100
            limited = solve_affine_integer(model; time_limit_sec = 60, max_grammar_work = budget)
            @test limited.status === :resource_limit && isnothing(limited.assignment)
            @test !limited.optimality_proven && !limited.infeasibility_proven
        end
        @test !verify_affine_integer_solution(source, best; require_optimality = true,
            time_limit_sec = 60, max_grammar_work = 0)
        @test solve_affine_integer(source; time_limit_sec = 0).status === :time_limit
    end
end

@testitem "XCSP3 SMT certifies explicit soft costs on infinite domains" tags=[:integer_smt] begin
    using XCSP3
    begin
        import z3_jll
        n = big(typemax(Int)) + 79
        source = """
            <instance format="XCSP3" type="COP"><variables>
              <var id="x">$n..+infinity</var><var id="y">$n..+infinity</var>
              <var id="k">0..+infinity</var><var id="d">0..+infinity</var>
              <var id="p">0..+infinity</var><var id="c">0..+infinity</var>
              <var id="flag">1</var></variables><constraints>
                <extension type="soft" defaultCost="7" reifiedBy="flag"><list>x</list>
                  <tuples cost="5">-infinity..$(n+1)</tuples>
                  <tuples cost="2">$(n+3)..+infinity</tuples><cost>k</cost>
                </extension>
                <extension type="soft" defaultCost="9"><list>x y</list>
                  <tuples cost="3">($(n+3),$(n+1))</tuples><cost>p</cost>
                </extension>
                <intension type="soft"><function>abs(sub(y,$(n+1)))</function><cost>(eq,d)</cost></intension>
                <and type="soft">
                  <intension type="soft" violationCost="11"><function>eq(x,$(n+4))</function>
                    <cost>(eq,0)</cost></intension>
                  <intension>eq(d,0)</intension>
                  <cost>c</cost>
                </and>
              </constraints><objectives><minimize>add(k,d,p,c)</minimize></objectives></instance>
            """
        original = parse_instance(source)
        expected = Dict("x" => n+3, "y" => n+1, "k" => 2, "d" => 0, "p" => 3, "c" => 1, "flag" => 1)
        for model in (original, parse_instance(write_instance(original; preserve_structure = false)),
                parse_instance_json(write_instance_json(original)))
            result = solve_affine_integer(model; time_limit_sec = 60)
            @test result.optimality_proven && result.assignment == expected
            @test result.objective_value == result.objective_bound == 6
            @test verify_integer_assignment(original, result.assignment; objective_value = 6)
            @test verify_affine_integer_solution(model, expected; require_optimality = true, time_limit_sec = 60)
        end
        default_model = parse_instance(replace(source, "</constraints>" =>
            "<intension>eq(x,$(n+2))</intension></constraints>"))
        default_result = solve_affine_integer(default_model; time_limit_sec = 60)
        @test default_result.optimality_proven && default_result.objective_value == 17
        @test default_result.assignment["k"] == 7 && default_result.assignment["p"] == 9
        @test verify_affine_integer_solution(default_model, default_result.assignment;
            require_optimality = true, time_limit_sec = 60)

        negated = parse_instance(replace(source, "<var id=\"flag\">1" => "<var id=\"flag\">0"))
        negated_result = solve_affine_integer(negated; time_limit_sec = 60)
        @test negated_result.optimality_proven && negated_result.objective_value == 4
        @test negated_result.assignment == merge(expected, Dict("flag" => 0, "k" => 0))
        @test verify_affine_integer_solution(negated, negated_result.assignment;
            require_optimality = true, time_limit_sec = 60)
        impossible = parse_instance(replace(source, "<var id=\"k\">0..+infinity" => "<var id=\"k\">6"))
        @test solve_affine_integer(impossible; time_limit_sec = 60).infeasibility_proven
    end
end

@testitem "XCSP3 SMT certifies soft list and slide violation measures" tags=[:integer_smt, :weighted] begin
    using XCSP3
    begin
        import z3_jll
        n = big(typemax(Int)) + 1
        source = """
            <instance format="XCSP3" type="WCSP"><variables>
              <var id="a">$n</var><var id="b">$(n+1)</var><var id="z">-infinity..+infinity</var>
            </variables><constraints lb="2">
              <allDifferent type="soft" violationMeasure="var"><list>a a z</list></allDifferent>
              <allDifferent type="soft" violationMeasure="dec">a a z</allDifferent>
              <slide type="soft" circular="true"><list>a a z</list><intension>ne(%0,%1)</intension></slide>
              <permutation type="soft" violationMeasure="var"><list>a a z</list><list>a b b</list></permutation>
            </constraints></instance>
            """
        model = parse_instance(source)
        best = Dict("a" => n, "b" => n+1, "z" => n+1)
        for instance in (model, parse_instance(write_instance(model; preserve_structure = false)),
                parse_instance_json(write_instance_json(model)))
            result = solve_affine_integer(instance; time_limit_sec = 60)
            @test result.optimality_proven && result.objective_value == result.objective_bound == 6
            @test result.assignment == best && verify_weighted_solution(instance, best, 6)
        end
        finite = parse_instance(replace(source, "-infinity..+infinity" => "$(n-1)..$(n+2)"))
        @test solve_weighted(finite; time_limit_sec = 60).objective_value == 6
        @test verify_affine_integer_solution(model, best; objective_value = 6,
            require_optimality = true, time_limit_sec = 60)
        for (value, cost) in ((n, 12), (n+2, 7))
            fixed = parse_instance(replace(source, "-infinity..+infinity" => string(value)))
            result = solve_affine_integer(fixed; time_limit_sec = 60)
            @test result.optimality_proven && result.objective_bound == cost
            @test result.objective_value == solve_weighted(fixed; time_limit_sec = 60).objective_value
        end
        explicit = replace(source, "type=\"WCSP\"" => "type=\"COP\"", " lb=\"2\"" => "",
            "</constraints>" => "</constraints><objectives><minimize>z</minimize></objectives>",
            "</list></allDifferent>" => "</list><cost>(eq,1)</cost></allDifferent>",
            "a a z</allDifferent>" => "<list>a a z</list><cost>(eq,1)</cost></allDifferent>",
            "</intension></slide>" => "</intension><cost>(eq,1)</cost></slide>",
            "<list>a b b</list></permutation>" => "<list>a b b</list><cost>(eq,1)</cost></permutation>")
        explicit_result = solve_affine_integer(parse_instance(explicit); time_limit_sec = 60)
        @test explicit_result.optimality_proven && explicit_result.objective_value == n+1
        @test explicit_result.assignment == best

        for (measure, cost) in (("var", 2), ("dec", 3))
            measured = """
                <instance format="XCSP3" type="CSP"><variables><var id="x">$n</var></variables>
                <constraints><allDifferent type="soft" violationMeasure="$measure">
                  <list>x x x</list><cost>(eq,$cost)</cost>
                </allDifferent></constraints></instance>
                """
            @test solve_affine_integer(parse_instance(measured); time_limit_sec = 60).status === :feasible
            wrong = parse_instance(replace(measured, "(eq,$cost)" => "(eq,$(5-cost))"))
            @test solve_affine_integer(wrong; time_limit_sec = 60).infeasibility_proven
        end
    end
end

@testitem "XCSP3 SMT distinguishes soft cardinality costs and undefined bounds" tags=[:integer_smt, :weighted] begin
    using XCSP3
    begin
        import z3_jll
        n = big(typemax(Int)) + 1
        source = """
            <instance format="XCSP3" type="WCSP"><variables>
              <var id="a">$n</var><var id="x">$(n+2)..+infinity</var>
            </variables><constraints>
              <cardinality type="soft" violationMeasure="var">
                <list>a a x</list><values closed="true">$n $(n+1)</values><occurs>1..1 1..2</occurs>
              </cardinality>
              <intension type="soft">dist(x,$(n+2))</intension>
            </constraints></instance>
            """
        expected = Dict("a" => n, "x" => n+2)
        for (measure, optimum) in (("var", 2), ("val", 3))
            model = parse_instance(replace(source, "Measure=\"var\"" => "Measure=\"$measure\""))
            for instance in (model, parse_instance(write_instance(model; preserve_structure = false)),
                    parse_instance_json(write_instance_json(model)))
                answer = solve_affine_integer(instance; time_limit_sec = 60)
                @test answer.optimality_proven && answer.objective_bound == optimum
                @test answer.assignment == expected && verify_weighted_solution(instance, expected, optimum)
            end
            @test verify_affine_integer_solution(model, expected; objective_value = optimum,
                require_optimality = true, time_limit_sec = 60)
        end
        underfilled = parse_instance(replace(source, "1..1 1..2" => "0 1"))
        @test solve_affine_integer(underfilled; time_limit_sec = 60).infeasibility_proven
        dynamic = """
            <instance format="XCSP3" type="CSP"><variables>
              <var id="a">$n</var><var id="b">$n</var><var id="x">-infinity..+infinity</var>
              <var id="lower">1</var><var id="upper">2</var><var id="flag">0</var>
            </variables><constraints>
              <cardinality type="soft" violationMeasure="var" reifiedBy="flag">
                <list>a a x</list><values closed="true">a b</values><occurs>lower upper</occurs><cost>(ge,0)</cost>
              </cardinality>
            </constraints></instance>
            """
        for measure in ("var", "val")
            duplicate = replace(dynamic, "Measure=\"var\"" => "Measure=\"$measure\"")
            answer = solve_affine_integer(parse_instance(duplicate); time_limit_sec = 60)
            @test answer.status === :feasible && verify_integer_assignment(parse_instance(duplicate), answer.assignment)
            distinct = parse_instance(replace(duplicate, "<var id=\"b\">$n" => "<var id=\"b\">$(n+1)"))
            @test solve_affine_integer(distinct; time_limit_sec = 60).infeasibility_proven
        end
    end
end

@testitem "XCSP3 SMT certifies distances to regular languages over open domains" tags=[:integer_smt, :weighted] begin
    using XCSP3
    begin
        import z3_jll
        n = big(typemax(Int)) + 1
        automaton = """
            <transitions>(q0,$(n+1),q1)(q0,$(n+1),dead)(q1,$(n+2),q2)(q2,$(n+3),q3)
                         (dead,0,dead)(other,0,other)</transitions><start>q0</start><final>q3</final>
            """
        function fixture(measure; domain = "$(n+1)..+infinity", states = automaton)
            return parse_instance("""
                <instance format="XCSP3" type="WCSP"><variables>
                  <var id="a">$(n+2)</var><var id="b">$(n+3)</var><var id="x">$domain</var>
                </variables><constraints>
                  <regular type="soft" violationMeasure="$measure"><list>a b x</list>$states</regular>
                  <intension type="soft">dist(x,$(n+1))</intension>
                </constraints></instance>
                """)
        end
        expected = Dict("a" => n+2, "b" => n+3, "x" => n+1)
        for (measure, optimum) in (("var", 3), ("edit", 2))
            model = fixture(measure)
            for instance in (model, parse_instance(write_instance(model; preserve_structure = false)),
                    parse_instance_json(write_instance_json(model)))
                answer = solve_affine_integer(instance; time_limit_sec = 60)
                @test answer.optimality_proven && answer.objective_bound == optimum
                @test answer.assignment == expected && verify_weighted_solution(instance, expected, optimum)
            end
            finite = fixture(measure; domain = "$(n+1)..$(n+4)")
            @test solve_weighted(finite; time_limit_sec = 60).objective_value == optimum
            @test verify_affine_integer_solution(model, expected; objective_value = optimum,
                require_optimality = true, time_limit_sec = 60)
            unreachable = fixture(measure; states = replace(automaton, "<final>q3" => "<final>other"))
            @test solve_affine_integer(unreachable; time_limit_sec = 60).infeasibility_proven
        end
        for (flag, status) in ((0, :feasible), (1, :infeasible))
            model = parse_instance("""
                <instance format="XCSP3" type="CSP"><variables>
                  <var id="x">-infinity..+infinity</var><var id="flag">$flag</var>
                </variables><constraints>
                  <regular type="soft" violationMeasure="var" reifiedBy="flag">
                    <list>x</list>$automaton<cost>(ge,0)</cost>
                  </regular>
                </constraints></instance>
                """)
            @test solve_affine_integer(model; time_limit_sec = 60).status === status
        end
    end
end

@testitem "XCSP3 SMT certifies exact fuzzy maximin on infinite domains" tags=[:integer_smt, :fuzzy] begin
    using XCSP3
    begin
        import z3_jll
        n = big(typemax(Int)) + 5
        source = """
            <instance format="XCSP3" type="FCSP"><variables>
              <var id="x">-infinity..+infinity</var><var id="y">$n</var>
            </variables><constraints>
              <extension type="fuzzy" defaultDegree="1/5"><list>x</list>
                <tuples degree="3/4">$(n+2)..+infinity</tuples>
              </extension>
              <extension type="fuzzy" defaultDegree="2/5"><list>x y</list>
                <tuples degree="11/15">($(n+3),$n)</tuples>
              </extension>
              <intension type="fuzzy">if(eq(fmod(sub(x,$n),-2),1),
                min(5/6,fdiv(add(10,sqr(fmod(sub(x,$n),2))),15)),1/3)</intension>
            </constraints></instance>
            """
        model = parse_instance(source)
        optimum = big(11)//15
        expected = Dict("x" => n+3, "y" => n)
        for instance in (model, parse_instance(write_instance(model; preserve_structure = false)),
                parse_instance_json(write_instance_json(model)))
            result = solve_affine_integer(instance; time_limit_sec = 60)
            @test result.optimality_proven && result.objective_value === result.objective_bound
            @test result.objective_value == optimum && result.assignment == expected
            @test verify_fuzzy_solution(instance, result.assignment, optimum)
        end
        finite = parse_instance(replace(source, "-infinity..+infinity" => "$(n-2)..$(n+4)"))
        @test solve_fuzzy(finite; time_limit_sec = 60).objective_value == optimum
        @test verify_affine_integer_solution(model, expected; objective_value = optimum,
            require_optimality = true, time_limit_sec = 60)
        @test !verify_affine_integer_solution(model, expected; objective_value = 3//4)
        @test !verify_affine_integer_solution(model, Dict("x" => n+1, "y" => n);
            require_optimality = true, time_limit_sec = 60)
        @test solve_affine_integer(model; max_steps = 0, time_limit_sec = 60).status === :resource_limit
        @test_throws ArgumentError solve_affine_integer(model; max_table_entries = 0, time_limit_sec = 60)
        unsupported = parse_instance(replace(source, "fdiv(add(10,sqr(fmod(sub(x,$n),2))),15)" => "nroot(1,x)"))
        @test_throws ArgumentError solve_affine_integer(unsupported; time_limit_sec = 60)
    end
end

@testitem "XCSP3 SMT certifies lifted comparisons and counting on integer collections" tags=[:integer_smt] begin
    using XCSP3
    begin
        import z3_jll
        names = ("x", "y", "u", "v")
        n = big(typemax(Int)) + 13
        variables = join("<var id=\"$name\">-infinity..+infinity</var>" for name in names)
        function pinned(body, raw)
            values = Dict(name => n + offset for (name, offset) in zip(names, raw))
            pins = join("<intension>eq($name,$(values[name]))</intension>" for name in names)
            return parse_instance("""
                <instance format="XCSP3" type="CSP"><variables>$variables</variables>
                  <constraints>$pins$body</constraints></instance>
                """), values
        end
        lists = "<list>x y</list><list>u v</list>"
        sets = "<set>x y</set><set>u v v</set>"
        msets = "<mset>x y y</mset><mset>u u v</mset>"
        function check_pinned(body, good, bad)
            instance, expected = pinned(body, good)
            model = parse_instance_json(write_instance_json(parse_instance(write_instance(instance; preserve_structure=false))))
            result = solve_affine_integer(model; time_limit_sec = 60)
            @test result.status === :feasible && result.assignment == expected
            @test verify_integer_assignment(model, expected)
            impossible, counterexample = pinned(body, bad)
            @test solve_affine_integer(impossible; time_limit_sec = 60).infeasibility_proven
            @test !verify_integer_assignment(impossible, counterexample)
        end
        for (body, good, bad, variant) in (
                ("<allDistant>$lists<condition>(eq,2)</condition></allDistant>", (0,1,1,0), (0,1,1,1), :tuple_hamming),
                ("<allDistant>$sets<condition>(eq,1)</condition></allDistant>", (0,1,2,3), (0,1,1,2), :set_minimum_distance),
                ("<allDistant case=\"overlapping\">$sets</allDistant>", (0,1,1,2), (0,1,2,3), :overlapping_sets),
                ("<allDistant case=\"disjoint\">$sets</allDistant>", (0,1,2,3), (0,1,1,2), :disjoint_sets),
                ("<allDistant>$msets<condition>(eq,2)</condition></allDistant>", (0,1,0,1), (0,1,1,0), :multiset_manhattan))
            entry = coverage_entry(:all_distant, variant)
            @test entry.verify_assignment && :z3_exact_affine_integer in entry.execution_profiles
            check_pinned(body, good, bad)
        end
        for (body, good, bad) in (
                ("<allEqual>$lists</allEqual>", (0,1,0,1), (0,1,1,0)),
                ("<allEqual>$lists<except>($n,$n)</except></allEqual>", (0,0,1,0), (0,1,1,0)),
                ("<allEqual>$sets</allEqual>", (0,1,1,0), (0,1,1,1)),
                ("<allEqual>$sets<except>{$n}</except></allEqual>", (0,0,1,1), (1,1,2,2)),
                ("<allEqual>$msets</allEqual>", (0,1,1,0), (0,1,0,1)),
                ("<allEqual>$msets<except>{{$n,$n,$n}}</except></allEqual>", (0,0,1,1), (1,1,2,2)),
                ("<allDifferent>$lists<except>($n,$n)</except></allDifferent>", (0,0,0,0), (1,1,1,1)),
                ("<allDifferent>$sets</allDifferent>", (0,1,1,2), (0,1,1,0)),
                ("<allDifferent>$msets</allDifferent>", (0,1,0,1), (0,1,1,0)),
                ("<allDifferent>$sets<except>{$n}</except></allDifferent>", (0,0,0,0), (0,1,1,0)),
                ("<allDifferent>$msets<except>{{$n,$n,$n}}</except></allDifferent>", (0,0,0,0), (0,1,1,0)),
                ("<ordered>$sets<operator>subset</operator></ordered>", (0,0,1,0), (0,1,1,0)),
                ("<ordered>$sets<operator>supseq</operator></ordered>", (0,1,1,1), (0,0,1,1)),
                ("<ordered>$msets<operator>subseq</operator></ordered>", (0,1,1,0), (0,1,0,1)),
                ("<allIncomparable>$lists</allIncomparable>", (0,1,1,0), (0,1,1,2)),
                ("<allIncomparable>$sets</allIncomparable>", (0,1,1,2), (0,1,1,1)),
                ("<allIncomparable>$msets</allIncomparable>", (0,1,0,1), (0,1,1,0)),
                ("<nValues>$lists<except>($n,$n)</except><condition>(eq,1)</condition></nValues>",
                    (0,0,1,0), (0,1,1,0)),
                ("<nValues>$sets<condition>(eq,1)</condition></nValues>", (0,1,1,0), (0,1,1,1)),
                ("<nValues>$msets<condition>(eq,1)</condition></nValues>", (0,1,1,0), (0,1,0,1)),
                ("<allDifferent><list restriction=\"convex\">x y u v</list></allDifferent>", (3,0,2,1), (4,0,2,1)),
                ("<allDifferent><list restriction=\"symmetric\" startIndex=\"$n\">x y u v</list></allDifferent>",
                    (1,0,2,3), (1,2,0,3)),
                ("<allDifferent><list restriction=\"symmetric irreflexive\" startIndex=\"$n\">x y u v</list></allDifferent>",
                    (1,0,3,2), (1,0,2,3)))
            check_pinned(body, good, bad)
        end

        strict_multiset, _ = pinned("<ordered>$msets<operator>subset</operator></ordered>", (0,1,1,0))
        @test solve_affine_integer(strict_multiset; time_limit_sec = 60).infeasibility_proven
        optimization = parse_instance("""
            <instance format="XCSP3" type="COP"><variables>
              <var id="x">$n..+infinity</var><var id="y">$n</var>
            </variables><constraints>
              <allDistant><set>x</set><set>y</set><condition>(ge,3)</condition></allDistant>
            </constraints><objectives><minimize>x</minimize></objectives></instance>
            """)
        optimum = solve_affine_integer(optimization; time_limit_sec = 60)
        @test optimum.optimality_proven && optimum.objective_value == optimum.objective_bound == n+3
        @test verify_affine_integer_solution(optimization, optimum.assignment; objective_value = n+3,
            require_optimality = true, time_limit_sec = 60)
    end
end

@testitem "XCSP3 SMT certifies integer nonlinear products and powers" tags=[:integer_smt] begin
    using XCSP3
    begin
        import z3_jll
        for family in (:intension, :functional_objective), variant in (:integer_nonlinear_products, :bounded_integer_exponent)
            entry = coverage_entry(family, variant)
            @test entry.verify_assignment && :z3_exact_nonlinear_integer in entry.execution_profiles
        end
        # Keep the nonlinear SMT input identical on 32- and 64-bit hosts.
        origin = big(typemax(Int64)) + 11
        source = """
            <instance format="XCSP3" type="COP"><variables>
              <var id="x">$origin..+infinity</var><var id="y">2..+infinity</var>
            </variables><constraints>
              <intension>eq(mul(sub(x,$origin),y),6)</intension>
            </constraints><objectives>
              <minimize>add(sqr(sub(x,$origin)),pow(y,add(1,2)),pow(x,0))</minimize>
            </objectives></instance>
            """
        model = parse_instance(source)
        expected = Dict("x" => origin + 3, "y" => 2)
        for instance in (model, parse_instance(write_instance(model; preserve_structure = false)),
                parse_instance_json(write_instance_json(model)))
            result = solve_affine_integer(instance; max_steps = 1_000_000, time_limit_sec = 60)
            @test result.assignment == expected && result.optimality_proven
            @test result.objective_value == result.objective_bound == 18
            @test verify_affine_integer_solution(instance, expected; objective_value = 18,
                require_optimality = true, max_steps = 1_000_000, time_limit_sec = 60)
        end
        bounded_proof = parse_instance(replace(source, "</constraints>" => "<intension>le(y,6)</intension></constraints>"))
        @test solve_affine_integer(bounded_proof; time_limit_sec = 60).optimality_proven
        finite = parse_instance(replace(source, "$origin..+infinity" => "$origin..$(origin+6)",
            "2..+infinity" => "2..6"))
        reference = solve_integer(finite; max_assignments = 35, time_limit_sec = 60)
        @test reference.optimality_proven && reference.assignment == expected && reference.objective_value == 18
        impossible = parse_instance(replace(source, "eq(mul(sub(x,$origin),y),6)" => "eq(sqr(sub(x,$origin)),2)"))
        @test solve_affine_integer(impossible; time_limit_sec = 60).infeasibility_proven
        for exponent in ("y", "-1")
            invalid = parse_instance(replace(source, "pow(x,0)" => "pow(x,$exponent)"))
            @test_throws ArgumentError solve_affine_integer(invalid; time_limit_sec = 60)
        end
        variable_power = """
            <instance format="XCSP3" type="CSP"><variables>
              <var id="x">-infinity..+infinity</var><var id="y">-1..2</var>
            </variables><constraints>
              <intension>ge(x,-3)</intension>
              <intension>eq(pow(x,add(y,1)),-8)</intension>
            </constraints></instance>
            """
        instance = parse_instance(variable_power)
        variable_result = solve_affine_integer(instance; time_limit_sec = 60)
        @test variable_result.status === :feasible && variable_result.assignment == Dict("x" => -2, "y" => 2)
        @test verify_affine_integer_solution(instance, variable_result.assignment)
        objective = parse_instance(replace(variable_power, "type=\"CSP\"" => "type=\"COP\"",
            "</instance>" => "<objectives><minimize>pow(x,add(y,1))</minimize></objectives></instance>"))
        optimum = solve_affine_integer(objective; time_limit_sec = 60)
        @test optimum.optimality_proven && optimum.objective_value == optimum.objective_bound == -8
        @test verify_affine_integer_solution(objective, optimum.assignment; objective_value=-8,
            require_optimality=true, time_limit_sec=60)
        negative_exponents = parse_instance(replace(variable_power, "add(y,1)" => "y"))
        @test_throws ArgumentError solve_affine_integer(negative_exponents; time_limit_sec = 60)
    end
end

@testitem "XCSP3 SMT preserves signed integer division with nonzero variable divisors" tags=[:integer_smt] begin
    using XCSP3
    begin
        import z3_jll
        for family in (:intension, :functional_objective)
            entry = coverage_entry(family, :nonzero_variable_integer_divisor)
            @test entry.verify_assignment && :z3_exact_nonlinear_integer in entry.execution_profiles
        end
        for numerator in (-7, 7), divisor in (-3, 3)
            quotient, remainder = divrem(numerator, divisor)
            source = """
                <instance format="XCSP3" type="CSP"><variables>
                  <var id="x">-infinity..+infinity</var><var id="y">-infinity..-1 1..+infinity</var>
                </variables><constraints>
                  <intension>eq(y,$divisor)</intension>
                  <intension>eq(div(x,y),$quotient)</intension>
                  <intension>eq(mod(x,y),$remainder)</intension>
                </constraints></instance>
                """
            original = parse_instance(source)
            instance = parse_instance_json(write_instance_json(original; preserve_structure=false))
            result = solve_affine_integer(instance; time_limit_sec = 60)
            @test result.assignment == Dict("x" => numerator, "y" => divisor)
            @test verify_affine_integer_solution(original, result.assignment)
            @test !verify_integer_assignment(original, Dict("x" => -numerator, "y" => divisor))
            impossible = parse_instance(replace(source, "mod(x,y),$remainder" => "mod(x,y),$divisor"))
            @test solve_affine_integer(impossible; time_limit_sec = 60).infeasibility_proven
        end
        objective_source = """
            <instance format="XCSP3" type="COP"><variables>
              <var id="x">-7</var><var id="y">1..+infinity</var><var id="z">1..+infinity</var>
            </variables><constraints><intension>eq(add(y,z),3)</intension></constraints>
            <objectives><minimize>div(x,add(y,z))</minimize></objectives></instance>
            """
        objective_instance = parse_instance(objective_source)
        optimum = solve_affine_integer(objective_instance; time_limit_sec = 60)
        @test optimum.optimality_proven && optimum.objective_value == optimum.objective_bound == -2
        @test verify_affine_integer_solution(objective_instance, optimum.assignment; objective_value = -2,
            require_optimality = true, time_limit_sec = 60)
        @test_throws ArgumentError solve_affine_integer(parse_instance(
            replace(objective_source, "1..+infinity" => "-1..+infinity")); time_limit_sec = 60)
        no_integer_root = parse_instance(replace(objective_source, "add(y,z))</minimize>" => "add(mul(2,y),1))</minimize>",
            "<var id=\"y\">1..+infinity" => "<var id=\"y\">-infinity..+infinity"))
        odd_divisor = solve_affine_integer(no_integer_root; time_limit_sec = 60)
        @test odd_divisor.optimality_proven && odd_divisor.objective_value == -7
    end
end

@testitem "XCSP3 fuzzy SMT certifies rational roots and fractional powers" tags=[:integer_smt, :fuzzy, :unbounded_exact_rational_roots, :finite_controls_for_roots_and_powers] begin
    using XCSP3
    begin
        import z3_jll
        origin = big(typemax(Int64)) + 23
        function fixture(expression, target)
            parse_instance("""
                <instance format="XCSP3" type="FCSP"><variables>
                  <var id="x">$origin..+infinity</var></variables><constraints>
                  <extension type="fuzzy" defaultDegree="0"><list>x</list>
                    <tuples degree="1">$target $(origin+2)</tuples>
                  </extension>
                  <intension type="fuzzy">$expression</intension>
                </constraints></instance>
                """)
        end
        for (expression, offset, degree) in (
                ("sqrt(fdiv(sub(x,$origin),9))", 4, 2//3),
                ("neg(nroot(fdiv(sub($origin,x),8),3))", 1, 1//2),
                ("pow(fdiv(sub(x,$origin),9),3/2)", 4, 8//27),
                ("if(eq(x,$origin),3/4,sqrt(sub($origin,x)))", 0, 3//4),
                ("if(eq(x,$origin),4/5,sqrt(-1))", 0, 4//5))
            instance = fixture(expression, origin+offset)
            model = parse_instance_json(write_instance_json(parse_instance(write_instance(instance; preserve_structure=false))))
            result = solve_affine_integer(model; time_limit_sec = 60)
            expected = Dict("x" => origin+offset)
            @test result.optimality_proven && result.objective_value == result.objective_bound == degree
            @test result.assignment == expected && verify_fuzzy_solution(model, expected, degree)
            @test verify_affine_integer_solution(model, expected; require_optimality = true,
                objective_value = degree, time_limit_sec = 60)
            @test !verify_affine_integer_solution(model, Dict("x" => origin+2); time_limit_sec = 60)
        end
        impossible = fixture("sqrt(fdiv(sub(x,$origin),9))", origin+4)
        impossible = parse_instance(replace(write_instance(impossible), "$origin..+infinity" => string(origin+2)))
        @test solve_affine_integer(impossible; time_limit_sec = 60).infeasibility_proven
        variable_degree = fixture("nroot(sub(x,$origin),sub(x,$origin))", origin+4)
        @test_throws ArgumentError solve_affine_integer(variable_degree; time_limit_sec = 60)
        for (expression, degree) in (("nroot(fdiv(sub(x,$origin),9),y)", 2//3),
                ("pow(fdiv(sub(x,$origin),9),fdiv(add(y,1),2))", 8//27))
            source = write_instance(fixture(expression, origin+4); preserve_structure=false)
            finite_controls = parse_instance(replace(source,
                "</variables>" => "<var id=\"y\">0..2</var></variables>",
                "</constraints>" => """<extension type="fuzzy" defaultDegree="0">
                    <list>y</list><tuples degree="1">2</tuples></extension></constraints>"""))
            replay = parse_instance(write_instance(finite_controls; preserve_structure=false))
            solution = solve_affine_integer(replay; time_limit_sec = 60)
            @test solution.optimality_proven && solution.objective_value == solution.objective_bound == degree
            @test solution.assignment == Dict("x" => origin+4, "y" => 2)
            @test verify_fuzzy_solution(finite_controls, solution.assignment, degree)
            @test_throws ArgumentError solve_affine_integer(finite_controls; max_table_entries = 3, time_limit_sec = 60)
        end
    end
end

@testitem "XCSP3 fuzzy SMT certifies negative rational powers on finite value sets" tags=[:integer_smt, :fuzzy, :negative_rational_power_with_finite_base, :finitely_valued_composite_operands] begin
    using XCSP3
    begin
        import z3_jll
        origin = big(typemax(Int64)) + 19
        source = """
            <instance format="XCSP3" type="FCSP"><variables>
              <var id="x">$origin..+infinity</var><var id="y">0 2 4 9</var>
            </variables><constraints>
              <intension type="fuzzy">if(eq(x,$origin),1/5,pow(y,-1/2))</intension>
            </constraints></instance>
            """
        original = parse_instance(source)
        for instance in (original, parse_instance(write_instance(original; preserve_structure=false)),
                parse_instance_json(write_instance_json(original)))
            answer = solve_affine_integer(instance; time_limit_sec = 60)
            @test answer.optimality_proven && answer.objective_value == answer.objective_bound == 1//2
            @test answer.assignment["x"] > origin && answer.assignment["y"] == 4
            @test verify_affine_integer_solution(instance, answer.assignment; objective_value = 1//2,
                require_optimality = true, time_limit_sec = 60)
        end
        @test verify_affine_integer_solution(original, Dict("x" => origin, "y" => 0); objective_value = 1//5)
        @test !verify_affine_integer_solution(original, Dict("x" => origin+1, "y" => 0))
        @test !verify_affine_integer_solution(original, Dict("x" => origin+1, "y" => 2))
        @test_throws ArgumentError solve_affine_integer(original; max_table_entries = 3, time_limit_sec = 60)
        coupled = parse_instance(replace(source, "<var id=\"y\">0 2 4 9</var>" => "",
            "if(eq(x,$origin),1/5,pow(y,-1/2))" =>
            "pow(if(eq(x,$origin),4,9),if(eq(x,$origin),-1/2,-1))"))
        optimum = solve_affine_integer(coupled; max_table_entries = 4, time_limit_sec = 60)
        @test optimum.optimality_proven && optimum.assignment == Dict("x" => origin)
        @test optimum.objective_value == optimum.objective_bound == 1//2
        @test verify_fuzzy_solution(coupled, optimum.assignment, 1//2)
        @test_throws ArgumentError solve_affine_integer(coupled; max_table_entries = 3, time_limit_sec = 60)

        division = parse_instance(replace(source, "<var id=\"y\">0 2 4 9</var>" => "",
            "if(eq(x,$origin),1/5,pow(y,-1/2))" => "fdiv(1,if(eq(x,$origin),3,2))"))
        result = solve_affine_integer(division; max_table_entries = 2, time_limit_sec = 60)
        @test result.optimality_proven && result.objective_value == result.objective_bound == 1//2
        @test result.assignment["x"] > origin
        @test verify_fuzzy_solution(division, result.assignment, 1//2)
        @test_throws ArgumentError solve_affine_integer(division; max_table_entries = 1, time_limit_sec = 60)
        composite = parse_instance(replace(write_instance(division), "if(eq(x,$origin),3,2)" =>
            "add(if(eq(x,$origin),1,2),if(eq(x,$origin),2,0))"))
        replay = parse_instance(write_instance(composite; preserve_structure=false))
        composed_result = solve_affine_integer(replay; max_table_entries = 8, time_limit_sec = 60)
        @test composed_result.optimality_proven && composed_result.objective_value == composed_result.objective_bound == 1//2
        @test composed_result.assignment["x"] > origin
        @test verify_fuzzy_solution(composite, composed_result.assignment, 1//2)
        @test_throws ArgumentError solve_affine_integer(composite; max_table_entries = 7, time_limit_sec = 60)
        unbounded_base = parse_instance(replace(source, "<var id=\"y\">0 2 4 9" => "<var id=\"y\">1..+infinity"))
        @test solve_affine_integer(unbounded_base; max_table_entries = 0, time_limit_sec = 60).objective_bound == 1
    end
end

@testitem "XCSP3 fuzzy SMT certifies bounded extrema over infinite operand domains" tags=[:integer_smt, :fuzzy, :finitely_valued_extrema_on_infinite_domains] begin
    using XCSP3
    begin
        import z3_jll
        origin = big(typemax(Int)) + 29
        function fixture(domain, expression)
            parse_instance("""
                <instance format="XCSP3" type="FCSP"><variables>
                  <var id="x">$domain</var></variables><constraints>
                  <intension type="fuzzy">$expression</intension>
                </constraints></instance>
                """)
        end
        clamp_model = fixture("-infinity..$origin",
            "fdiv(1,max(3/2,min(5/2,fdiv(sub(x,$origin),-2))))")
        for model in (clamp_model, parse_instance(write_instance(clamp_model; preserve_structure=false)),
                parse_instance_json(write_instance_json(clamp_model)))
            result = solve_affine_integer(model; max_table_entries = 3, time_limit_sec = 60)
            @test result.optimality_proven && result.objective_value == result.objective_bound == 2//3
            @test verify_fuzzy_solution(model, result.assignment, 2//3)
            @test verify_affine_integer_solution(model, Dict("x" => origin); objective_value = 2//3,
                require_optimality = true, time_limit_sec = 60)
        end
        @test_throws ArgumentError solve_affine_integer(clamp_model; max_table_entries = 2, time_limit_sec = 60)
        @test !verify_affine_integer_solution(clamp_model, Dict("x" => origin-5); objective_value = 2//3)

        half_bounded = fixture("1..+infinity", "fdiv(1,min(3,x))")
        optimum = solve_affine_integer(half_bounded; max_table_entries = 3, time_limit_sec = 60)
        @test optimum.optimality_proven && optimum.assignment == Dict("x" => 1)
        @test optimum.objective_value == optimum.objective_bound == 1
        unbounded = fixture("1..+infinity", "fdiv(1,max(3,x))")
        @test solve_affine_integer(unbounded; time_limit_sec = 60).objective_bound == 1//3
        squared_bound = fixture("-infinity..+infinity", "fdiv(1,min(3,add(1,sqr(sub(x,$origin)))))")
        square_result = solve_affine_integer(squared_bound; max_table_entries = 3, time_limit_sec = 60)
        @test square_result.optimality_proven && square_result.assignment == Dict("x" => origin)
        @test square_result.objective_value == 1

        sparse = fixture("-infinity..+infinity", "fdiv(1,max(1,if(eq(x,0),2,$origin)))")
        sparse_result = solve_affine_integer(sparse; max_table_entries = 5, time_limit_sec = 60)
        @test sparse_result.optimality_proven && sparse_result.objective_value == 1//2
        @test sparse_result.assignment == Dict("x" => 0)

        negative_base = fixture("-infinity..+infinity", "pow(max(-4,min(-2,sub(x,$origin))),-2)")
        power_result = solve_affine_integer(negative_base; max_table_entries = 3, time_limit_sec = 60)
        @test power_result.optimality_proven && power_result.objective_value == 1//4
        @test verify_fuzzy_solution(negative_base, power_result.assignment, 1//4)
        root_model = fixture("-infinity..+infinity", "nroot(1/4,max(1,min(2,x)))")
        root_result = solve_affine_integer(root_model; max_table_entries = 2, time_limit_sec = 60)
        @test root_result.optimality_proven && root_result.objective_value == 1//2
        @test verify_fuzzy_solution(root_model, root_result.assignment, 1//2)
    end
end

@testitem "XCSP3 certifies powers with fixed exponents and infinite FCSP domains" tags=[:integer_smt, :fuzzy, :negative_constant_powers_on_unbounded_domains, :fixed_radicals_with_variable_denominators] begin
    begin
        import z3_jll
        n = big(typemax(Int64)) + 31
        function fixture(domain, degree)
            parse_instance("""
                <instance format="XCSP3" type="FCSP"><variables>
                  <var id="x">$domain</var></variables><constraints>
                  <intension type="fuzzy">$degree</intension>
                </constraints></instance>
                """)
        end
        for (domain, expression, x, degree, max_steps) in (
                ("2..+infinity", "pow(x,-2)", 2, 1//4, 100_000),
                ("-infinity..-2", "neg(pow(x,-3))", -2, 1//8, 1_000_000),
                ("2..+infinity", "pow(x,-1/2)", 4, 1//2, 100_000),
                ("2..+infinity", "pow(fdiv(1,x),2)", 2, 1//4, 100_000),
                ("$n..+infinity", "if(eq(x,$n),3/4,mul(1/2,pow(sub(x,$n),-2)))", n, 3//4, 100_000))
            instance = fixture(domain, expression)
            answer = solve_affine_integer(instance; max_steps, max_table_entries=0, time_limit_sec=60)
            @test answer.optimality_proven && answer.objective_bound == answer.objective_value == degree
            @test answer.assignment == Dict("x"=>x) && verify_fuzzy_solution(instance, answer.assignment, degree)
            @test verify_affine_integer_solution(instance, answer.assignment;
                objective_value=degree, max_table_entries=0, require_optimality=true, time_limit_sec=60)
        end
        model = fixture("0..+infinity", "pow(x,-2)")
        @test !verify_affine_integer_solution(model, Dict("x"=>0))
        @test solve_affine_integer(model; max_table_entries=0, time_limit_sec=60).assignment == Dict("x"=>1)
        @test solve_affine_integer(fixture("-infinity..-1", "pow(x,-1/2)"); time_limit_sec=60).infeasibility_proven
        predicate = fixture("-infinity..-1", "if(lt(pow(x,-1),0),3/4,1/4)")
        roundtrip = parse_instance_json(write_instance_json(predicate; preserve_structure=false))
        @test solve_affine_integer(roundtrip; max_table_entries=0, time_limit_sec=60).objective_bound == 3//4

        entry = coverage_entry(:fcsp, :fixed_radicals_with_variable_denominators)
        @test entry.execution_profiles == (:z3_exact_affine_integer,)
        for (domain, expression, x, degree) in (
                ("8..+infinity", "sqrt(fdiv(4,x))", 9, 2//3),
                ("8..+infinity", "neg(nroot(fdiv(-8,x),3))", 8, 1),
                ("1..+infinity", "pow(fdiv(4,x),-1/2)", 4, 1))
            instance = fixture(domain, expression)
            assignment = Dict("x"=>x)
            @test verify_fuzzy_solution(instance, assignment, degree)
            @test verify_affine_integer_solution(instance, assignment; objective_value=degree,
                max_steps=1_000_000, max_table_entries=0, require_optimality=true, time_limit_sec=60)
            replay = parse_instance_json(write_instance_json(instance; preserve_structure=false))
            answer = solve_affine_integer(replay; max_steps=1_000_000, max_table_entries=0, time_limit_sec=60)
            @test answer.optimality_proven && answer.objective_value == answer.objective_bound == degree
            @test answer.assignment == assignment
        end
        irrational = fixture("2..2", "sqrt(fdiv(1,x))")
        @test !verify_affine_integer_solution(irrational, Dict("x"=>2))
        @test solve_affine_integer(irrational; time_limit_sec=60).infeasibility_proven
    end
end

@testitem "XCSP3 certifies FCSP radicals with finite controls and infinite bases" tags=[:integer_smt, :fuzzy, :finite_radical_controls_with_infinite_bases] begin
    begin
        import z3_jll
        function fixture(domain, control, expression)
            parse_instance("""
                <instance format="XCSP3" type="FCSP"><variables>
                  <var id="x">$domain</var><var id="k">$control</var></variables><constraints>
                  <intension type="fuzzy">$expression</intension>
                </constraints></instance>
                """)
        end
        root = fixture("8..+infinity", "0 2", "nroot(fdiv(4,x),k)")
        power = fixture("1..+infinity", "-1 2", "pow(fdiv(4,x),fdiv(k,2))")
        negative = fixture("1..+infinity", "-2 -1", "pow(x,k)")
        guarded = fixture("0..+infinity", "0 2", "if(eq(k,0),1,nroot(fdiv(4,x),k))")
        for (instance, expected_degree) in ((root, 2//3), (power, 1), (negative, 1), (guarded, 1))
            answer = solve_affine_integer(instance; max_steps=1_000_000, max_table_entries=2, time_limit_sec=60)
            @test answer.optimality_proven && answer.objective_bound == answer.objective_value == expected_degree
            @test verify_fuzzy_solution(instance, answer.assignment, expected_degree)
            @test verify_affine_integer_solution(instance, answer.assignment; objective_value=expected_degree,
                max_steps=1_000_000, max_table_entries=2, require_optimality=true, time_limit_sec=60)
        end
        @test !verify_affine_integer_solution(root, Dict("x"=>9, "k"=>0))
        @test !verify_affine_integer_solution(power, Dict("x"=>2, "k"=>-1))
        @test verify_fuzzy_solution(guarded, Dict("x"=>0, "k"=>0), 1)
        @test_throws ArgumentError solve_affine_integer(root; max_table_entries=1, time_limit_sec=60)
        predicate = fixture("8..+infinity", "0 2", "if(eq(nroot(fdiv(4,x),k),2/3),1,1/2)")
        predicate_answer = solve_affine_integer(predicate; max_steps=1_000_000, max_table_entries=2, time_limit_sec=60)
        @test predicate_answer.optimality_proven && predicate_answer.objective_bound == 1
        @test predicate_answer.assignment == Dict("x"=>9,"k"=>2)
    end
end

@testitem "XCSP3 verifies FCSP witnesses before compiling a solver model" tags=[:fuzzy] begin
    model = parse_instance("""
        <instance format="XCSP3" type="FCSP"><variables>
          <var id="x">0..+infinity</var></variables><constraints>
          <intension type="fuzzy">fdiv(1,x)</intension>
        </constraints></instance>
        """)
    @test verify_affine_integer_solution(model, Dict("x"=>2); objective_value=1//2, max_table_entries=0)
    @test !verify_affine_integer_solution(model, Dict("x"=>2); objective_value=1//3)
    @test !verify_affine_integer_solution(model, Dict("x"=>2); objective_value=0.5)
    @test !verify_affine_integer_solution(model, Dict("x"=>0))
    @test !verify_affine_integer_solution(model, Dict("x"=>-1))
    @test !verify_affine_integer_solution(model, Dict{String,Int}())
end

@testitem "XCSP3 certifies FCSP quotient optima by exact rational thresholds" tags=[:integer_smt, :fuzzy, :fractional_degrees_by_strict_improvement] begin
    begin
        import z3_jll
        function fixture(domain, terms)
            parse_instance("""
                <instance format="XCSP3" type="FCSP"><variables>
                  <var id="x">$domain</var></variables><constraints>$terms</constraints></instance>
                """)
        end
        proof(model, value; kwargs...) = verify_affine_integer_solution(model, Dict("x"=>value);
            require_optimality=true, time_limit_sec=60, kwargs...)
        degree = "<intension type=\"fuzzy\">fdiv(1,x)</intension>"
        reciprocal = fixture("2..+infinity", degree)
        attrs = Dict{String,String}()
        x = GenericVariable("x", :integer,
            CoreElement("var", Dict("id" => "x"), "2..+infinity", CoreElement[]))
        fuzzy = Dict("type" => "fuzzy")
        generated = Instance(; type="FCSP", variables=[x], constraints=[
            CoreConstraint(nothing, :intension,
                (; element=CoreElement("intension", fuzzy, "", [
                    CoreElement("function", attrs, "fdiv(1,x)", CoreElement[])])), fuzzy)])
        generated_xml = write_instance(generated; preserve_structure=false)
        @test occursin("<var id=\"x\">2..+infinity</var>", generated_xml)
        @test occursin("<intension type=\"fuzzy\"><function>fdiv(1,x)</function></intension>", generated_xml)
        for replay in (reciprocal, parse_instance(write_instance(reciprocal; preserve_structure=false)),
                parse_instance_json(write_instance_json(reciprocal; preserve_structure=false)), generated,
                parse_instance(generated_xml))
            answer = solve_affine_integer(replay; max_table_entries=0, time_limit_sec=60)
            @test answer.optimality_proven && answer.objective_value == answer.objective_bound == 1//2
            @test answer.assignment == Dict("x"=>2)
            @test proof(replay, 2; objective_value=1//2, max_table_entries=0)
            @test !proof(replay, 3; objective_value=1//3)
        end
        @test !proof(reciprocal, 2; max_steps=0)
        @test solve_affine_integer(reciprocal; max_steps=0, time_limit_sec=60).status === :resource_limit
        @test solve_affine_integer(reciprocal; time_limit_sec=0).status === :time_limit
        @test !verify_affine_integer_solution(reciprocal, Dict("x"=>2);
            require_optimality=true, time_limit_sec=0)
        invalid_high = fixture("2..+infinity", "<intension type=\"fuzzy\">if(eq(x,2),3/2,fdiv(1,x))</intension>")
        @test proof(invalid_high, 3; objective_value=1//3)
        @test !proof(invalid_high, 2)
        @test solve_affine_integer(invalid_high; time_limit_sec=60).objective_bound == 1//3
        negative = fixture("-infinity..-2", "<intension type=\"fuzzy\">fdiv(-1,x)</intension>")
        @test proof(negative, -2; objective_value=1//2)
        @test !proof(negative, -3; objective_value=1//3)
        guarded = fixture("-infinity..+infinity", """
            <intension type="fuzzy">if(eq(x,0),3/4,max(0,fdiv(1,add(sqr(x),1))))</intension>
            """)
        @test proof(guarded, 0; objective_value=3//4, max_table_entries=0)
        @test !proof(guarded, 1; objective_value=1//2)
        table = "<extension type=\"fuzzy\" defaultDegree=\"1/4\"><list>x</list><tuples degree=\"1\">3</tuples></extension>"
        tradeoff = fixture("2..+infinity", degree * table)
        @test proof(tradeoff, 3; objective_value=1//3, max_table_entries=1)
        @test !proof(tradeoff, 2; objective_value=1//4)
        @test_throws ArgumentError proof(tradeoff, 3; max_table_entries=0)
        @test solve_affine_integer(tradeoff; max_table_entries=1, time_limit_sec=60).objective_bound == 1//3
        @test_throws ArgumentError solve_affine_integer(tradeoff; max_table_entries=0, time_limit_sec=60)
        unattained = fixture("2..+infinity", "<intension type=\"fuzzy\">fdiv(x,add(x,1))</intension>")
        @test !proof(unattained, 100; objective_value=100//101)
    end
end

@testitem "XCSP3 fractional improvement retains verified incumbents at a limit" tags=[:fuzzy] begin
    source = """
        <instance format="XCSP3" type="FCSP"><variables><var id="x">2..+infinity</var></variables>
          <constraints><intension type="fuzzy">fdiv(x,add(x,1))</intension></constraints>
        </instance>
        """
    for (expression, midpoint_answer, last_value, bound) in (
            ("min(5/6,fdiv(x,add(x,1)))", :infeasible, 4, 9//10),
            ("fdiv(x,add(x,1))", :feasible, 10, nothing),
            ("min(5/6,fdiv(x,add(x,1)))", :resource_limit, 4, nothing))
        model = parse_instance(replace(source, "fdiv(x,add(x,1))" => expression))
        plan = XCSP3._prepare_fuzzy(model, 1, 0; domain_type=XCSP3._integer_witness_domain_type(model))
        compiled = XCSP3._smt_fuzzy_prepare_model(plan, Returns(nothing))
        script = XCSP3._smt_integer_script(compiled)
        cutoffs = [nothing, 2//3, 3//4, 9//10, last_value//(last_value+1)]
        calls = Ref(0)
        function run(query; symbols)
            calls[] += 1
            cutoff = cutoffs[calls[]]
            if isnothing(cutoff)
                @test query == script
            else
                @test occursin(XCSP3._smt_fuzzy_threshold(compiled, cutoff, Returns(nothing)), query)
            end
            if calls[] < 4
                return (; status=:feasible, values="(($(only(symbols)) $(calls[]+1)))")
            elseif calls[] == 4
                return (; status=midpoint_answer, values="(($(only(symbols)) $last_value))")
            end
            return (; status=:resource_limit)
        end
        incumbent = XCSP3._smt_fuzzy_optimize_fractions(plan, compiled, script, run, Returns(nothing))
        @test calls[] == 5 && incumbent.status === :resource_limit
        @test incumbent.assignment == Dict("x"=>last_value) && incumbent.objective_value == cutoffs[end]
        @test incumbent.objective_bound == bound && !incumbent.optimality_proven
        @test verify_fuzzy_solution(model, incumbent.assignment, incumbent.objective_value)
    end
end

@testitem "XCSP3 fuzzy SMT simplifies fixed quotients without enumerating divisors" tags=[:integer_smt, :fuzzy, :fixed_affine_quotients] begin
    begin
        import z3_jll
        n = big(typemax(Int)) + 31
        shifted = "sub(x,$n)"
        function fixture(expression)
            parse_instance("""
                <instance format="XCSP3" type="FCSP"><variables>
                  <var id="x">-infinity..+infinity</var></variables><constraints>
                  <intension type="fuzzy">$expression</intension>
                </constraints></instance>
                """)
        end
        for (expression, degree) in (
                ("neg(fdiv(add(mul(2,$shifted),6),add(mul(-3,$shifted),-9)))", 2//3),
                ("fdiv(sqr($shifted),sqr($shifted))", 1),
                ("fdiv(1,fdiv(mul(3,$shifted),$shifted))", 1//3),
                ("pow(fdiv(mul(4,$shifted),$shifted),-1)", 1//4),
                ("nroot(1/4,fdiv(mul(2,$shifted),$shifted))", 1//2),
                ("fdiv(1/2,add(sub(x,x),1))", 1//2),
                ("abs(fmod(x,add(sub(x,x),2)))", 1),
                ("if(eq(x,$n),3/4,fdiv(0,$shifted))", 3//4))
            model = fixture(expression)
            result = solve_affine_integer(model; max_table_entries=0, time_limit_sec=60)
            @test result.optimality_proven && result.objective_bound == result.objective_value == degree
            @test verify_fuzzy_solution(model, result.assignment, degree)
        end
        numerator = "add(mul(2,$shifted),6)"
        denominator = "add(mul(-3,$shifted),-9)"
        guarded_model = fixture("if(eq(x,$(n-3)),1/4,neg(fdiv($numerator,$denominator)))")
        for replay in (guarded_model, parse_instance(write_instance(guarded_model; preserve_structure=false)),
                parse_instance_json(write_instance_json(guarded_model; preserve_structure=false)))
            answer = solve_affine_integer(replay; max_table_entries=0, time_limit_sec=60)
            @test answer.optimality_proven && answer.objective_bound == 2//3
            @test verify_fuzzy_solution(replay, Dict("x"=>n-3), 1//4)
            @test verify_fuzzy_solution(replay, answer.assignment, 2//3)
        end
        @test !verify_affine_integer_solution(fixture("neg(fdiv($numerator,$denominator))"), Dict("x"=>n-3))
        @test solve_affine_integer(fixture("fdiv(1,sub(x,x))"); time_limit_sec=60).infeasibility_proven
        invalid = parse_instance(replace(write_instance(fixture("fdiv(add(x,1),x)")),
            "-infinity..+infinity" => "2..+infinity"))
        @test solve_affine_integer(invalid; time_limit_sec=60).infeasibility_proven
    end
end

@testitem "XCSP3 fuzzy SMT compares ratios with unbounded divisors" tags=[:integer_smt, :fuzzy, :fractional_predicates_with_unbounded_divisors, :fractional_predicates_with_conditionals_and_extrema] begin
    begin
        import z3_jll
        function fixture(condition, value)
            parse_instance("""
                <instance format="XCSP3" type="FCSP"><variables>
                  <var id="x">-infinity..+infinity</var></variables><constraints>
                  <extension type="fuzzy" defaultDegree="0"><list>x</list>
                    <tuples degree="1">$value</tuples></extension>
                  <intension type="fuzzy">if($condition,3/4,1/4)</intension>
                </constraints></instance>
                """)
        end
        for (condition, value, degree) in (
                ("lt(fdiv(1,x),1/2)", -1, 3//4), ("lt(fdiv(1,x),1/2)", 2, 1//4),
                ("lt(fdiv(1,x),1/2)", 3, 3//4), ("ge(fdiv(1,x),1/2)", -2, 1//4),
                ("eq(fdiv(1,x),fdiv(-2,mul(-2,x)))", -3, 3//4),
                ("ne(fdiv(1,x),fdiv(2,x))", 4, 3//4),
                ("le(add(fdiv(1,x),fdiv(1,add(x,1)),1/6),1)", 2, 3//4),
                ("eq(sub(sqr(fdiv(1,x)),mul(fdiv(1,x),abs(neg(fdiv(1,x))))),1/2)", -2, 3//4),
                ("gt(fdiv(fdiv(1,x),fdiv(1,add(x,1))),1)", 2, 3//4),
                ("or(eq(x,0),gt(fdiv(1,x),0))", 0, 3//4),
                ("eq(0,1,fdiv(1,x))", 0, 1//4),
                ("eq(1,1,fdiv(1,x))", 0, 0),
                ("eq(if(eq(x,0),1/2,fdiv(1,x)),1/2)", 0, 3//4),
                ("eq(if(eq(x,0),fdiv(1,x),1/2),1/2)", 0, 0),
                ("eq(if(lt(fdiv(1,x),0),fdiv(2,x),fdiv(1,x)),-1)", -2, 3//4),
                ("eq(min(1/2,fdiv(1,x)),1/2)", 0, 0),
                ("eq(max(fdiv(1,x),min(fdiv(2,x),-1/4),-3/4),-1/2)", -2, 3//4),
                ("ge(max(fdiv(1,x),1/2),1/2)", 2, 3//4),
                ("gt(min(fdiv(1,x),1/2),1/2)", 2, 1//4))
            source = fixture(condition, value)
            answer = solve_affine_integer(source; max_table_entries=1, time_limit_sec=60)
            @test answer.optimality_proven && answer.objective_value == answer.objective_bound == degree
            @test verify_fuzzy_solution(source, answer.assignment, degree)
            iszero(degree) || @test answer.assignment == Dict("x" => value)
        end
        roundtrip = fixture("eq(if(eq(x,0),1/2,min(fdiv(1,x),1/2)),1/2)", 0)
        for replay in (parse_instance(write_instance(roundtrip; preserve_structure=false)),
                parse_instance_json(write_instance_json(roundtrip; preserve_structure=false)))
            answer = solve_affine_integer(replay; max_table_entries=1, time_limit_sec=60)
            @test answer.optimality_proven && answer.objective_bound == 3//4
            @test verify_fuzzy_solution(replay, answer.assignment, 3//4)
        end
    end
end

@testitem "XCSP3 fuzzy SMT certifies bounded extrema with signed products" tags=[:integer_smt, :fuzzy, :finitely_valued_extrema_with_signed_products] begin
    using XCSP3
    begin
        import z3_jll
        function fixture(x_domain, y_domain, expression)
            parse_instance("""
                <instance format="XCSP3" type="FCSP"><variables>
                  <var id="x">$x_domain</var><var id="y">$y_domain</var></variables><constraints>
                  <intension type="fuzzy">$expression</intension>
                </constraints></instance>
                """)
        end
        for (source, expected, degree, budget) in (
                (fixture("1..+infinity", "2..+infinity", "fdiv(1,min(2,mul(1/2,x,y)))"), Dict("x"=>1, "y"=>2), 1, 3),
                (fixture("-infinity..-1", "2..+infinity", "fdiv(-1,max(-2,mul(1/2,x,y)))"), Dict("x"=>-1, "y"=>2), 1, 3),
                (fixture("-infinity..-1", "-infinity..-2", "fdiv(1,min(3,mul(x,y)))"), Dict("x"=>-1, "y"=>-2), 1//2, 2))
            for model in (source, parse_instance(write_instance(source)), parse_instance_json(write_instance_json(source)))
                result = solve_affine_integer(model; max_table_entries=budget, time_limit_sec=60)
                @test result.optimality_proven && result.objective_bound == result.objective_value == degree
                @test result.assignment == expected && verify_fuzzy_solution(model, result.assignment, degree)
            end
            @test_throws ArgumentError solve_affine_integer(source; max_table_entries=budget-1, time_limit_sec=60)
        end
        zero = fixture("-infinity..+infinity", "2..+infinity", "fdiv(1,min(3,add(1,mul(x,y,0))))")
        @test solve_affine_integer(zero; max_table_entries=1, time_limit_sec=60).objective_bound == 1
        unbounded = fixture("-infinity..+infinity", "2", "fdiv(1,min(3,mul(x,y)))")
        @test solve_affine_integer(unbounded; time_limit_sec=60).objective_bound == 1//2
    end
end

@testitem "XCSP3 fuzzy SMT certifies finitely valued signed remainders on infinite domains" tags=[:integer_smt, :fuzzy, :finitely_valued_remainders_on_infinite_domains] begin
    using XCSP3
    begin
        import z3_jll
        origin = big(typemax(Int)) + 31
        function fixture(domain, expression)
            parse_instance("""
                <instance format="XCSP3" type="FCSP"><variables>
                  <var id="x">$domain</var></variables><constraints>
                  <intension type="fuzzy">$expression</intension>
                </constraints></instance>
                """)
        end
        signed_model = fixture("-infinity..+infinity", "fdiv(1,add(3,fmod(x,2)))")
        result = solve_affine_integer(signed_model; time_limit_sec = 60)
        @test result.optimality_proven && result.objective_value == result.objective_bound == 1//2
        @test result.assignment["x"] < 0 && isodd(result.assignment["x"])
        @test verify_fuzzy_solution(signed_model, result.assignment, 1//2)
        @test verify_affine_integer_solution(signed_model, Dict("x" => -1); objective_value = 1//2,
            require_optimality = true, time_limit_sec = 60)

        fraction = fixture("-infinity..$origin", "fdiv(1,add(2,fmod(sub(x,$origin),-3/2)))")
        for model in (fraction, parse_instance(write_instance(fraction; preserve_structure=false)),
                parse_instance_json(write_instance_json(fraction)))
            answer = solve_affine_integer(model; time_limit_sec = 60)
            @test answer.optimality_proven && answer.objective_value == answer.objective_bound == 1
            @test verify_fuzzy_solution(model, answer.assignment, 1)
            @test verify_affine_integer_solution(model, Dict("x" => origin-1); objective_value = 1)
        end
        guarded = fixture("-infinity..$origin",
            "if(eq(x,$origin),1/4,pow(add(2,fmod(fdiv(sub(x,$origin),2),if(eq(x,$origin),0,3/2))),-1))")
        optimum = solve_affine_integer(guarded; time_limit_sec = 60)
        @test optimum.optimality_proven && optimum.objective_value == 1
        @test verify_fuzzy_solution(guarded, optimum.assignment, 1)
        @test verify_affine_integer_solution(guarded, Dict("x" => origin); objective_value = 1//4)
        @test verify_affine_integer_solution(guarded, Dict("x" => origin-2); objective_value = 1)
        fixed_zero = fixture("$origin..+infinity", "if(eq(x,$origin),3/4,fmod(x,0))")
        guarded_zero_result = solve_affine_integer(fixed_zero; time_limit_sec = 60)
        @test guarded_zero_result.optimality_proven && guarded_zero_result.assignment == Dict("x" => origin)
        @test guarded_zero_result.objective_value == 3//4

        budgeted = fixture("-infinity..+infinity", "fdiv(1,fmod(x,3))")
        proof = solve_affine_integer(budgeted; max_table_entries = 6, time_limit_sec = 60)
        @test proof.optimality_proven && proof.objective_value == 1
        @test !verify_affine_integer_solution(budgeted, Dict("x" => 0))
        @test_throws ArgumentError solve_affine_integer(budgeted; max_table_entries = 5, time_limit_sec = 60)
    end
end

@testitem "XCSP3 fuzzy SMT preserves exact variable divisors and evaluated branches" tags=[:integer_smt, :fuzzy, :finite_divisor_and_variable_remainder] begin
    using XCSP3
    begin
        import z3_jll
        n = big(typemax(Int)) + 5
        source = """
            <instance format="XCSP3" type="FCSP"><variables>
              <var id="x">-infinity..+infinity</var><var id="y">0..2</var>
            </variables><constraints>
              <extension type="fuzzy" defaultDegree="0"><list>x</list>
                <tuples degree="4/5">$(n+1)</tuples>
              </extension>
              <intension type="fuzzy">if(eq(y,0),1/4,min(1,max(0,fdiv(sub(x,$n),y))))</intension>
            </constraints></instance>
            """
        model = parse_instance(source)
        expected = Dict("x" => n+1, "y" => 1)
        for instance in (model, parse_instance(write_instance(model; preserve_structure = false)),
                parse_instance_json(write_instance_json(model)))
            answer = solve_affine_integer(instance; time_limit_sec = 60)
            @test answer.optimality_proven && answer.objective_bound == 4//5
            @test answer.assignment == expected && verify_fuzzy_solution(instance, expected, 4//5)
        end
        @test verify_affine_integer_solution(model, expected; objective_value = 4//5,
            require_optimality = true, time_limit_sec = 60)
        finite = parse_instance(replace(source, "-infinity..+infinity" => "$n..$(n+2)"))
        @test solve_fuzzy(finite; time_limit_sec = 60).objective_value == 4//5
        @test_throws ArgumentError solve_affine_integer(model; max_table_entries = 3, time_limit_sec = 60)
        zero_divisor_model = parse_instance(replace(source, "<var id=\"y\">0..2" => "<var id=\"y\">0"))
        @test solve_affine_integer(zero_divisor_model; time_limit_sec = 60).objective_value == 1//4
        shifted = parse_instance(replace(source, "sub(x,$n),y)" => "sub(x,$n),fdiv(add(y,1),2))"))
        @test solve_affine_integer(shifted; time_limit_sec = 60).objective_value == 4//5
        signed_divisor_model = parse_instance(replace(source, "<var id=\"y\">0..2" => "<var id=\"y\">-2..0",
            "$(n+1)</tuples>" => "$(n-1)</tuples>"))
        @test solve_affine_integer(signed_divisor_model; time_limit_sec = 60).assignment == Dict("x" => n-1, "y" => -1)
        guarded = parse_instance(replace(source, "if(eq(y,0),1/4,min(1,max(0,fdiv(sub(x,$n),y))))" =>
            "if(or(eq(y,0),eq(fdiv(1,y),1)),4/5,1/4)", "<var id=\"y\">0..2" => "<var id=\"y\">0"))
        @test solve_affine_integer(guarded; time_limit_sec = 60).objective_value == 4//5
        guarded_equality = parse_instance(replace(source, "if(eq(y,0),1/4,min(1,max(0,fdiv(sub(x,$n),y))))" =>
            "if(eq(0,1,fdiv(1,y)),1/4,4/5)", "<var id=\"y\">0..2" => "<var id=\"y\">0"))
        @test solve_affine_integer(guarded_equality; time_limit_sec = 60).objective_value == 4//5
        remainder = parse_instance(replace(source, "$(n+1)</tuples>" => "$(n-2)</tuples>",
            "<var id=\"y\">0..2" => "<var id=\"y\">-infinity..-3",
            "if(eq(y,0),1/4,min(1,max(0,fdiv(sub(x,$n),y))))" =>
                "if(eq(fmod(sub(x,$n),y),-2),3/5,1/4)"))
        result = solve_affine_integer(remainder; time_limit_sec = 60)
        @test result.optimality_proven && result.objective_value == 3//5
        @test verify_fuzzy_solution(remainder, result.assignment, 3//5)
    end
end
