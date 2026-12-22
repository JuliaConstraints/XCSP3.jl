const _RealNumber = Rational{BigInt}
const _REAL_LITERAL = r"\A([+-]?)([0-9]+)(?:([./])([0-9]+))?\z"

function _exact_real(text::AbstractString)
    m = match(_REAL_LITERAL, strip(text))
    isnothing(m) && throw(ArgumentError("invalid XCSP3 rational literal $text"))
    sign, whole, separator, part = m.captures
    numerator = parse(BigInt, whole::AbstractString)
    denominator = big(1)
    if separator == "."
        digits = part::AbstractString
        denominator = big(10)^ncodeunits(digits)
        numerator = numerator * denominator + parse(BigInt, digits)
    elseif separator == "/"
        denominator = parse(BigInt, part::AbstractString)
        iszero(denominator) && throw(ArgumentError("XCSP3 rational denominator must be positive"))
    end
    return (sign == "-" ? -numerator : numerator) // denominator
end

struct _RealInterval
    lower::Union{Nothing,_RealNumber}
    upper::Union{Nothing,_RealNumber}
    open_lower::Bool
    open_upper::Bool
end

const _REAL_INTERVAL = r"\G\s*([\[\]])\s*([^,\[\]]+),\s*([^,\[\]]+)\s*([\[\]])"

function _real_intervals(text; ordered::Bool = true)
    result = _RealInterval[]
    at = firstindex(text)
    while at <= lastindex(text)
        m = match(_REAL_INTERVAL, text, at)
        if isnothing(m)
            all(isspace, SubString(text, at)) && break
            throw(ArgumentError("expected an XCSP3 real interval"))
        end
        left, lo, hi, right = m.captures
        lo = lo::AbstractString
        hi = hi::AbstractString
        lower_unbounded = strip(lo) == "-infinity"
        upper_unbounded = strip(hi) == "+infinity"
        open_lower = left == "]"
        open_upper = right == "["
        (!lower_unbounded || open_lower) && (!upper_unbounded || open_upper) ||
            throw(ArgumentError("unbounded XCSP3 real endpoints must be open"))
        lower = lower_unbounded ? nothing : _exact_real(lo)
        upper = upper_unbounded ? nothing : _exact_real(hi)
        (lower_unbounded || upper_unbounded || lower < upper ||
            (lower == upper && !open_lower && !open_upper)) || throw(ArgumentError("empty or inverted real interval"))
        if ordered && !isempty(result)
            previous = last(result)
            !isnothing(previous.upper) && !lower_unbounded &&
                (previous.upper < lower || (previous.upper == lower && (previous.open_upper || open_lower))) ||
                throw(ArgumentError("XCSP3 real intervals must be ordered and disjoint"))
        end
        push!(result, _RealInterval(lower, upper, open_lower, open_upper))
        at = m.offset + ncodeunits(m.match)
        at <= lastindex(text) && !isspace(text[at]) && throw(ArgumentError("real intervals require a separator"))
    end
    return result
end

struct _RealAffine
    # Treat terms as read-only after construction. Constant shifts share them.
    terms::Dict{Int,_RealNumber}
    constant::_RealNumber
end

_real_constant(value) = _RealAffine(Dict{Int,_RealNumber}(), value)
_real_variable(index) = _RealAffine(Dict{Int,_RealNumber}(index => 1), 0)

function _real_scale(a, factor)
    iszero(factor) && return _real_constant(0)
    isone(factor) && return a
    isempty(a.terms) && return _RealAffine(a.terms, factor * a.constant)
    return _RealAffine(Dict(index => factor * value for (index, value) in a.terms), factor * a.constant)
end

function _real_add(a, b)
    isempty(b.terms) && return _RealAffine(a.terms, a.constant + b.constant)
    isempty(a.terms) && return _RealAffine(b.terms, a.constant + b.constant)
    terms = mergewith(+, a.terms, b.terms)
    filter!(entry -> !iszero(last(entry)), terms)
    return _RealAffine(terms, a.constant + b.constant)
end

function _real_sub(a, b)
    isempty(b.terms) && return _RealAffine(a.terms, a.constant - b.constant)
    return _real_add(a, _real_scale(b, -1))
end

struct _RealCall
    operator::Symbol
    arguments::Vector{Union{String,_RealNumber,_RealCall}}
end

struct _NonAffineReal <: Exception
    message::String
end

_real_is_e(expression) = expression isa _RealCall && expression.operator === :exp &&
    length(expression.arguments) == 1 && only(expression.arguments) == 1

function _normalized_real_call(operator, arguments)
    if operator === :log && length(arguments) == 2 && _real_is_e(last(arguments))
        return _normalized_real_call(:ln, arguments[1:1])
    elseif operator === :pow && length(arguments) == 2 && _real_is_e(first(arguments))
        return _normalized_real_call(:exp, arguments[2:2])
    elseif operator === :ln && length(arguments) == 1
        argument = only(arguments)
        _real_is_e(argument) && return one(_RealNumber)
        argument == 1 && return zero(_RealNumber)
    elseif operator in (:exp, :sinh, :cosh, :tanh) && length(arguments) == 1 && only(arguments) == 0
        return _RealNumber(operator in (:exp, :cosh) ? 1 : 0)
    end
    return _RealCall(operator, arguments)
end

function _read_real_expression(tokens, index, depth)
    depth <= 256 && index <= length(tokens) || throw(ArgumentError("invalid or excessively nested real expression"))
    token = tokens[index]
    occursin(_REAL_LITERAL, token) && return _exact_real(token), index + 1
    _is_scalar_reference(token) || throw(ArgumentError("expected an XCSP3 real expression operand"))
    index += 1
    if index > length(tokens) || tokens[index] != "("
        token == "PI" && return _RealCall(:pi, []), index
        token == "E" && return _RealCall(:exp, [_RealNumber(1)]), index
        return token, index
    end
    arguments = Union{String,_RealNumber,_RealCall}[]
    index += 1
    while true
        argument, index = _read_real_expression(tokens, index, depth + 1)
        push!(arguments, argument)
        index <= length(tokens) && tokens[index] == "," || break
        index += 1
    end
    index <= length(tokens) && tokens[index] == ")" || throw(ArgumentError("unclosed XCSP3 real expression"))
    return _normalized_real_call(Symbol(token), arguments), index + 1
end

function _parse_real_expression(text)
    pattern = r"\G\s*([+-]?[0-9]+(?:[./][0-9]+)?|[A-Za-z][A-Za-z_0-9]*(?:\[[0-9]+\])*|[(),])"
    source = strip(text)
    at = firstindex(source)
    tokens = String[]
    while at <= lastindex(source)
        m = match(pattern, source, at)
        isnothing(m) && throw(ArgumentError("invalid token in XCSP3 real expression"))
        push!(tokens, only(m.captures))
        at = m.offset + ncodeunits(m.match)
    end
    expression, position = _read_real_expression(tokens, 1, 1)
    position == length(tokens) + 1 || throw(ArgumentError("unexpected tokens in XCSP3 real expression"))
    return expression
end

_affine_real(value::Union{Integer,_RealNumber}, slots) = _real_constant(value)

function _affine_real(name::String, slots)
    index = get(slots, name, 0)
    index > 0 || throw(ArgumentError("unknown XCSP3 real variable $name"))
    return _real_variable(index)
end

const _EXACT_TRANSCENDENTAL_COMPARISONS = (:exp, :ln, :log, :sinh, :cosh, :tanh, :asin, :acos, :atan)

function _affine_real(expression::_RealCall, slots)
    operator = expression.operator
    (operator in (:pow, :sqr, :sqrt, :nroot, :if, :abs, :dist, :min, :max, :fmod) ||
        operator in _EXACT_TRANSCENDENTAL_COMPARISONS || operator in (:pi, :sin, :cos, :tan)) &&
        throw(_NonAffineReal("non-affine XCSP3 real operator $operator"))
    operands = [_affine_real(argument, slots) for argument in expression.arguments]
    n = length(operands)
    operator === :add && n >= 2 && return reduce(_real_add, operands)
    operator === :sub && n == 2 && return _real_sub(operands...)
    operator === :neg && n == 1 && return _real_scale(only(operands), -1)
    if operator === :mul && n >= 2
        varying = filter(operand -> !isempty(operand.terms), operands)
        length(varying) <= 1 || throw(_NonAffineReal("non-affine XCSP3 real multiplication"))
        factor = prod(operand.constant for operand in operands if isempty(operand.terms); init = one(_RealNumber))
        return isempty(varying) ? _real_constant(factor) : _real_scale(only(varying), factor)
    elseif operator === :fdiv && n == 2
        numerator, denominator = operands
        isempty(denominator.terms) && !iszero(denominator.constant) ||
            throw(_NonAffineReal("XCSP3 affine real division needs a nonzero constant denominator"))
        return _real_scale(numerator, inv(denominator.constant))
    end
    throw(ArgumentError("unsupported XCSP3 affine real operator $operator"))
end

struct _RealRow
    terms::Dict{Int,_RealNumber}
    upper::_RealNumber
    strict::Bool
end

_real_row(a::_RealAffine, strict) = _RealRow(a.terms, -a.constant, strict)

function _real_comparison(operator, difference)
    forward = _real_row(difference, operator in (:lt, :ne))
    backward = _real_row(_real_scale(difference, -1), operator in (:gt, :ne))
    operator === :eq && return [[forward, backward]]
    operator === :ne && return [[forward], [backward]]
    operator in (:le, :lt) && return [[forward]]
    operator in (:ge, :gt) && return [[backward]]
    throw(ArgumentError("unsupported XCSP3 real comparison $operator"))
end

function _real_interval_rows(a, interval; complement = false)
    rows = _RealRow[]
    if !isnothing(interval.lower)
        diff = _real_sub(_real_constant(interval.lower), a)
        push!(rows, _real_row(complement ? _real_scale(diff, -1) : diff,
            complement ? !interval.open_lower : interval.open_lower))
    end
    if !isnothing(interval.upper)
        diff = _real_sub(a, _real_constant(interval.upper))
        push!(rows, _real_row(complement ? _real_scale(diff, -1) : diff,
            complement ? !interval.open_upper : interval.open_upper))
    end
    return complement ? [[row] for row in rows] : [rows]
end

const _REAL_OPPOSITE = (eq = :ne, ne = :eq, le = :gt, lt = :ge, ge = :lt, gt = :le)
const _REAL_REVERSE_ORDER = (le = :ge, lt = :gt, ge = :le, gt = :lt)

struct _RealSlots{T} <: AbstractDict{String,T}
    indices::Dict{String,T}
    integer_domains::Dict{String,Domain}
end

Base.length(slots::_RealSlots) = length(slots.indices)
Base.iterate(slots::_RealSlots, state...) = iterate(slots.indices, state...)
Base.keys(slots::_RealSlots) = keys(slots.indices)
Base.haskey(slots::_RealSlots, name) = haskey(slots.indices, name)
Base.getindex(slots::_RealSlots, name) = slots.indices[name]
Base.get(slots::_RealSlots, name, default) = get(slots.indices, name, default)

_real_magnitude_argument(expression) = nothing
function _real_magnitude_argument(expression::_RealCall)
    (; operator, arguments) = expression
    operator === :abs && length(arguments) == 1 && return only(arguments)
    operator === :dist && length(arguments) == 2 && return _RealCall(:sub, arguments)
    return nothing
end

_real_split_piecewise(expression, limit) = nothing
function _real_split_piecewise(expression::_RealCall, limit)
    (; operator, arguments) = expression
    if operator === :if && length(arguments) == 3
        condition, yes, no = arguments
        return ((condition, yes), (_RealCall(:not, [condition]), no))
    end
    value = _real_magnitude_argument(expression)
    if value !== nothing
        zero_value = _RealNumber(0)
        return ((_RealCall(:ge, [value, zero_value]), value),
            (_RealCall(:lt, [value, zero_value]), _RealCall(:neg, [value])))
    end
    if operator in (:min, :max) && length(arguments) >= 2
        count = length(arguments)
        count <= div(limit, count - 1) ||
            throw(_NonAffineReal("XCSP3 affine extremum exceeds the projected row budget"))
        comparison = operator === :min ? :le : :ge
        # Ties may satisfy more than one guard, but each supplies the same value.
        return map(eachindex(arguments)) do index
            value = arguments[index]
            tests = [_RealCall(comparison, [value, arguments[j]])
                for j in eachindex(arguments) if j != index]
            guard = length(tests) == 1 ? only(tests) : _RealCall(:and, tests)
            return guard, value
        end
    end
    for (index, argument) in pairs(arguments)
        split = _real_split_piecewise(argument, limit)
        split === nothing && continue
        return map(split) do (condition, value)
            substituted = copy(arguments)
            substituted[index] = value
            return condition, _RealCall(operator, substituted)
        end
    end
    return nothing
end

function _real_piecewise_bound(left, right, operator)
    magnitude = _real_magnitude_argument(left)
    if magnitude !== nothing
        positive = _RealCall(operator, [magnitude, right])
        negative = _RealCall(operator, [_RealCall(:neg, [magnitude]), right])
        return _RealCall(operator in (:lt, :le) ? :and : :or, [positive, negative])
    end
    left isa _RealCall && left.operator in (:min, :max) && length(left.arguments) >= 2 ||
        return nothing
    conjunction = (left.operator === :max) == (operator in (:lt, :le))
    children = [_RealCall(operator, [value, right]) for value in left.arguments]
    return _RealCall(conjunction ? :and : :or, children)
end

function _real_boolean(expression, slots, inverted, limit)
    if expression isa String && slots isa _RealSlots
        _require_binary_domain(slots.integer_domains, expression)
        value = _real_constant(inverted ? 0 : 1)
        return _real_comparison(:eq, _real_sub(_affine_real(expression, slots), value))
    end
    expression isa _RealCall || throw(ArgumentError("expected a Boolean XCSP3 real expression"))
    operator, arguments = expression.operator, expression.arguments
    if operator === :not && length(arguments) == 1
        return _real_boolean(only(arguments), slots, !inverted, limit)
    elseif operator === :imp && length(arguments) == 2
        a, b = arguments
        context = _RealCall(:or, [_RealCall(:not, [a]), b])
        return _real_boolean(context, slots, inverted, limit)
    elseif operator === :if && length(arguments) == 3
        condition, yes, no = arguments
        selected = map(((yes, false), (no, true))) do (branch, negate)
            test = _real_boolean(condition, slots, negate, limit)
            result = _real_boolean(branch, slots, inverted, limit)
            _real_combine_branches((test, result), true, limit)
        end
        return _real_combine_branches(selected, false, limit)
    elseif operator in (:and, :or) && length(arguments) >= 2
        groups = [_real_boolean(argument, slots, inverted, limit) for argument in arguments]
        return _real_combine_branches(groups, (operator === :and) != inverted, limit)
    elseif operator in (:xor, :iff) && length(arguments) >= 2
        compile(argument, negate) = _real_boolean(argument, slots, negate, limit)
        return _real_parity_branches(compile, operator, arguments, inverted, limit)
    elseif operator in keys(_REAL_OPPOSITE) && (operator === :eq ? length(arguments) >= 2 : length(arguments) == 2)
        if operator in keys(_REAL_REVERSE_ORDER)
            left, right = arguments
            bound = _real_piecewise_bound(left, right, operator)
            if bound === nothing
                bound = _real_piecewise_bound(right, left, getproperty(_REAL_REVERSE_ORDER, operator))
            end
            bound === nothing || return _real_boolean(bound, slots, inverted, limit)
        end
        split = _real_split_piecewise(expression, limit)
        if split !== nothing
            length(split) <= limit || throw(ArgumentError("XCSP3 real formula branch budget exceeded"))
            selected = Vector{_RealRow}[]
            for (condition, branch) in split
                available = limit - length(selected)
                test = _real_boolean(condition, slots, false, available)
                result = _real_boolean(branch, slots, inverted, available)
                append!(selected, _real_combine_branches((test, result), true, available))
            end
            return selected
        end
        a = _affine_real(first(arguments), slots)
        predicate = inverted ? getproperty(_REAL_OPPOSITE, operator) : operator
        groups = [_real_comparison(predicate, _real_sub(a, _affine_real(b, slots))) for b in Iterators.drop(arguments, 1)]
        return _real_combine_branches(groups, !inverted, limit)
    end
    throw(ArgumentError("unsupported XCSP3 real predicate $operator"))
end

function _real_parity_branches(compile, operator, arguments, inverted, limit)
    affirm = [compile(argument, false) for argument in arguments]
    deny = [compile(argument, true) for argument in arguments]
    if operator === :iff
        if inverted
            rest_false = _real_combine_branches(@view(deny[2:end]), false, limit)
            rest_true = _real_combine_branches(@view(affirm[2:end]), false, limit)
            mismatch_true = _real_combine_branches((first(affirm), rest_false), true, limit)
            mismatch_false = _real_combine_branches((first(deny), rest_true), true, limit)
            return _real_combine_branches((mismatch_true, mismatch_false), false, limit)
        end
        all_true = _real_combine_branches(affirm, true, limit)
        all_false = _real_combine_branches(deny, true, limit)
        return _real_combine_branches((all_true, all_false), false, limit)
    end
    odd, even = first(affirm), first(deny)
    for i in 2:length(arguments)
        odd_false = _real_combine_branches((odd, deny[i]), true, limit)
        even_true = _real_combine_branches((even, affirm[i]), true, limit)
        even_false = _real_combine_branches((even, deny[i]), true, limit)
        odd_true = _real_combine_branches((odd, affirm[i]), true, limit)
        odd = _real_combine_branches((odd_false, even_true), false, limit)
        even = _real_combine_branches((even_false, odd_true), false, limit)
    end
    return inverted ? even : odd
end

function _real_combine_branches(groups, conjunction, limit)
    if !conjunction
        sum(length, groups; init = 0) <= limit || throw(ArgumentError("XCSP3 real formula branch budget exceeded"))
        return reduce(vcat, groups; init = Vector{_RealRow}[])
    end
    merged = [_RealRow[]]
    for group in groups
        big(length(merged)) * length(group) <= limit || throw(ArgumentError("XCSP3 real formula branch budget exceeded"))
        merged = [[a; b] for a in merged for b in group]
    end
    return merged
end
