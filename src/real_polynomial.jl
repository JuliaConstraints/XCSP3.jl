_polynomial_numeral(n::Integer) = n < 0 ? "(- $(abs(n)).0)" : "$n.0"

function _polynomial_numeral(value::_RealNumber)
    numerator_text = _polynomial_numeral(numerator(value))
    isinteger(value) && return numerator_text
    return "(/ $numerator_text $(_polynomial_numeral(denominator(value))))"
end

_polynomial_application(operator, operands) = "($operator $(join(operands, ' ')))"

struct _PolynomialCompilationTimeout <: Exception end

struct _PolynomialGuards{F,G}
    rows::Vector{String}
    auxiliaries::Vector{String}
    limit::Int
    domains::Dict{String,Vector{_RealInterval}}
    remainder_pieces::Base.RefValue{Int}
    check_time::F
    on_limit::G
    compact_integers::Set{String}
end

Base.push!(guards::_PolynomialGuards, row::String) = push!(guards.rows, row)
Base.isempty(guards::_PolynomialGuards) = isempty(guards.rows)
_polynomial_branch(guards::_PolynomialGuards) = _PolynomialGuards(String[], guards.auxiliaries,
    guards.limit, guards.domains, guards.remainder_pieces, guards.check_time, guards.on_limit,
    guards.compact_integers)

function _polynomial_affine_constant(expression)
    try
        return _affine_real(expression, Dict{String,Int}()).constant
    catch error
        error isa Union{_NonAffineReal,ArgumentError} || rethrow()
        return nothing
    end
end

function _polynomial_connective(operator, operands)
    isempty(operands) && return operator == "and" ? "true" : "false"
    length(operands) == 1 && return only(operands)
    return _polynomial_application(operator, operands)
end

function _polynomial_power(base, exponent)
    exponent == 0 && return "1.0"
    exponent == 1 && return base
    bits = digits(exponent; base=2)
    factors = ["power_$i" for (i, bit) in enumerate(bits) if bit == 1]
    body = length(factors) == 1 ? only(factors) : _polynomial_application("*", factors)
    for i in length(bits):-1:2
        body = "(let ((power_$i (* power_$(i - 1) power_$(i - 1)))) $body)"
    end
    return "(let ((power_1 $base)) $body)"
end

function _polynomial_inverse_pair(expression)
    expression isa _RealCall && length(expression.arguments) == 1 || return false
    inverse = get((ln = :exp, exp = :ln, sin = :asin, cos = :acos, tan = :atan),
        expression.operator, nothing)
    inverse === nothing && return false
    inner = only(expression.arguments)
    return inner isa _RealCall && inner.operator === inverse && length(inner.arguments) == 1
end

function _polynomial_cross_trig_term(operator, inner, names, guards)
    inner isa _RealCall && inner.operator in (:asin, :acos, :atan) &&
        length(inner.arguments) == 1 || return nothing
    argument = _polynomial_scalar(only(inner.arguments), names, guards)
    square = _polynomial_power(argument, 2)
    if inner.operator === :atan
        norm = _polynomial_root_term((; radicand="(+ 1.0 $square)", degree=2), guards)
        numerator = operator === :sin ? argument : "1.0"
        return "(/ $numerator $norm)"
    end
    push!(guards, _polynomial_unit_interval(argument))
    complement = _polynomial_root_term((; radicand="(- 1.0 $square)", degree=2), guards)
    operator === :tan || return complement
    numerator, denominator = inner.operator === :asin ? (argument, complement) : (complement, argument)
    push!(guards, "(distinct $denominator 0.0)")
    return "(/ $numerator $denominator)"
end

function _polynomial_squared_function_argument(expression, kind)
    expression isa _RealCall || return nothing
    arguments = expression.arguments
    squared = (expression.operator === :sqr && length(arguments) == 1) ||
        (expression.operator === :pow && length(arguments) == 2 &&
            _polynomial_affine_constant(last(arguments)) == 2)
    squared || return nothing
    term = first(arguments)
    term isa _RealCall && term.operator === kind && length(term.arguments) == 1 ||
        return nothing
    argument = only(term.arguments)
    # Squaring makes the supported even and odd functions invariant under negation.
    while argument isa _RealCall && argument.operator === :neg && length(argument.arguments) == 1
        argument = only(argument.arguments)
    end
    return argument
end

function _polynomial_hyperbolic_square_difference(arguments, names, guards)
    for (cosh_term, sinh_term, value) in (
            (first(arguments), last(arguments), "1.0"),
            (last(arguments), first(arguments), "(- 1.0)"))
        left = _polynomial_squared_function_argument(cosh_term, :cosh)
        right = _polynomial_squared_function_argument(sinh_term, :sinh)
        (isnothing(left) || isnothing(right)) && continue
        _polynomial_same_operand(left, right) || continue
        # Preserve the shared operand's definedness when the result is constant.
        _polynomial_scalar(left, names, guards)
        return value
    end
    return nothing
end

function _polynomial_trigonometric_square_sum(arguments, names, guards)
    for (cos_term, sin_term) in ((first(arguments), last(arguments)), (last(arguments), first(arguments)))
        left = _polynomial_squared_function_argument(cos_term, :cos)
        right = _polynomial_squared_function_argument(sin_term, :sin)
        (isnothing(left) || isnothing(right)) && continue
        _polynomial_same_operand(left, right) || continue
        _polynomial_scalar(left, names, guards)
        return "1.0"
    end
    return nothing
end

function _polynomial_if(compile, arguments, names, guards)
    test, yes, no = arguments
    condition = _polynomial_predicate(test, names, guards)
    when_true, when_false = _polynomial_branch(guards), _polynomial_branch(guards)
    left = compile(yes, names, when_true)
    right = compile(no, names, when_false)
    if !isempty(when_true) || !isempty(when_false)
        push!(guards, _polynomial_application("ite", (condition,
            _polynomial_connective("and", when_true.rows), _polynomial_connective("and", when_false.rows))))
    end
    return _polynomial_application("ite", (condition, left, right))
end

function _polynomial_scalar(expression, names, guards)
    isnothing(guards) || guards.check_time()
    expression isa _RealNumber && return _polynomial_numeral(expression)
    angle = _polynomial_constant_angle(expression, guards)
    isnothing(angle) || return angle
    if expression isa String
        name = get(names, expression, nothing)
        isnothing(name) && throw(ArgumentError("unknown XCSP3 real variable $expression"))
        return name
    end
    expression isa _RealCall || throw(ArgumentError("expected an XCSP3 real numeric expression"))
    (; operator, arguments) = expression
    n = length(arguments)
    if operator in (:log, :pow) && n == 2
        inverse = _polynomial_power_log_inverse(operator, arguments, names, guards)
        isnothing(inverse) || return inverse
    end
    if operator === :log && n == 2
        value = _polynomial_constant_base_log(arguments)
        isnothing(value) || return _polynomial_numeral(value)
    end
    if _polynomial_inverse_pair(expression)
        term = _polynomial_scalar(only(only(arguments).arguments), names, guards)
        operator === :exp && push!(guards, "(< 0.0 $term)")
        operator in (:sin, :cos) && push!(guards, _polynomial_unit_interval(term))
        return term
    end
    if operator in (:sin, :cos, :tan) && n == 1
        reduced = _polynomial_cross_trig_term(operator, only(arguments), names, guards)
        reduced === nothing || return reduced
    end
    if operator === :sub && n == 2
        reduced = _polynomial_hyperbolic_square_difference(arguments, names, guards)
        reduced === nothing || return reduced
    end
    if operator === :add && n == 2
        reduced = _polynomial_trigonometric_square_sum(arguments, names, guards)
        reduced === nothing || return reduced
    end
    if operator === :if && n == 3
        return _polynomial_if(_polynomial_scalar, arguments, names, guards)
    end
    if operator in (:pow, :sqr) && n == (operator === :pow ? 2 : 1)
        exponent = operator === :sqr ? _RealNumber(2) : _polynomial_affine_constant(last(arguments))
        isnothing(exponent) && return _polynomial_finite_parameter(:pow, arguments, names, guards)
        p, q = numerator(exponent), denominator(exponent)
        abs(p) <= typemax(Int32) && q <= typemax(Int32) ||
            throw(ArgumentError("XCSP3 exact real power exponent exceeds the supported range"))
        argument = first(arguments)
        if q != 1
            argument = _RealCall(:nroot, [argument, _RealNumber(q)])
        end
        root = _polynomial_root(argument, names, guards)
        if root === nothing
            base = _polynomial_scalar(argument, names, guards)
        elseif !iszero(rem(p, root.degree))
            base = _polynomial_root_term(root, guards)
        else
            base = root.radicand
            p = div(p, root.degree)
        end
        power = _polynomial_power(base, Int(abs(p)))
        p >= 0 && return power
        push!(guards, "(distinct $base 0.0)")
        return "(/ 1.0 $power)"
    end
    if operator === :nroot && n == 2 && isnothing(_polynomial_affine_constant(last(arguments)))
        return _polynomial_finite_parameter(:nroot, arguments, names, guards)
    end
    if _polynomial_root_call(expression)
        return _polynomial_root_term(_polynomial_root(expression, names, guards), guards)
    end
    operator === :fmod && n == 2 && return _polynomial_remainder(arguments, names, guards)
    operands = [_polynomial_scalar(argument, names, guards) for argument in arguments]
    operator === :add && n >= 2 && return _polynomial_application("+", operands)
    operator === :sub && n == 2 && return _polynomial_application("-", operands)
    operator === :neg && n == 1 && return _polynomial_application("-", operands)
    operator === :mul && n >= 2 && return _polynomial_application("*", operands)
    if operator === :fdiv && n == 2
        divisor = _polynomial_affine_constant(last(arguments))
        if !isnothing(divisor) && !iszero(divisor)
            return "(* $(first(operands)) $(_polynomial_numeral(inv(divisor))))"
        end
        push!(guards, "(distinct $(last(operands)) 0.0)")
        return _polynomial_application("/", operands)
    end
    if (operator === :abs && n == 1) || (operator === :dist && n == 2)
        operand = operator === :abs ? only(operands) : _polynomial_application("-", operands)
        return "(let ((magnitude_arg $operand)) (ite (<= 0.0 magnitude_arg) magnitude_arg (- magnitude_arg)))"
    end
    if operator in (:min, :max) && n >= 2
        return _polynomial_extremum(operator, operands)
    end
    throw(ArgumentError("unsupported XCSP3 polynomial real operator $operator"))
end

function _polynomial_parameter_values(operator, parameter, names, guards)
    variables = sort!(collect(keys(names)))
    slots = Dict(name => i for (i, name) in enumerate(variables))
    affine = try
        _affine_real(parameter, slots)
    catch error
        error isa _NonAffineReal || rethrow()
        return _polynomial_discrete_parameter_values(operator, parameter, guards)
    end
    values = _RealNumber[affine.constant]
    work = big(1)
    for (index, coefficient) in sort!(collect(affine.terms); by=first)
        guards.check_time()
        name = variables[index]
        domain = _polynomial_parameter_domain(operator, name, guards, guards.limit ÷ work)
        isempty(domain) && return _RealNumber[]
        work *= length(domain)
        work <= guards.limit || guards.on_limit(:row_limit)
        next_values = _RealNumber[]
        for value in values, component in domain
            guards.check_time()
            push!(next_values, value + coefficient * (component.lower::_RealNumber))
        end
        values = unique!(next_values)
    end
    return values
end

function _polynomial_parameter_domain(operator, name, guards, limit)
    domain = get(guards.domains, name, nothing)
    isnothing(domain) && throw(ArgumentError("unknown XCSP3 real variable $name"))
    if name in guards.compact_integers
        return _real_integer_points(domain, limit; guards.check_time, guards.on_limit)
    end
    all(component -> !isnothing(component.lower) && component.lower == component.upper &&
        !component.open_lower && !component.open_upper, domain) ||
        throw(ArgumentError("XCSP3 exact real $operator requires finite singleton parameter domains"))
    return domain
end

function _polynomial_discrete_parameter_values(operator, parameter, guards)
    variables = Set{String}()
    function collect_variables(expression)
        if expression isa String
            push!(variables, expression)
        elseif expression isa _RealCall
            foreach(collect_variables, expression.arguments)
        end
        return nothing
    end
    collect_variables(parameter)
    names = sort!(collect(variables))
    domains = Vector{_RealNumber}[]
    work = big(1)
    for name in names
        domain = _polynomial_parameter_domain(operator, name, guards, guards.limit ÷ work)
        isempty(domain) && return _RealNumber[]
        work *= length(domain)
        work <= guards.limit || guards.on_limit(:row_limit)
        push!(domains, _RealNumber[component.lower for component in domain])
    end
    function substitute(expression, assignment)
        expression isa String && return assignment[expression]
        expression isa _RealCall || return expression
        arguments = [substitute(arg, assignment) for arg in expression.arguments]
        any(isnothing, arguments) && return nothing
        operator = expression.operator
        if operator === :fdiv && length(arguments) == 2 &&
            _polynomial_affine_constant(last(arguments)) == 0
            return nothing
        end
        if operator in (:sqr, :abs, :dist, :min, :max)
            operands = map(_polynomial_affine_constant, arguments)
            if all(!isnothing, operands)
                operator === :sqr && length(operands) == 1 && return only(operands)^2
                operator === :abs && length(operands) == 1 && return abs(only(operands))
                operator === :dist && length(operands) == 2 && return abs(operands[1] - operands[2])
                operator === :min && length(operands) >= 2 && return minimum(operands)
                operator === :max && length(operands) >= 2 && return maximum(operands)
            end
        end
        return _RealCall(operator, arguments)
    end
    values = Set{_RealNumber}()
    for point in Iterators.product(domains...)
        guards.check_time()
        assignment = Dict(zip(names, point))
        specialized = substitute(parameter, assignment)
        isnothing(specialized) && continue
        value = _polynomial_affine_constant(specialized)
        isnothing(value) && throw(ArgumentError("XCSP3 exact real $operator requires rational parameter values"))
        push!(values, value)
    end
    return collect(values)
end

function _polynomial_finite_parameter(operator, arguments, names, guards)
    base, parameter = arguments
    values = sort!(_polynomial_parameter_values(operator, parameter, names, guards))
    symbol = _polynomial_scalar(parameter, names, guards)
    if isempty(values)
        push!(guards, "false")
        return "0.0"
    end
    return sprint() do io
        for value in values
            guards.check_time()
            condition = "(= $symbol $(_polynomial_numeral(value)))"
            branch = _polynomial_branch(guards)
            term = if operator === :nroot && (!isinteger(value) || value <= 0)
                push!(branch, "false")
                "0.0"
            else
                _polynomial_scalar(_RealCall(operator, [base, value]), names, branch)
            end
            if !isempty(branch)
                push!(guards, "(=> $condition $(_polynomial_connective("and", branch.rows)))")
            end
            print(io, "(ite ", condition, " ", term, " ")
        end
        print(io, "0.0", repeat(")", length(values)))
    end
end

function _polynomial_remainder_bounds(argument, slots, variables, domains, check_time)
    check_time()
    affine = try
        _affine_real(argument, slots)
    catch error
        error isa _NonAffineReal || rethrow()
        argument isa _RealCall || rethrow()
        return _polynomial_remainder_call_bounds(argument, slots, variables, domains, check_time)
    end
    return _polynomial_affine_bounds(affine, variables, domains)
end

function _polynomial_affine_bounds(affine, variables, domains)
    lower_bound = upper_bound = affine.constant
    for (index, coefficient) in affine.terms
        domain = domains[variables[index]]
        lower = first(domain).lower
        upper = last(domain).upper
        if lower === nothing || upper === nothing
            throw(ArgumentError("XCSP3 exact affine bounds require bounded operands"))
        end
        term_lower, term_upper = minmax(coefficient * lower, coefficient * upper)
        lower_bound += term_lower
        upper_bound += term_upper
    end
    return lower_bound, upper_bound
end

function _polynomial_remainder_call_bounds(expression, slots, variables, domains, check_time)
    (; operator, arguments) = expression
    if operator === :if
        _, when_true, when_false = arguments
        a, b = _polynomial_remainder_bounds(when_true, slots, variables, domains, check_time)
        c, d = _polynomial_remainder_bounds(when_false, slots, variables, domains, check_time)
        return min(a, c), max(b, d)
    end
    if operator === :pow
        base, parameter = arguments
        exponent = _polynomial_affine_constant(parameter)
        isnothing(exponent) &&
            throw(ArgumentError("XCSP3 exact real remainder requires a fixed integer power exponent"))
        isinteger(exponent) ||
            throw(ArgumentError("XCSP3 exact real remainder requires a fixed integer power exponent"))
        lower, upper = _polynomial_remainder_bounds(base, slots, variables, domains, check_time)
        return _polynomial_remainder_power_bounds(lower, upper, Int(exponent))
    end
    operator in (:add, :sub, :neg, :mul, :sqr, :abs, :dist, :min, :max, :fdiv) ||
        throw(ArgumentError("XCSP3 exact real remainder requires operands with supported bounds"))
    bounds = [_polynomial_remainder_bounds(argument, slots, variables, domains, check_time) for argument in arguments]
    if operator === :add
        return sum(first, bounds), sum(last, bounds)
    elseif operator === :sub
        (a, b), (c, d) = bounds
        return a - d, b - c
    elseif operator === :neg
        lower, upper = only(bounds)
        return -upper, -lower
    elseif operator in (:sqr, :abs, :dist)
        lower, upper = if operator === :dist
            (a, b), (c, d) = bounds
            a - d, b - c
        else
            only(bounds)
        end
        smallest, largest = minmax(abs(lower), abs(upper))
        minimum_magnitude = lower <= 0 <= upper ? zero(smallest) : smallest
        return operator === :sqr ? (minimum_magnitude^2, largest^2) : (minimum_magnitude, largest)
    elseif operator === :min
        return minimum(first, bounds), minimum(last, bounds)
    elseif operator === :max
        return maximum(first, bounds), maximum(last, bounds)
    elseif operator === :fdiv
        (a, b), (c, d) = bounds
        c <= 0 <= d && throw(ArgumentError(
            "XCSP3 exact real remainder requires a quotient denominator bounded away from zero"))
        return extrema((a / c, a / d, b / c, b / d))
    end
    # Shared variables can widen this enclosure. The SMT term retains the
    # exact expression, so the enclosure only affects the number of cases.
    return reduce(bounds) do lhs, rhs
        a, b = lhs
        c, d = rhs
        extrema((a * c, a * d, b * c, b * d))
    end
end

function _polynomial_remainder_power_bounds(lower, upper, exponent)
    if exponent < 0
        lower <= 0 <= upper && throw(ArgumentError(
            "XCSP3 exact real remainder requires a negative power base bounded away from zero"))
        lower, upper = inv(upper), inv(lower)
        exponent = -exponent
    end
    # Bound exact endpoint arithmetic before raising large rationals to powers.
    for endpoint in (lower, upper)
        abs(endpoint) in (0, 1) && continue
        bits = max(ndigits(numerator(endpoint); base=2), ndigits(denominator(endpoint); base=2))
        widemul(bits, exponent) <= 2^20 ||
            throw(ArgumentError("XCSP3 exact real remainder power bound exceeds the rational size limit"))
    end
    first_power, last_power = lower^exponent, upper^exponent
    isodd(exponent) && return first_power, last_power
    smallest, largest = minmax(first_power, last_power)
    return (exponent > 0 && lower <= 0 <= upper ? zero(smallest) : smallest), largest
end

function _polynomial_remainder(arguments, names, guards)
    argument, divisor = arguments
    variables = collect(keys(names))
    slots = Dict(name => i for (i, name) in enumerate(variables))
    dividend_term, divisor_term = (_polynomial_scalar(arg, names, guards) for arg in arguments)
    dmin, dmax = _polynomial_remainder_bounds(divisor, slots, variables, guards.domains, guards.check_time)
    if iszero(dmin) && iszero(dmax)
        push!(guards, "false")
        return "0.0"
    elseif dmax < 0
        dmin, dmax = -dmax, -dmin
        divisor_term = "(- $divisor_term)"
    elseif dmin <= 0
        domain = divisor isa String ? guards.domains[divisor] : nothing
        domain === nothing &&
            throw(ArgumentError("XCSP3 exact real remainder requires a divisor bounded away from zero"))
        dmax = max(-dmin, dmax)
        dmin = minimum(domain) do interval
            lower, upper = interval.lower, interval.upper
            if lower !== nothing && lower > 0
                return lower
            elseif upper !== nothing && upper < 0
                return -upper
            end
            throw(ArgumentError("XCSP3 exact real remainder requires a divisor bounded away from zero"))
        end
        divisor_term = "(ite (< $divisor_term 0.0) (- $divisor_term) $divisor_term)"
    end
    xmin, xmax = _polynomial_remainder_bounds(argument, slots, variables, guards.domains, guards.check_time)
    corners = (xmin / dmin, xmin / dmax, xmax / dmin, xmax / dmax)
    lower = trunc(BigInt, minimum(corners))
    upper = trunc(BigInt, maximum(corners))
    pieces = upper - lower + 1
    pieces <= guards.remainder_pieces[] || guards.on_limit(:row_limit)
    guards.remainder_pieces[] -= Int(pieces)
    function piece(first_quotient, last_quotient)
        if first_quotient == last_quotient
            return "(- dividend (* $(_polynomial_numeral(first_quotient)) divisor))"
        end
        pivot = fld(first_quotient + last_quotient, 2)
        # Truncation toward zero assigns exact negative boundaries to the left piece.
        test = pivot < 0 ? "<=" : "<"
        cutoff = _polynomial_numeral(pivot < 0 ? pivot : pivot + 1)
        return "(ite ($test dividend (* $cutoff divisor)) $(piece(first_quotient, pivot)) $(piece(pivot + 1, last_quotient)))"
    end
    return "(let ((dividend $dividend_term) (divisor $divisor_term)) $(piece(lower, upper)))"
end

function _polynomial_root_term(root, guards)
    root.degree == 1 && return root.radicand
    length(guards.auxiliaries) < guards.limit || guards.on_limit(:row_limit)
    symbol = "xcsp3_root_$(length(guards.auxiliaries) + 1)"
    push!(guards.auxiliaries, symbol)
    push!(guards, "(= $(_polynomial_power(symbol, root.degree)) $(root.radicand))")
    iseven(root.degree) && push!(guards, "(<= 0.0 $symbol)")
    return symbol
end

function _polynomial_extremum(operator, operands)
    comparison = operator === :min ? "<=" : ">="
    return foldl(operands) do lhs, rhs
        "(let ((extremum_left $lhs) (extremum_right $rhs)) (ite ($comparison extremum_left extremum_right) extremum_left extremum_right))"
    end
end

function _polynomial_nvalues(operands, max_rows, on_limit)
    length(operands) == 1 && return "1.0"
    widemul(length(operands), length(operands) - 1) ÷ 2 <= max_rows || on_limit(:row_limit)
    # A value contributes exactly at its first occurrence.
    symbols = ["distinct_$i" for i in eachindex(operands)]
    definitions = join(("($symbol $operand)" for (symbol, operand) in zip(symbols, operands)), ' ')
    summands = ["1.0"]
    for i in 2:length(symbols)
        novel = _polynomial_connective("and", ["(distinct $(symbols[j]) $(symbols[i]))" for j in 1:(i - 1)])
        push!(summands, "(ite $novel 1.0 0.0)")
    end
    return "(let ($definitions) $(_polynomial_application("+", summands)))"
end

function _polynomial_compare(operator, operands)
    operator === :ne && return _polynomial_application("distinct", operands)
    symbol = get((eq = "=", le = "<=", lt = "<", ge = ">=", gt = ">"), operator, nothing)
    isnothing(symbol) && throw(ArgumentError("unsupported XCSP3 polynomial real comparison $operator"))
    return _polynomial_application(symbol, operands)
end

function _polynomial_root(expression, names, guards)
    expression isa _RealCall || return nothing
    (; operator, arguments) = expression
    degree = if operator === :sqrt && length(arguments) == 1
        2
    elseif operator === :nroot && length(arguments) == 2
        value = _polynomial_affine_constant(last(arguments))
        isnothing(value) && return nothing
        value
    else
        return nothing
    end
    degree isa Real && isinteger(degree) && 1 <= degree <= typemax(Int32) ||
        throw(ArgumentError("XCSP3 exact real roots require a positive bounded integer degree"))
    degree = Int(degree)
    inner = _polynomial_root(first(arguments), names, guards)
    if inner === nothing
        radicand = _polynomial_scalar(first(arguments), names, guards)
    else
        product = widemul(degree, inner.degree)
        product <= typemax(Int32) ||
            throw(ArgumentError("XCSP3 composed real root degree exceeds the supported range"))
        degree = Int(product)
        radicand = inner.radicand
    end
    iseven(degree) && push!(guards, "(<= 0.0 $radicand)")
    return (; radicand, degree)
end

_polynomial_root_call(expression) =
    expression isa _RealCall && (expression.operator === :sqrt ||
        (expression.operator === :nroot && length(expression.arguments) == 2 &&
            !isnothing(_polynomial_affine_constant(last(expression.arguments)))))

_polynomial_reverse_comparison(operator) =
    get((lt = :gt, le = :ge, gt = :lt, ge = :le), operator, operator)

function _polynomial_isolate_root(operator, expression, target)
    expression isa _RealCall || return nothing
    arguments = expression.arguments
    arithmetic = expression.operator
    if arithmetic === :add && length(arguments) >= 2
        indices = findall(_polynomial_root_call, arguments)
        length(indices) == 1 || return nothing
        index = only(indices)
        rest = arguments[eachindex(arguments) .!= index]
        shift = length(rest) == 1 ? only(rest) : _RealCall(:add, rest)
        return operator, arguments[index], _RealCall(:sub, [target, shift])
    elseif arithmetic === :sub && length(arguments) == 2
        left, right = arguments
        if _polynomial_root_call(left) && !_polynomial_root_call(right)
            return operator, left, _RealCall(:add, [target, right])
        elseif _polynomial_root_call(right) && !_polynomial_root_call(left)
            return _polynomial_reverse_comparison(operator), right, _RealCall(:sub, [left, target])
        end
    elseif arithmetic === :neg && length(arguments) == 1 && _polynomial_root_call(only(arguments))
        return _polynomial_reverse_comparison(operator), only(arguments), _RealCall(:neg, [target])
    elseif arithmetic === :mul && length(arguments) >= 2
        indices = findall(_polynomial_root_call, arguments)
        length(indices) == 1 || return nothing
        index = only(indices)
        factors = _polynomial_affine_constant.(arguments[eachindex(arguments) .!= index])
        any(isnothing, factors) && return nothing
        scale = prod(factors)
        iszero(scale) && return nothing
        comparison = scale < 0 ? _polynomial_reverse_comparison(operator) : operator
        return comparison, arguments[index], _RealCall(:fdiv, [target, scale])
    elseif arithmetic === :fdiv && length(arguments) == 2 && _polynomial_root_call(first(arguments))
        scale = _polynomial_affine_constant(last(arguments))
        (isnothing(scale) || iszero(scale)) && return nothing
        comparison = scale < 0 ? _polynomial_reverse_comparison(operator) : operator
        return comparison, first(arguments), _RealCall(:mul, [target, scale])
    end
    return nothing
end

function _polynomial_root_comparison(operator, arguments, names, guards)
    left = _polynomial_root(first(arguments), names, guards)
    right = _polynomial_root(last(arguments), names, guards)
    if left !== nothing && right !== nothing
        common = gcd(left.degree, right.degree)
        comparison = _polynomial_compare(operator,
            (_polynomial_power(left.radicand, right.degree ÷ common),
                _polynomial_power(right.radicand, left.degree ÷ common)))
        # If only one root is odd, raising both roots to a common even power
        # preserves their order only when the odd root is nonnegative.
        if iseven(left.degree) != iseven(right.degree)
            odd = isodd(left.degree) ? left : right
            negative_result = (isodd(left.degree) ? operator in (:lt, :le, :ne) :
                operator in (:gt, :ge, :ne)) ? "true" : "false"
            return _polynomial_application("ite", ("(< $(odd.radicand) 0.0)", negative_result, comparison))
        end
        return comparison
    end
    if left === nothing && right === nothing
        lhs, rhs = arguments
        isolated = _polynomial_isolate_root(operator, lhs, rhs)
        if isolated === nothing
            isolated = _polynomial_isolate_root(_polynomial_reverse_comparison(operator), rhs, lhs)
        end
        isolated === nothing && return nothing
        comparison, radical, target = isolated
        return _polynomial_root_comparison(comparison, (radical, target), names, guards)
    end
    root, other = if left === nothing
        operator = _polynomial_reverse_comparison(operator)
        right, first(arguments)
    else
        left, last(arguments)
    end
    term = _polynomial_scalar(other, names, guards)
    power = _polynomial_power(term, root.degree)
    comparison = _polynomial_compare(operator, (root.radicand, power))
    isodd(root.degree) && return comparison
    negative_result = operator in (:gt, :ge, :ne) ? "true" : "false"
    return _polynomial_application("ite", ("(< $term 0.0)", negative_result, comparison))
end

_polynomial_monotone_call(expression) =
    expression isa _RealCall && expression.operator in _EXACT_TRANSCENDENTAL_COMPARISONS &&
        length(expression.arguments) == (expression.operator === :log ? 2 : 1) &&
        !_polynomial_inverse_pair(expression)

_polynomial_unit_interval(term) = "(and (<= (- 1.0) $term) (<= $term 1.0))"

_polynomial_trig_call(expression) = expression isa _RealCall &&
    expression.operator in (:sin, :cos, :tan) && length(expression.arguments) == 1 &&
    !_polynomial_inverse_pair(expression)

function _polynomial_trig_branch(kind, lower, upper, check_time)
    point = (lower + upper) / 2
    offset = kind === :cos ? 0 : big(1)//2
    # Certify both the branch number and its endpoints without evaluating
    # the trigonometric functions at approximate arguments.
    result = _polynomial_refine_pi(check_time) do pi_lower, pi_upper
        low, high = minmax(point / pi_lower, point / pi_upper)
        branch = floor(BigInt, low + offset)
        branch == floor(BigInt, high + offset) || return nothing
        start = branch - offset
        stop = start + 1
        first_low, first_high = minmax(start * pi_lower, start * pi_upper)
        last_low, last_high = minmax(stop * pi_lower, stop * pi_upper)
        (lower <= first_low || upper >= last_high) && return Some(nothing)
        return lower > first_high && upper < last_low ? Some(branch) : nothing
    end
    return isnothing(result) ? nothing : something(result)
end

_polynomial_pi(expression) = expression isa _RealCall && expression.operator === :pi && isempty(expression.arguments)

function _polynomial_named_constant(expression)
    _polynomial_pi(expression) && return :pi
    _real_is_e(expression) && return :e
    return nothing
end

_polynomial_enclosure_order(threshold, lower, upper) = threshold <= lower ? 1 : threshold >= upper ? -1 : nothing

function _polynomial_refine_pi(inspect, check_time=Returns(nothing))
    lower, upper = big(333)//106, big(355)//113
    result = inspect(lower, upper)
    isnothing(result) || return result
    # Machin's identity, with each alternating arctangent bracketed by
    # successive partial sums. The subtraction reverses the second bounds.
    left = right = zero(_RealNumber)
    left_power, right_power = big(1)//5, big(1)//239
    for k in 0:127
        check_time()
        left_next = left + left_power / (2k + 1)
        right_next = right + right_power / (2k + 1)
        lower = max(lower, 16 * min(left, left_next) - 4 * max(right, right_next))
        upper = min(upper, 16 * max(left, left_next) - 4 * min(right, right_next))
        result = inspect(lower, upper)
        isnothing(result) || return result
        left, right = left_next, right_next
        left_power /= -25
        right_power /= -(239^2)
    end
    return nothing
end

_polynomial_pi_order(threshold) =
    _polynomial_refine_pi((lower, upper) -> _polynomial_enclosure_order(threshold, lower, upper))

function _polynomial_e_order(threshold)
    order = _polynomial_enclosure_order(threshold, big(8)//3, big(11)//4)
    isnothing(order) || return order
    total = term = one(_RealNumber)
    for n in 1:128
        term /= n
        total += term
        # Bound the remaining factorial series by a geometric series with
        # ratio 1/(n+1), starting from the last term included.
        order = _polynomial_enclosure_order(threshold, total, total + term / n)
        isnothing(order) || return order
    end
    return nothing
end

function _polynomial_named_constant_order(operator, arguments)
    left, right = arguments
    a, b = _polynomial_named_constant(left), _polynomial_named_constant(right)
    if isnothing(a)
        isnothing(b) && return nothing
        a, b, right = b, a, left
        operator = _polynomial_reverse_comparison(operator)
    end
    order = if !isnothing(b)
        a === b ? 0 : a === :pi ? 1 : -1
    else
        threshold = _polynomial_affine_constant(right)
        isnothing(threshold) && return nothing
        # Irrationality settles equality against any rational. Strict rational
        # enclosures settle order only when the threshold is outside them.
        operator === :eq && return "false"
        operator === :ne && return "true"
        a === :pi ? _polynomial_pi_order(threshold) : _polynomial_e_order(threshold)
    end
    isnothing(order) && return nothing
    return string(operator === :eq ? iszero(order) : operator === :ne ? !iszero(order) :
        operator === :lt ? order < 0 : operator === :le ? order <= 0 :
        operator === :gt ? order > 0 : order >= 0)
end

function _polynomial_pi_factor(expression)
    _polynomial_pi(expression) && return one(_RealNumber)
    expression isa _RealCall || return nothing
    (; operator, arguments) = expression
    if operator === :neg && length(arguments) == 1
        factor = _polynomial_pi_factor(only(arguments))
        return isnothing(factor) ? nothing : -factor
    elseif operator === :fdiv && length(arguments) == 2
        factor = _polynomial_pi_factor(first(arguments))
        divisor = _polynomial_affine_constant(last(arguments))
        return isnothing(factor) || isnothing(divisor) || iszero(divisor) ? nothing : factor / divisor
    elseif operator === :mul && length(arguments) >= 2
        factor = nothing
        scale = one(_RealNumber)
        for argument in arguments
            coefficient = _polynomial_affine_constant(argument)
            if isnothing(coefficient)
                isnothing(factor) || return nothing
                factor = _polynomial_pi_factor(argument)
                isnothing(factor) && return nothing
            else
                scale *= coefficient
            end
        end
        return isnothing(factor) ? nothing : factor * scale
    end
    return nothing
end

function _polynomial_angle_square(phase)
    first_quadrant = min(mod(phase, 12), 12 - mod(phase, 12))
    first_quadrant == 0 && return _RealNumber(0)
    first_quadrant == 2 && return _RealNumber(1//4)
    first_quadrant == 3 && return _RealNumber(1//2)
    first_quadrant == 4 && return _RealNumber(3//4)
    first_quadrant == 6 && return _RealNumber(1)
    return nothing
end

function _polynomial_constant_angle(expression, guards)
    expression isa _RealCall || return nothing
    (; operator, arguments) = expression
    operator in (:sin, :cos, :tan) && length(arguments) == 1 || return nothing
    factor = _polynomial_pi_factor(only(arguments))
    isnothing(factor) && return nothing
    steps = 12 * factor
    isinteger(steps) || return nothing
    phase = Int(mod(numerator(steps), 24))
    operator === :cos && (phase = mod(phase + 6, 24))
    square = _polynomial_angle_square(phase)
    isnothing(square) && return nothing
    negative = phase > 12
    if operator === :tan
        if isone(square)
            push!(guards, "false")
            return "0.0"
        end
        square /= 1 - square
        negative = xor(negative, 6 < phase < 18)
    end
    root = if square in (0, 1, 1//4)
        _polynomial_numeral(square == 1//4 ? _RealNumber(1//2) : square)
    else
        _polynomial_root_term((; radicand=_polynomial_numeral(square), degree=2), guards)
    end
    return negative ? "(- $root)" : root
end

function _polynomial_split_phase(argument)
    factor = _polynomial_pi_factor(argument)
    isnothing(factor) || return nothing, factor
    argument isa _RealCall || return argument, zero(_RealNumber)
    operator, arguments = argument.operator, argument.arguments
    if operator === :add && length(arguments) >= 2
        parts = map(_polynomial_split_phase, arguments)
        terms = [term for (term, _) in parts if !isnothing(term)]
        residual = isempty(terms) ? nothing : length(terms) == 1 ? only(terms) : _RealCall(:add, terms)
        return residual, sum(last, parts)
    elseif operator === :sub && length(arguments) == 2
        left, left_turn = _polynomial_split_phase(first(arguments))
        right, right_turn = _polynomial_split_phase(last(arguments))
        residual = if isnothing(right)
            left
        elseif isnothing(left)
            _RealCall(:neg, [right])
        else
            _RealCall(:sub, [left, right])
        end
        return residual, left_turn - right_turn
    elseif operator === :neg && length(arguments) == 1
        term, turn = _polynomial_split_phase(only(arguments))
        return isnothing(term) ? nothing : _RealCall(:neg, [term]), -turn
    end
    return argument, zero(_RealNumber)
end

function _polynomial_sine_phase(kind, argument)
    residual, factor = _polynomial_split_phase(argument)
    # Express both functions as sine with a phase in units of pi/2.
    phase = 2 * factor + (kind === :cos ? 1 : 0)
    while residual isa _RealCall && residual.operator === :neg && length(residual.arguments) == 1
        # sin(-x + a) = sin(x + pi - a).
        residual = only(residual.arguments)
        phase = 2 - phase
    end
    return something(residual, zero(_RealNumber)), mod(phase, 4)
end

function _polynomial_trig_comparison(operator, arguments, names, guards)
    left, right = arguments
    if !_polynomial_trig_call(left)
        _polynomial_trig_call(right) || return nothing
        left, right = right, left
        operator = _polynomial_reverse_comparison(operator)
    end
    kind = left.operator
    if _polynomial_trig_call(right)
        other = only(right.arguments)
        other_kind = right.operator
    else
        _polynomial_affine_constant(right) == (kind === :cos ? 1 : 0) || return nothing
        other = big(0)//1
        other_kind = kind
    end
    argument = only(left.arguments)
    if kind in (:sin, :cos) && other_kind in (:sin, :cos)
        a = _polynomial_sine_phase(kind, argument)
        b = _polynomial_sine_phase(other_kind, other)
        if last(a) == last(b) && _polynomial_same_operand(first(a), first(b))
            _polynomial_scalar(first(a), names, guards)
            return string(operator in (:eq, :le, :ge))
        end
    end
    kind === other_kind || return nothing
    variables = collect(keys(names))
    slots = Dict(name => i for (i, name) in enumerate(variables))
    bounds = try
        map((argument, other)) do expression
            guards.check_time()
            _polynomial_affine_bounds(_affine_real(expression, slots), variables, guards.domains)
        end
    catch error
        error isa Union{ArgumentError,_NonAffineReal} || rethrow()
        return nothing
    end
    lower, upper = min(first.(bounds)...), max(last.(bounds)...)
    # Cosine is even and strictly decreases with absolute value here.
    squared_cosine = kind === :cos && -3 <= lower <= upper <= 3
    decreasing = if squared_cosine
        true
    else
        branch = _polynomial_trig_branch(kind, lower, upper, guards.check_time)
        branch === nothing && return nothing
        (kind === :cos && iseven(branch)) || (kind === :sin && isodd(branch))
    end
    lhs = _polynomial_scalar(argument, names, guards)
    rhs = _polynomial_scalar(other, names, guards)
    if squared_cosine
        lhs, rhs = _polynomial_power(lhs, 2), _polynomial_power(rhs, 2)
    end
    if decreasing
        operator = _polynomial_reverse_comparison(operator)
    end
    return _polynomial_compare(operator, (lhs, rhs))
end

function _polynomial_transcendental_range_order(operator, threshold)
    threshold === nothing && return nothing
    if (operator === :exp && threshold <= 0) ||
        (operator in (:cosh, :acos) && threshold < (operator === :cosh ? 1 : 0)) ||
        (operator === :tanh && threshold <= -1)
        return :above
    elseif operator === :tanh && threshold >= 1
        return :below
    end
    return nothing
end

function _polynomial_exponential_product(expression)
    expression isa _RealCall || return nothing
    (; operator, arguments) = expression
    operator === :exp && length(arguments) == 1 && return only(arguments)
    (operator === :mul && length(arguments) >= 2 ||
        operator === :fdiv && length(arguments) == 2) || return nothing
    exponents = map(_polynomial_exponential_product, arguments)
    any(isnothing, exponents) && return nothing
    return _RealCall(operator === :mul ? :add : :sub, exponents)
end

function _polynomial_normalize_exponential(expression)
    expression isa _RealCall && expression.operator in (:mul, :fdiv) || return expression
    exponent = _polynomial_exponential_product(expression)
    return exponent === nothing ? expression : _RealCall(:exp, [exponent])
end

# Search an exact common power with bounded preprocessing. Both bases exceed one.
function _polynomial_common_log_power(left, right; limit=64)
    lhs, rhs = left, right
    a = b = 1
    while lhs != rhs
        if lhs < rhs
            a == limit && return nothing
            lhs *= left
            a += 1
        else
            b == limit && return nothing
            rhs *= right
            b += 1
        end
    end
    return a, b
end

function _polynomial_constant_base_log(arguments)
    value, base = map(_polynomial_affine_constant, arguments)
    (isnothing(value) || isnothing(base) || value <= 0 || base <= 0 || base == 1) && return nothing
    value == 1 && return zero(_RealNumber)
    powers = _polynomial_common_log_power(max(value, inv(value)), max(base, inv(base)))
    isnothing(powers) && return nothing
    a, b = powers
    sign = xor(value < 1, base < 1) ? -1 : 1
    return _RealNumber(sign * b // a)
end

function _polynomial_log_factors!(factors, expression, sign)
    expression isa _RealCall || return nothing
    (; operator, arguments) = expression
    if operator === :ln && length(arguments) == 1
        push!(factors, (sign, only(arguments)))
        return :ln
    elseif operator === :log && length(arguments) == 2
        base = something(_polynomial_affine_constant(last(arguments)), last(arguments))
        push!(factors, (sign, first(arguments)))
        return base
    elseif operator === :neg && length(arguments) == 1
        return _polynomial_log_factors!(factors, only(arguments), -sign)
    elseif operator === :mul && length(arguments) >= 2
        logarithm = nothing
        for argument in arguments
            coefficient = _polynomial_affine_constant(argument)
            if isnothing(coefficient)
                isnothing(logarithm) || return nothing
                logarithm = argument
            else
                sign *= coefficient
            end
        end
        return _polynomial_log_factors!(factors, logarithm, sign)
    elseif operator === :fdiv && length(arguments) == 2
        divisor = _polynomial_affine_constant(last(arguments))
        (isnothing(divisor) || iszero(divisor)) && return nothing
        return _polynomial_log_factors!(factors, first(arguments), sign / divisor)
    elseif operator === :sub && length(arguments) == 2
        left = _polynomial_log_factors!(factors, first(arguments), sign)
        right = _polynomial_log_factors!(factors, last(arguments), -sign)
        return _polynomial_same_operand(left, right) ? left : nothing
    elseif operator === :add && length(arguments) >= 2
        base = _polynomial_log_factors!(factors, first(arguments), sign)
        base === nothing && return nothing
        for argument in arguments[2:end]
            _polynomial_same_operand(_polynomial_log_factors!(factors, argument, sign), base) || return nothing
        end
        return base
    end
    return nothing
end

function _polynomial_log_product(factors, scale, names, guards)
    numerator, denominator = String[], String[]
    for (coefficient, argument) in factors
        exponent = _polynomial_log_weight(coefficient * scale)
        term = _polynomial_scalar(argument, names, guards)
        push!(guards, "(< 0.0 $term)")
        iszero(exponent) && continue
        push!(exponent > 0 ? numerator : denominator, _polynomial_power(term, abs(exponent)))
    end
    product(terms) = isempty(terms) ? "1.0" :
        length(terms) == 1 ? only(terms) : _polynomial_application("*", terms)
    lhs = product(numerator)
    return isempty(denominator) ? lhs : "(/ $lhs $(product(denominator)))"
end

function _polynomial_log_weight(weight)
    isinteger(weight) && abs(weight) <= typemax(Int32) ||
        throw(ArgumentError("XCSP3 exact logarithm comparison weight exceeds the supported range"))
    return Int(weight)
end

function _polynomial_log_threshold(operator, argument, base::Union{Symbol,_RealNumber}, threshold::_RealNumber)
    if base isa Symbol
        base === :ln || return nothing
        iszero(threshold) || return nothing
        return _polynomial_compare(operator, (argument, "1.0"))
    end
    pair = _polynomial_log_threshold_terms(argument, _polynomial_numeral(base), threshold)
    base < 1 && (operator = _polynomial_reverse_comparison(operator))
    return _polynomial_compare(operator, pair)
end

function _polynomial_log_threshold_terms(argument, base, threshold)
    p, q = numerator(threshold), denominator(threshold)
    abs(p) <= typemax(Int32) && q <= typemax(Int32) ||
        throw(ArgumentError("XCSP3 exact logarithm comparison exponent exceeds the supported range"))
    lhs = _polynomial_power(argument, Int(q))
    rhs = _polynomial_power(base, Int(abs(p)))
    return p < 0 ? ("(* $lhs $rhs)", "1.0") : (lhs, rhs)
end

function _polynomial_compare_log_arguments(operator, lhs, base, rhs, right_base)
    if base == right_base
        base !== :ln && base < 1 && (operator = _polynomial_reverse_comparison(operator))
        return _polynomial_compare(operator, (lhs, rhs))
    end
    (base === :ln || right_base === :ln) && return nothing
    powers = _polynomial_common_log_power(
        base < 1 ? inv(base) : base,
        right_base < 1 ? inv(right_base) : right_base)
    powers === nothing && return nothing
    a, b = powers
    base < 1 && (lhs = "(/ 1.0 $lhs)")
    right_base < 1 && (rhs = "(/ 1.0 $rhs)")
    return _polynomial_compare(operator, (_polynomial_power(lhs, a), _polynomial_power(rhs, b)))
end

_polynomial_invalid_log_base(base) = base isa Real && (base <= 0 || base == 1)

_polynomial_same_operand(a, b) = isequal(a, b)
_polynomial_same_operand(a::_RealCall, b::_RealCall) = a.operator === b.operator &&
    length(a.arguments) == length(b.arguments) && all(_polynomial_same_operand.(a.arguments, b.arguments))

function _polynomial_log_base_term(base, names, guards)
    term = _polynomial_scalar(base, names, guards)
    push!(guards, "(and (< 0.0 $term) (distinct $term 1.0))")
    return term
end

function _polynomial_power_log_inverse(operator, arguments, names, guards)
    inner, base = operator === :log ? arguments : reverse(arguments)
    inverse = operator === :log ? :pow : :log
    inner isa _RealCall && inner.operator === inverse && length(inner.arguments) == 2 || return nothing
    inner_base, value = operator === :log ? inner.arguments : reverse(inner.arguments)
    _polynomial_same_operand(base, inner_base) || return nothing
    _polynomial_log_base_term(base, names, guards)
    term = _polynomial_scalar(value, names, guards)
    operator === :pow && push!(guards, "(< 0.0 $term)")
    return term
end

function _polynomial_shared_log_base(operator, arguments, names, guards)
    left, right = arguments
    all(arg -> arg isa _RealCall && arg.operator === :log && length(arg.arguments) == 2, arguments) || return nothing
    base = last(left.arguments)
    _polynomial_same_operand(base, last(right.arguments)) || return nothing
    # Constant bases already have a lower-cost directed comparison.
    isnothing(_polynomial_affine_constant(base)) || return nothing
    base_term = _polynomial_log_base_term(base, names, guards)
    lhs = _polynomial_scalar(first(left.arguments), names, guards)
    rhs = _polynomial_scalar(first(right.arguments), names, guards)
    push!(guards, "(and (< 0.0 $lhs) (< 0.0 $rhs))")
    return _polynomial_order_by_log_base(operator, (lhs, rhs), base_term)
end

function _polynomial_log_power_base(expression)
    exponent = big(1)
    while expression isa _RealCall
        args = expression.arguments
        degree = if expression.operator === :sqr && length(args) == 1
            2
        elseif expression.operator === :pow && length(args) == 2
            _polynomial_affine_constant(last(args))
        else
            break
        end
        isnothing(degree) && break
        isinteger(degree) && !iszero(degree) || return nothing
        exponent *= numerator(degree)
        abs(exponent) <= typemax(Int32) || return nothing
        expression = first(args)
    end
    return (; base=expression, exponent=Int(exponent))
end

function _polynomial_related_log_bases(operator, arguments, names, guards)
    all(arg -> arg isa _RealCall && arg.operator === :log && length(arg.arguments) == 2, arguments) || return nothing
    left, right = arguments
    left_base, right_base = last(left.arguments), last(right.arguments)
    a, b = _polynomial_log_power_base(left_base), _polynomial_log_power_base(right_base)
    (isnothing(a) || isnothing(b)) && return nothing
    (a.exponent != 1 || b.exponent != 1) && _polynomial_same_operand(a.base, b.base) || return nothing
    _polynomial_log_base_term(left_base, names, guards)
    _polynomial_log_base_term(right_base, names, guards)
    lhs = _polynomial_scalar(first(left.arguments), names, guards)
    rhs = _polynomial_scalar(first(right.arguments), names, guards)
    push!(guards, "(and (< 0.0 $lhs) (< 0.0 $rhs))")

    # For valid bases b^p and b^q, compare q*ln(lhs) and p*ln(rhs).
    # The direction depends on p*q and on whether |b| exceeds one.
    p, q = a.exponent, b.exponent
    xor(p < 0, q < 0) && (operator = _polynomial_reverse_comparison(operator))
    divisor = gcd(abs(p), abs(q))
    function power(term, exponent)
        magnitude = _polynomial_power(term, abs(exponent))
        return exponent < 0 ? "(/ 1.0 $magnitude)" : magnitude
    end
    base = _polynomial_scalar(a.base, names, guards)
    return _polynomial_order_by_log_base(operator,
        (power(lhs, q ÷ divisor), power(rhs, p ÷ divisor)), _polynomial_power(base, 2))
end

function _polynomial_order_by_log_base(operator, operands, base)
    increasing = _polynomial_compare(operator, operands)
    decreasing = _polynomial_compare(_polynomial_reverse_comparison(operator), operands)
    return "(ite (< 1.0 $base) $increasing $decreasing)"
end

_polynomial_binary_power(expression) = expression isa _RealCall && expression.operator === :pow &&
    length(expression.arguments) == 2

function _polynomial_strictly_positive_affine(expression, names, domains)
    variables = collect(keys(names))
    slots = Dict(name => i for (i, name) in enumerate(variables))
    affine = try
        _affine_real(expression, slots)
    catch error
        error isa Union{_NonAffineReal,ArgumentError} || rethrow()
        return false
    end
    lower = affine.constant
    strict = false
    for (index, coefficient) in affine.terms
        iszero(coefficient) && continue
        domain = domains[variables[index]]
        isempty(domain) && return false
        end_point = coefficient > 0 ? first(domain).lower : last(domain).upper
        isnothing(end_point) && return false
        lower += coefficient * end_point
        strict |= coefficient > 0 ? first(domain).open_lower : last(domain).open_upper
    end
    return lower > 0 || (iszero(lower) && strict)
end

function _polynomial_shared_positive_power_base(operator, arguments, names, guards)
    left, right = arguments
    if !_polynomial_binary_power(left)
        _polynomial_binary_power(right) || return nothing
        left, right = right, left
        operator = _polynomial_reverse_comparison(operator)
    end
    base, exponent = left.arguments
    other_exponent = if _polynomial_binary_power(right) && _polynomial_same_operand(base, first(right.arguments))
        last(right.arguments)
    elseif _polynomial_affine_constant(right) == 1
        zero(_RealNumber)
    else
        return nothing
    end
    # Leave existing algebraic power handling in charge when it can accept
    # zero or negative bases, which have different domains of definition.
    _polynomial_strictly_positive_affine(base, names, guards.domains) || return nothing
    term = _polynomial_scalar(base, names, guards)
    lhs = _polynomial_scalar(exponent, names, guards)
    rhs = _polynomial_scalar(other_exponent, names, guards)
    increasing = _polynomial_compare(operator, (lhs, rhs))
    decreasing = _polynomial_compare(_polynomial_reverse_comparison(operator), (lhs, rhs))
    equal = string(operator in (:eq, :le, :ge))
    return "(ite (< 1.0 $term) $increasing (ite (< $term 1.0) $decreasing $equal))"
end

function _polynomial_shared_power_exponent(operator, arguments, names, guards)
    all(_polynomial_binary_power, arguments) || return nothing
    left, right = arguments
    left_base, exponent = left.arguments
    right_base, right_exponent = right.arguments
    _polynomial_same_operand(exponent, right_exponent) || return nothing
    _polynomial_strictly_positive_affine(left_base, names, guards.domains) &&
        _polynomial_strictly_positive_affine(right_base, names, guards.domains) || return nothing
    lhs = _polynomial_scalar(left_base, names, guards)
    rhs = _polynomial_scalar(right_base, names, guards)
    term = _polynomial_scalar(exponent, names, guards)
    increasing = _polynomial_compare(operator, (lhs, rhs))
    decreasing = _polynomial_compare(_polynomial_reverse_comparison(operator), (lhs, rhs))
    equal = string(operator in (:eq, :le, :ge))
    return "(ite (< 0.0 $term) $increasing (ite (< $term 0.0) $decreasing $equal))"
end

function _polynomial_log_sum_comparison(operator, arguments, names, guards)
    any(arg -> arg isa _RealCall && arg.operator in (:add, :sub, :neg, :mul, :fdiv), arguments) || return nothing
    left, right = arguments
    Factor = Tuple{_RealNumber,Union{String,_RealNumber,_RealCall}}
    lhs_factors, rhs_factors = Factor[], Factor[]
    base = _polynomial_log_factors!(lhs_factors, left, 1)
    right_base = _polynomial_log_factors!(rhs_factors, right, 1)
    if base === nothing
        right_base === nothing && return nothing
        right = left
        base, right_base = right_base, nothing
        lhs_factors, rhs_factors = rhs_factors, lhs_factors
        operator = _polynomial_reverse_comparison(operator)
    end
    variable_base = base isa Union{String,_RealCall}
    if variable_base || right_base isa Union{String,_RealCall}
        (right_base === nothing || _polynomial_same_operand(base, right_base)) || return nothing
    end
    threshold = right_base === nothing ? _polynomial_affine_constant(right) : nothing
    right_base === nothing && threshold === nothing && return nothing
    if _polynomial_invalid_log_base(base) || _polynomial_invalid_log_base(right_base)
        push!(guards, "false")
        return "true"
    end
    scale = foldl(lcm, (denominator(coefficient) for (coefficient, _) in Iterators.flatten((lhs_factors, rhs_factors)));
        init=big(1))
    if threshold !== nothing
        lhs = _polynomial_log_product(lhs_factors, scale, names, guards)
        if base isa Union{String,_RealCall}
            term = _polynomial_log_base_term(base, names, guards)
            operands = _polynomial_log_threshold_terms(lhs, term, threshold * scale)
            return _polynomial_order_by_log_base(operator, operands, term)
        end
        return _polynomial_log_threshold(operator, lhs, base, threshold * scale)
    end
    lhs = _polynomial_log_product(lhs_factors, scale, names, guards)
    if variable_base
        term = _polynomial_log_base_term(base, names, guards)
        operands = (lhs, _polynomial_log_product(rhs_factors, scale, names, guards))
        return _polynomial_order_by_log_base(operator, operands, term)
    end
    rhs = _polynomial_log_product(rhs_factors, scale, names, guards)
    return _polynomial_compare_log_arguments(operator, lhs, base, rhs, right_base)
end

const _POLYNOMIAL_MONOTONE_SUM_TERMS = (:sinh, :tanh, :cosh, :asin, :acos, :atan)

_polynomial_monotone_sum(expression) =
    expression isa _RealCall && expression.operator === :add &&
    any(term -> term isa _RealCall && term.operator in _POLYNOMIAL_MONOTONE_SUM_TERMS, expression.arguments)

function _polynomial_monotone_sum_comparison(operator, expression, target, names, guards)
    _polynomial_monotone_sum(expression) && length(expression.arguments) >= 2 ||
        return nothing
    terms = filter(term -> !(term isa _RealNumber), expression.arguments)
    isempty(terms) && return nothing
    first_term = first(terms)
    first_term isa _RealCall && first_term.operator in _POLYNOMIAL_MONOTONE_SUM_TERMS || return nothing
    kind = first_term.operator
    if length(expression.arguments) == length(terms) == 2 &&
            all(term -> term isa _RealCall && term.operator in (:asin, :acos) &&
                length(term.arguments) == 1, terms) && kind !== last(terms).operator &&
            _polynomial_pi_factor(target) == 1//2
        # asin(a) + acos(b) - pi/2 = asin(a) - asin(b).
        operands = map(terms) do term
            _polynomial_scalar(only(term.arguments), names, guards)
        end
        append!(guards.rows, _polynomial_unit_interval.(operands))
        a, b = kind === :asin ? operands : reverse(operands)
        return _polynomial_compare(operator, (a, b))
    end
    all(term -> term isa _RealCall && term.operator === kind && length(term.arguments) == 1, terms) ||
        return nothing
    if kind in (:asin, :acos) && length(expression.arguments) == length(terms) == 2
        factor = _polynomial_pi_factor(target)
        if kind === :acos && factor !== nothing
            # acos(a) + acos(b) = pi - (asin(a) + asin(b)).
            factor = 1 - factor
            operator = _polynomial_reverse_comparison(operator)
        end
        if kind === :acos && factor == 0
            operands = [_polynomial_scalar(only(term.arguments), names, guards) for term in terms]
            append!(guards.rows, _polynomial_unit_interval.(operands))
            return _polynomial_compare(operator, (_polynomial_application("+", operands), "0.0"))
        elseif factor in (-1//2, 1//2)
            operands = [_polynomial_scalar(only(term.arguments), names, guards) for term in terms]
            append!(guards.rows, _polynomial_unit_interval.(operands))
            a, b = operands
            if factor < 0
                a, b = "(- $a)", "(- $b)"
                operator = _polynomial_reverse_comparison(operator)
            end
            # A negative argument puts the sum below pi/2. For nonnegative
            # inputs compare a with sqrt(1-b^2) by squaring both sides.
            below = string(operator in (:lt, :le, :ne))
            squares = "(+ (* $a $a) (* $b $b))"
            comparison = _polynomial_compare(operator, (squares, "1.0"))
            return "(ite (or (< $a 0.0) (< $b 0.0)) $below $comparison)"
        end
    end
    kind === :acos && return nothing
    if kind === :atan && length(expression.arguments) == length(terms) == 2
        if target isa _RealCall && target.operator === :atan && length(target.arguments) == 1
            a, b = [_polynomial_scalar(only(term.arguments), names, guards) for term in terms]
            c = _polynomial_scalar(only(target.arguments), names, guards)
            sum_term = "(+ $a $b)"
            product = "(* $a $b)"
            inside = _polynomial_compare(operator, (sum_term, "(* $c (- 1.0 $product))"))
            below = string(operator in (:lt, :le, :ne))
            above = string(operator in (:gt, :ge, :ne))
            # atan(c) is strictly between -pi/2 and pi/2. When 1-a*b
            # is positive, cross-multiply the tangent addition formula.
            return "(ite (< $product 1.0) $inside (ite (< $sum_term 0.0) $below $above))"
        end
        factor = _polynomial_pi_factor(target)
        if factor in (-1//2, -1//4, 1//4, 1//2)
            a, b = [_polynomial_scalar(only(term.arguments), names, guards) for term in terms]
            sum_term = "(+ $a $b)"
            if factor < 0
                sum_term = "(- $sum_term)"
                operator = _polynomial_reverse_comparison(operator)
            end
            # On the positive half of (-pi, pi), cos changes sign at pi/2.
            # Its sign here is the sign of 1 - a*b.
            below = string(operator in (:lt, :le, :ne))
            product = "(* $a $b)"
            comparison = if abs(factor) == 1//2
                _polynomial_compare(operator, (product, "1.0"))
            else
                above = string(operator in (:gt, :ge, :ne))
                # Below pi/2 the tangent is increasing and 1 - a*b is positive.
                quarter = _polynomial_compare(operator, (sum_term, "(- 1.0 $product)"))
                "(ite (<= 1.0 $product) $above $quarter)"
            end
            return "(ite (<= $sum_term 0.0) $below $comparison)"
        end
    end
    threshold = _polynomial_affine_constant(target)
    threshold === nothing && return nothing
    threshold -= sum((term for term in expression.arguments if term isa _RealNumber); init=zero(_RealNumber))
    if kind === :tanh && abs(threshold) >= length(terms)
        # A sum of n finite tanh values lies strictly inside (-n, n).
        for term in terms
            _polynomial_scalar(only(term.arguments), names, guards)
        end
        order = threshold < 0 ? _polynomial_reverse_comparison(operator) : operator
        return string(order in (:lt, :le, :ne))
    end
    if kind === :cosh
        threshold <= length(terms) || return nothing
        operands = [_polynomial_scalar(only(term.arguments), names, guards) for term in terms]
        threshold < length(terms) && return string(operator in (:gt, :ge, :ne))
        # Each cosh reaches its minimum 1 exactly when its argument vanishes.
        squares = [_polynomial_power(operand, 2) for operand in operands]
        return _polynomial_compare(operator, (_polynomial_application("+", squares), "0.0"))
    end
    length(terms) <= 2 && threshold == 0 || return nothing
    # Odd, strictly increasing f gives sign(f(a) + f(b)) = sign(a + b).
    operands = [_polynomial_scalar(only(term.arguments), names, guards) for term in terms]
    kind === :asin && append!(guards.rows, _polynomial_unit_interval.(operands))
    return _polynomial_compare(operator, (_polynomial_application("+", operands), "0.0"))
end

function _polynomial_monotone_comparison(operator, arguments, names, guards)
    lhs, rhs = arguments
    for (term, threshold, comparison) in (
            (lhs, rhs, operator), (rhs, lhs, _polynomial_reverse_comparison(operator)))
        term isa _RealCall && term.operator === :add && length(term.arguments) == 2 || continue
        _polynomial_affine_constant(threshold) == 2 || continue
        a, b = term.arguments
        all(expression -> expression isa _RealCall && expression.operator === :exp &&
            length(expression.arguments) == 1, (a, b)) || continue
        x, y = only(a.arguments), only(b.arguments)
        for (argument, opposite) in ((x, y), (y, x))
            opposite isa _RealCall && opposite.operator === :neg &&
                length(opposite.arguments) == 1 || continue
            _polynomial_same_operand(argument, only(opposite.arguments)) || continue
            # exp(t) + exp(-t) - 2 has the sign and zero set of t².
            scalar = _polynomial_scalar(argument, names, guards)
            return _polynomial_compare(comparison, (_polynomial_power(scalar, 2), "0.0"))
        end
    end
    summed = _polynomial_monotone_sum_comparison(operator, lhs, rhs, names, guards)
    summed === nothing || return summed
    summed = _polynomial_monotone_sum_comparison(
        _polynomial_reverse_comparison(operator), rhs, lhs, names, guards)
    summed === nothing || return summed
    left, right = map(_polynomial_normalize_exponential, arguments)
    if !_polynomial_monotone_call(left)
        _polynomial_monotone_call(right) || return nothing
        left, right = right, left
        operator = _polynomial_reverse_comparison(operator)
    end
    function_name = left.operator
    if _polynomial_monotone_call(right)
        pair = (function_name, right.operator)
        if pair in ((:sinh, :cosh), (:tanh, :cosh), (:tanh, :sinh),
                (:cosh, :sinh), (:cosh, :tanh), (:sinh, :tanh))
            if pair in ((:cosh, :sinh), (:cosh, :tanh), (:sinh, :tanh))
                left, right = right, left
                operator = _polynomial_reverse_comparison(operator)
            end
            lhs = _polynomial_scalar(only(left.arguments), names, guards)
            rhs = _polynomial_scalar(only(right.arguments), names, guards)
            opposite = lhs == "(- $rhs)" || rhs == "(- $lhs)"
            if (left.operator === :tanh && right.operator === :cosh) ||
                    (left.operator === :sinh && (lhs == rhs || opposite))
                return string(operator in (:lt, :le, :ne))
            elseif lhs == rhs || opposite
                # sinh(t) ± tanh(t) have the sign of t, including at zero.
                return _polynomial_compare(operator, ("0.0", rhs))
            end
            return nothing
        end
    end
    if _polynomial_monotone_call(right) &&
            (function_name, right.operator) in ((:acos, :asin), (:acos, :atan),
                (:asin, :acos), (:atan, :acos))
        if function_name !== :acos
            left, right = right, left
            operator = _polynomial_reverse_comparison(operator)
        end
        x = _polynomial_scalar(only(left.arguments), names, guards)
        y = _polynomial_scalar(only(right.arguments), names, guards)
        push!(guards, _polynomial_unit_interval(x))
        xx, yy = _polynomial_power(x, 2), _polynomial_power(y, 2)
        if right.operator === :asin
            push!(guards, _polynomial_unit_interval(y))
            lhs, rhs = xx, "(- 1.0 $yy)"
        else
            lhs, rhs = "(* $xx (+ 1.0 $yy))", "1.0"
        end
        # A negative right angle, or an obtuse left angle, makes acos larger.
        # Otherwise cosine reverses the order and both cosines are nonnegative.
        greater = string(operator in (:gt, :ge, :ne))
        comparison = _polynomial_compare(_polynomial_reverse_comparison(operator), (lhs, rhs))
        return "(ite (or (< $x 0.0) (< $y 0.0)) $greater $comparison)"
    end
    if _polynomial_monotone_call(right) &&
            (function_name, right.operator) in ((:asin, :atan), (:atan, :asin))
        if function_name === :atan
            left, right = right, left
            operator = _polynomial_reverse_comparison(operator)
        end
        # Both angles lie in the interval where sine is strictly increasing.
        lhs = _polynomial_scalar(only(left.arguments), names, guards)
        push!(guards, _polynomial_unit_interval(lhs))
        argument = only(right.arguments)
        squared = _RealCall(:sqr, [argument])
        norm = _RealCall(:sqrt, [_RealCall(:add, [big(1)//1, squared])])
        rhs = _polynomial_scalar(_RealCall(:fdiv, [argument, norm]), names, guards)
        return _polynomial_compare(operator, (lhs, rhs))
    end
    anchor = function_name in (:exp, :cosh) ? 1 : 0
    paired = _polynomial_monotone_call(right) && right.operator === left.operator
    if function_name === :log
        base = _polynomial_affine_constant(last(left.arguments))
        if isnothing(base)
            paired && return nothing
            threshold = _polynomial_affine_constant(right)
            isnothing(threshold) && return nothing
            term = _polynomial_log_base_term(last(left.arguments), names, guards)
            argument = _polynomial_scalar(first(left.arguments), names, guards)
            push!(guards, "(< 0.0 $argument)")
            operands = _polynomial_log_threshold_terms(argument, term, threshold)
            return _polynomial_order_by_log_base(operator, operands, term)
        end
        lhs = _polynomial_scalar(first(left.arguments), names, guards)
        push!(guards, "(< 0.0 $lhs)")
        if paired
            right_base = _polynomial_affine_constant(last(right.arguments))
            right_base === nothing && return nothing
            rhs = _polynomial_scalar(first(right.arguments), names, guards)
            push!(guards, "(< 0.0 $rhs)")
            if _polynomial_invalid_log_base(base) || _polynomial_invalid_log_base(right_base)
                push!(guards, "false")
                return "true"
            end
            return _polynomial_compare_log_arguments(operator, lhs, base, rhs, right_base)
        end
        threshold = _polynomial_affine_constant(right)
        threshold === nothing && return nothing
        if _polynomial_invalid_log_base(base)
            push!(guards, "false")
            return "true"
        end
        return _polynomial_log_threshold(operator, lhs, base, threshold)
    end
    threshold = paired ? nothing : _polynomial_affine_constant(right)
    range_order = _polynomial_transcendental_range_order(function_name, threshold)
    paired || threshold == anchor || range_order !== nothing || return nothing
    lhs = _polynomial_scalar(only(left.arguments), names, guards)
    if range_order !== nothing
        function_name === :acos && push!(guards, _polynomial_unit_interval(lhs))
        satisfied = range_order === :above ? operator in (:gt, :ge, :ne) : operator in (:lt, :le, :ne)
        return string(satisfied)
    end
    argument_at_anchor = function_name in (:ln, :acos) ? "1.0" : "0.0"
    rhs = paired ? _polynomial_scalar(only(right.arguments), names, guards) : argument_at_anchor
    if function_name === :ln
        push!(guards, "(< 0.0 $lhs)")
        paired && push!(guards, "(< 0.0 $rhs)")
    elseif function_name in (:asin, :acos)
        push!(guards, _polynomial_unit_interval(lhs))
        paired && push!(guards, _polynomial_unit_interval(rhs))
        function_name === :acos && (operator = _polynomial_reverse_comparison(operator))
    elseif function_name === :cosh
        # cosh is strictly increasing in the absolute value of its argument.
        lhs, rhs = _polynomial_power(lhs, 2), _polynomial_power(rhs, 2)
    end
    return _polynomial_compare(operator, (lhs, rhs))
end

function _polynomial_predicate(expression, names, guards)
    guards.check_time()
    if expression isa String && names isa _RealSlots
        _require_binary_domain(names.integer_domains, expression)
        return "(= $(names[expression]) 1.0)"
    end
    expression isa _RealCall || throw(ArgumentError("expected a Boolean XCSP3 real expression"))
    (; operator, arguments) = expression
    n = length(arguments)
    if operator === :if && n == 3
        return _polynomial_if(_polynomial_predicate, arguments, names, guards)
    end
    if operator in keys(_REAL_OPPOSITE) && (operator === :eq ? n >= 2 : n == 2)
        if n == 2
            for (term, target, comparison) in (
                    (first(arguments), last(arguments), operator),
                    (last(arguments), first(arguments), _polynomial_reverse_comparison(operator)))
                term isa _RealCall && length(term.arguments) == 2 || continue
                if term.operator === :sub && _polynomial_affine_constant(target) == 0
                    reduced = _polynomial_hyperbolic_square_difference(term.arguments, names, guards)
                    reduced === nothing || return _polynomial_compare(comparison, (reduced, "0.0"))
                    return _polynomial_predicate(_RealCall(comparison, term.arguments), names, guards)
                elseif term.operator === :fdiv
                    denominator = last(term.arguments)
                    if _polynomial_monotone_call(denominator) &&
                            denominator.operator in (:exp, :cosh) && _polynomial_affine_constant(target) == 1
                        return _polynomial_predicate(_RealCall(comparison, term.arguments), names, guards)
                    end
                end
            end
            power_order = _polynomial_shared_positive_power_base(operator, arguments, names, guards)
            power_order === nothing || return power_order
            exponent_order = _polynomial_shared_power_exponent(operator, arguments, names, guards)
            exponent_order === nothing || return exponent_order
            same_base_order = _polynomial_shared_log_base(operator, arguments, names, guards)
            same_base_order === nothing || return same_base_order
            related_base_order = _polynomial_related_log_bases(operator, arguments, names, guards)
            related_base_order === nothing || return related_base_order
            constant_order = _polynomial_named_constant_order(operator, arguments)
            constant_order === nothing || return constant_order
            rooted = _polynomial_root_comparison(operator, arguments, names, guards)
            rooted === nothing || return rooted
            logarithmic = _polynomial_log_sum_comparison(operator, arguments, names, guards)
            logarithmic === nothing || return logarithmic
            monotone = _polynomial_monotone_comparison(operator, arguments, names, guards)
            monotone === nothing || return monotone
            trig = _polynomial_trig_comparison(operator, arguments, names, guards)
            trig === nothing || return trig
        elseif any(arg -> _polynomial_root_call(arg) || _polynomial_monotone_call(arg) ||
                _polynomial_monotone_sum(arg) ||
                _polynomial_trig_call(arg) || (_polynomial_binary_power(arg) &&
                    isnothing(_polynomial_affine_constant(last(arg.arguments)))), arguments)
            # Compare to a common operand while retaining the domains of
            # all participating functions.
            anchor_index = any(_polynomial_monotone_sum, arguments) ?
                something(findfirst(arg -> arg isa _RealNumber, arguments), 1) : 1
            anchor = arguments[anchor_index]
            equalities = map(filter(!=(anchor_index), eachindex(arguments))) do index
                _polynomial_predicate(_RealCall(:eq, [anchor, arguments[index]]), names, guards)
            end
            return _polynomial_connective("and", equalities)
        end
        return _polynomial_compare(operator, [_polynomial_scalar(argument, names, guards) for argument in arguments])
    end
    if (operator === :not && n == 1) || (operator === :imp && n == 2) ||
        (operator in (:and, :or, :xor, :iff) && n >= 2)
        symbol = operator === :imp ? "=>" : operator === :iff ? "=" : String(operator)
        return _polynomial_application(symbol, [_polynomial_predicate(argument, names, guards) for argument in arguments])
    end
    throw(ArgumentError("unsupported XCSP3 polynomial real predicate $operator"))
end


function _polynomial_weighted_products(terms)
    variables, weights = terms
    return map(variables, weights) do variable, weight
        coefficient = _is_scalar_reference(weight) ? weight : _exact_real(weight)
        _RealCall(:mul, [variable, coefficient])
    end
end

function _polynomial_list_terms(list::AbstractString, coefficients, layouts)
    if occursin('(', list)
        operands = _parse_real_expression.(_sum_tokens(list, layouts))
        isnothing(coefficients) && return operands
        weights = _expanded_tokens(coefficients, layouts; limit=length(operands))
        length(weights) == length(operands) ||
            throw(DimensionMismatch("real weighted terms need one coefficient per operand"))
        return _polynomial_weighted_products((operands, weights))
    end
    terms = _real_variable_weighted_terms(list, coefficients, layouts)
    return isnothing(terms) ? nothing : _polynomial_weighted_products(terms)
end

function _polynomial_sum_predicate(terms, operator, target, slots, guards, references)
    expression = length(terms) == 1 ? only(terms) : _RealCall(:add, terms)
    if operator in (:in, :notin)
        intervals = _real_intervals(target)
        length(intervals) == 1 || throw(ArgumentError("a real sum condition needs one interval"))
        isnothing(references) || _polynomial_references!(references, expression)
        value = _polynomial_scalar(expression, slots, guards)
        predicate = _polynomial_interval(value, only(intervals))
        return operator === :in ? predicate : "(not $predicate)"
    end
    predicate = _RealCall(operator, [expression, _parse_real_expression(target)])
    isnothing(references) || _polynomial_references!(references, predicate)
    return _polynomial_predicate(predicate, slots, guards)
end

function _polynomial_real_counting(element, semantic, slots, guards, layouts, references)
    children = element.children
    tracked_values = semantic === :count
    tags = tracked_values ? (["list", "values", "condition"],) :
        (["list", "condition"], ["list", "except", "condition"])
    all(name -> name in ("id", "class"), keys(element.attributes)) &&
        isempty(element.text) && [child.tag for child in children] in tags &&
        all(child -> isempty(child.children) && isempty(child.attributes), children) ||
        throw(ArgumentError("unsupported XCSP3 real $(element.tag) structure"))
    list = _parsed_scalar_list(first(children).text, layouts)
    list === nothing && throw(ArgumentError("XCSP3 real $(element.tag) requires named operands"))
    !isempty(list) || throw(ArgumentError("XCSP3 real $(element.tag) requires named operands"))
    condition = _counting_condition(last(children).text)
    target = condition.target
    condition.operator in _RELATIONAL_OPERATORS && target isa Union{AbstractString,Integer} ||
        throw(ArgumentError("XCSP3 real $(element.tag) requires a scalar comparison"))
    function scalar(value::AbstractString)
        isnothing(references) || push!(references, value)
        return _polynomial_scalar(String(value), slots, guards)
    end
    scalar(value::Integer) = _polynomial_numeral(value)
    if target isa AbstractString && !haskey(slots.integer_domains, target)
        throw(ArgumentError("XCSP3 real $(element.tag) requires an integer count variable"))
    end
    threshold = scalar(target)
    count = if tracked_values
        values = unique(_counting_atom.(_counting_tokens(children[2].text, layouts)))
        isempty(values) && throw(ArgumentError("XCSP3 real count requires tracked values"))
        widemul(length(list), length(values)) <= guards.limit || guards.on_limit(:row_limit)
        _smt_integer_count(map(scalar, list), map(scalar, values), guards.check_time)
    elseif length(children) == 3
        excluded = unique(_exact_real.(_tokens(children[2].text)))
        isempty(excluded) && throw(ArgumentError("XCSP3 real nValues requires a nonempty exception list"))
        names = unique(list)
        operands = big(length(names))
        comparisons = operands * (operands - 1) ÷ 2 + operands * length(excluded)
        comparisons <= guards.limit || guards.on_limit(:row_limit)
        _smt_integer_nvalues(scalar.(names), _polynomial_numeral.(excluded), false, guards.check_time)
    else
        _polynomial_nvalues(scalar.(unique(list)), guards.limit, guards.on_limit)
    end
    return _polynomial_compare(condition.operator, (count, threshold))
end

function _polynomial_real_cardinality_matrix(element, slots, guards, layouts, references)
    all(name -> name in ("id", "class"), keys(element.attributes)) &&
        isempty(element.text) && all(child -> isempty(child.children) && isempty(child.attributes), element.children) ||
        throw(ArgumentError("unsupported XCSP3 real cardinality matrix structure"))
    matrix_node, values_node, rows_node, columns_node = element.children
    matrix = _connection_matrix(matrix_node.text, layouts)
    values = _exact_real.(_tokens(values_node.text))
    rows = _connection_matrix(rows_node.text, layouts, _cardinality_occurrence)
    columns = _connection_matrix(columns_node.text, layouts, _cardinality_occurrence)
    arguments = (; matrix, values, rows, columns)
    _validate_cardinality_matrix(arguments; valid_value=value -> value isa _RealNumber)
    all(line -> all(value -> !(value isa AbstractString) || haskey(slots.integer_domains, value), line),
        Iterators.flatten((rows, columns))) ||
        throw(ArgumentError("XCSP3 real cardinality matrix requires integer occurrence counts"))
    2 * big(length(matrix)) * length(first(matrix)) * length(values) <= guards.limit || guards.on_limit(:row_limit)
    function scalar(value::AbstractString)
        name = String(value)
        isnothing(references) || push!(references, name)
        return _polynomial_scalar(name, slots, guards)
    end
    scalar(value::Real) = _polynomial_numeral(value)
    return _smt_integer_counting(:cardinality, arguments, scalar, guards.check_time)
end

function _polynomial_real_cardinality(element, slots, guards, layouts, references)
    children = element.children
    if [child.tag for child in children] == ["matrix", "values", "rowOccurs", "colOccurs"]
        return _polynomial_real_cardinality_matrix(element, slots, guards, layouts, references)
    end
    all(name -> name in ("id", "class"), keys(element.attributes)) &&
        isempty(element.text) && [child.tag for child in children] == ["list", "values", "occurs"] &&
        all(child -> isempty(child.children), children) ||
        throw(ArgumentError("XCSP3 real cardinality requires a scalar list, values and occurrences"))
    list_node, values_node, occurs_node = children
    isempty(list_node.attributes) && isempty(occurs_node.attributes) &&
        all(==("closed"), keys(values_node.attributes)) ||
        throw(ArgumentError("unsupported XCSP3 real cardinality attributes"))
    list = _parsed_scalar_list(list_node.text, layouts)
    list === nothing && throw(ArgumentError("XCSP3 real cardinality requires named operands"))
    !isempty(list) || throw(ArgumentError("XCSP3 real cardinality requires named operands"))
    values = _counting_atom.(_counting_tokens(values_node.text, layouts))
    isempty(values) && throw(ArgumentError("XCSP3 real cardinality requires tracked values"))
    occurs = _cardinality_occurrence.(_expanded_tokens(occurs_node.text, layouts; limit=length(values)))
    length(occurs) == length(values) ||
        throw(DimensionMismatch("cardinality requires one occurrence for each tracked value"))
    all(occurrence -> _is_counting_interval(occurrence) || occurrence isa Integer ||
        occurrence isa AbstractString && haskey(slots.integer_domains, occurrence), occurs) ||
        throw(ArgumentError("XCSP3 real cardinality requires integer occurrence counts"))
    closed = parse(Bool, get(values_node.attributes, "closed", "false"))
    comparisons = (closed ? 2 : 1) * widemul(length(list), length(values))
    comparisons <= guards.limit || guards.on_limit(:row_limit)
    function scalar(value::AbstractString)
        isnothing(references) || push!(references, value)
        return _polynomial_scalar(String(value), slots, guards)
    end
    scalar(value::Integer) = _polynomial_numeral(value)
    return _smt_integer_cardinality(scalar.(list), (; values, occurs, closed), scalar, guards.check_time)
end

function _polynomial_real_precedence(element, slots, guards, layouts, references)
    children = element.children
    all(name -> name in ("id", "class"), keys(element.attributes)) &&
        isempty(element.text) && [child.tag for child in children] == ["list", "values"] &&
        all(child -> isempty(child.children), children) ||
        throw(ArgumentError("XCSP3 real precedence requires a scalar list and explicit rational values"))
    list_node, values_node = children
    isempty(list_node.attributes) && all(==("covered"), keys(values_node.attributes)) ||
        throw(ArgumentError("unsupported XCSP3 real precedence attributes"))
    list = _parsed_scalar_list(list_node.text, layouts)
    list === nothing && throw(ArgumentError("XCSP3 real precedence requires at least two named operands"))
    length(list) >= 2 || throw(ArgumentError("XCSP3 real precedence requires at least two named operands"))
    values = _exact_real.(_tokens(values_node.text))
    length(values) >= 2 && allunique(values) ||
        throw(ArgumentError("XCSP3 real precedence requires at least two distinct rational values"))
    covered = parse(Bool, get(values_node.attributes, "covered", "false"))
    widemul(length(list), length(values)) <= guards.limit || guards.on_limit(:row_limit)
    function scalar(value)
        isnothing(references) || push!(references, value)
        return _polynomial_scalar(value, slots, guards)
    end
    return _smt_integer_precedence((; list, values, covered), scalar, slots.integer_domains, guards.check_time;
        numeral=_polynomial_numeral)
end

function _polynomial_real_hybrid_table(element, slots, guards, layouts, references)
    root = EzXML.root(_parse_xml(_element_xml(element)))
    arguments = _parse_extension_table(root, layouts, element.attributes)
    hasproperty(arguments, :hybrid) || throw(ArgumentError("unsupported XCSP3 real hybrid extension"))
    _validate_extension_table(arguments)
    width = length(arguments.list)
    terms = widemul(length(arguments.entries), width)
    for row in arguments.entries, cell in row
        guards.check_time()
        if cell isa _HybridMembership && cell.set isa AbstractVector
            terms += length(cell.set)
        end
        terms <= guards.limit || guards.on_limit(:row_limit)
    end
    function scalar(name)
        isnothing(references) || push!(references, name)
        return _polynomial_scalar(name, slots, guards)
    end
    return _smt_integer_table(arguments, scalar)
end

function _polynomial_real_grammar(element, slots, guards, layouts, references)
    all(name -> name in ("id", "class"), keys(element.attributes)) ||
        throw(ArgumentError("unsupported XCSP3 real grammar attributes"))
    symbol_type = Union{String,_RealNumber}
    word_type = Vector{symbol_type}
    parse_word(text) = symbol_type[_is_language_state(token) ? String(token) : _exact_real(token)
        for token in split(text)]
    arguments = _parse_grammar(EzXML.root(_parse_xml(_element_xml(element))), layouts; parse_word, word_type)
    hasproperty(arguments, :rules) || throw(ArgumentError("unsupported XCSP3 real grammar structure"))
    all(rule -> length(first(rule)) == 1, arguments.rules) ||
        throw(ArgumentError("XCSP3 real grammar requires context-free productions"))
    symbols = sum(rule -> big(1) + length(last(rule)), arguments.rules; init=big(0))
    width = big(length(arguments.list))
    symbols * (symbols + width^3) <= guards.limit || guards.on_limit(:row_limit)
    prepared = _prepare_grammar(arguments; valid_terminal=value -> value isa _RealNumber, word_type)
    function scalar(name)
        isnothing(references) || push!(references, name)
        return _polynomial_scalar(name, slots, guards)
    end
    return _smt_integer_grammar((; arguments..., prepared), scalar, guards.check_time;
        terminal_type=_RealNumber, numeral=_polynomial_numeral)
end

function _polynomial_real_language(element, semantic, slots, guards, layouts, references)
    root = EzXML.root(_parse_xml(_element_xml(element)))
    parse_transitions(text) = _language_transitions(text, Tuple{String,_RealNumber,String}, _exact_real)
    arguments = _parse_language_constraint(root, semantic, layouts, element.attributes; parse_transitions)
    hasproperty(arguments, :list) || throw(ArgumentError("unsupported XCSP3 real $(element.tag) structure"))
    _validate_language_constraint(semantic, arguments; valid_label=value -> value isa _RealNumber)
    widemul(length(arguments.list), length(arguments.transitions)) <= guards.limit || guards.on_limit(:row_limit)
    start = semantic === :regular ? arguments.start : arguments.root
    accepting = semantic === :regular ? Set(arguments.final) : Set([arguments.terminal])
    prepared = (; variables=arguments.list, outgoing=_language_transition_index(_RealNumber, arguments.transitions),
        start, accepting)
    function scalar(name)
        isnothing(references) || push!(references, name)
        return _polynomial_scalar(name, slots, guards)
    end
    return _smt_integer_language(prepared, scalar, guards.check_time; numeral=_polynomial_numeral)
end

function _polynomial_real_list_distance(element, slots, guards, layouts, references)
    children = element.children
    all(name -> name in ("id", "class"), keys(element.attributes)) &&
        isempty(element.text) && length(children) >= 3 && last(children).tag == "condition" &&
        all(child -> isempty(child.children) && isempty(child.attributes), children) &&
        all(child -> child.tag == "list", @view(children[1:end-1])) ||
        throw(ArgumentError("XCSP3 real allDistant requires scalar lists and a condition"))
    collections = map(@view children[1:end-1]) do child
        coordinates = _parsed_scalar_list(child.text, layouts)
        coordinates === nothing && throw(ArgumentError("XCSP3 real allDistant requires named coordinates"))
        return coordinates
    end
    _validate_integer_collections(:list, collections, nothing)
    condition = _counting_condition(last(children).text)
    condition.operator in _RELATIONAL_OPERATORS ||
        throw(ArgumentError("XCSP3 real allDistant lists require a scalar comparison"))
    target = condition.target
    target isa Integer || haskey(slots.integer_domains, target) ||
        throw(ArgumentError("XCSP3 real allDistant lists require an integer mismatch threshold"))
    rows = length(collections)
    big(length(first(collections))) * rows * (rows - 1) ÷ 2 <= guards.limit || guards.on_limit(:row_limit)
    function scalar(value::AbstractString)
        name = String(value)
        isnothing(references) || push!(references, name)
        return _polynomial_scalar(name, slots, guards)
    end
    scalar(value::Integer) = _polynomial_numeral(value)
    return _smt_integer_lifted_comparison(:all_distant, (; kind=:list, collections, condition),
        scalar, guards.check_time)
end

function _polynomial_real_stretch(element, slots, guards, layouts, references)
    children = element.children
    all(name -> name in ("id", "class"), keys(element.attributes)) &&
        isempty(element.text) && [child.tag for child in children] in
            (["list", "values", "widths"], ["list", "values", "widths", "patterns"]) &&
        all(child -> isempty(child.children) && isempty(child.attributes), children) ||
        throw(ArgumentError("XCSP3 real stretch requires a named list, values, widths and optional patterns"))
    list = _parsed_scalar_list(first(children).text, layouts)
    list === nothing && throw(ArgumentError("XCSP3 real stretch requires at least two named operands"))
    length(list) >= 2 || throw(ArgumentError("XCSP3 real stretch requires at least two named operands"))
    values = _exact_real.(_tokens(children[2].text))
    !isempty(values) && allunique(values) ||
        throw(ArgumentError("XCSP3 real stretch requires distinct values"))
    widths = _counting_interval.(_tokens(children[3].text))
    length(widths) == length(values) || throw(DimensionMismatch("stretch values and widths differ"))
    all(_is_counting_interval, widths) ||
        throw(ArgumentError("stretch widths must be ordered integer intervals"))
    patterns = if length(children) == 4
        rows = _table_rows(_exact_real, _RealNumber, last(children).text)
        !isempty(rows) && all(row -> length(row) == 2, rows) ||
            throw(ArgumentError("XCSP3 real stretch patterns require a nonempty list of value pairs"))
        rows
    end
    comparisons = length(list) * (big(length(values)) + (isnothing(patterns) ? 0 : length(patterns)))
    comparisons <= guards.limit || guards.on_limit(:row_limit)
    function scalar(name)
        isnothing(references) || push!(references, name)
        return _polynomial_scalar(name, slots, guards)
    end
    return _smt_integer_stretch((; list, values, widths, patterns), scalar, guards.check_time;
        numeral=_polynomial_numeral)
end

function _polynomial_real_sum_costs(element, slots, guards, layouts, references)
    all(name -> name in ("id", "class", "defaultCost"), keys(element.attributes)) ||
        throw(ArgumentError("unsupported XCSP3 real sumCosts attributes"))
    arguments = _parse_sum_costs(EzXML.root(_parse_xml(_element_xml(element))), layouts, copy(element.attributes))
    hasproperty(arguments, :form) && arguments.form in (:values, :literals) ||
        throw(ArgumentError("XCSP3 real sumCosts requires explicit value or literal cost groups"))
    _validate_sum_costs(arguments)
    index = _sum_cost_index(arguments)
    count = length(arguments.list)
    shared = length(get(index, "*", ()))
    terms = sum(name -> big(shared) + length(get(index, name, ())) + 1, arguments.list)
    arguments.distinct && (terms += big(count) * (count - 1) ÷ 2)
    terms <= guards.limit || guards.on_limit(:row_limit)
    function scalar(value::AbstractString)
        name = String(value)
        isnothing(references) || push!(references, name)
        return _polynomial_scalar(name, slots, guards)
    end
    scalar(value::Integer) = _polynomial_numeral(value)
    scalar(value::ExpressionLiteral) = scalar(value.value)
    return _smt_integer_sum_costs((; arguments..., index), scalar, slots.integer_domains, guards.check_time)
end

function _real_flow_capacities(text)
    occursin(r"[\[\]]", text) && return _real_intervals(text; ordered=false)
    return map(_tokens(text)) do token
        bounds = split(token, ".."; limit=2)
        length(bounds) == 2 || throw(ArgumentError("XCSP3 real flow expects an interval for each capacity"))
        lo, hi = bounds
        lower = lo == "-infinity" ? nothing : _exact_real(lo)
        upper = hi == "+infinity" ? nothing : _exact_real(hi)
        isnothing(lower) || isnothing(upper) || lower <= upper ||
            throw(ArgumentError("inverted XCSP3 real flow capacity"))
        return _RealInterval(lower, upper, isnothing(lower), isnothing(upper))
    end
end

function _polynomial_real_flow(element, slots, guards, layouts, references)
    all(name -> name in ("id", "class"), keys(element.attributes)) ||
        throw(ArgumentError("unsupported XCSP3 real flow attributes"))
    arguments = _parse_flow(EzXML.root(_parse_xml(_element_xml(element))), layouts;
        parse_capacities=_real_flow_capacities)
    hasproperty(arguments, :list) || throw(ArgumentError("unsupported XCSP3 real flow structure"))
    _validate_flow(arguments; valid_capacity=capacity -> capacity isa _RealInterval)
    length(arguments.list) + length(arguments.balance) <= guards.limit || guards.on_limit(:row_limit)
    function scalar(value::AbstractString)
        name = String(value)
        isnothing(references) || push!(references, name)
        return _polynomial_scalar(name, slots, guards)
    end
    scalar(value::Integer) = _polynomial_numeral(value)
    scalar(value::ExpressionLiteral) = scalar(value.value)
    return _smt_integer_flow(arguments, scalar, Ref(false), guards.check_time;
        capacity_predicate=_polynomial_interval)
end

function _polynomial_real_permutation(element, slots, guards, layouts, references)
    children = element.children
    all(name -> name in ("id", "class"), keys(element.attributes)) &&
        isempty(element.text) && [child.tag for child in children] in
            (["list", "list"], ["list", "list", "mapping"]) &&
        all(child -> isempty(child.children), children) ||
        throw(ArgumentError("XCSP3 real permutation requires two named lists and optional mapping"))
    left, right = children[1:2]
    has_mapping = length(children) == 3
    isempty(left.attributes) && all(name -> name in ("startIndex", "restriction"), keys(right.attributes)) &&
        (!has_mapping || isempty(last(children).attributes)) ||
        throw(ArgumentError("unsupported XCSP3 real permutation attributes"))
    has_mapping || !haskey(right.attributes, "startIndex") ||
        throw(ArgumentError("permutation startIndex requires a mapping"))
    first_list = _parsed_scalar_list(left.text, layouts)
    second_list = _parsed_scalar_list(right.text, layouts)
    first_list === nothing && throw(ArgumentError("XCSP3 real permutation requires named operands"))
    second_list === nothing && throw(ArgumentError("XCSP3 real permutation requires named operands"))
    mapping = has_mapping ? _parsed_scalar_list(last(children).text, layouts) : nothing
    !has_mapping || !isnothing(mapping) && all(name -> haskey(slots.integer_domains, name), mapping) ||
        throw(ArgumentError("XCSP3 real permutation requires integer mapping variables"))
    start_index = _parse_integer_literal(get(right.attributes, "startIndex", "0"))
    restriction = get(right.attributes, "restriction", "")
    restriction in ("", "increasing") || throw(ArgumentError("unsupported XCSP3 real permutation restriction"))
    increasing = restriction == "increasing"
    arguments = (; first_list, second_list, mapping, start_index, increasing)
    _validate_permutation(arguments)
    count = length(first_list)
    (has_mapping ? 1 : 2) * widemul(count, count) <= guards.limit || guards.on_limit(:row_limit)
    function scalar(name)
        isnothing(references) || push!(references, name)
        return _polynomial_scalar(name, slots, guards)
    end
    return _smt_integer_permutation(arguments, scalar, guards.check_time)
end

function _polynomial_real_dispersion(element, semantic, slots, guards, layouts, references)
    children = element.children
    balance = semantic === :balance
    optional = balance ? "values" : "total"
    all(name -> name in ("id", "class"), keys(element.attributes)) &&
        isempty(element.text) && [child.tag for child in children] in
            (["list", "condition"], ["list", optional, "condition"]) &&
        all(child -> isempty(child.children) && isempty(child.attributes), children) ||
        throw(ArgumentError("XCSP3 real $(element.tag) requires a scalar list and a condition"))
    list = _parsed_scalar_list(first(children).text, layouts)
    list === nothing && throw(ArgumentError("XCSP3 real $(element.tag) requires at least two named operands"))
    length(list) >= 2 || throw(ArgumentError("XCSP3 real $(element.tag) requires at least two named operands"))
    condition = _counting_condition(last(children).text)
    condition.operator in _RELATIONAL_OPERATORS ||
        throw(ArgumentError("XCSP3 real $(element.tag) requires a scalar comparison"))
    function scalar(value::AbstractString)
        name = String(value)
        isnothing(references) || push!(references, name)
        return _polynomial_scalar(name, slots, guards)
    end
    scalar(value::Integer) = _polynomial_numeral(value)
    count = length(list)
    supplied = length(children) == 3 ? strip(children[2].text) : nothing
    if balance
        target = condition.target
        target isa Integer || haskey(slots.integer_domains, target) ||
            throw(ArgumentError("XCSP3 real balance requires an integer frequency threshold"))
        values = isnothing(supplied) ? nothing : _parse_integer_literal.(_tokens(supplied))
        isnothing(values) || !isempty(values) ||
            throw(ArgumentError("XCSP3 real balance requires a nonempty explicit value list"))
        terms = big(count) * (count + (isnothing(values) ? 0 : length(values)))
        terms <= guards.limit || guards.on_limit(:row_limit)
        return _smt_integer_balance((; values, condition), scalar.(list), scalar, guards.check_time)
    end
    total = supplied
    isnothing(total) || _is_scalar_reference(total) ||
        throw(ArgumentError("XCSP3 real $(element.tag) requires a named total"))
    terms = semantic === :spread ? widemul(count, count - 1) ÷ 2 : count
    terms <= guards.limit || guards.on_limit(:row_limit)
    return _smt_integer_dispersion(semantic, (; list, total, condition), scalar, Ref(false), guards.check_time)
end

function _polynomial_real_cumulative(element, slots, guards, layouts, references)
    children = element.children
    tags = [child.tag for child in children]
    has_ends = "ends" in tags
    indexed = !isempty(tags) && last(tags) == "conditions"
    expected = has_ends ? ["origins", "lengths", "ends", "heights"] : ["origins", "lengths", "heights"]
    append!(expected, indexed ? ["machines", "conditions"] : ["condition"])
    all(name -> name in ("id", "class"), keys(element.attributes)) &&
        isempty(element.text) && tags == expected && all(child -> isempty(child.children), children) &&
        all(child -> isempty(child.attributes), @view(children[1:end-1])) &&
        all(name -> indexed && name == "startIndex", keys(last(children).attributes)) ||
        throw(ArgumentError("XCSP3 real cumulative requires scalar tasks and resource conditions"))
    origins = _parsed_scalar_list(first(children).text, layouts)
    origins === nothing && throw(ArgumentError("XCSP3 real cumulative requires at least two named origins"))
    length(origins) >= 2 || throw(ArgumentError("XCSP3 real cumulative requires at least two named origins"))
    count = length(origins)
    lengths = _counting_atom.(_expanded_tokens(children[2].text, layouts; limit=count))
    heights = _counting_atom.(_expanded_tokens(children[has_ends ? 4 : 3].text, layouts; limit=count))
    length(lengths) == length(heights) == count ||
        throw(DimensionMismatch("XCSP3 real cumulative task arrays differ"))
    condition_node = last(children)
    conditions = if indexed
        _counting_condition.(_top_level_tokens(replace(condition_node.text, r"\)\s*\(" => ") (")))
    else
        [_counting_condition(condition_node.text)]
    end
    all(condition -> condition.operator in _RELATIONAL_OPERATORS, conditions) ||
        throw(ArgumentError("XCSP3 real cumulative requires a scalar comparison"))
    2 * big(count)^2 * length(conditions) <= guards.limit || guards.on_limit(:row_limit)
    function scalar(value::AbstractString)
        isnothing(references) || push!(references, value)
        return _polynomial_scalar(String(value), slots, guards)
    end
    scalar(value::Integer) = _polynomial_numeral(value)
    # Loads are constant between events over real time as well as integer time.
    # One concrete argument shape per branch keeps the callee field types precise.
    if indexed
        length(conditions) >= 2 || throw(ArgumentError("XCSP3 real cumulative requires at least two indexed resources"))
        machines = _parsed_scalar_list(children[end - 1].text, layouts)
        isnothing(machines) &&
            throw(ArgumentError("XCSP3 real cumulative requires one integer machine variable per task"))
        length(machines) == count &&
            all(name -> haskey(slots.integer_domains, name), machines) ||
            throw(ArgumentError("XCSP3 real cumulative requires one integer machine variable per task"))
        start_index = _parse_integer_literal(get(condition_node.attributes, "startIndex", "0"))
        if has_ends
            ends = _parsed_scalar_list(children[3].text, layouts)
            isnothing(ends) &&
                throw(DimensionMismatch("XCSP3 real cumulative requires one named end per task"))
            length(ends) == count ||
                throw(DimensionMismatch("XCSP3 real cumulative requires one named end per task"))
            return _smt_integer_cumulative((; origins, lengths, heights, machines, conditions, start_index, ends),
                scalar, guards.check_time)
        end
        return _smt_integer_cumulative((; origins, lengths, heights, machines, conditions, start_index),
            scalar, guards.check_time)
    end
    condition = only(conditions)
    if has_ends
        ends = _parsed_scalar_list(children[3].text, layouts)
        isnothing(ends) &&
            throw(DimensionMismatch("XCSP3 real cumulative requires one named end per task"))
        length(ends) == count ||
            throw(DimensionMismatch("XCSP3 real cumulative requires one named end per task"))
        return _smt_integer_cumulative((; origins, lengths, heights, condition, ends),
            scalar, guards.check_time)
    end
    return _smt_integer_cumulative((; origins, lengths, heights, condition), scalar, guards.check_time)
end

function _polynomial_packing_scalar(value, slots, guards, references)
    value isa Integer && return _polynomial_numeral(value)
    value isa AbstractString ||
        throw(ArgumentError("XCSP3 real packing requires scalar references or rational literals"))
    if _is_scalar_reference(value)
        isnothing(references) || push!(references, value)
        return _polynomial_scalar(String(value), slots, guards)
    end
    return _polynomial_numeral(_exact_real(value))
end

function _polynomial_real_bin_packing(element, slots, guards, layouts, references)
    children = element.children
    tags = [child.tag for child in children]
    all(name -> name in ("id", "class"), keys(element.attributes)) &&
        isempty(element.text) && length(tags) == 3 && tags[1:2] == ["list", "sizes"] &&
        last(tags) in ("condition", "conditions", "limits", "loads") &&
        all(child -> isempty(child.children), children) && all(child -> isempty(child.attributes), children[1:2]) &&
        all(name -> last(tags) == "conditions" && name == "startIndex", keys(last(children).attributes)) ||
        throw(ArgumentError("XCSP3 real binPacking requires scalar bins, sizes and load conditions"))
    names = _parsed_scalar_list(first(children).text, layouts)
    names === nothing && throw(ArgumentError("XCSP3 real binPacking requires at least two integer bin variables"))
    length(names) >= 2 && all(name -> haskey(slots.integer_domains, name), names) ||
        throw(ArgumentError("XCSP3 real binPacking requires at least two integer bin variables"))
    tokens = _expanded_tokens(children[2].text, layouts; limit=length(names))
    length(tokens) == length(names) || throw(DimensionMismatch("XCSP3 real binPacking requires one size per item"))
    scalar(value) = _polynomial_packing_scalar(value, slots, guards, references)
    mode = Symbol(last(tags))
    if mode !== :condition
        node = last(children)
        conditions = if mode === :conditions
            _counting_condition.(_top_level_tokens(replace(node.text, r"\)\s*\(" => ") (")))
        else
            operator = mode === :limits ? :le : :eq
            [(; operator, target=_counting_atom(token)) for token in _counting_tokens(node.text, layouts)]
        end
        length(conditions) >= 2 || throw(DimensionMismatch("XCSP3 real binPacking requires at least two indexed bins"))
        all(condition -> condition.operator in _RELATIONAL_OPERATORS, conditions) ||
            throw(ArgumentError("XCSP3 real binPacking requires scalar comparisons"))
        start_index = _parse_integer_literal(get(node.attributes, "startIndex", "0"))
        widemul(length(names), length(conditions)) <= guards.limit || guards.on_limit(:row_limit)
        arguments = (; list=names, sizes=tokens, mode, conditions, start_index)
        return _smt_integer_bin_packing(arguments, scalar, guards.check_time; size_scalar=scalar)
    end
    condition = _counting_condition(last(children).text)
    condition.operator in _RELATIONAL_OPERATORS ||
        throw(ArgumentError("XCSP3 real binPacking requires a scalar comparison"))
    bins = scalar.(names)
    occupied = unique(bins)
    widemul(length(bins), length(occupied)) <= guards.limit || guards.on_limit(:row_limit)
    sizes = scalar.(tokens)
    target = scalar(condition.target)
    # Each candidate denotes an occupied bin because it is an assigned bin.
    rules = map(occupied) do bin
        load = _smt_integer_bin_load(bin, bins, sizes, guards.check_time)
        return _polynomial_compare(condition.operator, (load, target))
    end
    return _polynomial_connective("and", rules)
end

function _polynomial_real_knapsack(element, slots, guards, layouts, references)
    children = element.children
    all(name -> name in ("id", "class"), keys(element.attributes)) &&
        isempty(element.text) && [child.tag for child in children] == ["list", "weights", "condition", "profits", "condition"] &&
        all(child -> isempty(child.children) && isempty(child.attributes), children) ||
        throw(ArgumentError("XCSP3 real knapsack requires scalar quantities, weights and profits"))
    names = _parsed_scalar_list(first(children).text, layouts)
    names === nothing && throw(ArgumentError("XCSP3 real knapsack requires at least two integer quantity variables"))
    length(names) >= 2 && all(name -> haskey(slots.integer_domains, name), names) ||
        throw(ArgumentError("XCSP3 real knapsack requires at least two integer quantity variables"))
    count = length(names)
    2 * big(count) <= guards.limit || guards.on_limit(:row_limit)
    scalar(value) = _polynomial_packing_scalar(value, slots, guards, references)
    quantities = scalar.(names)
    rules = map(((children[2], children[3]), (children[4], children[5]))) do (coefficients_node, condition_node)
        tokens = _expanded_tokens(coefficients_node.text, layouts; limit=count)
        length(tokens) == count || throw(DimensionMismatch("XCSP3 real knapsack needs one coefficient per quantity"))
        condition = _counting_condition(condition_node.text)
        condition.operator in _RELATIONAL_OPERATORS ||
            throw(ArgumentError("XCSP3 real knapsack requires scalar comparisons"))
        terms = String[]
        sizehint!(terms, count)
        for (quantity, coefficient) in zip(quantities, tokens)
            push!(terms, "(* $quantity $(scalar(coefficient)))")
        end
        return _polynomial_compare(condition.operator, (_smt_integer_total(terms), scalar(condition.target)))
    end
    return _polynomial_connective("and", rules)
end

@testitem "XCSP3 real cumulative and knapsack keep exact certificates across argument shapes" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function cumulative(; indexed=false, ends=false)
            end_vars = ends ? "<var id=\"e\" type=\"real\">[3/2,3/2]</var><var id=\"f\" type=\"real\">[1,3]</var>" : ""
            ends_xml = ends ? "<ends>e f</ends>" : ""
            resource = indexed ? "<machines>m1 m2</machines><conditions startIndex=\"-1\">(le,cap)(le,cap)</conditions>" :
                "<condition>(le,cap)</condition>"
            machine_vars = indexed ? "<var id=\"m1\">-1</var><var id=\"m2\">-1..0</var>" : ""
            parse_instance("""
                <instance format="XCSP3" type="NCOP">
                  <variables>
                    <var id="a" type="real">[0,0]</var><var id="b" type="real">[0,2]</var>
                    <var id="d" type="real">[3/2,3/2]</var><var id="cap" type="real">[3/4,3/4]</var>
                    $end_vars$machine_vars
                  </variables>
                  <constraints>
                    <cumulative><origins>a b</origins><lengths>d 1</lengths>$ends_xml<heights>cap cap</heights>
                      $resource</cumulative>
                  </constraints>
                  <objectives><minimize>b</minimize></objectives>
                </instance>
                """)
        end
        for (indexed, ends, optimum, machine, last_end) in ((false, false, 3//2, nothing, nothing),
                (false, true, 3//2, nothing, 5//2), (true, false, 0, 0, nothing), (true, true, 0, 0, 1))
            source = cumulative(; indexed, ends)
            result = solve_polynomial_real(source; time_limit_sec=60)
            @test result.status === :optimal && result.optimality_proven
            @test result.assignment["b"] == result.objective_value == optimum
            @test get(result.assignment, "m2", nothing) == machine
            @test get(result.assignment, "f", nothing) == last_end
            @test verify_polynomial_real_solution(source, result.assignment;
                objective_value=optimum, require_optimality=true, time_limit_sec=60)
        end
        knapsack = parse_instance("""
            <instance format="XCSP3" type="NCOP">
              <variables>
                <var id="x">0..1</var><var id="y">0..2</var><var id="w" type="real">[3/4,3/4]</var>
                <var id="cap" type="real">[1,1]</var><var id="p" type="real">[0,2]</var>
              </variables>
              <constraints>
                <knapsack><list>x y</list><weights>w 1/2</weights><condition>(le,cap)</condition>
                  <profits>5/4 1/2</profits><condition>(eq,p)</condition></knapsack>
              </constraints>
              <objectives><maximize>p</maximize></objectives>
            </instance>
            """)
        proof = solve_polynomial_real(knapsack; time_limit_sec=60)
        @test proof.status === :optimal && proof.optimality_proven
        @test proof.assignment == Dict("x" => 1, "y" => 0, "w" => 3//4, "cap" => 1, "p" => 5//4)
        @test proof.objective_value == proof.objective_bound == 5//4
        @test verify_polynomial_real_solution(knapsack, proof.assignment;
            objective_value=5//4, require_optimality=true, time_limit_sec=60)
    end
end

function _polynomial_real_collection_equality(kind, lists, exception, slots, guards, layouts, references)
    collections = map(lists) do child
        names = _parsed_scalar_list(child.text, layouts)
        names === nothing && throw(ArgumentError("XCSP3 real allEqual requires named collection entries"))
        return names
    end
    width = _validate_comparison_rows(collections, _is_scalar_reference)
    except = isnothing(exception) ? nothing : _parse_collection_exceptions(exception.text, kind, _exact_real)
    isnothing(except) || all(row -> length(row) == width, except) ||
        throw(DimensionMismatch("XCSP3 real allEqual exception must match collection width"))
    count = length(collections)
    excluded = isnothing(except) ? 0 : length(except)
    pairs = big(count) * (count - 1) ÷ 2
    pair_cost = kind === :mset ? 2 * big(width)^2 : big(width)
    pair_cost * pairs * (1 + 2 * big(excluded)) <= guards.limit || guards.on_limit(:row_limit)
    function scalar(value::AbstractString)
        name = String(value)
        isnothing(references) || push!(references, name)
        return _polynomial_scalar(name, slots, guards)
    end
    scalar(value::_RealNumber) = _polynomial_numeral(value)
    return _smt_integer_lifted_comparison(:all_equal, (; kind, collections, except), scalar, guards.check_time)
end

function _polynomial_real_equality(element, semantic, slots, guards, layouts, references)
    children = element.children
    all(name -> name in ("id", "class"), keys(element.attributes)) &&
        isempty(element.text) &&
        all(child -> isempty(child.children) && isempty(child.attributes), children) ||
        throw(ArgumentError("unsupported XCSP3 real $(element.tag) structure"))
    has_exceptions = !isempty(children) && last(children).tag == "except"
    lists = @view children[1:(length(children) - has_exceptions)]
    if semantic === :all_equal && length(lists) >= 2 && first(lists).tag in ("list", "mset") &&
        all(child -> child.tag == first(lists).tag, lists)
        exception = has_exceptions ? last(children) : nothing
        return _polynomial_real_collection_equality(Symbol(first(lists).tag), lists, exception,
            slots, guards, layouts, references)
    end
    if semantic === :all_different && length(lists) == 1 && only(lists).tag == "matrix"
        rows = _connection_matrix(only(lists).text, layouts)
        width = _validate_comparison_rows(rows, _is_scalar_reference)
        exceptions = has_exceptions ? unique(_parse_integer_literal.(_tokens(last(children).text))) : Int[]
        height = length(rows)
        cells = widemul(height, width)
        terms = isempty(exceptions) ? 2 * cells :
            big(cells) * (height + width - 2) ÷ 2 * (1 + 2 * big(length(exceptions)))
        terms <= guards.limit || guards.on_limit(:row_limit)
        encoded = map(rows) do row
            guards.check_time()
            isnothing(references) || union!(references, row)
            [_polynomial_scalar(name, slots, guards) for name in row]
        end
        excluded = _polynomial_numeral.(exceptions)
        distinct(values) = _smt_integer_distinct_or_equal(values, excluded, false)
        return _polynomial_connective("and", [map(distinct, encoded); map(distinct, _comparison_columns(encoded))])
    end
    !isempty(lists) && all(child -> child.tag == "list", lists) ||
        throw(ArgumentError("XCSP3 real $(element.tag) requires lists with optional integer exceptions"))
    if length(lists) > 1
        semantic === :all_different ||
            throw(ArgumentError("XCSP3 real tuple comparison requires allDifferent"))
        rows = map(lists) do child
            names = _parsed_scalar_list(child.text, layouts)
            names === nothing && throw(ArgumentError("XCSP3 real allDifferent tuples require named operands"))
            return names
        end
        width = _validate_comparison_rows(rows, _is_scalar_reference)
        exceptions = has_exceptions ? _scheduling_list(last(children).text, layouts, _parse_integer_literal) : ()
        all(row -> length(row) == width, exceptions) ||
            throw(DimensionMismatch("XCSP3 real allDifferent exceptions must match tuple width"))
        count = length(rows)
        pairs = big(count) * (count - 1) ÷ 2
        comparisons = width * pairs * (1 + 2 * big(length(exceptions)))
        comparisons <= guards.limit || guards.on_limit(:row_limit)
        values = map(rows) do row
            guards.check_time()
            isnothing(references) || union!(references, row)
            [_polynomial_scalar(name, slots, guards) for name in row]
        end
        return _smt_integer_tuple_distinct(values, [map(_polynomial_numeral, row) for row in exceptions])
    end
    operands = _parse_real_expression.(_sum_tokens(first(children).text, layouts))
    count = length(operands)
    count >= 2 || throw(ArgumentError("XCSP3 real $(element.tag) requires at least two operands"))
    exceptions = length(children) == 2 ? unique(_parse_integer_literal.(split(last(children).text))) : Int[]
    rules = isempty(exceptions) ? count : big(count) * (count - 1) ÷ 2 * (1 + 2 * big(length(exceptions)))
    rules <= guards.limit || guards.on_limit(:row_limit)
    values = map(operands) do expression
        isnothing(references) || _polynomial_references!(references, expression)
        return _polynomial_scalar(expression, slots, guards)
    end
    # SMT equality and distinctness describe the same relation over Real.
    return _smt_integer_distinct_or_equal(values, _polynomial_numeral.(exceptions), semantic === :all_equal)
end

function _polynomial_constraint(element, slots, guards, layouts, affine_slots, names, symbols, references)
    semantic = get(CORE_TAG_TO_SEMANTIC, element.tag, nothing)
    if element.tag == "realWindowCount"
        cost = CoreElement("cost", Dict{String,String}(), element.text, CoreElement[])
        condition = _weighted_cost_condition(cost, slots)
        scalar(value::AbstractString) = slots[value]
        scalar(value::Integer) = _polynomial_numeral(value)
        scalar(value::ExpressionLiteral) = scalar(value.value)
        if !isnothing(references) && condition.target isa AbstractString
            push!(references, condition.target)
        end
        failures = map(element.children) do child
            child_predicate = _polynomial_constraint(child, slots, guards, layouts, affine_slots, names, symbols, references)
            "(ite $child_predicate 0.0 1.0)"
        end
        count = isempty(failures) ? "0.0" : length(failures) == 1 ? only(failures) : _polynomial_application("+", failures)
        return _smt_integer_condition(count, condition, scalar)
    elseif semantic === :element
        predicate = _real_element_predicate(element, layouts, slots.integer_domains, guards.limit, guards.on_limit)
        isnothing(references) || _polynomial_references!(references, predicate)
        return _polynomial_predicate(predicate, slots, guards)
    elseif semantic === :all_incomparable
        predicate = _real_incomparable_predicate(element, layouts, guards.limit, guards.on_limit)
        isnothing(references) || _polynomial_references!(references, predicate)
        return _polynomial_predicate(predicate, slots, guards)
    elseif semantic === :extension
        if get(element.attributes, "type", nothing) in _HYBRID_TYPES
            return _polynomial_real_hybrid_table(element, slots, guards, layouts, references)
        end
        predicate = _real_extension_predicate(element, layouts, slots, guards.limit, guards.on_limit)
        isnothing(references) || _polynomial_references!(references, predicate)
        return _polynomial_predicate(predicate, slots, guards)
    elseif semantic === :instantiation
        predicate = _real_instantiation_predicate(element, layouts, guards.limit, guards.on_limit)
        isnothing(references) || _polynomial_references!(references, predicate)
        return _polynomial_predicate(predicate, slots, guards)
    elseif semantic in (:count, :nvalues)
        return _polynomial_real_counting(element, semantic, slots, guards, layouts, references)
    elseif semantic === :cardinality
        return _polynomial_real_cardinality(element, slots, guards, layouts, references)
    elseif semantic === :precedence
        return _polynomial_real_precedence(element, slots, guards, layouts, references)
    elseif semantic === :permutation
        return _polynomial_real_permutation(element, slots, guards, layouts, references)
    elseif semantic === :flow
        return _polynomial_real_flow(element, slots, guards, layouts, references)
    elseif semantic === :sum_costs
        return _polynomial_real_sum_costs(element, slots, guards, layouts, references)
    elseif semantic === :stretch
        return _polynomial_real_stretch(element, slots, guards, layouts, references)
    elseif semantic in (:regular, :mdd)
        return _polynomial_real_language(element, semantic, slots, guards, layouts, references)
    elseif semantic === :grammar
        return _polynomial_real_grammar(element, slots, guards, layouts, references)
    elseif semantic in _DISPERSION_CONSTRAINTS
        return _polynomial_real_dispersion(element, semantic, slots, guards, layouts, references)
    elseif semantic in (:minimum, :maximum)
        predicate = _real_extremum_predicate(element, semantic, layouts)
        isnothing(references) || _polynomial_references!(references, predicate)
        return _polynomial_predicate(predicate, slots, guards)
    elseif semantic in _ARG_EXTREMA
        predicate = _real_extremum_index_predicate(element, semantic, layouts, slots.integer_domains, guards.limit, guards.on_limit)
        isnothing(references) || _polynomial_references!(references, predicate)
        return _polynomial_predicate(predicate, slots, guards)
    elseif semantic === :ordered
        predicate = _real_ordered_predicate(element, layouts)
        isnothing(references) || _polynomial_references!(references, predicate)
        return _polynomial_predicate(predicate, slots, guards)
    elseif semantic === :all_distant
        if length(element.children) >= 3
            return _polynomial_real_list_distance(element, slots, guards, layouts, references)
        end
        predicate = _real_all_distant_predicate(element, layouts, guards.limit, guards.on_limit)
        isnothing(references) || _polynomial_references!(references, predicate)
        return _polynomial_predicate(predicate, slots, guards)
    elseif semantic === :lex
        predicate = _real_lex_predicate(element, layouts, guards.limit, guards.on_limit)
        isnothing(references) || _polynomial_references!(references, predicate)
        return _polynomial_predicate(predicate, slots, guards)
    elseif semantic === :no_overlap
        predicate = _real_no_overlap_predicate(element, layouts, guards.limit, guards.on_limit)
        isnothing(references) || _polynomial_references!(references, predicate)
        return _polynomial_predicate(predicate, slots, guards)
    elseif semantic === :cumulative
        return _polynomial_real_cumulative(element, slots, guards, layouts, references)
    elseif semantic === :bin_packing
        return _polynomial_real_bin_packing(element, slots, guards, layouts, references)
    elseif semantic === :knapsack
        return _polynomial_real_knapsack(element, slots, guards, layouts, references)
    elseif semantic in (:all_equal, :all_different)
        return _polynomial_real_equality(element, semantic, slots, guards, layouts, references)
    elseif semantic === :intension
        all(name -> name in ("id", "class"), keys(element.attributes)) &&
            all(child -> isempty(child.children) && isempty(child.attributes), element.children) ||
            throw(ArgumentError("unsupported XCSP3 real constraint structure"))
        expression = _real_intension_expression(element)
        isnothing(references) || _polynomial_references!(references, expression)
        return _polynomial_predicate(expression, slots, guards)
    elseif semantic in _LOGICAL_CONSTRAINTS
        all(name -> name in ("id", "class"), keys(element.attributes)) && isempty(element.text) &&
            _logical_arity(semantic, length(element.children)) ||
            throw(ArgumentError("invalid XCSP3 polynomial real meta-constraint $(element.tag)"))
        compile(child, context) = _polynomial_constraint(child, slots, context, layouts,
            affine_slots, names, symbols, references)
        if semantic in (:if_then, :if_then_else)
            condition = compile(first(element.children), guards)
            when_true, when_false = _polynomial_branch(guards), _polynomial_branch(guards)
            yes = compile(element.children[2], when_true)
            no = semantic === :if_then_else ? compile(element.children[3], when_false) : "true"
            if !isempty(when_true) || !isempty(when_false)
                push!(guards, _polynomial_application("ite", (condition,
                    _polynomial_connective("and", when_true.rows), _polynomial_connective("and", when_false.rows))))
            end
            return _polynomial_application("ite", (condition, yes, no))
        end
        predicates = [compile(child, guards)
            for child in element.children]
        operator = semantic === :iff ? "=" : String(semantic)
        return _polynomial_application(operator, predicates)
    elseif semantic === :sum
        all(name -> name in ("id", "class"), keys(element.attributes)) &&
            all(child -> isempty(child.children) && isempty(child.attributes), element.children) ||
            throw(ArgumentError("unsupported XCSP3 real constraint structure"))
        list, coefficients, operator, target = _real_sum_arguments(element)
        terms = _polynomial_list_terms(list, coefficients, layouts)
        isnothing(terms) || return _polynomial_sum_predicate(terms, operator, target, slots, guards, references)
    end
    branches = _real_element_rows(element, layouts, affine_slots, false, guards.limit)
    groups = map(branches) do rows
        predicates = map(rows) do row
            isnothing(references) || union!(references, (names[i] for i in keys(row.terms)))
            left = _polynomial_linear(row.terms, symbols)
            return "($(row.strict ? "<" : "<=") $left $(_polynomial_numeral(row.upper)))"
        end
        return _polynomial_connective("and", predicates)
    end
    return _polynomial_connective("or", groups)
end

function _polynomial_unary_bounds!(unary, element, layouts, slots, limit)
    if element.tag == "and"
        foreach(child -> _polynomial_unary_bounds!(unary, child, layouts, slots, limit), element.children)
    elseif element.tag == "intension"
        _polynomial_predicate_bounds!(unary, _real_intension_expression(element), slots, limit)
    elseif element.tag == "sum"
        _collect_polynomial_unary_bounds!(unary) do
            _real_element_rows(element, layouts, slots, false, limit)
        end
    end
    return nothing
end

function _polynomial_predicate_bounds!(unary, expression, slots, limit)
    if expression isa _RealCall && expression.operator === :and && length(expression.arguments) >= 2
        foreach(child -> _polynomial_predicate_bounds!(unary, child, slots, limit), expression.arguments)
    else
        _collect_polynomial_unary_bounds!(unary) do
            _real_boolean(expression, slots, false, limit)
        end
    end
    return nothing
end

function _collect_polynomial_unary_bounds!(compile, unary)
    branches = try
        compile()
    catch error
        error isa Union{_NonAffineReal,ArgumentError} || rethrow()
        return nothing
    end
    length(branches) == 1 || return nothing
    for row in only(branches)
        length(row.terms) == 1 || continue
        push!(unary[only(keys(row.terms))], row)
    end
    return nothing
end

function _polynomial_interval(expression, interval)
    endpoints = String[]
    if !isnothing(interval.lower)
        op = interval.open_lower ? "<" : "<="
        push!(endpoints, "($op $(_polynomial_numeral(interval.lower)) $expression)")
    end
    if !isnothing(interval.upper)
        op = interval.open_upper ? "<" : "<="
        push!(endpoints, "($op $expression $(_polynomial_numeral(interval.upper)))")
    end
    return _polynomial_connective("and", endpoints)
end

function _polynomial_linear(terms, symbols, constant = nothing)
    operands = ["(* $(_polynomial_numeral(coefficient)) $(symbols[index]))"
        for (index, coefficient) in sort!(collect(terms); by=first)]
    isnothing(constant) || iszero(constant) || push!(operands, _polynomial_numeral(constant))
    return isempty(operands) ? "0.0" :
        length(operands) == 1 ? only(operands) : _polynomial_application("+", operands)
end

_polynomial_conditional(expression) = expression isa _RealCall &&
    (expression.operator in (:if, :fmod) || any(_polynomial_conditional, expression.arguments))

function _polynomial_references!(references, expression)
    if expression isa String
        push!(references, expression)
    elseif expression isa _RealCall
        foreach(argument -> _polynomial_references!(references, argument), expression.arguments)
    end
    return references
end

function _polynomial_definition!(definitions, expression, slots)
    expression isa _RealCall && expression.operator === :eq && length(expression.arguments) == 2 || return
    for (name, body) in (Tuple(expression.arguments), Tuple(reverse(expression.arguments)))
        name isa String && !haskey(definitions, name) && !_polynomial_conditional(body) || continue
        (_polynomial_root_call(body) || _polynomial_monotone_call(body) ||
            _polynomial_isolate_root(:eq, body, name) !== nothing) && continue
        references = _polynomial_references!(Set{String}(), body)
        name in references && continue
        guards = _PolynomialGuards(String[], String[], typemax(Int), Dict{String,Vector{_RealInterval}}(),
            Ref(0), Returns(nothing), _real_budget_error, Set{String}())
        term = _polynomial_scalar(body, slots, guards)
        isempty(guards) || continue
        definitions[name] = (; body = term, references)
        return
    end
end

function _polynomial_ordered_definitions(definitions, slots)
    ordered = Pair{String,String}[]
    pending = sort!(collect(keys(definitions)); by = name -> slots[name])
    while !isempty(pending)
        ready = findfirst(name -> !any(dep -> dep in pending, definitions[name].references), pending)
        isnothing(ready) && break
        name = pending[ready]
        push!(ordered, slots[name] => definitions[name].body)
        deleteat!(pending, ready)
    end
    return ordered
end

function _polynomial_objective_term(expression, slots, references, model_guards)
    isnothing(references) || _polynomial_references!(references, expression)
    guards = _polynomial_branch(model_guards)
    objective = _polynomial_scalar(expression, slots, guards)
    append!(model_guards.rows, guards.rows)
    return (; objective, continuous_objective=!_polynomial_conditional(expression), objective_guards=guards.rows)
end

function _polynomial_objective_operands(source, slots, layouts, affine_slots, names, symbols, references, model_guards)
    list, coefficients = _real_objective_terms(source)
    list isa AbstractString || throw(ArgumentError("XCSP3 real specialized objective requires operands"))
    terms = _polynomial_list_terms(list, coefficients, layouts)
    if isnothing(terms)
        return map(_real_weighted_terms(list, coefficients, layouts, affine_slots)) do affine
            isnothing(references) || union!(references, (names[i] for i in keys(affine.terms)))
            objective = _polynomial_linear(affine.terms, symbols, affine.constant)
            return (; objective, continuous_objective=true, objective_guards=String[])
        end
    end
    return map(terms) do expression
        _polynomial_objective_term(expression, slots, references, model_guards)
    end
end

function _polynomial_objective(source, slots, layouts, affine_slots, names, symbols, references, model_guards, max_rows)
    _real_lex_objective(source) &&
        throw(ArgumentError("an XCSP3 specialized real lex objective must be the sole objective"))
    minimize = _objective_minimizes(source)
    specialized = _real_nonlinear_objective_type(source)
    sum_objective = source isa GenericObjective ? get(source.element.attributes, "type", nothing) == "sum" :
        source isa Union{MinimizeObjective,MaximizeObjective} && source.type === Sum
    if specialized !== nothing || sum_objective
        terms = _polynomial_objective_operands(source, slots, layouts, affine_slots, names, symbols, references, model_guards)
        operands = getproperty.(terms, :objective)
        continuous_objective = specialized !== :nvalues && all(term -> term.continuous_objective, terms)
        objective = if sum_objective
            length(operands) == 1 ? only(operands) : _polynomial_application("+", operands)
        elseif specialized === :nvalues
            _polynomial_nvalues(operands, max_rows, model_guards.on_limit)
        else
            _polynomial_extremum(specialized, operands)
        end
        objective_guards = reduce(vcat, (term.objective_guards for term in terms); init=String[])
        return (; objective, minimize, continuous_objective, objective_guards)
    end
    if source isa Union{MinimizeObjective,MaximizeObjective} && source.type === Expression
        expression = _parse_real_expression(source.expression)
        term = _polynomial_objective_term(expression, slots, references, model_guards)
        return (; term..., minimize)
    end
    affine = _real_objective(source, layouts, affine_slots)
    isnothing(references) || union!(references, (names[i] for i in keys(affine.terms)))
    objective = _polynomial_linear(affine.terms, symbols, affine.constant)
    return (; objective, minimize, continuous_objective = true, objective_guards = String[])
end

function _polynomial_integer_domain(symbol, domain, remaining, auxiliaries, check_time, on_limit)
    ranges = Tuple{BigInt,BigInt}[]
    for interval in domain
        check_time()
        lo, hi = ceil(BigInt, interval.lower), floor(BigInt, interval.upper)
        interval.open_lower && lo == interval.lower && (lo += 1)
        interval.open_upper && hi == interval.upper && (hi -= 1)
        lo <= hi && push!(ranges, (lo, hi))
    end
    count = sum(hi - lo + 1 for (lo, hi) in ranges; init=big(0))
    if count <= remaining
        points = _real_integer_points(domain, remaining; check_time, on_limit)
        return points, _polynomial_connective("or", [_polynomial_interval(symbol, p) for p in points]),
            length(points), false
    end
    width = maximum(hi - lo for (lo, hi) in ranges)
    bits = iszero(width) ? 0 : ndigits(width; base=2)
    cost = big(bits) + 2 * big(length(ranges))
    cost <= remaining || on_limit(:row_limit)
    names = ["$(symbol)_integer_bit_$i" for i in 1:bits]
    append!(auxiliaries, names)
    predicates = ["(or (= $bit 0.0) (= $bit 1.0))" for bit in names]
    terms = ["(* $(_polynomial_numeral(big(1) << (i-1))) $bit)" for (i, bit) in enumerate(names)]
    components = String[]
    normalized = _RealInterval[]
    for (lo, hi) in ranges
        check_time()
        value = _polynomial_connective("+", [_polynomial_numeral(lo); terms])
        push!(components, "(and (= $symbol $value) (<= $symbol $(_polynomial_numeral(hi))))")
        push!(normalized, _RealInterval(lo, hi, false, false))
    end
    push!(predicates, _polynomial_connective("or", components))
    return normalized, _polynomial_connective("and", predicates), Int(cost), true
end

function _polynomial_model(instance; max_variables, max_rows, references = nothing, check_time = Returns(nothing),
    on_limit = _real_budget_error)
    check_time()
    instance.type in ("NCSP", "CSP", "NCOP", "COP") && _has_real_variables(instance) ||
        throw(ArgumentError("the polynomial profile requires XCSP3 real variables"))
    optimize = instance.type in ("NCOP", "COP")
    objectives = instance.objectives
    (optimize ? !isnothing(objectives) && !isempty(objectives) : isnothing(objectives) || isempty(objectives)) ||
        throw(ArgumentError("polynomial optimization requires objectives; satisfaction has none"))
    combination = _real_objective_combination(instance)
    for limit in (max_variables, max_rows)
        _is_xcsp_integer(limit) && 0 <= limit <= typemax(Int) ||
            throw(ArgumentError("invalid XCSP3 polynomial input budget"))
    end
    layouts = _solution_array_layouts(instance)
    names, domains, integer_domains = _real_domains(instance, layouts, max_variables, max_rows;
        check_time, on_limit)
    isempty(names) && throw(ArgumentError("XCSP3 polynomial instances require real variables"))
    symbols = ["v$index" for index in eachindex(names)]
    slots = _RealSlots(Dict(zip(names, symbols)), integer_domains)
    affine_slots = _RealSlots(Dict(name => i for (i, name) in enumerate(names)), integer_domains)
    elements = CoreElement[]
    remaining_elements = Ref(max_rows)
    for source in instance.constraints
        check_time()
        element = _real_source_element(source, layouts, remaining_elements, on_limit)
        push!(elements, _lower_real_reification(element, integer_domains))
    end
    remaining = remaining_elements[]
    declared_domains = copy(domains)
    unary = [_RealRow[] for _ in names]
    for element in elements
        check_time()
        _polynomial_unary_bounds!(unary, element, layouts, affine_slots, max(1, max_rows))
    end
    assertions = String[]
    auxiliaries = String[]
    compact_integers = Set{String}()
    for (index, name) in enumerate(names)
        check_time()
        narrowed = _narrow_real_components(domains[index], unary[index], index)
        if haskey(integer_domains, name)
            domain, assertion, cost, compact = _polynomial_integer_domain(symbols[index],
                narrowed, remaining, auxiliaries, check_time, on_limit)
            domains[index] = domain
            remaining -= cost
            push!(assertions, assertion)
            compact && push!(compact_integers, name)
        else
            isempty(narrowed) || (domains[index] = narrowed)
            remaining -= length(domains[index])
            push!(assertions, _polynomial_connective("or",
                [_polynomial_interval(symbols[index], interval) for interval in domains[index]]))
        end
        remaining >= 0 || on_limit(:row_limit)
    end
    limit = Int(min(max_rows, typemax(Int)))
    guards = _PolynomialGuards(assertions, auxiliaries, limit, Dict(zip(names, domains)),
        Ref(limit), check_time, on_limit, compact_integers)
    definitions = Dict{String,NamedTuple{(:body,:references),Tuple{String,Set{String}}}}()
    for element in elements
        check_time()
        if element.tag == "intension"
            expression = _real_intension_expression(element)
            isnothing(references) || _polynomial_references!(references, expression)
            predicate = _polynomial_predicate(expression, slots, guards)
            push!(assertions, predicate)
            optimize && _polynomial_definition!(definitions, expression, slots)
        else
            predicate = _polynomial_constraint(element, slots, guards, layouts,
                affine_slots, names, symbols, references)
            push!(assertions, predicate)
        end
    end
    criteria = if isnothing(objectives)
        []
    elseif length(objectives) == 1 && _real_lex_objective(only(objectives))
        source = only(objectives)
        minimize = _objective_minimizes(source)
        operands = _polynomial_objective_operands(source, slots, layouts, affine_slots, names, symbols, references, guards)
        [(; term..., minimize) for term in operands]
    else
        [_polynomial_objective(source, slots, layouts, affine_slots, names, symbols, references, guards, max_rows)
            for source in objectives]
    end
    primary = combination === :scalar && length(criteria) == 1 ? only(criteria) :
        (; objective = nothing, minimize = false, continuous_objective = true, objective_guards = String[])
    ordered = _polynomial_ordered_definitions(definitions, slots)
    return (; names, domains, declared_domains, integer_domains, symbols, auxiliaries, assertions,
        input_rows=max_rows - remaining,
        primary..., definitions = ordered, combination, criteria)
end

@testitem "XCSP3 large mixed integer domains retain exact polynomial optima" tags=[:real_polynomial] begin
    begin
        import z3_jll
        source = parse_instance("""
            <instance format="XCSP3" type="NCOP">
              <variables><var id="n">-20..-5 -2..100</var><var id="r" type="real">[0,2]</var></variables>
              <constraints><intension>eq(add(sqr(n),r),2)</intension></constraints>
              <objectives><minimize>n</minimize></objectives>
            </instance>
            """)
        replay = parse_instance_json(write_instance_json(source))
        compiled = XCSP3._polynomial_model(replay; max_variables=2, max_rows=20)
        @test !isempty(compiled.auxiliaries)
        solved = solve_polynomial_real(replay; max_rows=20, time_limit_sec=60)
        @test solved.optimality_proven && solved.objective_value == -1
        @test verify_polynomial_real_solution(source, solved.assignment;
            objective_value=-1, require_optimality=true, max_rows=20, time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, Dict("n"=>1//2, "r"=>7//4);
            max_rows=20, time_limit_sec=60)
        claim = RealSolution(:optimum, ["n", "r"], [-1, 1]; cost=-1)
        verified = verify_solution(source, claim; max_rows=20, require_optimality=true, time_limit_sec=60)
        @test verified.feasible && verified.optimality === :proven
        limited = verify_solution(source, claim; max_rows=14, require_optimality=true, time_limit_sec=60)
        @test limited.status === :row_limit && limited.feasible === nothing &&
            limited.optimality === :unverified

        mixed_objective = parse_instance("""
            <instance format="XCSP3" type="NCOP">
              <variables><var id="n">-20..100</var><var id="r" type="real">[0,2]</var></variables>
              <constraints><intension>eq(r,add(n,1/2))</intension></constraints>
              <objectives><minimize>sqr(r)</minimize></objectives>
            </instance>
            """)
        routed = solve_real(mixed_objective; polynomial_fallback=true, max_rows=20, time_limit_sec=60)
        @test routed.profile === :polynomial && routed.optimality_proven && routed.objective_value == 1//4
        optimum = RealSolution(:optimum, ["n", "r"], [0, 1//2]; cost=1//4)
        verified = verify_solution(mixed_objective, optimum; max_rows=20, require_optimality=true, time_limit_sec=60)
        @test verified.feasible && verified.optimality === :proven

        for expression in ("eq(pow(2,n),8)", "eq(nroot(64,n),4)")
            redundant = repeat("<intension>ge(r,1)</intension>", 5)
            parameter = parse_instance("""
                <instance format="XCSP3" type="NCSP">
                  <variables><var id="n">0..15</var><var id="r" type="real">[1,2]</var></variables>
                  <constraints>$redundant<intension>$expression</intension></constraints>
                </instance>
                """)
            model = XCSP3._polynomial_model(parameter; max_variables=2, max_rows=20)
            @test any(name -> occursin("integer_bit", name), model.auxiliaries)
            point = solve_polynomial_real(parameter; max_rows=20, time_limit_sec=60)
            @test point.assignment["n"] == 3
            @test verify_polynomial_real_solution(parameter, point.assignment; max_rows=20, time_limit_sec=60)
            @test solve_polynomial_real(parameter; max_rows=15, time_limit_sec=60).status === :row_limit
        end
    end
end

const _POLYNOMIAL_COST = "xcsp3_cost"

function _polynomial_smtlib(model; assertions = model.assertions)
    io = IOBuffer()
    for symbol in Iterators.flatten((model.symbols, model.auxiliaries))
        println(io, "(declare-const ", symbol, " Real)")
    end
    for assertion in assertions
        println(io, "(assert ", assertion, ')')
    end
    if !isnothing(model.objective)
        println(io, "(declare-const ", _POLYNOMIAL_COST, " Real)")
        println(io, "(assert (= ", _POLYNOMIAL_COST, ' ', model.objective, "))")
    end
    return String(take!(io))
end

function _polynomial_sexpression(tokens, next, depth)
    depth <= 256 && next <= length(tokens) || throw(ArgumentError("invalid Z3 polynomial response"))
    token = tokens[next]
    token == ")" && throw(ArgumentError("unexpected delimiter in Z3 polynomial response"))
    token == "(" || return token, next + 1
    operands = Any[]
    next += 1
    while next <= length(tokens) && tokens[next] != ")"
        operand, next = _polynomial_sexpression(tokens, next, depth + 1)
        push!(operands, operand)
    end
    next <= length(tokens) || throw(ArgumentError("unclosed Z3 polynomial response"))
    return operands, next + 1
end

function _polynomial_sexpression(text::AbstractString)
    tokens = [String(m.match) for m in eachmatch(r"\(|\)|[^\s()]+", text)]
    expression, next = _polynomial_sexpression(tokens, 1, 1)
    next == length(tokens) + 1 || throw(ArgumentError("trailing tokens in Z3 polynomial response"))
    return expression
end

# A satisfiable query without requested symbols has an empty model projection.
_polynomial_sexpression(::Nothing) = Any[]

function _algebraic_polynomial(expression)
    expression == "x" && return "x"
    if expression isa String
        coefficient = tryparse(BigInt, expression)
        isnothing(coefficient) && throw(ArgumentError("invalid algebraic polynomial coefficient"))
        return coefficient < 0 ? "(- $(abs(coefficient)))" : string(coefficient)
    end
    expression isa Vector && length(expression) >= 2 || throw(ArgumentError("invalid algebraic polynomial"))
    operator = first(expression)
    operator in ("+", "-", "*", "^") || throw(ArgumentError("invalid algebraic polynomial operator"))
    operands = expression[2:end]
    if operator == "^"
        length(operands) == 2 && operands[2] isa String ||
            throw(ArgumentError("invalid algebraic polynomial exponent"))
        exponent = tryparse(UInt32, operands[2])
        isnothing(exponent) && throw(ArgumentError("invalid algebraic polynomial exponent"))
        return "(^ $(_algebraic_polynomial(operands[1])) $exponent)"
    end
    (operator == "-" ? length(operands) in (1, 2) : length(operands) >= 2) ||
        throw(ArgumentError("invalid algebraic polynomial arity"))
    return _polynomial_application(operator, _algebraic_polynomial.(operands))
end

"""An exact real root, identified by its integer polynomial and 1-based real root index."""
struct AlgebraicReal
    polynomial::String
    root_index::Int

    function AlgebraicReal(polynomial::AbstractString, root_index::Integer)
        !(root_index isa Bool) && 0 < root_index <= typemax(Int32) ||
            throw(ArgumentError("invalid algebraic real root index"))
        canonical = _algebraic_polynomial(_polynomial_sexpression(polynomial))
        return new(canonical, Int(root_index))
    end
end

Base.:(==)(a::AlgebraicReal, b::AlgebraicReal) =
    a.polynomial == b.polynomial && a.root_index == b.root_index
Base.hash(a::AlgebraicReal, hash_seed::UInt) = hash((a.polynomial, a.root_index), hash_seed)

_polynomial_value(value::AlgebraicReal) = "(root-obj $(value.polynomial) $(value.root_index))"

_polynomial_exact_value(value) = value isa AlgebraicReal ||
    (value isa Union{Integer,Rational,AbstractFloat} && !(value isa Bool) && isfinite(value))

function _polynomial_value(value)
    _polynomial_exact_value(value) ||
        throw(ArgumentError("invalid XCSP3 real assignment value"))
    return _polynomial_numeral(_RealNumber(value))
end

function _polynomial_decoded_value(expression)
    expression isa String && return _exact_real(expression)
    expression isa Vector && length(expression) >= 2 ||
        throw(ArgumentError("invalid Z3 real value"))
    if first(expression) == "root-obj" && length(expression) == 3 && expression[3] isa String
        return AlgebraicReal(_algebraic_polynomial(expression[2]), parse(Int, expression[3]))
    elseif first(expression) == "-" && length(expression) == 2
        value = _polynomial_decoded_value(expression[2])
        value isa _RealNumber || throw(ArgumentError("invalid Z3 rational negation"))
        return -value
    elseif first(expression) == "/" && length(expression) == 3
        a, b = _polynomial_decoded_value(expression[2]), _polynomial_decoded_value(expression[3])
        a isa _RealNumber && b isa _RealNumber && !iszero(b) ||
            throw(ArgumentError("invalid Z3 rational division"))
        return (a::_RealNumber) / (b::_RealNumber)
    end
    throw(ArgumentError("invalid Z3 real value"))
end

function _polynomial_values(values, symbols)
    values isa Vector && length(values) == length(symbols) ||
        throw(ArgumentError("Z3 response does not cover the XCSP3 assignment"))
    decoded = Union{_RealNumber,AlgebraicReal}[]
    for (symbol, value) in zip(symbols, values)
        value isa Vector && length(value) == 2 && first(value) == symbol ||
            throw(ArgumentError("unexpected Z3 assignment variable"))
        push!(decoded, _polynomial_decoded_value(last(value)))
    end
    return decoded
end

function _polynomial_model_values(model, values)
    optimize = !isnothing(model.objective)
    symbols = optimize ? [model.symbols; _POLYNOMIAL_COST] : model.symbols
    decoded = _polynomial_values(values, symbols)
    assignment = Dict(zip(model.names, decoded))
    cost = optimize ? last(decoded) : nothing
    return (; assignment, cost)
end

_polynomial_assignment(model, response) = _polynomial_model_values(model, _polynomial_sexpression(response)).assignment

function _polynomial_query end

function _polynomial_run(script, started, seconds, max_steps; symbols = String[], mode = :decision)
    remaining = seconds - (time_ns() - started) / 1e9
    remaining > 0 || return (; status = :time_limit, values = nothing)
    milliseconds = max(1, floor(Int, min(1000 * remaining, typemax(Int32))))
    applicable(_polynomial_query, script, symbols, milliseconds, max_steps, mode) ||
        throw(ArgumentError("load z3_jll to use the XCSP3 polynomial real profile"))
    return _polynomial_query(script, symbols, milliseconds, max_steps, mode)
end

function _polynomial_assignment_rows(model, assignment)
    length(assignment) == length(model.names) && all(name -> haskey(assignment, name), model.names) ||
        return nothing
    rows = IOBuffer()
    for (name, symbol) in zip(model.names, model.symbols)
        value = get(assignment, name, nothing)
        _polynomial_exact_value(value) || return nothing
        println(rows, "(assert (= ", symbol, ' ', _polynomial_value(value), "))")
    end
    return String(take!(rows))
end

_polynomial_bound_row(operator, value) = "(assert ($operator $_POLYNOMIAL_COST $(_polynomial_value(value))))\n"

function _timed_polynomial_model(instance, started, seconds; options...)
    check_time() = (time_ns() - started) / 1e9 < seconds || throw(_PolynomialCompilationTimeout())
    try
        return _polynomial_model(instance; check_time, options...)
    catch error
        error isa _PolynomialCompilationTimeout || rethrow()
        return nothing
    end
end

"""
Verify a real polynomial assignment and, when supplied, its exact objective
value or vector. With `require_optimality=true`, also rule out a better
objective according to the source combination.
"""
function verify_polynomial_real_solution(instance::Instance, assignment::AbstractDict;
    objective_value = nothing, require_optimality::Bool = false,
    max_variables::Integer = 1000, max_rows::Integer = 100000,
    max_steps::Integer = 100000, time_limit_sec::Real = 1.0)
    started = time_ns()
    _validate_valued_search_limits(max_steps, time_limit_sec)
    model = _timed_polynomial_model(instance, started, time_limit_sec; max_variables, max_rows)
    isnothing(model) && return false
    equations = _polynomial_assignment_rows(model, assignment)
    isnothing(equations) && return false
    run(source) = _polynomial_run(source, started, time_limit_sec, max_steps).status
    if model.combination !== :scalar
        script, costs = _polynomial_vector_script(model)
        checks = _polynomial_vector_rows(costs, objective_value)
        isnothing(checks) && return false
        require_optimality && isnothing(objective_value) && return false
        run(script * equations * checks) === :feasible || return false
        require_optimality || return true
        better = _polynomial_vector_improvement(model, costs, objective_value)
        return run(script * "(assert $better)\n") === :infeasible
    end
    script = _polynomial_smtlib(model)
    checks = ""
    if !isnothing(objective_value)
        !isnothing(model.objective) && _polynomial_exact_value(objective_value) || return false
        checks = _polynomial_bound_row("=", objective_value)
    end
    require_optimality && isnothing(objective_value) && return false
    run(script * equations * checks) === :feasible || return false
    require_optimality || return true
    direction = model.minimize ? "<" : ">"
    return run(script * _polynomial_bound_row(direction, objective_value)) === :infeasible
end

_polynomial_infinitesimal(expression) = expression == "epsilon" ||
    (expression isa Vector && !isempty(expression) && first(expression) in ("-", "*") && last(expression) == "epsilon")

function _polynomial_bound(expression)
    expression == "oo" && return :unbounded
    if expression isa Vector && length(expression) == 2 && first(expression) == "-" && last(expression) == "oo"
        return :unbounded
    end
    if expression isa Vector && length(expression) == 3 && first(expression) == "*" && last(expression) == "oo"
        _polynomial_decoded_value(expression[2]) == -1 ||
            throw(ArgumentError("invalid Z3 infinite objective bound"))
        return :unbounded
    end
    # Optimize prints a finite endpoint plus an infinitesimal for some open
    # optima. The subsequent exact queries establish the endpoint and its status.
    _polynomial_infinitesimal(expression) && return zero(_RealNumber)
    if expression isa Vector && length(expression) == 3 && first(expression) == "+" &&
            _polynomial_infinitesimal(last(expression))
        return _polynomial_decoded_value(expression[2])
    end
    return _polynomial_decoded_value(expression)
end

function _polynomial_proposal(model, response)
    data = _polynomial_sexpression("($response)")
    data isa Vector && length(data) == 2 && first(data) isa Vector ||
        throw(ArgumentError("invalid Z3 optimization response"))
    objectives = first(data)
    length(objectives) == 2 && first(objectives) == "objectives" ||
        throw(ArgumentError("invalid Z3 objective response"))
    bound = last(objectives)
    bound isa Vector && length(bound) == 2 && first(bound) == _POLYNOMIAL_COST ||
        throw(ArgumentError("unexpected Z3 objective identifier"))
    return (; witness = _polynomial_model_values(model, last(data)), bound = _polynomial_bound(last(bound)))
end

const _POLYNOMIAL_PARAMETER = "xcsp3_t"

function _polynomial_path_counterexample(model, coordinates, interval, predicate; lift = false)
    bindings = join(("($symbol $value)" for (symbol, value) in zip(model.symbols, coordinates)), ' ')
    if !isempty(model.auxiliaries)
        variables = join(("($symbol Real)" for symbol in model.auxiliaries), ' ')
        predicate = "(exists ($variables) $predicate)"
    end
    if lift
        for (symbol, value) in Iterators.reverse(model.definitions)
            predicate = "(let (($symbol $value)) $predicate)"
        end
    end
    return "(declare-const $_POLYNOMIAL_PARAMETER Real)\n(assert $interval)\n" *
        "(assert (let ($bindings) (not $predicate)))\n"
end

function _polynomial_check_path(model, run, coordinates, interval, predicate; lift = false)
    query = _polynomial_path_counterexample(model, coordinates, interval, predicate; lift)
    return isempty(model.auxiliaries) ? run(query) : run(query; mode=:quantified_path)
end

function _polynomial_relaxed_script(model)
    # A constraint's nonzero guard may vanish at a limit point. The path
    # proof below still checks every original assertion on the open segment.
    relaxed = [replace(row, "(< " => "(<= ", "(> " => "(>= ") for row in model.assertions
        if !(startswith(row, "(distinct ") && endswith(row, " 0.0)") &&
            row ∉ model.objective_guards)]
    return _polynomial_smtlib(model; assertions=relaxed)
end

function _polynomial_interpolate(boundary, witness, parameter)
    start = _polynomial_value(boundary)
    finish = _polynomial_value(witness)
    return "(+ $start (* $parameter (- $finish $start)))"
end

function _polynomial_segment(model, boundary, witness)
    return [_polynomial_interpolate(boundary[name], witness[name], _POLYNOMIAL_PARAMETER)
        for name in model.names]
end

const _POLYNOMIAL_QUADRATIC_PATH_LIMIT = 8

function _polynomial_quadratic_paths(model, boundary, witness, segment)
    t = _POLYNOMIAL_PARAMETER
    changing = Iterators.filter(eachindex(model.names)) do index
        name = model.names[index]
        boundary[name] != witness[name]
    end
    return Iterators.map(Iterators.take(changing, _POLYNOMIAL_QUADRATIC_PATH_LIMIT)) do index
        name = model.names[index]
        coordinates = copy(segment)
        coordinates[index] = _polynomial_interpolate(boundary[name], witness[name], "(* $t $t)")
        return coordinates
    end
end

function _polynomial_open_bound(model, run, witness, bound, symbols)
    status = model.continuous_objective ? _polynomial_continuous_bound(model, run, witness, bound, symbols) :
        _polynomial_approachable_bound(model, run, bound)
    if status === :unknown && !isempty(model.objective_guards)
        return _polynomial_singular_bound(model, run, witness, bound)
    end
    return status
end

function _polynomial_approachable_bound(model, run, bound)
    epsilon = _POLYNOMIAL_PARAMETER
    value = _polynomial_value(bound)
    distance = model.minimize ? "(- $(model.objective) $value)" : "(- $value $(model.objective))"
    nearby = _polynomial_connective("and", [model.assertions; "(< $distance $epsilon)"])
    variables = [model.symbols; model.auxiliaries]
    if !isempty(variables)
        bindings = join(("($symbol Real)" for symbol in variables), ' ')
        nearby = "(exists ($bindings) $nearby)"
    end
    # The caller has proved validity and nonattainment. The bound is sharp
    # if no positive tolerance separates it from all feasible objective values.
    script = "(declare-const $epsilon Real)\n(assert (< 0.0 $epsilon))\n(assert (not $nearby))\n"
    status = run(script; mode=:quantified_path).status
    return status === :infeasible ? (model.minimize ? :infimum : :supremum) :
        status === :feasible ? :unknown : status
end

function _polynomial_continuous_bound(model, run, witness, bound, symbols)
    # A limit point is only a proposal. Check the original constraints
    # along each candidate trajectory.
    model.continuous_objective || return :unknown
    boundary_script = _polynomial_relaxed_script(model) * _polynomial_bound_row("=", bound)
    proposal = run(boundary_script; symbols)
    proposal.status === :feasible || return proposal.status === :infeasible ? :unknown : proposal.status
    boundary = _polynomial_model_values(model, _polynomial_sexpression(proposal.values))
    verified = _polynomial_check_witness(model, run, boundary_script, boundary)
    verified === :feasible || return verified
    t = _POLYNOMIAL_PARAMETER
    coordinates = _polynomial_segment(model, boundary.assignment, witness.assignment)
    interval = "(and (< 0.0 $t) (<= $t 1.0))"
    feasible = _polynomial_connective("and", model.assertions)
    # A branch-free quotient is continuous at the certified endpoint only if
    # its denominators are nonzero there. Check this even after lifting a path.
    endpoint = _polynomial_connective("and",
        [model.objective_guards; "(= $(model.objective) $(_polynomial_value(bound)))"])
    check = _polynomial_check_path(model, run, coordinates, interval, feasible)
    lift = check.status === :feasible && !isempty(model.definitions)
    if lift
        check = _polynomial_check_path(model, run, coordinates, interval, feasible; lift)
    end
    quadratic = false
    if check.status === :feasible
        lift = false
        for candidate in _polynomial_quadratic_paths(model, boundary.assignment, witness.assignment, coordinates)
            check = _polynomial_check_path(model, run, candidate, interval, feasible)
            if check.status === :infeasible
                coordinates = candidate
                quadratic = true
            end
            check.status === :feasible || break
        end
    end
    if check.status === :infeasible && (quadratic || lift || !isempty(model.objective_guards))
        limit_check = _polynomial_check_path(model, run, coordinates, "(= $t 0.0)", endpoint; lift)
        limit_check.status === :infeasible || return limit_check.status === :feasible ? :unknown : limit_check.status
    end
    return check.status === :infeasible ? (model.minimize ? :infimum : :supremum) :
        check.status === :feasible ? :unknown : check.status
end

function _polynomial_singular_origin(model, run)
    guards = _polynomial_connective("and", model.objective_guards)
    # This relaxation only proposes a path origin. The path queries below
    # use every source assertion, including the original objective guards.
    proposal_model = merge(model, (; objective = nothing,
        assertions = [row for row in model.assertions if row ∉ model.objective_guards]))
    proposal_script = _polynomial_relaxed_script(proposal_model) * "(assert (not $guards))\n"
    proposal = run(proposal_script; symbols=model.symbols)
    assignment = proposal.status === :feasible ? _polynomial_assignment(proposal_model, proposal.values) : nothing
    return (; proposal.status, assignment)
end

function _polynomial_singular_bound(model, run, witness, bound)
    boundary = _polynomial_singular_origin(model, run)
    boundary.status === :feasible || return boundary.status === :infeasible ? :unknown : boundary.status
    coordinates = _polynomial_segment(model, boundary.assignment, witness.assignment)
    t = _POLYNOMIAL_PARAMETER
    target = _polynomial_value(bound)
    cost = model.objective
    known_side, difference = model.minimize ? ("(<= $target $cost)", "(- $cost $target)") :
        ("(<= $cost $target)", "(- $target $cost)")
    sample_cost = _polynomial_value(witness.cost)
    gap = model.minimize ? "(- $sample_cost $target)" : "(- $target $sample_cost)"
    lifts = isempty(model.definitions) ? (false,) : (false, true)
    for lift in lifts, scale in (1, 16, 256)
        interval = "(and (< 0.0 $t) (<= (* $scale.0 $t) 1.0))"
        margin = "(* $scale.0 (+ 1.0 $gap) $t)"
        predicate = _polynomial_connective("and", [model.assertions; known_side; "(<= $difference $margin)"])
        check = _polynomial_check_path(model, run, coordinates, interval, predicate; lift)
        check.status === :infeasible && return model.minimize ? :infimum : :supremum
        check.status === :feasible || return check.status
    end
    return :unknown
end

function _polynomial_ray_signs(model, defined, lift, direction)
    return map(eachindex(model.domains)) do index
        lift && model.symbols[index] in defined && return nothing
        domain = model.domains[index]
        lower = isnothing(first(domain).lower)
        upper = isnothing(last(domain).upper)
        lower || upper || return nothing
        return lower && upper ? direction : upper ? "+" : "-"
    end
end

function _polynomial_unbounded(model, run, witness)
    t = _POLYNOMIAL_PARAMETER
    origin = [_polynomial_value(witness.assignment[name]) for name in model.names]
    comparison, operation = model.minimize ? ("<=", "-") : (">=", "+")
    sample = _polynomial_value(witness.cost)
    improvement = "($comparison $(model.objective) ($operation $sample $t))"
    interval = "(<= 1.0 $t)"
    predicate = _polynomial_connective("and", [model.assertions; improvement])
    lifts = isempty(model.definitions) ? (false,) : (false, true)
    defined = Set(first.(model.definitions))
    for lift in lifts, index in eachindex(origin), direction in ("+", "-")
        lift && model.symbols[index] in defined && continue
        coordinates = copy(origin)
        coordinates[index] = "($direction $(origin[index]) $t)"
        check = _polynomial_check_path(model, run, coordinates, interval, predicate; lift)
        check.status === :infeasible && return :unbounded
        check.status === :time_limit && return :time_limit
    end
    # Coordinates may have to move together to keep the constraints true.
    # A proposal only certifies unboundedness when the path query rules out
    # every parameter where feasibility or the required gain would fail.
    two_sided = any(domain -> isnothing(first(domain).lower) && isnothing(last(domain).upper), model.domains)
    directions = two_sided ? ("+", "-") : ("+",)
    for lift in lifts, direction in directions
        signs = _polynomial_ray_signs(model, defined, lift, direction)
        count(!isnothing, signs) > 1 || continue
        coordinates = map(origin, signs) do start, sign
            isnothing(sign) ? start : "($sign $start $t)"
        end
        check = _polynomial_check_path(model, run, coordinates, interval, predicate; lift)
        check.status === :infeasible && return :unbounded
        check.status === :time_limit && return :time_limit
    end
    pole = _polynomial_unbounded_at_pole(model, run, witness)
    pole === :unknown || return pole

    # A faster-growing coordinate can accommodate curved constraints or
    # an objective that grows more slowly than the coordinates.
    magnitudes = ["(ite (< $value 0.0) (- $value) $value)" for value in [origin; sample]]
    scale = _polynomial_application("+", ["1.0"; magnitudes])
    growth = "(* $scale $scale $t $t)"
    attempts = 0
    for lift in lifts, direction in directions
        signs = _polynomial_ray_signs(model, defined, lift, direction)
        linear = map(origin, signs) do start, sign
            isnothing(sign) ? start : "($sign $start $t)"
        end
        for (index, sign) in pairs(signs)
            isnothing(sign) && continue
            attempts == _POLYNOMIAL_QUADRATIC_PATH_LIMIT && return :unknown
            attempts += 1
            coordinates = copy(linear)
            coordinates[index] = "($sign $(origin[index]) $growth)"
            check = _polynomial_check_path(model, run, coordinates, interval, predicate; lift)
            check.status === :infeasible && return :unbounded
            check.status === :time_limit && return :time_limit
        end
    end
    return :unknown
end

function _polynomial_unbounded_at_pole(model, run, witness)
    isempty(model.objective_guards) && return :unknown
    boundary = _polynomial_singular_origin(model, run)
    boundary.status === :feasible || return boundary.status === :infeasible ? :unknown : boundary.status
    coordinates = _polynomial_segment(model, boundary.assignment, witness.assignment)
    t = _POLYNOMIAL_PARAMETER
    lifts = isempty(model.definitions) ? (false,) : (false, true)
    sample = _polynomial_value(witness.cost)
    gain = model.minimize ? "(- $sample $(model.objective))" : "(- $(model.objective) $sample)"
    # For every positive t in the selected neighborhood, prove feasibility
    # and gain >= (1/t - 1)/divisor.
    # Multiplying by t preserves the inequality and avoids dividing by it.
    for lift in lifts, divisor in (1, 16, 256)
        interval = "(and (< 0.0 $t) (<= (* $divisor.0 $t) 1.0))"
        improvement = "(>= (* $divisor.0 $t $gain) (- 1.0 $t))"
        predicate = _polynomial_connective("and", [model.assertions; improvement])
        check = _polynomial_check_path(model, run, coordinates, interval, predicate; lift)
        check.status === :infeasible && return :unbounded
        check.status === :feasible || return check.status
    end
    return :unknown
end

function _polynomial_result(status, witness = nothing, bound = nothing)
    return (; status, assignment = isnothing(witness) ? nothing : witness.assignment,
        objective_value = isnothing(witness) ? nothing : witness.cost, objective_bound = bound,
        bound_proven = status in (:optimal, :infimum, :supremum),
        optimality_proven = status === :optimal, infeasibility_proven = status === :infeasible,
        unbounded_proven = status === :unbounded, profile = :polynomial)
end

function _polynomial_check_witness(model, run, script, witness; optimization_proposal=false)
    equations = _polynomial_assignment_rows(model, witness.assignment)
    # A partial solver response cannot be verified; report it without querying.
    isnothing(equations) && return :unknown
    objective = isnothing(witness.cost) ? "" : _polynomial_bound_row("=", witness.cost)
    checked = run(string(script, equations, objective))
    checked.status === :infeasible && !optimization_proposal &&
        error("invalid internal XCSP3 polynomial witness")
    return checked.status
end

@testitem "XCSP3 polynomial witness checks handle partial solver responses safely" tags=[:real_polynomial] begin
    begin
        import z3_jll
        source = parse_instance("""
            <instance format="XCSP3" type="NCSP">
              <variables>
                <var id="x" type="real">[0,2]</var><var id="y" type="real">[0,2]</var>
              </variables>
              <constraints><intension>ge(add(x,y),1)</intension></constraints>
            </instance>
            """)
        prepared = XCSP3._polynomial_model(source; max_variables=10, max_rows=1000)
        script = XCSP3._polynomial_smtlib(prepared)
        started = time_ns()
        calls = Ref(0)
        run(query; options...) = (calls[] += 1; XCSP3._polynomial_run(query, started, 60, 100000; options...))
        partial = (; assignment = Dict("x" => 1), cost = nothing)
        @test XCSP3._polynomial_check_witness(prepared, run, script, partial) === :unknown
        @test calls[] == 0
        inexact = (; assignment = Dict("x" => 1, "y" => Inf), cost = nothing)
        @test XCSP3._polynomial_check_witness(prepared, run, script, inexact) === :unknown
        @test calls[] == 0
        solved = solve_polynomial_real(source; time_limit_sec=60)
        @test solved.status === :feasible
        witness = (; assignment = solved.assignment, cost = nothing)
        @test XCSP3._polynomial_check_witness(prepared, run, script, witness) === :feasible
        @test calls[] == 1
        wrong = (; assignment = Dict("x" => 0, "y" => 0), cost = nothing)
        @test_throws ErrorException XCSP3._polynomial_check_witness(prepared, run, script, wrong)
        @test XCSP3._polynomial_check_witness(prepared, run, script, wrong; optimization_proposal=true) === :infeasible
    end
end

function _verify_polynomial_xml_solution(instance, solution, started;
    max_variables, max_rows, max_steps, time_limit_sec, prove)
    _validate_valued_search_limits(max_steps, time_limit_sec)
    references = Set{String}()
    initial_claim = solution.kind === :optimum ? :unverified : :not_claimed
    unresolved(status; feasible = nothing) =
        (; status, feasible, objective_value = nothing, cost_matches = nothing,
            optimality = prove && feasible === false ? :invalid_claim : initial_claim, assignment = nothing)
    model = try
        _timed_polynomial_model(instance, started, time_limit_sec; max_variables, max_rows, references,
            on_limit=_real_budget_limit)
    catch error
        error isa _RealSearchLimit || rethrow()
        return unresolved(error.status)
    end
    isnothing(model) && return unresolved(:time_limit)
    _validate_real_solution_domains(solution, model.names, model.declared_domains, model.integer_domains)
    values = solution_assignment(solution)
    all(name -> haskey(values, name), references) || return unresolved(:incomplete)
    length(values) <= max_rows - model.input_rows ||
        return unresolved(:row_limit)
    assertions = copy(model.assertions)
    for (name, symbol) in zip(model.names, model.symbols)
        value = get(values, name, nothing)
        isnothing(value) && continue
        predicate = value isa RealSolutionInterval ? _polynomial_interval(symbol, value) :
            "(= $symbol $(_polynomial_value(value)))"
        push!(assertions, predicate)
    end
    script = _polynomial_smtlib(model; assertions)
    optimize = !isnothing(model.objective)
    symbols = optimize ? [model.symbols; _POLYNOMIAL_COST] : model.symbols
    run(source; symbols = String[]) = _polynomial_run(source, started, time_limit_sec, max_steps; symbols)

    matched = optimize ? run(script * _polynomial_bound_row("=", solution.cost); symbols) : nothing
    response = optimize && matched.status === :feasible ? matched : run(script; symbols)
    response.status === :feasible ||
        return unresolved(response.status; feasible = response.status === :infeasible ? false : nothing)
    witness = _polynomial_model_values(model, _polynomial_sexpression(response.values))
    checked = _polynomial_check_witness(model, run, script, witness)
    checked === :feasible || return unresolved(checked)
    cost_matches = if !optimize
        nothing
    elseif witness.cost == solution.cost
        true
    else
        matched.status === :infeasible ? false : nothing
    end
    status = optimize && isnothing(cost_matches) ? matched.status : :feasible
    optimality = if prove && cost_matches === false
        :invalid_claim
    elseif prove && cost_matches === true
        _prove_polynomial_xml_optimum(model, run, symbols, witness.cost)
    else
        initial_claim
    end
    return (; status, feasible = true, objective_value = witness.cost, cost_matches, optimality,
        assignment = witness.assignment)
end

function _prove_polynomial_xml_optimum(model, run, symbols, cost)
    direction = model.minimize ? "<" : ">"
    script = _polynomial_smtlib(model) * _polynomial_bound_row(direction, cost)
    better = run(script; symbols)
    better.status === :infeasible && return :proven
    if better.status === :feasible
        witness = _polynomial_model_values(model, _polynomial_sexpression(better.values))
        checked = _polynomial_check_witness(model, run, script, witness)
        checked === :feasible && return :refuted
        return checked in (:resource_limit, :time_limit) ? :budget_exceeded : :unverified
    end
    return better.status in (:resource_limit, :time_limit) ? :budget_exceeded : :unverified
end

function _solve_polynomial_optimization(model, run, script::AbstractString, symbols)
    direction = model.minimize ? :minimize : :maximize
    proposal = run(script; symbols, mode=direction)
    proposal_witness, proposal_bound = if proposal.status === :feasible
        proposed = _polynomial_proposal(model, proposal.values)
        checked = _polynomial_check_witness(model, run, script, proposed.witness; optimization_proposal=true)
        checked in (:feasible, :infeasible) || return _polynomial_result(checked)
        (checked === :feasible ? proposed.witness : nothing, proposed.bound)
    else
        (nothing, nothing)
    end
    witness = if isnothing(proposal_witness)
        evidence = run(script; symbols)
        evidence.status === :feasible || return _polynomial_result(evidence.status)
        feasible_witness = _polynomial_model_values(model, _polynomial_sexpression(evidence.values))
        checked = _polynomial_check_witness(model, run, script, feasible_witness)
        checked === :feasible || return _polynomial_result(checked)
        feasible_witness
    else
        proposal_witness
    end

    # Keep a proposed bound even if its witness had to be replaced.
    bound = isnothing(proposal_bound) ? witness.cost : proposal_bound
    if proposal.status !== :feasible
        relaxed = _polynomial_relaxed_script(model)
        if relaxed != script
            alternate = run(relaxed; symbols, mode=direction)
            if alternate.status === :feasible
                bound = _polynomial_proposal(model, alternate.values).bound
            end
        end
    end
    if bound === :unbounded
        return _polynomial_result(_polynomial_unbounded(model, run, witness), witness)
    end
    strict = model.minimize ? "<" : ">"
    better = run(script * _polynomial_bound_row(strict, bound))
    if better.status !== :infeasible
        status = better.status === :feasible ? _polynomial_unbounded(model, run, witness) : better.status
        return _polynomial_result(status, witness)
    end
    witness.cost == bound && return _polynomial_result(:optimal, witness, bound)

    endpoint_script = script * _polynomial_bound_row("=", bound)
    at_bound = run(endpoint_script; symbols)
    if at_bound.status === :feasible
        optimum = _polynomial_model_values(model, _polynomial_sexpression(at_bound.values))
        status = _polynomial_check_witness(model, run, endpoint_script, optimum)
        return status === :feasible ? _polynomial_result(:optimal, optimum, bound) :
            _polynomial_result(status, witness)
    end
    at_bound.status === :infeasible || return _polynomial_result(at_bound.status, witness)

    limit = _polynomial_open_bound(model, run, witness, bound, symbols)
    return _polynomial_result(limit, witness, limit in (:infimum, :supremum) ? bound : nothing)
end

@testitem "XCSP3 polynomial optimization accepts any abstract string script" tags=[:real_polynomial] begin
    begin
        import z3_jll
        source = parse_instance("""
            <instance format="XCSP3" type="NCOP">
              <variables><var id="x" type="real">[1/2,2]</var></variables>
              <constraints/>
              <objectives><minimize>x</minimize></objectives>
            </instance>
            """)
        model = XCSP3._polynomial_model(source; max_variables=10, max_rows=1000)
        script = XCSP3._polynomial_smtlib(model)
        started = time_ns()
        run(query; options...) = XCSP3._polynomial_run(query, started, 60, 100000; options...)
        symbols = [model.symbols; XCSP3._POLYNOMIAL_COST]
        abstract_script = SubString(script, firstindex(script), lastindex(script))
        result = XCSP3._solve_polynomial_optimization(model, run, abstract_script, symbols)
        @test result.status === :optimal && result.optimality_proven
        @test result.objective_value == 1//2
        @test result.assignment["x"] == 1//2
    end
end

"""
    solve_polynomial_real(instance; max_variables=1000, max_rows=100000,
        max_steps=100000, max_rounds=10000, time_limit_sec=1.0)

Solve a real polynomial NCSP or NCOP through the optional Z3 backend. Return
exact rational numbers and identified algebraic roots. Recheck the extracted
assignment against the source in a fresh solver before returning feasibility.
For optimization, certify attained optima, unattained bounds or unboundedness
through separate queries. Multiple objectives support lexicographic priorities
and a certified nondominated assignment for Pareto. Resource or time limits
leave unproven claims open.
"""
function solve_polynomial_real(instance::Instance; max_variables::Integer = 1000,
    max_rows::Integer = 100000, max_steps::Integer = 100000, max_rounds::Integer = 10000,
    time_limit_sec::Real = 1.0)
    started = time_ns()
    _validate_valued_search_limits(max_steps, time_limit_sec)
    _is_xcsp_integer(max_rounds) && 0 <= max_rounds <= typemax(Int) ||
        throw(ArgumentError("invalid XCSP3 multi-objective search budget"))
    model = try
        _timed_polynomial_model(instance, started, time_limit_sec; max_variables, max_rows,
            on_limit=_real_budget_limit)
    catch error
        error isa _RealSearchLimit || rethrow()
        return _polynomial_result(error.status)
    end
    isnothing(model) && return _polynomial_result(:time_limit)
    script = _polynomial_smtlib(model)
    run(source; options...) = _polynomial_run(source, started, time_limit_sec, max_steps; options...)
    if model.combination !== :scalar
        return _solve_polynomial_vector(model, run, max_rounds)
    end
    if !isnothing(model.objective)
        return _solve_polynomial_optimization(model, run, script, [model.symbols; _POLYNOMIAL_COST])
    end
    evidence = run(script; symbols=model.symbols)
    evidence.status === :feasible || return _polynomial_result(evidence.status)
    witness = _polynomial_model_values(model, _polynomial_sexpression(evidence.values))
    status = _polynomial_check_witness(model, run, script, witness)
    return _polynomial_result(status, status === :feasible ? witness : nothing)
end

@testitem "XCSP3 conditional objectives certify sharp unattained bounds" tags=[:real_polynomial] begin
    begin
        import z3_jll
        for (sense, objective, expected, slack_bound) in (
                ("minimize", "if(lt(x,1/2),sqrt(x),2)", :infimum, -1),
                ("maximize", "if(lt(x,1/2),neg(sqrt(x)),-2)", :supremum, 1))
            xml = """
                <instance format="XCSP3" type="NCOP">
                  <variables><var id="x" type="real">]0,1]</var></variables>
                  <constraints/><objectives><$sense>$objective</$sense></objectives>
                </instance>
                """
            model = parse_instance(xml)
            result = solve_polynomial_real(model; time_limit_sec=60)
            @test result.status === expected && result.bound_proven
            @test !result.optimality_proven && result.objective_bound == 0
            @test expected === :infimum ? result.objective_value > 0 : result.objective_value < 0
            @test verify_polynomial_real_solution(model, result.assignment;
                objective_value=result.objective_value, time_limit_sec=60)
            @test !verify_polynomial_real_solution(model, Dict("x" => 0); time_limit_sec=60)
            closed = parse_instance(replace(xml, "]0,1]" => "[0,1]"))
            attained = solve_polynomial_real(closed; time_limit_sec=60)
            @test attained.optimality_proven && attained.assignment == Dict("x" => 0)
            prepared = XCSP3._polynomial_model(model; max_variables=2, max_rows=100)
            started = time_ns()
            run(query; options...) = XCSP3._polynomial_run(query, started, 60, 100000; options...)
            @test XCSP3._polynomial_approachable_bound(prepared, run, slack_bound) === :unknown
        end
        @test :z3_exact_polynomial_optimization in
            coverage_entry(:ncop, :quantified_conditional_objective_bound).execution_profiles
    end
end

@testitem "XCSP3 real sums with variable coefficients certify bilinear constraints" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(constraint; optimize=true)
            objective = optimize ? "<objectives><minimize>x</minimize></objectives>" : ""
            framework = optimize ? "NCOP" : "NCSP"
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables>
                    <var id="x" type="real">[1,4]</var><var id="y" type="real">[0,2]</var>
                  </variables>
                  <constraints>$constraint</constraints>
                  $objective
                </instance>
                """)
        end
        weighted(condition) = "<sum><list>x</list><coeffs>y</coeffs><condition>$condition</condition></sum>"
        source = fixture(weighted("(ge,4)"))
        expected = Dict("x" => 2, "y" => 2)
        reference = fixture("<intension>ge(mul(x,y),4)</intension>")
        for result in (solve_polynomial_real(source; time_limit_sec=60),
                solve_real(source; polynomial_fallback=true, time_limit_sec=60),
                solve_polynomial_real(reference; time_limit_sec=60))
            @test result.status === :optimal && result.optimality_proven
            @test result.assignment == expected
            @test result.objective_value == result.objective_bound == 2
        end
        @test verify_polynomial_real_solution(source, expected; objective_value=2, time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, Dict("x" => 2, "y" => 1); time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, Dict("x" => 3, "y" => 2);
            objective_value=3, require_optimality=true, time_limit_sec=60)
        open = solve_polynomial_real(fixture(weighted("(gt,4)")); time_limit_sec=60)
        @test open.status === :infimum && open.bound_proven && open.objective_bound == 2
        mixed = fixture("<sum><list>x y</list><coeffs>y 1/2</coeffs><condition>(in,[4,5])</condition></sum>";
            optimize=false)
        @test verify_polynomial_real_solution(mixed, expected; time_limit_sec=60)
        @test !verify_polynomial_real_solution(mixed, Dict("x" => 3, "y" => 2); time_limit_sec=60)
        replay = parse_instance(write_instance(mixed; preserve_structure=false))
        feasible = solve_polynomial_real(replay; time_limit_sec=60)
        @test feasible.status === :feasible
        @test verify_polynomial_real_solution(mixed, feasible.assignment; time_limit_sec=60)
        impossible = fixture(weighted("(gt,8)"); optimize=false)
        @test solve_polynomial_real(impossible; time_limit_sec=60).infeasibility_proven
        profiles = coverage_entry(:sum, :real_variable_coefficients).execution_profiles
        @test :z3_exact_polynomial_satisfaction in profiles
        @test :z3_exact_polynomial_optimization in profiles
    end
end

@testitem "XCSP3 real quotients require defined active denominators" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(domain, predicate; objective = "")
            framework = isempty(objective) ? "NCSP" : "NCOP"
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables><var id="x" type="real">$domain</var></variables>
                  <constraints><intension>$predicate</intension></constraints>
                  $objective
                </instance>
                """)
        end
        solve(model) = solve_real(model; polynomial_fallback=true, time_limit_sec=60)
        verifies(model, x) = verify_polynomial_real_solution(model, Dict("x" => x); time_limit_sec=60)
        quotient = fixture("[-1,1]", "eq(fdiv(1,x),-2)")
        for model in (quotient, parse_instance(write_instance(quotient; preserve_structure=false)),
                parse_instance_json(write_instance_json(quotient; preserve_structure=false)))
            result = solve(model)
            @test result.status === :feasible && result.assignment["x"] == -1//2
            @test verifies(model, -1//2) && !verifies(model, 0) && !verifies(model, 1//2)
        end
        negative = fixture("[-1,1]", "lt(fdiv(1,x),0)")
        @test verifies(negative, -1) && !verifies(negative, 1) && !verifies(negative, 0)
        reciprocal_power = fixture("[-1,1]", "eq(pow(x,-3),-8)")
        @test solve(reciprocal_power).assignment["x"] == -1//2
        @test verifies(reciprocal_power, -1//2) && !verifies(reciprocal_power, 0)
        computed_power = fixture("[-1,1]", "eq(pow(x,sub(1,4)),-8)")
        @test verifies(computed_power, -1//2) && !verifies(computed_power, 1//2)
        guarded_power = fixture("[0,1]", "eq(if(eq(x,0),1,pow(x,-2)),1)")
        @test verifies(guarded_power, 0) && verifies(guarded_power, 1) && !verifies(guarded_power, 1//2)
        principal = fixture("[-4,4]", "eq(x,sqrt(4))")
        @test solve(principal).assignment["x"] == 2
        @test !verifies(principal, -2)
        ordered_root = fixture("[-4,4]", "lt(x,sqrt(4))")
        @test verifies(ordered_root, -3) && verifies(ordered_root, 1) && !verifies(ordered_root, 2)
        odd_root = fixture("[-8,8]", "eq(nroot(x,3),-2)")
        @test solve(odd_root).assignment["x"] == -8
        undefined_root = fixture("[-1,-1]", "ne(sqrt(x),0)")
        @test solve(undefined_root).infeasibility_proven
        paired_roots = fixture("[0,4]", "lt(sqrt(x),sqrt(4))")
        @test verifies(paired_roots, 1) && !verifies(paired_roots, 4)
        mixed_roots = fixture("[-9,9]", "lt(nroot(x,3),sqrt(4))")
        @test verifies(mixed_roots, -9) && verifies(mixed_roots, 1) && !verifies(mixed_roots, 8)
        reversed_roots = fixture("[-9,9]", "gt(sqrt(4),nroot(x,3))")
        @test verifies(reversed_roots, -9) && !verifies(reversed_roots, 9)
        odd_roots = fixture("[-40,0]", "lt(nroot(x,5),nroot(-8,3))")
        @test verifies(odd_roots, -33) && !verifies(odd_roots, -32)
        multi_root = fixture("[-8,8]", "eq(2,sqrt(4),nroot(x,3))")
        @test verifies(multi_root, 8) && !verifies(multi_root, -8)
        nested_roots = fixture("[-64,64]", "eq(sqrt(nroot(x,3)),2)")
        @test verifies(nested_roots, 64) && !verifies(nested_roots, -64)
        nested_odd_roots = fixture("[-512,0]", "eq(nroot(nroot(x,3),3),-2)")
        @test verifies(nested_odd_roots, -512) && !verifies(nested_odd_roots, -8)
        rooted_power = fixture("[-4,4]", "eq(sqr(sqrt(x)),x)")
        @test verifies(rooted_power, 4) && !verifies(rooted_power, -4)
        inverse_cube = fixture("[-4,4]", "eq(pow(nroot(x,3),-3),-1/2)")
        @test verifies(inverse_cube, -2) && !verifies(inverse_cube, 0)
        translated_root = fixture("[-9,9]", "eq(add(1,sqrt(x),2),5)")
        @test verifies(translated_root, 4) && !verifies(translated_root, -4)
        reflected_root = fixture("[0,9]", "lt(sub(3,sqrt(x)),1)")
        @test verifies(reflected_root, 9) && !verifies(reflected_root, 4)
        negative_root = fixture("[0,9]", "lt(-2,neg(sqrt(x)))")
        @test verifies(negative_root, 1) && !verifies(negative_root, 4)
        scaled_root = fixture("[0,9]", "lt(mul(-3,sqrt(x),2),-12)")
        @test verifies(scaled_root, 9) && !verifies(scaled_root, 4)
        divided_root = fixture("[0,9]", "ge(-1,fdiv(sqrt(x),-2))")
        @test verifies(divided_root, 4) && !verifies(divided_root, 1)
        impossible = fixture("[0,0]", "eq(fdiv(0,x),0)")
        @test solve(impossible).infeasibility_proven
        @test !verifies(impossible, 0)
        guarded = fixture("[0,1]", "eq(if(eq(x,0),1,fdiv(1,x)),1)")
        @test verifies(guarded, 0) && verifies(guarded, 1) && !verifies(guarded, 1//2)
        inactive = fixture("[0,0]", "eq(if(eq(x,0),1,fdiv(1,0)),1)")
        @test solve(inactive).status === :feasible
        attained = fixture("[-1,1]", "eq(fdiv(1,x),-2)";
            objective="<objectives><minimize>x</minimize></objectives>")
        optimum = solve(attained)
        @test optimum.optimality_proven && optimum.objective_bound == -1//2
        @test verify_polynomial_real_solution(attained, optimum.assignment;
            objective_value=-1//2, require_optimality=true, time_limit_sec=60)
        objective = "<objectives><minimize>fdiv(1,x)</minimize></objectives>"
        reciprocal = fixture("[0,2]", "ge(x,0)"; objective)
        best = solve(reciprocal)
        @test best.optimality_proven && best.assignment["x"] == 2 && best.objective_bound == 1//2
        @test verify_polynomial_real_solution(reciprocal, best.assignment;
            objective_value=1//2, require_optimality=true, time_limit_sec=60)
        @test !verifies(reciprocal, 0)

        guarded_entry = coverage_entry(:ncop, :path_certified_guarded_quotient_bound)
        @test guarded_entry.verify_assignment && :z3_exact_polynomial_optimization in guarded_entry.execution_profiles
        for (sense, status, bound) in (("minimize", :infimum, 1//2), ("maximize", :supremum, 1//1))
            open_objective = "<objectives><$sense>fdiv(1,x)</$sense></objectives>"
            limit_model = fixture("]1,2[", "ge(x,0)"; objective=open_objective)
            result = solve(limit_model)
            @test result.status === status && result.objective_bound == bound
            @test result.bound_proven && !result.optimality_proven
            @test verify_polynomial_real_solution(limit_model, result.assignment;
                objective_value=result.objective_value, time_limit_sec=60)
        end

        curve = parse_instance("""
            <instance format="XCSP3" type="NCOP">
              <variables><var id="x" type="real">]1,2[</var><var id="y" type="real">[1,4]</var></variables>
              <constraints><intension>eq(y,pow(x,2))</intension></constraints>
              <objectives><minimize>fdiv(1,y)</minimize></objectives>
            </instance>
            """)
        model = XCSP3._polynomial_model(curve; max_variables=10, max_rows=10)
        started = time_ns()
        run(source; options...) = XCSP3._polynomial_run(source, started, 60, 100000; options...)
        symbols = [model.symbols; XCSP3._POLYNOMIAL_COST]
        witness = (; assignment=Dict("x" => 3//2, "y" => 9//4), cost=4//9)
        @test XCSP3._polynomial_open_bound(model, run, witness, 1//4, symbols) === :infimum

        pole = fixture("]0,1]", "ge(x,0)";
            objective="<objectives><minimize>fdiv(x,x)</minimize></objectives>")
        prepared = XCSP3._polynomial_model(pole; max_variables=10, max_rows=10)
        @test XCSP3._polynomial_open_bound(prepared, run, (; assignment=Dict("x" => 1), cost=1),
            0, [prepared.symbols; XCSP3._POLYNOMIAL_COST]) === :unknown

        removable_entry = coverage_entry(:ncop, :path_certified_removable_quotient_bound)
        @test removable_entry.verify_assignment && :z3_exact_polynomial_optimization in removable_entry.execution_profiles
        for (sense, operation, status) in (("minimize", "add", :infimum),
                ("maximize", "sub", :supremum))
            singular_objective = "<objectives><$sense>fdiv(mul(x,$operation(1,x)),x)</$sense></objectives>"
            singular_model = fixture("]0,1]", "ge(x,0)"; objective=singular_objective)
            result = solve(singular_model)
            @test result.status === status && result.objective_bound == 1
            @test result.bound_proven && !result.optimality_proven && !verifies(singular_model, 0)
            @test verify_polynomial_real_solution(singular_model, result.assignment;
                objective_value=result.objective_value, time_limit_sec=60)
        end

        singular_curve = parse_instance(replace(write_instance(curve),
            "]1,2[" => "]0,2[", "[1,4]" => "[0,4]", "fdiv(1,y)" => "fdiv(mul(y,add(1,x)),y)"))
        curve_model = XCSP3._polynomial_model(singular_curve; max_variables=10, max_rows=10)
        @test XCSP3._polynomial_open_bound(curve_model, run, (; witness..., cost=5//2),
            1, [curve_model.symbols; XCSP3._POLYNOMIAL_COST]) === :infimum
        divergent = fixture("]0,1]", "ge(x,0)"; objective="<objectives><minimize>fdiv(1,x)</minimize></objectives>")
        divergent_model = XCSP3._polynomial_model(divergent; max_variables=10, max_rows=10)
        @test XCSP3._polynomial_singular_bound(divergent_model, run,
            (; assignment=Dict("x" => 1), cost=1), 0) === :unknown
        @test XCSP3._polynomial_unbounded(divergent_model, run,
            (; assignment=Dict("x" => 1), cost=1)) === :unknown
        disconnected_domain = "]0,1/2] [2,3]"
        disconnected = fixture(disconnected_domain, "ge(x,0)";
            objective="<objectives><maximize>fdiv(1,x)</maximize></objectives>")
        disconnected_model = XCSP3._polynomial_model(disconnected; max_variables=10, max_rows=10)
        @test XCSP3._polynomial_unbounded_at_pole(disconnected_model, run,
            (; assignment=Dict("x" => 3), cost=1//3)) === :unbounded
        removable = fixture(disconnected_domain, "ge(x,0)";
            objective="<objectives><minimize>fdiv(mul(x,add(1,x)),x)</minimize></objectives>")
        removable_model = XCSP3._polynomial_model(removable; max_variables=10, max_rows=10)
        @test XCSP3._polynomial_singular_bound(removable_model, run,
            (; assignment=Dict("x" => 3), cost=4), 1) === :infimum
        pole_entry = coverage_entry(:ncop, :path_certified_pole_unboundedness)
        @test pole_entry.verify_assignment && :z3_exact_polynomial_optimization in pole_entry.execution_profiles
        for (sense, numerator) in (("maximize", 1), ("minimize", -1))
            pole_objective = "<objectives><$sense>fdiv($numerator,x)</$sense></objectives>"
            pole_model = fixture("]0,1]", "ge(x,0)"; objective=pole_objective)
            result = solve(pole_model)
            @test result.status === :unbounded && result.unbounded_proven
            @test result.objective_bound === nothing && !result.optimality_proven
            @test verify_polynomial_real_solution(pole_model, result.assignment;
                objective_value=result.objective_value, time_limit_sec=60)

            function decision_only(source; mode=:decision, options...)
                mode === :decision || return (; status=:unknown, values=nothing)
                return run(source; options...)
            end
            prepared_pole = XCSP3._polynomial_model(pole_model; max_variables=10, max_rows=10)
            fallback = XCSP3._solve_polynomial_optimization(prepared_pole, decision_only,
                XCSP3._polynomial_smtlib(prepared_pole), [prepared_pole.symbols; XCSP3._POLYNOMIAL_COST])
            @test fallback.status === :unbounded && fallback.unbounded_proven
        end
    end
end

@testitem "XCSP3 certifies arcsine and arccosine sums against half pi thresholds" tags=[:real_polynomial] begin
    begin
        import z3_jll
        for variant in (:real_asin_sum_half_pi, :real_acos_sum_half_pi, :real_asin_acos_sum_half_pi)
            entry = coverage_entry(:intension, variant)
            @test entry.verify_assignment
            @test entry.execution_profiles == (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)
        end
        function fixture(predicate; objective="")
            kind = isempty(objective) ? "NCSP" : "NCOP"
            parse_instance("""
                <instance format="XCSP3" type="$kind">
                  <variables><var id="x" type="real">[-2,2]</var></variables>
                  <constraints><intension>$predicate</intension></constraints>$objective
                </instance>
                """)
        end
        verifies(model, x) = verify_polynomial_real_solution(model, Dict("x"=>x); time_limit_sec=60)
        positive = "add(asin(x),asin(4/5))"
        negative = "add(asin(x),asin(-4/5))"
        half_pi = "fdiv(PI,2)"
        minus_half_pi = "neg($half_pi)"
        cosine_positive = "add(acos(x),acos(4/5))"
        cosine_negative = "add(acos(x),acos(-4/5))"
        three_half_pi = "mul(3,$half_pi)"
        for (sum_term, threshold, sign, direction) in (
            (positive, half_pi, 1, 1), (negative, minus_half_pi, -1, 1),
            (cosine_positive, half_pi, 1, -1), (cosine_negative, three_half_pi, -1, -1),
        )
            for (operator, compare) in (("eq", ==), ("ne", !=), ("lt", <),
                    ("le", <=), ("gt", >), ("ge", >=))
                model = fixture("$operator($threshold,$sum_term)")
                for (x, order) in ((sign, sign), (sign*3//5, 0), (0, -sign), (-sign, -sign))
                    @test verifies(model, x) == compare(0, direction*order)
                end
                @test !verifies(model, 2sign)
            end
        end
        @test !verifies(fixture("lt(add(asin(x),asin(2)),$half_pi)"), 0)
        @test !verifies(fixture("gt(add(acos(x),acos(2)),$half_pi)"), 0)
        for (sum_term, direction) in (("add(asin(x),acos(4/5))", 1), ("add(acos(x),asin(4/5))", -1))
            for (operator, compare) in (("eq", ==), ("ne", !=), ("lt", <),
                    ("le", <=), ("gt", >), ("ge", >=))
                model = fixture("$operator($half_pi,$sum_term)")
                for (x, order) in ((-1, -1), (4//5, 0), (1, 1))
                    @test verifies(model, x) == compare(0, direction*order)
                end
                @test !verifies(model, 2)
            end
        end
        @test !verifies(fixture("ne(add(asin(2),acos(x)),$half_pi)"), 0)
        for (sum_term, threshold, comparison, sense, status, bound) in (
            (positive, half_pi, "gt", "minimize", :infimum, 3//5),
            (negative, minus_half_pi, "lt", "maximize", :supremum, -3//5),
            (cosine_positive, half_pi, "lt", "minimize", :infimum, 3//5),
            (cosine_negative, three_half_pi, "gt", "maximize", :supremum, -3//5),
            ("add(acos(4/5),asin(x))", half_pi, "gt", "minimize", :infimum, 4//5),
        )
            model = fixture("$comparison($sum_term,$threshold)";
                objective="<objectives><$sense>x</$sense></objectives>")
            result = solve_real(model; polynomial_fallback=true, time_limit_sec=60)
            @test result.status === status && result.bound_proven && !result.optimality_proven
            @test result.objective_bound == bound
            @test verifies(model, result.assignment["x"])
            @test !verifies(model, bound)
        end
    end
end

@testitem "XCSP3 compares exponential and logarithmic terms via monotonicity" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function check_profile(variant)
            entry = coverage_entry(:intension, variant)
            @test entry.verify_assignment && :z3_exact_polynomial_satisfaction in entry.execution_profiles
        end
        function fixture(predicate; domain="[-4,4]")
            parse_instance("""
                <instance format="XCSP3" type="NCSP">
                  <variables><var id="x" type="real">$domain</var></variables>
                  <constraints><intension>$predicate</intension></constraints>
                </instance>
                """)
        end
        verifies(model, x) = verify_polynomial_real_solution(model, Dict("x" => x); time_limit_sec=60)
        exponential = fixture("eq(exp(x),exp(2))")
        @test solve_real(exponential; polynomial_fallback=true, time_limit_sec=60).assignment["x"] == 2
        @test !verifies(exponential, 1)
        check_profile(:exact_transcendental_comparison_reductions)
        exponential_difference = fixture("gt(0,sub(exp(x),exp(2)))")
        @test verifies(exponential_difference, 1) && !verifies(exponential_difference, 2)
        logarithmic_difference = fixture("eq(sub(ln(x),ln(2)),0)")
        @test verifies(logarithmic_difference, 2) && !verifies(logarithmic_difference, 0)
        check_profile(:real_transcendental_difference_to_zero)
        @test verifies(fixture("eq(sub(cosh(x),cosh(2)),0)"), -2)
        inverse_sine = fixture("eq(add(asin(x),asin(1/2)),0)")
        @test verifies(inverse_sine, -1//2) && !verifies(inverse_sine, -2)
        inverse_tangent = fixture("lt(add(atan(x),atan(2)),0)")
        @test verifies(inverse_tangent, -3) && !verifies(inverse_tangent, -2)
        check_profile(:real_inverse_trigonometric_sum_identity)
        positive_half_pi = fixture("gt(add(atan(x),atan(2)),fdiv(PI,2))")
        @test verifies(positive_half_pi, 1) && !verifies(positive_half_pi, 1//2) && !verifies(positive_half_pi, -2)
        negative_half_pi = fixture("lt(add(atan(x),atan(-2)),neg(fdiv(PI,2)))")
        @test verifies(negative_half_pi, -1) && !verifies(negative_half_pi, -1//2) && !verifies(negative_half_pi, 2)
        @test verifies(fixture("eq(add(atan(x),atan(2)),fdiv(PI,2))"), 1//2)
        positive_quarter_pi = fixture("gt(add(atan(x),atan(1/2)),fdiv(PI,4))")
        @test verifies(positive_quarter_pi, 1) && verifies(positive_quarter_pi, 3) &&
            !verifies(positive_quarter_pi, 1//3) && !verifies(positive_quarter_pi, -1)
        @test verifies(fixture("eq(add(atan(x),atan(1/2)),fdiv(PI,4))"), 1//3)
        @test verifies(fixture("eq(add(atan(x),atan(-1/2)),neg(fdiv(PI,4)))"), -1//3)
        check_profile(:real_atan_sum_angle_threshold)
        variable_angle = fixture("eq(add(atan(x),atan(1/2)),atan(add(x,2)))")
        @test verifies(variable_angle, 1) && verifies(variable_angle, -3) && !verifies(variable_angle, 0)
        crossed_half_pi = fixture("gt(add(atan(x),atan(x)),atan(add(x,1)))")
        @test verifies(crossed_half_pi, 1) && !verifies(crossed_half_pi, -1)
        @test !verifies(fixture("lt(add(atan(x),atan(1)),atan(fdiv(1,x)))"), 0)
        check_profile(:real_atan_sum_variable_threshold)
        inverse_cosine = fixture("gt(add(acos(x),acos(1/2)),PI)")
        @test verifies(inverse_cosine, -1) && !verifies(inverse_cosine, -1//2) && !verifies(inverse_cosine, -2)
        ratio = fixture("gt(1,fdiv(cosh(x),cosh(2)))")
        @test verifies(ratio, -1) && !verifies(ratio, -2) && !verifies(ratio, 3)
        @test verifies(fixture("eq(fdiv(cosh(x),cosh(2)),1)"), -2)
        @test !verifies(fixture("lt(fdiv(tanh(0),cosh(fdiv(1,x))),1)"), 0)
        check_profile(:real_positive_transcendental_quotient_to_one)
        anchor = fixture("gt(1,exp(x))")
        @test verifies(anchor, -1) && !verifies(anchor, 0)
        @test verifies(fixture("gt(exp(x),0)"), -4)
        @test verifies(fixture("lt(-1,exp(x))"), 4)
        @test verifies(fixture("gt(cosh(x),0)"), 0)
        @test verifies(fixture("lt(tanh(x),1)"), 4)
        @test verifies(fixture("lt(-1,tanh(x))"), -4)
        @test verifies(fixture("gt(cosh(neg(x)),tanh(x))"), 4)
        @test verifies(fixture("lt(sinh(add(x,1)),cosh(add(x,1)))"), -4)
        @test verifies(fixture("lt(tanh(x),sinh(x))"), 1)
        @test !verifies(fixture("lt(tanh(x),sinh(x))"), -1)
        @test verifies(fixture("eq(sinh(x),tanh(x))"), 0)
        minimum_cosh = fixture("eq(add(cosh(x),cosh(neg(x)),cosh(0)),3)")
        @test verifies(minimum_cosh, 0) && !verifies(minimum_cosh, 1)
        chained_cosh = fixture("eq(add(cosh(x),cosh(0)),add(x,2),2)")
        @test verifies(chained_cosh, 0) && !verifies(chained_cosh, 1)
        strict_cosh = fixture("lt(2,add(cosh(x),cosh(0)))")
        @test verifies(strict_cosh, -1) && !verifies(strict_cosh, 0)
        tanh_range = "add(tanh(x),tanh(add(x,1)),tanh(sub(x,1)),2)"
        @test verifies(fixture("lt($tanh_range,5)"), 4)
        @test verifies(fixture("lt(-1,$tanh_range)"), -4)
        @test solve_real(fixture("eq($tanh_range,5)"); polynomial_fallback=true,
            time_limit_sec=60).infeasibility_proven
        @test !verifies(fixture("lt(add(tanh(fdiv(1,x)),tanh(1)),2)"), 0)
        @test !verifies(fixture("gt(add(cosh(fdiv(1,x)),cosh(0)),1)"), 0)
        @test solve_real(fixture("lt(add(cosh(x),cosh(0)),2)"); polynomial_fallback=true,
            time_limit_sec=60).infeasibility_proven
        check_profile(:real_hyperbolic_sum_bounds)
        for kind in ("sinh", "tanh")
            summed = fixture("gt(0,add($kind(x),$kind(2)))")
            @test verifies(summed, -3) && !verifies(summed, -2) && !verifies(summed, -1)
            @test verifies(fixture("eq(add($kind(x),$kind(2)),0)"), -2)
            chained_sum = fixture("eq(add($kind(x),$kind(2)),add(x,2),0)")
            @test verifies(chained_sum, -2) && !verifies(chained_sum, -1)
            @test !verifies(fixture("eq(add($kind(fdiv(1,x)),$kind(fdiv(-1,x))),0)"), 0)
        end
        @test verifies(fixture("lt(sinh(neg(x)),cosh(x))"), -4)
        opposite = fixture("gt(tanh(neg(x)),sinh(x))")
        @test verifies(opposite, -1) && !verifies(opposite, 0) && !verifies(opposite, 1)
        @test verifies(fixture("lt(sinh(neg(x)),tanh(x))"), 1)
        @test !verifies(fixture("lt(sinh(fdiv(1,x)),cosh(neg(fdiv(1,x))))"), 0)
        @test verifies(fixture("eq(sub(sqr(cosh(x)),pow(sinh(x),2)),1)"), 2)
        @test verifies(fixture("eq(sub(sqr(cosh(neg(x))),sqr(sinh(x))),1)"), 2)
        @test verifies(fixture("lt(sub(pow(sinh(x),2),sqr(cosh(x))),0)"), -2)
        identity = fixture("eq(sub(sqr(cosh(fdiv(1,x))),sqr(sinh(fdiv(1,x)))),1)")
        @test verifies(identity, 2) && !verifies(identity, 0)
        opposite_identity = fixture("eq(sub(sqr(cosh(fdiv(1,x))),sqr(sinh(neg(fdiv(1,x))))),1)")
        @test verifies(opposite_identity, 2) && !verifies(opposite_identity, 0)
        @test solve_real(fixture("eq(sub(sqr(cosh(x)),sqr(sinh(x))),0)");
            polynomial_fallback=true, time_limit_sec=60).infeasibility_proven
        square_entry = coverage_entry(:intension, :real_hyperbolic_square_difference)
        @test square_entry.verify_assignment
        @test :z3_exact_polynomial_satisfaction in square_entry.execution_profiles
        @test :z3_exact_polynomial_optimization in square_entry.execution_profiles
        hyperbolic_entry = coverage_entry(:intension, :real_hyperbolic_shared_or_opposite_arguments)
        @test hyperbolic_entry.verify_assignment
        @test :z3_exact_polynomial_satisfaction in hyperbolic_entry.execution_profiles
        @test :z3_exact_polynomial_optimization in hyperbolic_entry.execution_profiles
        source = parse_instance("""
            <instance format="XCSP3" type="NCOP">
              <variables><var id="x" type="real">[-4,4]</var></variables>
              <constraints><intension>ge(tanh(neg(x)),sinh(x))</intension></constraints>
              <objectives><maximize>x</maximize></objectives>
            </instance>
            """)
        generated = parse_instance(write_instance(source; preserve_structure=false))
        replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
        optimum = solve_polynomial_real(replay; time_limit_sec=60)
        @test optimum.optimality_proven && optimum.objective_value == optimum.objective_bound == 0
        @test verify_polynomial_real_solution(source, optimum.assignment;
            objective_value=0, require_optimality=true, time_limit_sec=60)
        identity_objective = parse_instance("""
            <instance format="XCSP3" type="NCOP">
              <variables><var id="x" type="real">[1,2]</var></variables>
              <constraints/>
              <objectives><minimize>add(x,sub(sqr(cosh(x)),sqr(sinh(x))))</minimize></objectives>
            </instance>
            """)
        identity_optimum = solve_polynomial_real(identity_objective; time_limit_sec=60)
        @test identity_optimum.optimality_proven && identity_optimum.objective_bound == 2
        @test verify_polynomial_real_solution(identity_objective, identity_optimum.assignment;
            objective_value=2, require_optimality=true, time_limit_sec=60)
        @test !verifies(fixture("gt(cosh(0),tanh(fdiv(1,x)))"), 0)
        @test solve_real(fixture("eq(cosh(x),sinh(x))"); polynomial_fallback=true,
            time_limit_sec=60).infeasibility_proven
        @test verifies(fixture("gt(acos(x),-1)"), 1)
        @test !verifies(fixture("gt(acos(x),-1)"), 2)
        impossible = solve_real(fixture("eq(tanh(x),1)"); polynomial_fallback=true, time_limit_sec=60)
        @test impossible.infeasibility_proven
        chained = fixture("eq(exp(x),exp(2),exp(2))")
        @test verifies(chained, 2) && !verifies(chained, 1)
        combined = fixture("eq(fdiv(mul(exp(x),exp(3)),exp(1)),exp(4))")
        @test verifies(combined, 2) && !verifies(combined, 0)
        guarded_product = fixture("gt(mul(exp(fdiv(1,x)),exp(x)),0)")
        @test verifies(guarded_product, 1) && !verifies(guarded_product, 0)
        logarithm = fixture("lt(ln(x),ln(2))")
        @test verifies(logarithm, 1) && !verifies(logarithm, 0) && !verifies(logarithm, 2)
        logarithm_sum = fixture("eq(add(ln(x),ln(x)),ln(4))")
        @test verifies(logarithm_sum, 2) && !verifies(logarithm_sum, -2)
        logarithm_difference = fixture("lt(0,sub(log(x,1/2),log(2,1/2)))")
        @test verifies(logarithm_difference, 1) && !verifies(logarithm_difference, 2) &&
            !verifies(logarithm_difference, 0)
        logarithm_cancellation = fixture("eq(add(ln(x),neg(ln(x))),0)")
        @test verifies(logarithm_cancellation, 1) && !verifies(logarithm_cancellation, -1)
        fractional_sum = fixture("eq(add(log(x,4),log(2,4)),1/2)")
        @test verifies(fractional_sum, 1) && !verifies(fractional_sum, 2)
        decreasing_sum = fixture("lt(sub(log(x,1/4),log(2,1/4)),-1/2)")
        @test !verifies(decreasing_sum, 4) && !verifies(decreasing_sum, 0)
        cross_base = fixture("eq(add(log(x,4),log(2,4)),log(1/8,1/8))")
        @test verifies(cross_base, 2) && !verifies(cross_base, 1) && !verifies(cross_base, -2)
        negated = fixture("not(gt(ln(x),0))")
        @test verifies(negated, 1) && !verifies(negated, -1)
        guarded = fixture("eq(if(le(x,0),0,if(gt(ln(x),0),1,0)),0)")
        @test verifies(guarded, -1) && verifies(guarded, 1) && !verifies(guarded, 2)
        hyperbolic = fixture("lt(cosh(x),cosh(-2))")
        @test verifies(hyperbolic, 1) && !verifies(hyperbolic, -2) && !verifies(hyperbolic, 3)
        for expression in ("lt(sinh(x),0)", "gt(0,tanh(x))", "lt(atan(x),atan(0))")
            model = fixture(expression)
            @test verifies(model, -2) && !verifies(model, 1)
        end
        inverse = fixture("lt(acos(x),acos(0))")
        @test verifies(inverse, 1//2) && !verifies(inverse, -1//2) && !verifies(inverse, 2)
        arcsine = fixture("le(asin(x),0)")
        @test verifies(arcsine, -1) && !verifies(arcsine, -2)
        angle = fixture("eq(asin(x),atan(3/4))")
        @test verifies(angle, 3//5) && !verifies(angle, -3//5)
        @test solve_real(angle; polynomial_fallback=true, time_limit_sec=60).assignment["x"] == 3//5
        reversed_angle = fixture("gt(atan(-3/4),asin(x))")
        @test verifies(reversed_angle, -1) && !verifies(reversed_angle, -3//5) &&
            !verifies(reversed_angle, -2)
        check_profile(:real_arcsine_arctangent_comparison)
        cosine_angle = fixture("eq(acos(x),atan(3/4))")
        @test verifies(cosine_angle, 4//5) && !verifies(cosine_angle, -4//5)
        @test solve_real(cosine_angle; polynomial_fallback=true, time_limit_sec=60).assignment["x"] == 4//5
        reversed_cosine = fixture("le(asin(3/5),acos(x))")
        @test verifies(reversed_cosine, -1) && verifies(reversed_cosine, 4//5) &&
            !verifies(reversed_cosine, 1)
        @test verifies(fixture("gt(acos(x),asin(-1))"), 1)
        @test !verifies(fixture("gt(acos(x),asin(-2))"), 1)
        check_profile(:real_arccosine_cross_comparison)
        sine = fixture("eq(sin(x),sin(1/2),sin(1/2))"; domain="[-3/2,3/2]")
        @test verifies(sine, 1//2) && !verifies(sine, -1//2)
        cosine = fixture("gt(cos(x),cos(-2))"; domain="[-3,3]")
        @test verifies(cosine, -1) && !verifies(cosine, 2)
        @test verifies(fixture("eq(cos(x),1)"; domain="[-3,3]"), 0)
        tangent = fixture("lt(0,tan(add(x,1/2)))"; domain="[-1,1]")
        @test verifies(tangent, 1//2) && !verifies(tangent, -1//2)
        @test_throws ArgumentError XCSP3._polynomial_model(fixture("lt(tan(x),0)");
            max_variables=10, max_rows=10)
        check_profile(:real_principal_trigonometric_comparisons)
        shifted_sine = fixture("lt(sin(x),sin(3))"; domain="[2,4]")
        @test verifies(shifted_sine, 4) && !verifies(shifted_sine, 2)
        shifted_cosine = fixture("gt(cos(x),cos(9/2))"; domain="[4,5]")
        @test verifies(shifted_cosine, 5) && !verifies(shifted_cosine, 4)
        shifted_tangent = fixture("lt(tan(x),tan(-3))"; domain="[-4,-2]")
        @test verifies(shifted_tangent, -4) && !verifies(shifted_tangent, -2)
        crossing_pole = fixture("lt(tan(x),tan(4))"; domain="[4,5]")
        @test_throws ArgumentError XCSP3._polynomial_model(crossing_pole; max_variables=10, max_rows=10)
        check_profile(:real_shifted_trigonometric_comparisons)
        log_base = fixture("lt(log(x,1/2),log(1,1/2))")
        @test verifies(log_base, 2) && !verifies(log_base, 1//2) && !verifies(log_base, 0)
        related_bases = fixture("eq(log(x,4),log(2,8))")
        witness = solve_real(related_bases; polynomial_fallback=true, time_limit_sec=60)
        @test verifies(related_bases, witness.assignment["x"])
        @test !verifies(related_bases, 1)
        reciprocal_base = fixture("lt(log(x,1/4),log(1/8,8))")
        @test !verifies(reciprocal_base, 4) && !verifies(reciprocal_base, 0)
        reversed = fixture("lt(log(2,8),log(x,1/4))")
        @test verifies(reversed, 1//2) && !verifies(reversed, 1)
        both_decreasing = fixture("eq(log(x,1/4),log(1/8,1/8))")
        @test verifies(both_decreasing, 1//4) && !verifies(both_decreasing, 4)
        @test !verifies(fixture("eq(log(x,1),log(2,8))"), 1)
        @test XCSP3._polynomial_common_log_power(big(2)//1, big(3)//1) === nothing
        log_anchor = fixture("ge(1,log(x,2))")
        @test verifies(log_anchor, 2) && !verifies(log_anchor, 3)
        fractional_log = fixture("ge(log(x,1/4),-1/2)")
        @test verifies(fractional_log, 2) && !verifies(fractional_log, 3) && !verifies(fractional_log, 0)
        negative_log = fixture("eq(log(x,1/2),-1)")
        @test verifies(negative_log, 2) && !verifies(negative_log, 1)
        invalid_base = fixture("eq(log(x,1),0)")
        @test !verifies(invalid_base, 1)
        inverse_pair = fixture("eq(exp(ln(x)),1)")
        @test verifies(inverse_pair, 1) && !verifies(inverse_pair, 0)
        inverse_arithmetic = fixture("eq(add(ln(exp(x)),2),1)")
        @test verifies(inverse_arithmetic, -1) && !verifies(inverse_arithmetic, 1)
        trig_inverse = fixture("and(eq(sin(asin(x)),x),eq(cos(acos(x)),x),eq(tan(atan(x)),x))")
        @test verifies(trig_inverse, -1) && verifies(trig_inverse, 1) && !verifies(trig_inverse, 2)
        pythagorean = fixture("eq(add(pow(sin(neg(x)),2),sqr(cos(x))),1)")
        @test verifies(pythagorean, 0) && verifies(pythagorean, 3)
        guarded_identity = fixture("eq(add(sqr(cos(fdiv(1,x))),sqr(sin(fdiv(1,x)))),1)")
        @test verifies(guarded_identity, 2) && !verifies(guarded_identity, 0)
        @test solve_real(fixture("eq(add(sqr(cos(x)),sqr(sin(x))),0)");
            polynomial_fallback=true, time_limit_sec=60).infeasibility_proven
        check_profile(:real_trigonometric_square_sum)
        unrestricted_tangent = fixture("eq(add(tan(atan(x)),1),-2)")
        @test verifies(unrestricted_tangent, -3) && !verifies(unrestricted_tangent, 3)
        guarded_trig = fixture("eq(if(gt(x,1),2,sin(asin(x))),2)")
        @test verifies(guarded_trig, 3) && !verifies(guarded_trig, -2)
        @test verifies(fixture("eq(sin(atan(x)),3/5)"), 3//4)
        @test verifies(fixture("eq(cos(atan(x)),4/5)"), -3//4)
        @test verifies(fixture("eq(sin(acos(x)),4/5)"), -3//5)
        @test verifies(fixture("eq(cos(asin(x)),4/5)"), 3//5)
        tangent_sine = fixture("le(tan(asin(x)),1)")
        @test verifies(tangent_sine, -3//5) && !verifies(tangent_sine, -1) &&
            !verifies(tangent_sine, 2)
        tangent_cosine = fixture("eq(tan(acos(x)),-4/3)")
        @test verifies(tangent_cosine, -3//5) && !verifies(tangent_cosine, 0)
        inactive_pole = fixture("eq(if(eq(x,0),1,tan(acos(x))),1)")
        @test verifies(inactive_pole, 0)
        check_profile(:real_cross_trigonometric_compositions)
    end
end

@testitem "XCSP3 real roots in arithmetic are projected onto source variables" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(predicate)
            parse_instance("""
                <instance format="XCSP3" type="NCSP">
                  <variables><var id="x" type="real">[-4,4]</var></variables>
                  <constraints><intension>$predicate</intension></constraints>
                </instance>
                """)
        end
        model = fixture("eq(mul(sqrt(x),sqrt(add(x,5))),6)")
        result = solve_real(model; polynomial_fallback=true, time_limit_sec=60)
        @test result.status === :feasible && result.assignment == Dict("x" => 4)
        @test verify_polynomial_real_solution(model, result.assignment; time_limit_sec=60)
        @test !verify_polynomial_real_solution(model, Dict("x" => -4); time_limit_sec=60)
        guarded = fixture("eq(if(lt(x,0),0,mul(sqrt(x),sqrt(add(x,5)))),0)")
        @test verify_polynomial_real_solution(guarded, Dict("x" => -4); time_limit_sec=60)
        odd_power = fixture("eq(pow(x,2/3),1)")
        @test verify_polynomial_real_solution(odd_power, Dict("x" => -1); time_limit_sec=60)
        @test verify_polynomial_real_solution(odd_power, Dict("x" => 1); time_limit_sec=60)
        reciprocal_power = fixture("eq(pow(x,-1/2),1/2)")
        @test verify_polynomial_real_solution(reciprocal_power, Dict("x" => 4); time_limit_sec=60)
        @test !verify_polynomial_real_solution(reciprocal_power, Dict("x" => -4); time_limit_sec=60)
        @test !verify_polynomial_real_solution(reciprocal_power, Dict("x" => 0); time_limit_sec=60)

        radical_entry = coverage_entry(:ncop, :path_certified_bound_with_radical_auxiliaries)
        @test radical_entry.verify_assignment && :z3_exact_polynomial_optimization in radical_entry.execution_profiles
        bounded = parse_instance("""
            <instance format="XCSP3" type="NCOP">
              <variables><var id="x" type="real">]0,1]</var></variables>
              <constraints/>
              <objectives><minimize>add(sqrt(x),1)</minimize></objectives>
            </instance>
            """)
        replay = parse_instance_json(write_instance_json(bounded; preserve_structure=false))
        solved = solve_polynomial_real(replay; time_limit_sec=60)
        @test solved.status === :infimum && solved.bound_proven && !solved.optimality_proven
        @test solved.objective_bound == 1
        @test verify_polynomial_real_solution(bounded, solved.assignment;
            objective_value=solved.objective_value, time_limit_sec=60)
        prepared = XCSP3._polynomial_model(bounded; max_variables=10, max_rows=10)
        started = time_ns()
        run(source; options...) = XCSP3._polynomial_run(source, started, 60, 100000; options...)
        witness = (; assignment=Dict("x" => 1), cost=2)
        @test XCSP3._polynomial_open_bound(prepared, run, witness, 1,
            [prepared.symbols; XCSP3._POLYNOMIAL_COST]) === :infimum
        parameter = XCSP3._POLYNOMIAL_PARAMETER
        feasible = XCSP3._polynomial_connective("and", prepared.assertions)
        counterexample = XCSP3._polynomial_check_path(prepared, run, ["(- $parameter)"],
            "(and (< 0.0 $parameter) (<= $parameter 1.0))", feasible)
        @test counterexample.status === :feasible
    end
end

@testitem "XCSP3 bounded real remainder follows signed truncation" tags=[:real_polynomial] begin
    begin
        import z3_jll
        model = parse_instance("""
            <instance format="XCSP3" type="NCSP">
              <variables><var id="x" type="real">[-4,4]</var><var id="y" type="real">[-2,2]</var></variables>
              <constraints><intension>eq(y,fmod(x,-2))</intension></constraints>
            </instance>
            """)
        for x in (-4, -3, -2, -3//2, 0, 3//2, 2, 3, 4)
            expected = rem(x, -2)
            @test verify_polynomial_real_solution(model, Dict("x" => x, "y" => expected); time_limit_sec=60)
            @test !verify_polynomial_real_solution(model, Dict("x" => x, "y" => expected + 1//4); time_limit_sec=60)
        end
        @test solve_real(model; polynomial_fallback=true, time_limit_sec=60).status === :feasible
        @test solve_polynomial_real(model; max_rows=4, time_limit_sec=60).status === :row_limit
        affine = parse_instance(replace(write_instance(model), "fmod(x,-2)" => "fmod(sub(1,mul(2,x)),-2)"))
        for x in (-4, -1//2, 1//2, 4)
            expected = rem(1 - 2x, -2)
            @test verify_polynomial_real_solution(affine, Dict("x" => x, "y" => expected); time_limit_sec=60)
        end
        variable_divisor = parse_instance(replace(write_instance(model), "fmod(x,-2)" => "fmod(x,sub(-5,x))"))
        for x in (-4, -7//2, 1//2)
            expected = rem(x, -5 - x)
            @test verify_polynomial_real_solution(variable_divisor, Dict("x" => x, "y" => expected); time_limit_sec=60)
            @test !verify_polynomial_real_solution(variable_divisor, Dict("x" => x, "y" => expected + 1//4); time_limit_sec=60)
        end
        crosses_zero = parse_instance(replace(write_instance(model), "fmod(x,-2)" => "fmod(x,y)"))
        @test_throws ArgumentError solve_polynomial_real(crosses_zero; time_limit_sec=60)
        signed_divisor = parse_instance(replace(write_instance(model), "</variables>" =>
            "<var id=\"d\" type=\"real\">[-2,-1] [1,2]</var></variables>", "fmod(x,-2)" => "fmod(x,d)"))
        for d in (-3//2, 3//2)
            point = Dict("x" => -4, "y" => -1, "d" => d)
            @test verify_polynomial_real_solution(signed_divisor, point; time_limit_sec=60)
            point["y"] = 1
            @test !verify_polynomial_real_solution(signed_divisor, point; time_limit_sec=60)
        end
    end
end

@testitem "XCSP3 remainder with a bounded product dividend keeps exact optima" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(xdomain, ydomain, dividend, divisor="2"; sense=nothing)
            kind = isnothing(sense) ? "NCSP" : "NCOP"
            objective = isnothing(sense) ? "" : "<objectives><$sense>y</$sense></objectives>"
            parse_instance("""
                <instance format="XCSP3" type="$kind">
                  <variables><var id="x" type="real">$xdomain</var><var id="y" type="real">$ydomain</var></variables>
                  <constraints><intension>eq(y,fmod($dividend,$divisor))</intension></constraints>
                  $objective
                </instance>
                """)
        end
        real_declaration(id, bounds) = GenericVariable(id, :real,
            CoreElement("var", Dict("id" => id, "type" => "real"), bounds, CoreElement[]))
        variables = [real_declaration("x", "[3/2,7/4]"), real_declaration("y", "[1/4,17/16]")]
        attributes = Dict("id" => "remainder")
        predicate = CoreElement("intension", attributes, "eq(y,fmod(mul(x,x),2))", CoreElement[])
        constraints = [CoreConstraint("remainder", :intension, (element=predicate,), copy(attributes))]
        entry = coverage_entry(:intension, :bounded_affine_product_real_remainder_dividend)
        @test entry.generate && entry.validate && entry.verify_assignment
        @test :z3_exact_polynomial_optimization in entry.execution_profiles
        for (objective, x, cost) in ((MinimizeObjective("cost", "y"), 3//2, 1//4),
                (MaximizeObjective("cost", "y"), 7//4, 17//16))
            local source = Instance(; type="NCOP", variables, constraints, objectives=[objective])
            local xml = parse_instance(write_instance(source; preserve_structure=false))
            local replay = parse_instance_json(write_instance_json(xml; preserve_structure=false))
            expected = Dict("x" => x, "y" => cost)
            @test verify_polynomial_real_solution(source, expected;
                objective_value=cost, require_optimality=true, time_limit_sec=60)
            for model in (source, xml, replay)
                local solved = solve_polynomial_real(model; time_limit_sec=60)
                @test solved.optimality_proven && solved.objective_value == cost
                @test verify_polynomial_real_solution(source, solved.assignment;
                    objective_value=cost, time_limit_sec=60)
            end
        end
        signed = fixture("[-2,2]", "[-2,2]", "mul(x,sub(x,3))")
        for x in (-2, -1, 0, 3//2, 2)
            y = rem(x * (x - 3), 2)
            @test verify_polynomial_real_solution(signed, Dict("x" => x, "y" => y); time_limit_sec=60)
            @test !verify_polynomial_real_solution(signed, Dict("x" => x, "y" => y + 1//4); time_limit_sec=60)
        end
        budgeted = fixture("[0,4]", "[0,2]", "mul(x,x)")
        limited = solve_polynomial_real(budgeted; max_rows=4, time_limit_sec=60)
        @test limited.status === :row_limit
        @test limited.assignment === nothing
        @test !limited.bound_proven && !limited.optimality_proven && !limited.infeasibility_proven
        unbounded = fixture("]-infinity,+infinity[", "[0,2]", "mul(x,x)")
        @test_throws ArgumentError solve_polynomial_real(unbounded; time_limit_sec=60)
        for (sense, cost) in (("minimize", 0), ("maximize", 2)),
                divisor in ("add(sqr(x),1)", "neg(add(sqr(x),1))")
            model = fixture("[1,2]", "[0,2]", "add(sqr(x),3)", divisor; sense)
            local replay = parse_instance_json(write_instance_json(model; preserve_structure=false))
            local solved = solve_polynomial_real(replay; time_limit_sec=60)
            @test solved.optimality_proven && solved.objective_value == cost
            @test verify_polynomial_real_solution(model, solved.assignment;
                objective_value=cost, require_optimality=true, time_limit_sec=60)
            @test !verify_polynomial_real_solution(model, Dict("x" => 1, "y" => 2); time_limit_sec=60)
        end
        composed_entry = coverage_entry(:intension, :bounded_polynomial_real_remainder_operands)
        @test composed_entry.generate && composed_entry.validate && composed_entry.verify_assignment
        @test all(in(composed_entry.execution_profiles),
            (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
        variables = [real_declaration("x", "[1,2]"), real_declaration("y", "[0,3]")]
        predicate = CoreElement("intension", attributes,
            "eq(y,fmod(sub(mul(x,sqr(x)),1),add(sqr(x),1)))", CoreElement[])
        constraints = [CoreConstraint("remainder", :intension, (element=predicate,), copy(attributes))]
        source = Instance(; type="NCSP", variables, constraints)
        xml = parse_instance(write_instance(source; preserve_structure=false))
        replay = parse_instance_json(write_instance_json(xml; preserve_structure=false))
        for model in (source, xml, replay)
            local solved = solve_polynomial_real(model; time_limit_sec=60)
            @test verify_polynomial_real_solution(source, solved.assignment; time_limit_sec=60)
            @test verify_polynomial_real_solution(model, Dict("x" => 3//2, "y" => 19//8); time_limit_sec=60)
            @test !verify_polynomial_real_solution(model, Dict("x" => 3//2, "y" => 2); time_limit_sec=60)
        end
        crossing = fixture("[0,2]", "[0,2]", "add(sqr(x),3)", "sub(sqr(x),1)")
        @test_throws ArgumentError("XCSP3 exact real remainder requires a divisor bounded away from zero") solve_polynomial_real(
            crossing; time_limit_sec=60)
        clamped = fixture("[-1,1]", "[0,2]", "min(dist(sqr(x),2),abs(sub(sqr(x),3)))",
            "max(3,sqr(x))"; sense="maximize")
        solved = solve_polynomial_real(clamped; time_limit_sec=60)
        @test solved.optimality_proven && solved.objective_value == 2
        @test verify_polynomial_real_solution(clamped, solved.assignment;
            objective_value=2, require_optimality=true, time_limit_sec=60)
        quotients = fixture("[1,2]", "[0,2]", "fdiv(add(sqr(x),3),add(sqr(x),1))",
            "fdiv(add(sqr(x),4),neg(add(sqr(x),1)))"; sense="maximize")
        solved = solve_polynomial_real(quotients; time_limit_sec=60)
        @test solved.optimality_proven && solved.objective_value == 2
        @test verify_polynomial_real_solution(quotients, solved.assignment;
            objective_value=2, require_optimality=true, time_limit_sec=60)
        @test verify_polynomial_real_solution(quotients, Dict("x" => 2, "y" => 7//5); time_limit_sec=60)
        @test !verify_polynomial_real_solution(quotients, Dict("x" => 2, "y" => 2); time_limit_sec=60)
        singular = fixture("[0,2]", "[0,2]", "fdiv(1,sub(sqr(x),1))")
        @test_throws ArgumentError("XCSP3 exact real remainder requires a quotient denominator bounded away from zero") solve_polynomial_real(
            singular; time_limit_sec=60)
        conditional = fixture("[-1,1]", "[0,2]", "if(lt(x,0),4,2)", "if(lt(x,0),2,3)"; sense="maximize")
        solved = solve_polynomial_real(conditional; time_limit_sec=60)
        @test solved.optimality_proven && solved.objective_value == 2
        @test verify_polynomial_real_solution(conditional, solved.assignment;
            objective_value=2, require_optimality=true, time_limit_sec=60)
        @test verify_polynomial_real_solution(conditional, Dict("x" => -1, "y" => 0); time_limit_sec=60)
        @test !verify_polynomial_real_solution(conditional, Dict("x" => -1, "y" => 2); time_limit_sec=60)
        @test verify_polynomial_real_solution(conditional, Dict("x" => 0, "y" => 2); time_limit_sec=60)
        for (domain, dividend, divisor, expected) in (
                ("[-2,1]", "pow(x,3)", "add(pow(x,4),9)", -8),
                ("[-2,2]", "pow(x,4)", "17", 0),
                ("[-2,-1]", "pow(x,-3)", "2", -1),
                ("[-2,2]", "pow(x,0)", "2", 1))
            powered = fixture(domain, "[-8,16]", dividend, divisor; sense="minimize")
            local solved = solve_polynomial_real(powered; time_limit_sec=60)
            @test solved.optimality_proven && solved.objective_value == expected
            @test verify_polynomial_real_solution(powered, solved.assignment;
                objective_value=expected, require_optimality=true, time_limit_sec=60)
        end
        @test_throws ArgumentError("XCSP3 exact real remainder requires a negative power base bounded away from zero") solve_polynomial_real(
            fixture("[-1,1]", "[-1,1]", "pow(x,-1)"); time_limit_sec=60)
        @test_throws ArgumentError("XCSP3 exact real remainder power bound exceeds the rational size limit") solve_polynomial_real(
            fixture("[1,2]", "[0,2]", "pow(x,1048576)"); time_limit_sec=60)
    end
end

@testitem "XCSP3 real specialized extrema use exact coefficients" tags=[:real_polynomial] begin
    begin
        import z3_jll
        entry = coverage_entry(:specialized_objective, :real_weighted_extrema)
        @test all(in(entry.execution_profiles), (:exact_rational_affine, :z3_exact_polynomial_optimization))
        for (sense, kind, coefficients, bound) in (
                ("minimize", "maximum", "1/2 1", 4//3),
                ("maximize", "minimum", "1/2 1", 4//3),
                ("maximize", "maximum", "1/2 1", 3//1),
                ("minimize", "minimum", "1/2 1", 1//2),
                ("maximize", "minimum", "-1/2 -1", -4//3),
                ("minimize", "maximum", "0 1", 1//1))
            model = parse_instance("""
                <instance format="XCSP3" type="NCOP">
                  <variables><var id="x" type="real">[1,3]</var><var id="y" type="real">[1,3]</var></variables>
                  <constraints><intension>eq(add(x,y),4)</intension></constraints>
                  <objectives><$sense type="$kind"><list>x y</list><coeffs>$coefficients</coeffs></$sense></objectives>
                </instance>
                """)
            xml = parse_instance(write_instance(model; preserve_structure=false))
            replay = parse_instance_json(write_instance_json(xml; preserve_structure=false))
            affine = solve_real(replay; time_limit_sec=60)
            result = solve_polynomial_real(replay; time_limit_sec=60)
            @test affine.optimality_proven && affine.objective_bound == bound
            @test result.optimality_proven && result.objective_bound == bound
            @test verify_real_solution(model, affine.assignment) == (; feasible=true, objective_value=bound)
            @test verify_polynomial_real_solution(model, result.assignment;
                objective_value=bound, require_optimality=true, time_limit_sec=60)
            @test !verify_polynomial_real_solution(model, result.assignment;
                objective_value=bound + 1, time_limit_sec=60)
        end
        variable_weights = parse_instance("""
            <instance format="XCSP3" type="NCOP"><variables>
              <var id="x" type="real">[1,3]</var><var id="y" type="real">[1,3]</var>
              <var id="w" type="real">[1,2]</var><var id="t" type="real">[1,1]</var>
            </variables><constraints><intension>eq(add(x,y),4)</intension></constraints>
            <objectives><maximize type="minimum"><list>x y</list><coeffs>w t</coeffs></maximize></objectives>
            </instance>
            """)
        variable_replay = parse_instance_json(write_instance_json(variable_weights; preserve_structure=false))
        variable_result = solve_polynomial_real(variable_replay; time_limit_sec=60)
        @test variable_result.optimality_proven && variable_result.objective_bound == 8//3
        @test variable_result.assignment == Dict("x"=>4//3, "y"=>8//3, "w"=>2, "t"=>1)
        @test verify_polynomial_real_solution(variable_weights, variable_result.assignment;
            objective_value=8//3, require_optimality=true, time_limit_sec=60)
        @test !verify_polynomial_real_solution(variable_weights, variable_result.assignment;
            objective_value=3, time_limit_sec=60)
    end
end

@testitem "XCSP3 polynomial real meta-constraints preserve exact certificates" tags=[:real_polynomial] begin
    begin
        import z3_jll
        positive = "<intension>gt(x,0)</intension>"
        square = "<intension>eq(pow(x,2),1)</intension>"
        impossible = "<sum><list>x</list><condition>(gt,2)</condition></sum>"
        function fixture(body)
            parse_instance("""
                <instance format="XCSP3" type="NCOP">
                  <variables><var id="x" type="real">[-2,2]</var></variables>
                  <constraints>$body</constraints><objectives><minimize>x</minimize></objectives>
                </instance>
                """)
        end
        for (families, body, optimum) in (
            ((:if_then_else, :and), "<ifThenElse>$positive<and>$square<or>$positive$impossible</or></and>$impossible</ifThenElse>", 1),
            ((:or,), "<or>$square$impossible</or>", -1),
            ((:xor,), "<xor>$square$positive$impossible</xor>", -1),
            ((:iff,), "<iff>$square$positive<not>$impossible</not></iff>", 1),
            ((:not,), "<not>$square</not>", -2),
        )
            for family in families
                entry = coverage_entry(family, :real_polynomial_children)
                @test entry.verify_assignment && :z3_exact_polynomial_optimization in entry.execution_profiles
            end
            model = parse_instance(write_instance(fixture(body); preserve_structure=false))
            result = solve_real(model; polynomial_fallback=true, time_limit_sec=60)
            @test result.optimality_proven && result.objective_bound == optimum
            @test verify_polynomial_real_solution(model, result.assignment;
                objective_value=optimum, require_optimality=true, time_limit_sec=60)
            wrong_x = :not in families ? 1 : 0
            @test !verify_polynomial_real_solution(model, Dict("x" => wrong_x); time_limit_sec=60)
        end
        conflict = fixture("<and>$square<not>$square</not></and>")
        @test solve_real(conflict; polynomial_fallback=true, time_limit_sec=60).infeasibility_proven
        quotient = "<intension>eq(fdiv(1,x),1)</intension>"
        conditional_entry = coverage_entry(:if_then, :real_polynomial_children)
        @test conditional_entry.verify_assignment &&
            :z3_exact_polynomial_optimization in conditional_entry.execution_profiles
        conditional = fixture("<and><intension>eq(x,0)</intension><ifThen>$positive$quotient</ifThen></and>")
        conditional_result = solve_real(conditional; polynomial_fallback=true, time_limit_sec=60)
        @test conditional_result.optimality_proven && conditional_result.objective_bound == 0
        @test verify_polynomial_real_solution(conditional, Dict("x" => 0); time_limit_sec=60)
        active = fixture("<and><intension>eq(x,0)</intension><ifThenElse>$positive$square$quotient</ifThenElse></and>")
        @test solve_real(active; polynomial_fallback=true, time_limit_sec=60).infeasibility_proven
        @test !verify_polynomial_real_solution(active, Dict("x" => 0); time_limit_sec=60)
        reified_entry = coverage_entry(:reification, :real_polynomial_full)
        @test reified_entry.verify_assignment && :z3_exact_polynomial_optimization in reified_entry.execution_profiles
        reified = parse_instance("""
            <instance format="XCSP3" type="NCOP">
              <variables><var id="x" type="real">[0,2]</var><var id="b">1</var></variables>
              <constraints><intension reifiedBy="b">eq(pow(x,2),1)</intension></constraints>
              <objectives><minimize>x</minimize></objectives>
            </instance>
            """)
        reified_result = solve_real(reified; polynomial_fallback=true, time_limit_sec=60)
        @test reified_result.optimality_proven && reified_result.objective_bound == 1
        @test verify_polynomial_real_solution(reified, reified_result.assignment;
            objective_value=1, require_optimality=true, time_limit_sec=60)
        @test !verify_polynomial_real_solution(reified, Dict("x" => 0, "b" => 1);
            time_limit_sec=60)
        mixed = parse_instance("""
            <instance format="XCSP3" type="NCOP">
              <variables><var id="x" type="real">[0,2]</var><var id="i">0..1000000000000</var></variables>
              <constraints><and>
                <intension>gt(i,1/3)</intension><intension>lt(i,7/3)</intension>
                <or><intension>eq(i,1)</intension><intension>eq(i,2)</intension></or>
                <intension>eq(pow(x,2),i)</intension>
              </and></constraints><objectives><maximize>x</maximize></objectives>
            </instance>
            """)
        mixed_result = solve_real(mixed; polynomial_fallback=true, max_rows=32, time_limit_sec=60)
        @test mixed_result.optimality_proven && mixed_result.assignment["i"] == 2
        @test mixed_result.objective_bound isa AlgebraicReal
        @test verify_polynomial_real_solution(mixed, mixed_result.assignment;
            objective_value=mixed_result.objective_bound, require_optimality=true, max_rows=32, time_limit_sec=60)
        wrong = RealSolution(:solution, ["x", "i"], [2, 4]; cost=2)
        @test validate_solution(wrong; instance=mixed)
        @test !verify_solution(mixed, wrong; max_rows=32, time_limit_sec=60).feasible
        intension_mixed = parse_instance("""
            <instance format="XCSP3" type="NCOP">
              <variables><var id="x" type="real">[0,2]</var><var id="i">0..1000000000000</var></variables>
              <constraints><intension>and(gt(i,1/3),lt(i,7/3),or(eq(i,1),eq(i,2)),eq(pow(x,2),i))</intension></constraints>
              <objectives><maximize>x</maximize></objectives>
            </instance>
            """)
        intension_result = solve_real(intension_mixed; polynomial_fallback=true, max_rows=32, time_limit_sec=60)
        @test intension_result.optimality_proven && intension_result.assignment["i"] == 2
        @test intension_result.objective_bound == mixed_result.objective_bound
        variable_power = parse_instance("""
            <instance format="XCSP3" type="NCOP">
              <variables><var id="x" type="real">[0,0]</var><var id="n">-1 2</var></variables>
              <constraints><intension>eq(pow(x,n),0)</intension></constraints>
              <objectives><minimize>n</minimize></objectives>
            </instance>
            """)
        power_result = solve_real(variable_power; polynomial_fallback=true, time_limit_sec=60)
        @test power_result.optimality_proven && power_result.objective_bound == 2
        @test verify_polynomial_real_solution(variable_power, Dict("x"=>0,"n"=>2);
            objective_value=2, require_optimality=true, time_limit_sec=60)
        @test !verify_polynomial_real_solution(variable_power, Dict("x"=>0,"n"=>-1); time_limit_sec=60)
        @test :z3_exact_polynomial_optimization in coverage_entry(:intension, :real_finite_domain_power_exponents).execution_profiles
        variable_root = parse_instance("""
            <instance format="XCSP3" type="NCOP">
              <variables><var id="x" type="real">[-8,-8]</var><var id="n">0 2..3</var></variables>
              <constraints><intension>eq(nroot(x,n),-2)</intension></constraints>
              <objectives><minimize>n</minimize></objectives>
            </instance>
            """)
        root_result = solve_real(variable_root; polynomial_fallback=true, time_limit_sec=60)
        @test root_result.optimality_proven && root_result.objective_bound == 3
        @test verify_polynomial_real_solution(variable_root, root_result.assignment;
            objective_value=3, require_optimality=true, time_limit_sec=60)
        for degree in (0, 2)
            @test !verify_polynomial_real_solution(variable_root, Dict("x"=>-8, "n"=>degree); time_limit_sec=60)
        end
        @test :z3_exact_polynomial_optimization in coverage_entry(:intension, :real_finite_domain_root_degrees).execution_profiles
        affine_degree = parse_instance("""
            <instance format="XCSP3" type="NCOP">
              <variables><var id="x" type="real">[-8,-8]</var><var id="n">1..2</var><var id="m">1..2</var></variables>
              <constraints><intension>eq(nroot(x,add(n,m)),-2)</intension></constraints>
              <objectives><minimize>n</minimize></objectives>
            </instance>
            """)
        affine_result = solve_real(affine_degree; polynomial_fallback=true, time_limit_sec=60)
        @test affine_result.optimality_proven && affine_result.assignment == Dict("x"=>-8, "n"=>1, "m"=>2)
        @test verify_polynomial_real_solution(affine_degree, Dict("x"=>-8, "n"=>2, "m"=>1); time_limit_sec=60)
        @test !verify_polynomial_real_solution(affine_degree, Dict("x"=>-8, "n"=>2, "m"=>2); time_limit_sec=60)
        product_degree = parse_instance("""
            <instance format="XCSP3" type="NCOP">
              <variables><var id="x" type="real">[-8,-8]</var><var id="n">0..3</var></variables>
              <constraints><intension>eq(nroot(x,mul(n,n)), -2)</intension></constraints>
              <objectives><minimize>n</minimize></objectives>
            </instance>
            """)
        @test solve_real(product_degree; polynomial_fallback=true, time_limit_sec=60).infeasibility_proven
        square_degree = parse_instance(replace(write_instance(product_degree), "mul(n,n)" => "sqr(n)"))
        @test solve_real(square_degree; polynomial_fallback=true, time_limit_sec=60).infeasibility_proven
        identity_root = parse_instance("""
            <instance format="XCSP3" type="NCOP">
              <variables><var id="x" type="real">[-8,-1]</var><var id="n">-1 1</var></variables>
              <constraints/>
              <objectives><maximize>nroot(x,sqr(n))</maximize></objectives>
            </instance>
            """)
        compiled_identity = XCSP3._polynomial_model(identity_root; max_variables=2, max_rows=16)
        @test isempty(compiled_identity.auxiliaries)
        identity_result = solve_real(identity_root; polynomial_fallback=true, time_limit_sec=60)
        @test identity_result.optimality_proven && identity_result.objective_bound == -1
        @test verify_polynomial_real_solution(identity_root, identity_result.assignment;
            objective_value=-1, require_optimality=true, time_limit_sec=60)
        for expression in ("abs(sub(n,4))", "dist(n,4)", "min(4,add(n,2))", "max(1,add(n,2))")
            model = parse_instance(replace(write_instance(product_degree), "mul(n,n)" => expression))
            result = solve_real(model; polynomial_fallback=true, time_limit_sec=60)
            @test result.optimality_proven && result.objective_bound == 1
            @test verify_polynomial_real_solution(model, result.assignment;
                objective_value=1, require_optimality=true, time_limit_sec=60)
        end
        product_power = parse_instance("""
            <instance format="XCSP3" type="NCOP">
              <variables><var id="x" type="real">[0,0]</var><var id="n">-2..2</var></variables>
              <constraints><intension>eq(pow(x,mul(n,sub(n,1))),0)</intension></constraints>
              <objectives><maximize>n</maximize></objectives>
            </instance>
            """)
        product_model = parse_instance_json(write_instance_json(product_power; preserve_structure=false))
        product_result = solve_real(product_model; polynomial_fallback=true, time_limit_sec=60)
        @test product_result.optimality_proven && product_result.objective_bound == 2
        @test verify_polynomial_real_solution(product_power, product_result.assignment;
            objective_value=2, require_optimality=true, time_limit_sec=60)
        @test !verify_polynomial_real_solution(product_power, Dict("x"=>0, "n"=>1); time_limit_sec=60)
        quotient_degree_xml = """
            <instance format="XCSP3" type="NCOP">
              <variables><var id="x" type="real">[-8,-8]</var><var id="n">0..2</var></variables>
              <constraints><intension>eq(nroot(x,fdiv(6,n)),-2)</intension></constraints>
              <objectives><minimize>n</minimize></objectives>
            </instance>
            """
        quotient_degree = parse_instance(quotient_degree_xml)
        quotient_result = solve_real(quotient_degree; polynomial_fallback=true, time_limit_sec=60)
        @test quotient_result.optimality_proven && quotient_result.objective_bound == 2
        @test verify_polynomial_real_solution(quotient_degree, quotient_result.assignment;
            objective_value=2, require_optimality=true, time_limit_sec=60)
        @test !verify_polynomial_real_solution(quotient_degree, quotient_result.assignment;
            objective_value=2, require_optimality=true, max_rows=1, time_limit_sec=0)
        claim = RealSolution(:optimum, ["x", "n"], [-8, 2]; cost=2)
        expired_claim = XCSP3._verify_polynomial_xml_solution(quotient_degree, claim, time_ns();
            max_variables=2, max_rows=1, max_steps=100000, time_limit_sec=0, prove=true)
        @test expired_claim.status === :time_limit && expired_claim.optimality === :unverified
        @test isnothing(expired_claim.assignment) && isnothing(expired_claim.feasible)
        @test !verify_polynomial_real_solution(quotient_degree, Dict("x"=>-8, "n"=>0); time_limit_sec=60)
        undefined_xml = replace(quotient_degree_xml, ">0..2</var>" => ">0</var>")
        undefined_degree = parse_instance(undefined_xml)
        @test solve_real(undefined_degree; polynomial_fallback=true, time_limit_sec=60).infeasibility_proven
        visits = Ref(0)
        stop_materialization() = (visits[] += 1; visits[] < 3 || throw(XCSP3._PolynomialCompilationTimeout()))
        @test_throws XCSP3._PolynomialCompilationTimeout XCSP3._real_integer_points(
            XCSP3._real_intervals("[0,100]"), 101; check_time=stop_materialization)
        @test visits[] == 3
        for model in (quotient_degree, undefined_degree)
            limited = solve_real(model; polynomial_fallback=true, max_pairs=0, time_limit_sec=60)
            @test limited.status === :resource_limit
            @test isnothing(limited.assignment) && isnothing(limited.objective_bound)
            @test !limited.optimality_proven && !limited.bound_proven && !limited.infeasibility_proven
            expired = solve_polynomial_real(model; max_rows=1, time_limit_sec=0)
            @test expired.status === :time_limit && isnothing(expired.assignment)
            @test !expired.optimality_proven && !expired.bound_proven && !expired.infeasibility_proven
        end
        inactive_xml = replace(undefined_xml, "nroot(x,fdiv(6,n))" => "if(eq(n,0),-2,nroot(x,fdiv(6,n)))")
        inactive = solve_real(parse_instance(inactive_xml); polynomial_fallback=true, time_limit_sec=60)
        @test inactive.optimality_proven && inactive.objective_bound == 0
        slide = parse_instance("""
            <instance format="XCSP3" type="NCSP">
              <variables><array id="x" type="real" size="[3]">[0,2]</array></variables>
              <constraints><intension>eq(x[0],1/2)</intension>
              <slide><list>x[]</list><intension>eq(%1,pow(%0,2))</intension></slide></constraints>
            </instance>
            """)
        roundtrip = parse_instance(write_instance(slide; preserve_structure=false))
        slide_result = solve_real(roundtrip; polynomial_fallback=true, time_limit_sec=60)
        @test slide_result.assignment == Dict("x[0]"=>1//2, "x[1]"=>1//4, "x[2]"=>1//16)
        @test verify_polynomial_real_solution(roundtrip, slide_result.assignment; time_limit_sec=60)
        @test :z3_exact_polynomial_satisfaction in coverage_entry(:slide, :real_intensional_windows).execution_profiles
        seqbin = parse_instance("""
            <instance format="XCSP3" type="NCOP">
              <variables><array id="x" type="real" size="[3]">[0,2]</array><var id="n">0..2</var></variables>
              <constraints><intension>eq(x[0],x[2],1/2)</intension>
                <seqbin><list>x[]</list><intension>ne(%0,%1)</intension>
                <intension violable="true">lt(%0,%1)</intension><number>n</number></seqbin>
              </constraints><objectives><minimize>n</minimize></objectives>
            </instance>
            """)
        seqbin = parse_instance(write_instance(seqbin; preserve_structure=false))
        seqbin_result = solve_real(seqbin; time_limit_sec=60)
        @test seqbin_result.optimality_proven && seqbin_result.objective_bound == 1
        @test verify_real_solution(seqbin, seqbin_result.assignment).feasible
        @test solve_polynomial_real(seqbin; time_limit_sec=60).objective_bound == 1
        @test all(profile -> profile in coverage_entry(:seqbin, :real_windows_integer_violation_count).execution_profiles,
            (:exact_rational_affine, :z3_exact_polynomial_optimization))
        @test verify_polynomial_real_solution(seqbin, seqbin_result.assignment;
            objective_value=1, require_optimality=true, time_limit_sec=60)
        @test !verify_polynomial_real_solution(seqbin, merge(seqbin_result.assignment, Dict("n"=>0)); time_limit_sec=60)
        @test !verify_polynomial_real_solution(seqbin, merge(seqbin_result.assignment, Dict("x[1]"=>1//2, "n"=>2)); time_limit_sec=60)
        soft = fixture("<intension type=\"soft\" violationCost=\"7\"><function>eq(pow(x,2),1)</function><cost>(in,0..0)</cost></intension>")
        soft_result = solve_real(soft; polynomial_fallback=true, time_limit_sec=60)
        @test soft_result.optimality_proven && soft_result.objective_bound == -1
        @test :z3_exact_polynomial_optimization in coverage_entry(:soft_constraints, :real_fixed_penalty_explicit_cost).execution_profiles
        @test verify_polynomial_real_solution(soft, soft_result.assignment;
            objective_value=-1, require_optimality=true, time_limit_sec=60)
        nested_cost = parse_instance("""
            <instance format="XCSP3" type="NCOP">
              <variables><var id="x" type="real">[0,0]</var><var id="c">0 7</var><var id="d">0 5</var></variables>
              <constraints><and type="soft" violationCost="5">
                <intension type="soft" violationCost="7"><function>eq(pow(x,2),1)</function><cost>c</cost></intension>
                <intension>eq(x,0)</intension><cost>d</cost>
              </and></constraints><objectives><minimize>d</minimize></objectives>
            </instance>
            """)
        nested_cost = parse_instance(write_instance(nested_cost; preserve_structure=false))
        nested_result = solve_real(nested_cost; polynomial_fallback=true, time_limit_sec=60)
        @test nested_result.optimality_proven && nested_result.objective_bound == 0
        @test :z3_exact_polynomial_optimization in coverage_entry(:soft_constraints, :real_nested_logical_fixed_cost).execution_profiles
        @test nested_result.assignment == Dict("x"=>0, "c"=>7, "d"=>0)
        @test verify_polynomial_real_solution(nested_cost, Dict("x"=>0, "c"=>0, "d"=>5); time_limit_sec=60)
        @test !verify_polynomial_real_solution(nested_cost, Dict("x"=>0, "c"=>0, "d"=>0); time_limit_sec=60)
        for (variant, body) in ((:real_slide_counted_cost, """
            <slide type="soft"><list>x[]</list><intension>lt(%0,%1)</intension><cost>n</cost></slide>
            """), (:real_conjunction_counted_cost, """
            <and type="soft"><intension>lt(x[0],x[1])</intension><intension>lt(x[1],x[2])</intension><cost>n</cost></and>
            """))
            counted = parse_instance("""
                <instance format="XCSP3" type="NCOP">
                  <variables><array id="x" type="real" size="[3]">[0,0]</array><var id="n">0..2</var></variables>
                  <constraints>$body</constraints><objectives><minimize>n</minimize></objectives>
                </instance>
                """)
            count_result = solve_real(counted; time_limit_sec=60)
            @test count_result.optimality_proven && count_result.objective_bound == 2
            @test verify_real_solution(counted, count_result.assignment).feasible
            @test solve_polynomial_real(counted; time_limit_sec=60).objective_bound == 2
            @test all(profile -> profile in coverage_entry(:soft_constraints, variant).execution_profiles,
                (:exact_rational_affine, :z3_exact_polynomial_optimization))
            @test !verify_polynomial_real_solution(counted, merge(count_result.assignment, Dict("n"=>1)); time_limit_sec=60)
        end
        for (body, expected) in (("""
            <slide type="soft"><list>x[]</list><intension>lt(%0,%1)</intension><cost>(in,set(1,2))</cost></slide>
            """, 0), ("""
            <intension type="soft" violationCost="7"><function>gt(x[0],0)</function><cost>(notin,set(0,5))</cost></intension>
            """, 0))
            membership = parse_instance("""
                <instance format="XCSP3" type="NCOP">
                  <variables><array id="x" type="real" size="[3]">[0,0]</array><var id="n">0..2 7</var></variables>
                  <constraints>$body</constraints><objectives><minimize>n</minimize></objectives>
                </instance>
                """)
            found = solve_real(membership; time_limit_sec=60)
            @test found.optimality_proven && found.objective_bound == expected
            @test solve_polynomial_real(membership; time_limit_sec=60).objective_bound == expected
            @test all(profile -> profile in coverage_entry(:soft_constraints, :real_explicit_cost_set_membership).execution_profiles,
                (:exact_rational_affine, :z3_exact_polynomial_optimization))
        end
    end
end

@testitem "XCSP3 named real constants use exact reductions" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function check_profile(variant)
            entry = coverage_entry(:intension, variant)
            @test entry.verify_assignment && :z3_exact_polynomial_satisfaction in entry.execution_profiles
        end
        function fixture(predicate)
            parse_instance("""
                <instance format="XCSP3" type="NCSP">
                  <variables><var id="x" type="real">[-2,2]</var></variables>
                  <constraints><intension>$predicate</intension></constraints>
                </instance>
                """)
        end
        model = fixture("and(gt(PI,E),lt(E,11/4),gt(PI,333/106),ne(PI,22/7),eq(x,add(cos(PI),sin(PI),tan(PI))))")
        roundtrip = parse_instance(write_instance(model; preserve_structure=false))
        result = solve_real(roundtrip; polynomial_fallback=true, time_limit_sec=60)
        @test result.assignment == Dict("x" => -1)
        @test verify_polynomial_real_solution(roundtrip, result.assignment; time_limit_sec=60)
        check_profile(:real_named_constant_comparison_reductions)
        @test solve_real(fixture("eq(PI,22/7)"); polynomial_fallback=true, time_limit_sec=60).infeasibility_proven
        @test solve_real(fixture("eq(exp(x),E)"); polynomial_fallback=true, time_limit_sec=60).assignment == Dict("x" => 1)
        nested_logs = fixture("eq(x,add(log(8,4),log(1/8,4),ln(E),cosh(0)))")
        @test solve_real(nested_logs; polynomial_fallback=true, time_limit_sec=60).assignment == Dict("x" => 2)
        @test verify_polynomial_real_solution(nested_logs, Dict("x" => 2); time_limit_sec=60)
        check_profile(:real_exact_logarithmic_constants)
        natural_base = fixture("eq(exp(log(x,E)),x)")
        positive = solve_real(natural_base; polynomial_fallback=true, time_limit_sec=60)
        @test positive.assignment["x"] > 0
        @test !verify_polynomial_real_solution(natural_base, Dict("x" => 0); time_limit_sec=60)
        inverse = fixture("""
            and(eq(log(pow(x,3/2),x),3/2),eq(pow(x,log(1/2,x)),1/2),lt(log(2,x),log(1,x)))
            """)
        inverse_result = solve_real(inverse; polynomial_fallback=true, time_limit_sec=60)
        @test inverse_result.status === :feasible
        @test verify_polynomial_real_solution(inverse, Dict("x" => 1//2); time_limit_sec=60)
        @test !verify_polynomial_real_solution(inverse, Dict("x" => 1); time_limit_sec=60)
        @test !verify_polynomial_real_solution(inverse, Dict("x" => 3//2); time_limit_sec=60)
        check_profile(:real_shared_variable_logarithm_base)
        pow_log = fixture("eq(pow(2,log(x,2)),x)")
        @test !verify_polynomial_real_solution(pow_log, Dict("x" => 0); time_limit_sec=60)
        negative_threshold = fixture("eq(log(2,x),-1/2)")
        threshold_result = solve_real(negative_threshold; polynomial_fallback=true, time_limit_sec=60)
        @test threshold_result.assignment == Dict("x" => 1//4)
        @test verify_polynomial_real_solution(negative_threshold, threshold_result.assignment; time_limit_sec=60)
        check_profile(:real_variable_logarithm_base_rational_threshold)
        inequality = fixture("gt(log(2,x),1/2)")
        @test verify_polynomial_real_solution(inequality, Dict("x" => 2); time_limit_sec=60)
        @test !verify_polynomial_real_solution(inequality, Dict("x" => 1//2); time_limit_sec=60)
        @test !verify_polynomial_real_solution(inequality, Dict("x" => 1); time_limit_sec=60)
        log_sum = fixture("eq(sub(log(8,add(x,1)),log(2,add(x,1))),2)")
        log_sum_result = solve_real(log_sum; polynomial_fallback=true, time_limit_sec=60)
        @test log_sum_result.assignment == Dict("x" => 1)
        @test verify_polynomial_real_solution(log_sum, log_sum_result.assignment; time_limit_sec=60)
        check_profile(:real_variable_base_logarithmic_sums)
        log_order = fixture("lt(add(log(2,x),log(2,x)),log(2,x))")
        @test verify_polynomial_real_solution(log_order, Dict("x" => 1//2); time_limit_sec=60)
        @test !verify_polynomial_real_solution(log_order, Dict("x" => 2); time_limit_sec=60)
        @test !verify_polynomial_real_solution(log_order, Dict("x" => 1); time_limit_sec=60)
        weighted = fixture("eq(add(mul(1/2,log(4,x)),fdiv(log(8,x),3)),2)")
        weighted_result = solve_real(weighted; polynomial_fallback=true, time_limit_sec=60)
        @test weighted_result.assignment == Dict("x" => 2)
        @test verify_polynomial_real_solution(weighted, weighted_result.assignment; time_limit_sec=60)
        check_profile(:real_rationally_weighted_logarithmic_sums)
        zero_weight = fixture("eq(mul(0,log(x,2)),0)")
        @test !verify_polynomial_real_solution(zero_weight, Dict("x" => 0); time_limit_sec=60)
        function power_model(predicate; domain="[1/2,2]")
            parse_instance("""
                <instance format="XCSP3" type="NCSP">
                  <variables><var id="b" type="real">$domain</var><var id="x" type="real">[-2,2]</var></variables>
                  <constraints><intension>$predicate</intension></constraints>
                </instance>
                """)
        end
        ordered = power_model("lt(pow(b,x),pow(b,1))")
        for (base, exponent, feasible) in ((1//2, 2, true), (2, 0, true), (1, 0, false), (2, 2, false))
            @test verify_polynomial_real_solution(ordered, Dict("b" => base, "x" => exponent);
                time_limit_sec=60) == feasible
        end
        identity = power_model("and(eq(b,1),eq(x,2),eq(1,pow(b,x)))")
        @test solve_real(identity; polynomial_fallback=true, time_limit_sec=60).assignment == Dict("b" => 1, "x" => 2)
        open_positive = power_model("lt(pow(b,x),1)"; domain="]0,+infinity[")
        @test verify_polynomial_real_solution(open_positive, Dict("b" => 1//2, "x" => 1); time_limit_sec=60)
        @test verify_polynomial_real_solution(open_positive, Dict("b" => 3, "x" => -1); time_limit_sec=60)
        @test !verify_polynomial_real_solution(open_positive, Dict("b" => 0, "x" => 1); time_limit_sec=60)
        check_profile(:real_shared_positive_power_base)
        implied_positive = power_model("and(gt(b,0),lt(pow(b,x),1))"; domain="[0,+infinity[")
        implied_result = solve_real(implied_positive; polynomial_fallback=true, time_limit_sec=60)
        @test implied_result.status === :feasible
        @test verify_polynomial_real_solution(implied_positive, implied_result.assignment; time_limit_sec=60)
        @test !verify_polynomial_real_solution(implied_positive, Dict("b" => 0, "x" => 1); time_limit_sec=60)
        reflected = power_model("lt(pow(sub(2,b),x),1)"; domain="]-infinity,2[")
        @test verify_polynomial_real_solution(reflected, Dict("b" => 3//2, "x" => 1); time_limit_sec=60)
        exponent_order = power_model("lt(pow(b,x),pow(2,x))"; domain="]0,+infinity[")
        for (base, exponent, feasible) in ((1, 1, true), (3, -1, true), (1, -1, false), (3, 0, false))
            @test verify_polynomial_real_solution(exponent_order, Dict("b" => base, "x" => exponent);
                time_limit_sec=60) == feasible
        end
        equal_powers = power_model("eq(pow(b,x),pow(2,x),pow(3,x))")
        @test iszero(solve_real(equal_powers; polynomial_fallback=true, time_limit_sec=60).assignment["x"])
        check_profile(:real_shared_power_exponent_positive_bases)
        negative_base = fixture("eq(pow(-2,3),x)")
        @test solve_real(negative_base; polynomial_fallback=true, time_limit_sec=60).infeasibility_proven
        close = fixture("""
            and(gt(PI,3.141592653589793238462643383279),lt(PI,3.141592653589793238462643383280),
                gt(E,2.718281828459045235360287471352),lt(E,2.718281828459045235360287471353),eq(x,0))
            """)
        @test solve_real(close; polynomial_fallback=true, time_limit_sec=60).assignment == Dict("x" => 0)
        @test verify_polynomial_real_solution(close, Dict("x" => 0); time_limit_sec=60)
        false_order = fixture("lt(E,2.718281828459045235360287471352)")
        @test solve_real(false_order; polynomial_fallback=true, time_limit_sec=60).infeasibility_proven
        common = fixture("and(eq(sin(fdiv(PI,6)),1/2),eq(tan(mul(-3/4,PI)),1),eq(x,cos(fdiv(PI,4))))")
        angle_result = solve_real(common; polynomial_fallback=true, time_limit_sec=60)
        @test angle_result.assignment["x"] isa AlgebraicReal
        @test verify_polynomial_real_solution(common, angle_result.assignment; time_limit_sec=60)
        check_profile(:real_rational_pi_angles)
        @test !verify_polynomial_real_solution(common, Dict("x" => -1//2); time_limit_sec=60)
        pole = fixture("ne(tan(mul(5/2,PI)),0)")
        @test solve_real(pole; polynomial_fallback=true, time_limit_sec=60).infeasibility_proven
        inactive_pole = fixture("eq(x,if(eq(x,0),0,tan(fdiv(PI,2))))")
        @test solve_real(inactive_pole; polynomial_fallback=true, time_limit_sec=60).assignment == Dict("x" => 0)
    end
end

@testitem "XCSP3 real nValues counts distinct weighted values" tags=[:real_polynomial] begin
    begin
        import z3_jll
        entry = coverage_entry(:specialized_objective, :real_weighted_nvalues)
        @test :z3_exact_polynomial_optimization in entry.execution_profiles
        for (sense, bound) in (("minimize", 1), ("maximize", 2))
            model = parse_instance("""
                <instance format="XCSP3" type="NCOP">
                  <variables>
                    <var id="x" type="real">[2,4]</var><var id="y" type="real">[1,1]</var>
                  </variables>
                  <constraints/>
                  <objectives><$sense type="nValues"><list>x y y</list><coeffs>1/2 1 1</coeffs></$sense></objectives>
                </instance>
                """)
            replay = parse_instance_json(write_instance_json(model; preserve_structure=false))
            result = solve_real(replay; polynomial_fallback=true, time_limit_sec=60)
            @test result.profile === :polynomial
            @test result.optimality_proven && result.objective_bound == bound
            @test verify_polynomial_real_solution(model, result.assignment;
                objective_value=bound, require_optimality=true, time_limit_sec=60)
            @test solve_polynomial_real(model; max_rows=2, time_limit_sec=60).status === :row_limit
        end
    end
end

@testitem "XCSP3 specialized real objectives certify mixed exact weights" tags=[:real_polynomial] begin
    begin
        import z3_jll
        for (kind, sense, bound, x) in (("sum", "minimize", 2, 0),
                ("maximum", "minimize", 8//5, 4//5),
                ("minimum", "maximize", 8//5, 4//5),
                ("nValues", "minimize", 1, 4//5))
            xml = """
                <instance format="XCSP3" type="NCOP">
                  <variables>
                    <var id="x" type="real">[0,4]</var><var id="y" type="real">[2,2]</var>
                    <var id="z" type="real">[0,4]</var>
                  </variables>
                  <constraints><intension>eq(add(x,z),4)</intension></constraints>
                  <objectives><$sense type="$kind"><list>x z</list><coeffs>y 1/2</coeffs></$sense></objectives>
                </instance>
                """
            model = parse_instance(xml)
            result = solve_real(model; polynomial_fallback=true, time_limit_sec=60)
            @test result.profile === :polynomial && result.optimality_proven && result.bound_proven
            @test result.assignment == Dict("x" => x, "y" => 2, "z" => 4-x)
            @test result.objective_value == result.objective_bound == bound
            @test verify_polynomial_real_solution(model, result.assignment;
                objective_value=bound, require_optimality=true, time_limit_sec=60)
            @test !verify_polynomial_real_solution(model, result.assignment;
                objective_value=bound + 1, time_limit_sec=60)
        end
        @test :z3_exact_polynomial_optimization in
            coverage_entry(:specialized_objective, :real_mixed_weights).execution_profiles
    end
end

@testitem "XCSP3 real objectives accept named variable coefficients" tags=[:real_polynomial] begin
    begin
        import z3_jll
        entry = coverage_entry(:specialized_objective, :real_variable_weights)
        @test :z3_exact_polynomial_optimization in entry.execution_profiles
        for (kind, bound) in (("sum", 4), ("maximum", 2), ("nValues", 1))
            model = parse_instance("""
                <instance format="XCSP3" type="NCOP">
                  <variables>
                    <var id="x" type="real">[1,3]</var><var id="y" type="real">[2,4]</var>
                  </variables>
                  <constraints/>
                  <objectives><minimize type="$kind"><list>x y</list><coeffs>y x</coeffs></minimize></objectives>
                </instance>
                """)
            xml = parse_instance(write_instance(model; preserve_structure=false))
            result = solve_real(xml; polynomial_fallback=true, time_limit_sec=60)
            @test result.profile === :polynomial
            @test result.optimality_proven && result.objective_bound == bound
            @test verify_polynomial_real_solution(model, result.assignment;
                objective_value=bound, require_optimality=true, time_limit_sec=60)
        end
    end
end

@testitem "XCSP3 polynomial optimization certifies exact optima and open bounds" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(domain, objective; sense="minimize", constraints="")
            parse_instance("""
                <instance format="XCSP3" type="NCOP">
                  <variables><var id="x" type="real">$domain</var></variables>
                  <constraints>$constraints</constraints>
                  <objectives><$sense>$objective</$sense></objectives>
                </instance>
                """)
        end
        attained_entry = coverage_entry(:ncop, :attained_scalar_polynomial_cost)
        @test attained_entry.verify_assignment && :z3_exact_polynomial_optimization in attained_entry.execution_profiles
        irrational = fixture("]0,2]", "x"; constraints="<intension>eq(pow(x,2),2)</intension>")
        for model in (irrational, parse_instance(write_instance(irrational; preserve_structure=false)),
                parse_instance_json(write_instance_json(irrational; preserve_structure=false)))
            result = solve_real(model; polynomial_fallback=true, time_limit_sec=60)
            @test result.status === :optimal && result.optimality_proven && result.bound_proven
            @test result.objective_value isa AlgebraicReal && result.objective_bound == result.objective_value
            @test verify_polynomial_real_solution(model, result.assignment;
                objective_value=result.objective_value, time_limit_sec=60)
            @test !verify_polynomial_real_solution(model, result.assignment; objective_value=1, time_limit_sec=60)
        end
        interior = solve_polynomial_real(fixture("[0,4]", "add(pow(sub(x,2),2),1)"); time_limit_sec=60)
        @test interior.status === :optimal && interior.assignment["x"] == 2
        @test interior.objective_value == interior.objective_bound == 1
        open_entry = coverage_entry(:ncop, :path_certified_open_bound)
        @test open_entry.verify_assignment && :z3_exact_polynomial_optimization in open_entry.execution_profiles
        for (sense, expected, endpoint) in (("minimize", :infimum, 1), ("maximize", :supremum, 4))
            model = fixture("]1,2[", "pow(x,2)"; sense)
            result = solve_polynomial_real(model; time_limit_sec=60)
            @test result.status === expected && result.bound_proven && !result.optimality_proven
            @test result.objective_bound == endpoint
            @test verify_polynomial_real_solution(model, result.assignment;
                objective_value=result.objective_value, time_limit_sec=60)
        end
        symmetric = fixture("]-2,0[", "add(pow(sub(x,-1),2),3)"; sense="maximize")
        resolved = solve_polynomial_real(symmetric; time_limit_sec=60)
        @test resolved.status === :supremum && resolved.objective_bound == 4
        unbounded_entry = coverage_entry(:ncop, :path_certified_unboundedness)
        @test unbounded_entry.verify_assignment && :z3_exact_polynomial_optimization in unbounded_entry.execution_profiles
        unbounded = solve_polynomial_real(fixture("]-infinity,+infinity[", "neg(pow(x,2))"); time_limit_sec=60)
        @test unbounded.unbounded_proven && !isnothing(unbounded.assignment)
        @test isnothing(unbounded.objective_bound) && !unbounded.bound_proven
        curve = parse_instance("""
            <instance format="XCSP3" type="NCOP">
              <variables><var id="x" type="real">]0,+infinity[</var><var id="y" type="real">[0,+infinity[</var></variables>
              <constraints><intension>eq(y,pow(x,2))</intension></constraints>
              <objectives><minimize>y</minimize></objectives>
            </instance>
            """)
        limit = solve_polynomial_real(curve; time_limit_sec=60)
        @test limit.status === :infimum && limit.objective_bound == 0 && !limit.optimality_proven
        @test verify_polynomial_real_solution(curve, limit.assignment;
            objective_value=limit.objective_value, time_limit_sec=60)
        unbounded_curve = parse_instance(replace(write_instance(curve), "minimize" => "maximize"))
        @test solve_polynomial_real(unbounded_curve; time_limit_sec=60).unbounded_proven
        impossible = fixture("[-2,2]", "pow(x,2)"; constraints="<intension>eq(pow(x,2),-1)</intension>")
        @test solve_polynomial_real(impossible; time_limit_sec=60).infeasibility_proven
        isolated = fixture("]0,1]", "pow(x,2)"; constraints="<intension>or(eq(x,0),ge(x,1))</intension>")
        prepared = XCSP3._polynomial_model(isolated; max_variables=10, max_rows=10)
        started = time_ns()
        run(source; options...) = XCSP3._polynomial_run(source, started, 60, 100000; options...)
        @test XCSP3._polynomial_open_bound(prepared, run, (; assignment=Dict("x" => 1), cost=1), 0,
            [prepared.symbols; XCSP3._POLYNOMIAL_COST]) === :unknown
        limited = solve_polynomial_real(irrational; max_steps=0, time_limit_sec=60)
        @test limited.status === :resource_limit && !limited.optimality_proven && !limited.bound_proven
    end
end

@testitem "XCSP3 polynomial lowering preserves exact bounds and restricts algebraic syntax" tags=[:real_polynomial] begin
    model = parse_instance("""
        <instance format="XCSP3" type="NCSP">
          <variables><var id="x" type="real">]0,1/3]</var></variables>
          <constraints><intension>eq(pow(x,3),1/27)</intension></constraints>
        </instance>
        """)
    prepared = XCSP3._polynomial_model(model; max_variables=1, max_rows=2)
    script = XCSP3._polynomial_smtlib(prepared)
    @test occursin("(< 0.0 v1)", script)
    @test occursin("(<= v1 (/ 1.0 3.0))", script)
    @test occursin("(* power_1 power_2)", script)
    @test XCSP3._polynomial_assignment(prepared, "((v1 (/ 1.0 3.0)))") == Dict("x" => 1//3)
    @test_throws ArgumentError AlgebraicReal("(+ x 1) (assert false)", 1)
    @test_throws ArgumentError AlgebraicReal("(+ x v1)", 1)
    @test_throws ArgumentError AlgebraicReal("(- (^ x 2) 2)", 0)
end

@testitem "XCSP3 constructs nonlinear real predicates from Julia declarations" tags=[:real_polynomial, :generation] begin
    import XCSP3: AbstractVariable, IntegerVariable

    declare(name, domain) = GenericVariable(name, :real,
        CoreElement("var", Dict("id" => name, "type" => "real"), domain, CoreElement[]))
    function authored(variables, expression; objectives=nothing)
        element = CoreElement("intension", Dict{String,String}(), expression, CoreElement[])
        constraint = CoreConstraint(nothing, :intension, (; element))
        type = isnothing(objectives) ? "NCSP" : "NCOP"
        return Instance(; type, variables, constraints = [constraint], objectives)
    end
    lower(model) = XCSP3._polynomial_smtlib(XCSP3._polynomial_model(model; max_variables=2, max_rows=128))
    function roundtrip(variables, expression; objectives=nothing)
        model = authored(variables, expression; objectives)
        xml = write_instance(model; preserve_structure=false)
        @test occursin("<intension>$expression</intension>", xml)
        generated = parse_instance(xml)
        @test lower(generated) == lower(model)
        malformed = authored(variables, "and($expression,eq(undeclared,0))"; objectives)
        @test_throws ArgumentError lower(parse_instance(write_instance(malformed; preserve_structure=false)))
        return model, generated
    end

    begin
        import z3_jll
        function check_predicate(variables, expression, valid, invalid)
            source, generated = roundtrip(variables, expression)
            @test verify_polynomial_real_solution(source, valid; time_limit_sec=60)
            @test verify_polynomial_real_solution(generated, valid; time_limit_sec=60)
            @test !verify_polynomial_real_solution(generated, invalid; time_limit_sec=60)
        end
        for (domain, expression, accepted, rejected) in (
                ("[-2,2]", "eq(sqr(x),1)", 1, 0),
                ("[-1,1]", "eq(fdiv(1,x),-2)", -1//2, 0),
                ("[-1,1]", "eq(pow(x,-3),-8)", -1//2, 0),
                ("[-8,8]", "eq(nroot(x,3),-2)", -8, 8),
                ("[-9,9]", "eq(add(1,sqrt(x),2),5)", 4, -4),
                ("[-4,4]", "eq(mul(sqrt(x),sqrt(add(x,5))),6)", 4, -4),
                ("[-4,4]", "eq(pow(x,-1/2),1/2)", 4, 0),
                ("[-4,4]", "eq(fmod(sub(1,mul(2,x)),-2),-1)", 1, 0),
                ("[-2,2]", "eq(exp(x),exp(2))", 2, 1),
                ("[-2,2]", "and(gt(PI,E),eq(x,1))", 1, 0),
                ("[-2,2]", "eq(x,log(8,4))", 3//2, 1),
                ("[1/4,2]", "lt(log(2,x),log(1,x))", 1//2, 1),
                ("[0,2]", "eq(log(2,x),-1/2)", 1//4, 0),
                ("[-2,2]", "eq(sub(log(8,add(x,1)),log(2,add(x,1))),2)", 1, 0),
                ("[0,3]", "eq(add(mul(1/2,log(4,x)),fdiv(log(8,x),3)),2)", 2, 1),
                ("[-2,2]", "lt(pow(add(x,3),x),pow(add(x,3),1))", 0, 2),
                ("[-2,2]", "lt(pow(add(x,3),x),pow(4,x))", 1//2, 1),
                ("[-2,2]", "eq(x,sin(fdiv(PI,6)))", 1//2, 0),
                ("[-2,2]", "eq(asin(x),atan(3/4))", 3//5, 2),
                ("[-2,2]", "eq(acos(x),atan(3/4))", 4//5, -4//5),
                ("[-1,1]", "lt(sin(x),sin(0))", -1, 0),
                ("[-1,1]", "lt(sin(add(x,1/2)),0)", -1, 0),
                ("[-2,2]", "eq(sin(acos(x)),4/5)", 3//5, 2),
                ("[-4,4]", "lt(tanh(neg(x)),sinh(x))", 1, 0),
                ("[-4,4]", "gt(add(sinh(x),sinh(2)),0)", 0, -2),
                ("[-4,4]", "lt(fdiv(cosh(x),cosh(2)),1)", 0, 2),
                ("[-4,4]", "gt(sub(exp(x),exp(-2)),0)", -1, -2),
                ("[-4,4]", "eq(x,sub(sqr(cosh(x)),pow(sinh(x),2)))", 1, 0),
                ("[-4,4]", "gt(add(atan(x),atan(1/2)),fdiv(PI,4))", 1, 1//3),
                ("[-4,4]", "gt(add(asin(x),asin(4/5)),fdiv(PI,2))", 4//5, 3//5),
                ("[-4,4]", "lt(add(acos(x),acos(4/5)),fdiv(PI,2))", 4//5, 3//5),
                ("[-4,4]", "gt(add(acos(4/5),asin(x)),fdiv(PI,2))", 9//10, 4//5),
                ("[-4,4]", "eq(x,add(sqr(cos(x)),pow(sin(neg(x)),2)))", 1, 0),
                ("[-4,4]", "eq(cos(sub(fdiv(PI,2),fdiv(1,x))),sin(fdiv(1,x)))", -4, 0),
                ("[-4,4]", "eq(add(atan(x),atan(1/2)),atan(add(x,2)))", -3, 0),
                ("[-4,4]", "eq(add(acos(x),acos(1/2)),PI)", -1//2, 0),
                ("[1.57079630,1.57079632]", "lt(tan(x),tan(1.57079631))", 157079630//100000000, 157079631//100000000))
            @testset "$expression" begin
                check_predicate([declare("x", domain)], expression, Dict("x" => accepted), Dict("x" => rejected))
            end
        end
        check_predicate([declare("b", "[-2,-2]"), declare("x", "[0,4]")],
            "eq(log(x,sqr(b)),log(4,pow(b,4)))", Dict("b" => -2, "x" => 2), Dict("b" => -2, "x" => 1))
        remainder_variables = [declare("x", "[1,2]"), declare("y", "[0,3]")]
        for (expression, accepted, rejected) in (
                ("eq(y,fmod(mul(x,x),2))", 1//4, 1//2),
                ("eq(y,fmod(sub(mul(x,sqr(x)),1),add(sqr(x),1)))", 19//8, 2))
            check_predicate(remainder_variables, expression,
                Dict("x" => 3//2, "y" => accepted), Dict("x" => 3//2, "y" => rejected))
        end
        for (domain, expression, accepted) in (("[1,2]", "eq(pow(x,n),4)", 2),
                ("[4,8]", "eq(nroot(x,n),2)", 4))
            variables = AbstractVariable[declare("x", domain), IntegerVariable("n", [(1, 3)])]
            source, generated = roundtrip(variables, expression; objectives=[MinimizeObjective("cost", "n")])
            result = solve_polynomial_real(generated; time_limit_sec=60)
            expected = Dict("x" => accepted, "n" => 2)
            @test result.optimality_proven && result.objective_value == result.objective_bound == 2
            @test result.assignment == expected
            @test verify_polynomial_real_solution(source, expected; objective_value=2,
                require_optimality=true, time_limit_sec=60)
            @test !verify_polynomial_real_solution(generated, merge(expected, Dict("n" => 3)); time_limit_sec=60)
        end
    end
end

@testitem "XCSP3 constructs real comparison and language constraints from Julia declarations" tags=[:real_polynomial, :generation] begin
    leaf(tag, text) = CoreElement(tag, Dict{String,String}(), text, CoreElement[])
    variables = [GenericVariable(name, :real,
        CoreElement("var", Dict("id" => name, "type" => "real"), "[0,1]", CoreElement[]))
        for name in ("a", "b", "x", "y")]
    function authored(semantic, tag, children)
        element = CoreElement(tag, Dict{String,String}(), "", collect(children))
        constraint = CoreConstraint(nothing, semantic, (; element))
        return Instance(; type = "NCSP", variables, constraints = [constraint])
    end
    function lower(model)
        references = Set{String}()
        prepared = XCSP3._polynomial_model(model; max_variables=4, max_rows=512, references)
        return prepared, references
    end

    scalar = (leaf("list", "x y a b"), leaf("except", "0"))
    single_operand = (leaf("list", "x"), leaf("except", "0"))
    matrix = leaf("matrix", "(a,b)(x,y)")
    ragged = leaf("matrix", "(a,b)(x)")
    tuples = (leaf("list", "a b"), leaf("list", "x y"))
    word = leaf("list", "x y")
    transitions = leaf("transitions", "(root,1/4,middle)(middle,1/2,accepting)")
    start = leaf("start", "root")
    stretch_scope = leaf("list", "a x y b")
    stretch_values = leaf("values", "1/4 0.75")
    stretch_pattern = leaf("patterns", "(0.25,3/4)")
    ordered_collections = (leaf("list", "a a b"), leaf("list", "x a b"), leaf("list", "y y y"))
    multisets = (leaf("mset", "a a b"), leaf("mset", "x b a"), leaf("mset", "y y y"))
    terminals = leaf("terminal", "1/4 1/2")
    grammar_start = leaf("start", "S")
    cases = (
        (:all_equal, "allEqual", scalar, single_operand, ArgumentError, ["a", "b", "x", "y"]),
        (:all_equal, "allEqual", (ordered_collections..., leaf("except", "(0.125,1/8,1/8)")),
            (ordered_collections..., leaf("except", "(0.125,1/8)")), DimensionMismatch, ["a", "b", "x", "y"]),
        (:all_equal, "allEqual", (multisets..., leaf("except", "{{0.125,1/8,1/8}}")),
            (multisets..., leaf("except", "{{0.125,1/8}}")), DimensionMismatch, ["a", "b", "x", "y"]),
        (:all_different, "allDifferent", scalar, single_operand, ArgumentError, ["a", "b", "x", "y"]),
        (:all_different, "allDifferent", (tuples..., leaf("except", "(0,0)")),
            (tuples..., leaf("except", "(0,0,0)")), DimensionMismatch, ["a", "b", "x", "y"]),
        (:all_different, "allDifferent", (matrix, leaf("except", "0")),
            (ragged, leaf("except", "0")), DimensionMismatch, ["a", "b", "x", "y"]),
        (:lex, "lex", (matrix, leaf("operator", "le")),
            (matrix, leaf("operator", "eq")), ArgumentError, ["a", "b", "x", "y"]),
        (:regular, "regular", (word, transitions, start, leaf("final", "accepting")),
            (word, transitions, start, leaf("final", "missing")), ArgumentError, ["x", "y"]),
        (:mdd, "mdd", (word, transitions),
            (word, leaf("transitions", transitions.text * "(root,3/4,accepting)")), ArgumentError, ["x", "y"]),
        (:stretch, "stretch", (stretch_scope, stretch_values, leaf("widths", "2..2 2..2"), stretch_pattern),
            (stretch_scope, stretch_values, leaf("widths", "2..2"), stretch_pattern),
            DimensionMismatch, ["a", "b", "x", "y"]),
        (:grammar, "grammar", (word, terminals, leaf("rules", "(S,A B)(A,1/4)(B,1/2)"), grammar_start),
            (word, terminals, leaf("rules", "(S,A B)(A,1/4)(B,3/4)"), grammar_start),
            ArgumentError, ["x", "y"]),
    )
    for (semantic, tag, children, malformed, error_type, expected_references) in cases
        model = authored(semantic, tag, children)
        prepared, references = lower(model)
        @test references == Set(expected_references)
        @test prepared.names == ["a", "b", "x", "y"]
        xml = write_instance(model; preserve_structure=false)
        @test occursin("<$tag>", xml)
        replay = parse_instance(xml)
        reparsed, reloaded_references = lower(replay)
        @test reloaded_references == references
        @test XCSP3._polynomial_smtlib(reparsed) == XCSP3._polynomial_smtlib(prepared)
        @test_throws error_type lower(authored(semantic, tag, malformed))
    end
end

@testitem "XCSP3 checks algebraic polynomial witnesses against the numerical specification example" tags=[:real_polynomial] begin
    begin
        import z3_jll
        xml = """
            <instance format="XCSP3" type="NCSP">
              <variables><var id="x" type="real">[-4,4]</var><var id="y" type="real">[-4,4]</var></variables>
              <constraints>
                <intension>eq(sub(y,pow(x,2)),0)</intension>
                <intension>eq(sub(y,add(x,1)),0)</intension>
              </constraints>
            </instance>
            """
        model = parse_instance(xml)
        for source in (model, parse_instance(write_instance(model; preserve_structure=false)),
                parse_instance_json(write_instance_json(model; preserve_structure=false)))
            result = solve_polynomial_real(source; time_limit_sec=60)
            @test result.status === :feasible && result.assignment["x"] isa AlgebraicReal
            @test verify_polynomial_real_solution(source, result.assignment; time_limit_sec=60)
            wrong = merge(result.assignment, Dict("y" => 0))
            @test !verify_polynomial_real_solution(source, wrong; time_limit_sec=60)
        end
        @test solve_real(model; polynomial_fallback=true, time_limit_sec=60).status === :feasible
        @test_throws ArgumentError solve_real(model; time_limit_sec=60)
        impossible = parse_instance(replace(xml, "<constraints>" => "<constraints><intension>eq(x,0)</intension>"))
        @test solve_polynomial_real(impossible; time_limit_sec=60).infeasibility_proven
        @test solve_polynomial_real(model; max_steps=0, time_limit_sec=60).status === :resource_limit
        @test solve_polynomial_real(model; time_limit_sec=0).status === :time_limit
        piecewise = parse_instance(replace(xml, "<constraints>" =>
            "<constraints><intension>lt(abs(dist(x,y)),max(2,min(3,4)))</intension>"))
        @test solve_polynomial_real(piecewise; time_limit_sec=60).status === :feasible
    end
end

@testitem "XCSP3 real sums certify structured polynomial operands" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(body; optimize=true)
            framework = optimize ? "NCOP" : "NCSP"
            objective = optimize ? "<objectives><minimize>x</minimize></objectives>" : ""
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables>
                    <var id="x" type="real">[0,4]</var><array id="y" size="[1]" type="real">[2,2]</array>
                  </variables>
                  <constraints>$body</constraints>
                  $objective
                </instance>
                """)
        end
        body = "<sum><list>sqr (sub(x, 2)) y[]</list><coeffs>1 1/2</coeffs><condition>(le,1)</condition></sum>"
        source = fixture(body)
        reference = fixture("<intension>le(add(sqr(sub(x,2)),mul(1/2,y[0])),1)</intension>")
        replay = parse_instance_json(write_instance_json(source; preserve_structure=false))
        assignment = Dict("x" => 2, "y[0]" => 2)
        for model in (source, reference, replay)
            proof = solve_real(model; polynomial_fallback=true, time_limit_sec=60)
            @test proof.profile === :polynomial && proof.optimality_proven && proof.bound_proven
            @test proof.objective_value == proof.objective_bound == 2
            @test proof.assignment == assignment
            @test verify_polynomial_real_solution(source, proof.assignment;
                objective_value=2, require_optimality=true, time_limit_sec=60)
        end
        decision = fixture(body; optimize=false)
        witness = solve_polynomial_real(decision; time_limit_sec=60)
        @test witness.status === :feasible && witness.assignment == assignment
        impossible = fixture(replace(body, "(le,1)" => "(lt,1)"); optimize=false)
        @test solve_polynomial_real(impossible; time_limit_sec=60).infeasibility_proven
        unweighted = fixture("<sum><list>sqr(sub(x,2))</list><condition>(in,[0,0])</condition></sum>";
            optimize=false)
        @test solve_polynomial_real(unweighted; time_limit_sec=60).assignment == assignment

        guarded = fixture("<sum><list>fdiv(1,x) y[]</list><coeffs>0 1</coeffs><condition>(eq,2)</condition></sum>";
            optimize=false)
        @test verify_polynomial_real_solution(guarded, Dict("x" => 1, "y[0]" => 2); time_limit_sec=60)
        @test !verify_polynomial_real_solution(guarded, Dict("x" => 0, "y[0]" => 2); time_limit_sec=60)
        @test_throws DimensionMismatch solve_polynomial_real(
            fixture(replace(body, "1 1/2" => "1")); time_limit_sec=60)
        profiles = coverage_entry(:sum, :real_polynomial_operands).execution_profiles
        @test :z3_exact_polynomial_satisfaction in profiles
        @test :z3_exact_polynomial_optimization in profiles
    end
end

@testitem "XCSP3 real optimization certifies coupled unboundedness" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(domain, sense, objective)
            parse_instance("""
                <instance format="XCSP3" type="NCOP">
                  <variables>
                    <var id="x" type="real">$domain</var><var id="y" type="real">[0,+infinity[</var>
                  </variables>
                  <constraints><intension>le(y,sqr(x))</intension></constraints>
                  <objectives><$sense>$objective</$sense></objectives>
                </instance>
                """)
        end
        for (sense, objective, bound) in (("maximize", "y", 4), ("minimize", "neg(y)", -4))
            source = fixture("[0,+infinity[", sense, objective)
            result = solve_polynomial_real(source; time_limit_sec=60)
            @test result.status === :unbounded && result.unbounded_proven
            @test !result.bound_proven && !result.optimality_proven && isnothing(result.objective_bound)
            @test verify_polynomial_real_solution(source, result.assignment;
                objective_value=result.objective_value, time_limit_sec=60)

            bounded = fixture("[0,2]", sense, objective)
            optimum = solve_polynomial_real(bounded; time_limit_sec=60)
            @test optimum.optimality_proven && optimum.objective_bound == bound
            @test optimum.assignment == Dict("x" => 2, "y" => 4)
            local prepared = XCSP3._polynomial_model(bounded; max_variables=2, max_rows=100)
            local started = time_ns()
            run(query; options...) = XCSP3._polynomial_run(query, started, 60, 100000; options...)
            witness = (; assignment=Dict("x" => 0, "y" => 0), cost=0)
            @test XCSP3._polynomial_unbounded(prepared, run, witness) === :unknown
        end
        uncapped = fixture("[0,+infinity[", "maximize", "y")
        capped = parse_instance(replace(write_instance(uncapped), "</constraints>" =>
            "<intension>le(add(y,sqr(x)),add(4,sqr(x)))</intension></constraints>"))
        prepared = XCSP3._polynomial_model(capped; max_variables=2, max_rows=100)
        @test all(domain -> isnothing(last(domain).upper), prepared.domains)
        started = time_ns()
        run_capped(query; options...) = XCSP3._polynomial_run(query, started, 60, 100000; options...)
        @test XCSP3._polynomial_unbounded(prepared, run_capped,
            (; assignment=Dict("x" => 0, "y" => 0), cost=0)) === :unknown
        @test :z3_exact_polynomial_optimization in
            coverage_entry(:ncop, :path_certified_coupled_unboundedness).execution_profiles
    end
end

@testitem "XCSP3 real optimization certifies curved open bounds" tags=[:real_polynomial] begin
    names = ["x$i" for i in 1:12]
    boundary = Dict(name => 0 for name in names)
    witness = Dict(name => 1 for name in names)
    segment = XCSP3._polynomial_segment((; names), boundary, witness)
    paths = collect(XCSP3._polynomial_quadratic_paths((; names), boundary, witness, segment))
    @test length(paths) == 8
    for (index, path) in enumerate(paths)
        @test findall(i -> path[i] != segment[i], eachindex(path)) == [index]
    end

    begin
        import z3_jll
        function fixture(domain, predicate)
            parse_instance("""
                <instance format="XCSP3" type="NCOP">
                  <variables>
                    <var id="x" type="real">$domain</var><var id="y" type="real">[0,2]</var>
                  </variables>
                  <constraints><intension>$predicate</intension></constraints>
                  <objectives><minimize>x</minimize></objectives>
                </instance>
                """)
        end
        cusp = "and(le(sqr(x),y),le(y,mul(2,sqr(x))))"
        source = fixture("]0,1]", cusp)
        result = solve_polynomial_real(source; time_limit_sec=60)
        @test result.status === :infimum && result.bound_proven && !result.optimality_proven
        @test result.objective_bound == 0 && result.objective_value > 0
        @test verify_polynomial_real_solution(source, result.assignment;
            objective_value=result.objective_value, time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, Dict("x" => 0, "y" => 0); time_limit_sec=60)
        closed = solve_polynomial_real(fixture("[0,1]", cusp); time_limit_sec=60)
        @test closed.optimality_proven && closed.assignment == Dict("x" => 0, "y" => 0)

        disconnected = fixture("]0,1]", "and($cusp,or(eq(x,0),ge(x,1/2)))")
        optimum = solve_polynomial_real(disconnected; time_limit_sec=60)
        @test optimum.optimality_proven && optimum.objective_bound == 1//2
        prepared = XCSP3._polynomial_model(disconnected; max_variables=2, max_rows=100)
        started = time_ns()
        run(query; options...) = XCSP3._polynomial_run(query, started, 60, 100000; options...)
        symbols = [prepared.symbols; XCSP3._POLYNOMIAL_COST]
        candidate = XCSP3._polynomial_relaxed_script(prepared) * XCSP3._polynomial_bound_row("=", 0)
        @test run(candidate; symbols).status === :feasible
        @test XCSP3._polynomial_continuous_bound(prepared, run,
            (; optimum.assignment, cost=optimum.objective_value), 0, symbols) === :unknown
        @test :z3_exact_polynomial_optimization in
            coverage_entry(:ncop, :path_certified_quadratic_open_bound).execution_profiles
    end
end

@testitem "XCSP3 real optimization certifies quadratic escape paths" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(variables, constraint, objective)
            parse_instance("""
                <instance format="XCSP3" type="NCOP">
                  <variables>$variables</variables>
                  <constraints>$constraint</constraints>
                  <objectives><maximize>$objective</maximize></objectives>
                </instance>
                """)
        end
        radical = "<var id=\"x\" type=\"real\">[1,+infinity[</var>"
        parabola = "<var id=\"x\" type=\"real\">[0,+infinity[</var><var id=\"y\" type=\"real\">[0,+infinity[</var>"
        for (variables, bounded_variables, constraint, objective, optimum_point) in (
                (radical, replace(radical, "+infinity[" => "4]"), "", "sqrt(x)", Dict("x" => 4)),
                (parabola, replace(parabola, "id=\"y\" type=\"real\">[0,+infinity[" =>
                    "id=\"y\" type=\"real\">[0,4]"), "<intension>ge(y,sqr(x))</intension>", "x",
                    Dict("x" => 2, "y" => 4)))
            source = fixture(variables, constraint, objective)
            proof = solve_polynomial_real(source; time_limit_sec=60)
            @test proof.status === :unbounded && proof.unbounded_proven
            @test !proof.optimality_proven && !proof.bound_proven && isnothing(proof.objective_bound)
            @test verify_polynomial_real_solution(source, proof.assignment;
                objective_value=proof.objective_value, time_limit_sec=60)

            bounded = fixture(bounded_variables, constraint, objective)
            optimum = solve_polynomial_real(bounded; time_limit_sec=60)
            @test optimum.optimality_proven && optimum.objective_bound == 2
            @test optimum.assignment == optimum_point
        end
        @test :z3_exact_polynomial_optimization in
            coverage_entry(:ncop, :path_certified_quadratic_unboundedness).execution_profiles
    end

    names = ["x$i" for i in 1:12]
    domains = fill(XCSP3._real_intervals("[0,+infinity["), length(names))
    model = (; names, domains, symbols=names, objective=first(names), minimize=false,
        assertions=String[], auxiliaries=String[], definitions=Pair{String,String}[], objective_guards=String[])
    witness = (; assignment=Dict(name => 0 for name in names), cost=0)
    quadratic_queries = Ref(0)
    function reject_path(query)
        occursin("xcsp3_t xcsp3_t", query) && (quadratic_queries[] += 1)
        return (; status=:feasible)
    end
    @test XCSP3._polynomial_unbounded(model, reject_path, witness) === :unknown
    @test quadratic_queries[] == 8
end

@testitem "XCSP3 specialized real objectives certify polynomial operands" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(objective)
            parse_instance("""
                <instance format="XCSP3" type="NCOP">
                  <variables><var id="x" type="real">[0,2]</var></variables>
                  <constraints/><objectives>$objective</objectives>
                </instance>
                """)
        end
        operands = "sqr (x) sqr(sub(x, 2))"
        for (sense, kind, expected) in (("minimize", "sum", 2), ("minimize", "maximum", 1),
                ("maximize", "minimum", 1), ("minimize", "nValues", 1))
            source = fixture("<$sense type=\"$kind\"><list>$operands</list></$sense>")
            xml = parse_instance(write_instance(source; preserve_structure=false))
            model = parse_instance_json(write_instance_json(xml; preserve_structure=false))
            local result = solve_real(model; polynomial_fallback=true, time_limit_sec=60)
            @test result.profile === :polynomial && result.optimality_proven && result.bound_proven
            @test result.assignment == Dict("x" => 1)
            @test result.objective_value == result.objective_bound == expected
            @test verify_polynomial_real_solution(source, result.assignment;
                objective_value=expected, require_optimality=true, time_limit_sec=60)
        end
        functional = solve_polynomial_real(fixture("<minimize>max(sqr(x),sqr(sub(x,2)))</minimize>");
            time_limit_sec=60)
        @test functional.optimality_proven && functional.objective_bound == 1

        lex = fixture("<minimize type=\"lex\"><list>sqr(sub(x,1)) sqr(x)</list></minimize>")
        result = solve_real(lex; polynomial_fallback=true, time_limit_sec=60)
        @test result.optimality_proven && result.objective_combination === :lexico
        @test result.assignment == Dict("x" => 1) && result.objective_bound == [0, 1]
        @test verify_polynomial_real_solution(lex, result.assignment;
            objective_value=[0, 1], require_optimality=true, time_limit_sec=60)

        weighted = fixture("<minimize type=\"sum\"><list>sqr(sub(x,2)) fdiv(1,x)</list><coeffs>1/2 0</coeffs></minimize>")
        proof = solve_real(weighted; polynomial_fallback=true, time_limit_sec=60)
        @test proof.optimality_proven && proof.assignment == Dict("x" => 2)
        @test proof.objective_value == proof.objective_bound == 0
        @test !verify_polynomial_real_solution(weighted, Dict("x" => 0); time_limit_sec=60)
        @test verify_polynomial_real_solution(weighted, Dict("x" => 1); objective_value=1//2, time_limit_sec=60)
        profiles = coverage_entry(:specialized_objective, :real_polynomial_objective_terms).execution_profiles
        @test :z3_exact_polynomial_optimization in profiles
        @test :z3_exact_polynomial_multiobjective in profiles
    end
end

@testitem "XCSP3 certifies exact sine and cosine phase equivalence" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(predicate; optimize=false, domain="[-4,4]")
            framework = optimize ? "NCOP" : "NCSP"
            objective = optimize ? "<objectives><minimize>x</minimize></objectives>" : ""
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables><var id="x" type="real">$domain</var></variables>
                  <constraints><intension>$predicate</intension></constraints>
                  $objective
                </instance>
                """)
        end
        for terms in ("sin(add(x,PI,PI)),sin(x)", "cos(sub(fdiv(PI,2),x)),sin(x)",
                "sin(add(neg(x),fdiv(mul(5,PI),2))),cos(x)",
                "cos(sub(x,mul(8,PI))),cos(x)",
                "sin(add(x,fdiv(PI,3))),sin(add(x,fdiv(mul(7,PI),3)))")
            source = fixture("eq($terms)"; optimize=true)
            replay = parse_instance_json(write_instance_json(source; preserve_structure=false))
            proof = solve_real(replay; polynomial_fallback=true, time_limit_sec=60)
            @test proof.optimality_proven && proof.assignment == Dict("x" => -4)
            @test proof.objective_value == proof.objective_bound == -4
            @test verify_polynomial_real_solution(source, proof.assignment;
                objective_value=-4, require_optimality=true, time_limit_sec=60)
            @test solve_polynomial_real(fixture("ge($terms)"); time_limit_sec=60).status === :feasible
            @test solve_polynomial_real(fixture("lt($terms)"); time_limit_sec=60).infeasibility_proven
            @test solve_polynomial_real(fixture("ne($terms)"); time_limit_sec=60).infeasibility_proven
        end
        guarded = fixture("eq(cos(sub(fdiv(PI,2),fdiv(1,x))),sin(fdiv(1,x)))")
        for (x, expected) in ((-1, true), (0, false), (1, true))
            @test verify_polynomial_real_solution(guarded, Dict("x" => x); time_limit_sec=60) == expected
        end
        @test_throws ArgumentError solve_polynomial_real(
            fixture("eq(sin(add(x,fdiv(PI,3))),cos(x))"); time_limit_sec=60)
        odd = fixture("eq(sin(x),sin(neg(x)))"; optimize=true, domain="[-1,1]")
        optimum = solve_polynomial_real(odd; time_limit_sec=60)
        @test optimum.optimality_proven && optimum.assignment == Dict("x" => 0)
        profiles = coverage_entry(:intension, :real_sine_cosine_phase_equivalence).execution_profiles
        @test :z3_exact_polynomial_satisfaction in profiles
        @test :z3_exact_polynomial_optimization in profiles
    end
end

@testitem "XCSP3 constructs real element constraints from Julia declarations" tags=[:real_affine, :generation] begin
    import XCSP3: AbstractVariable, IntegerVariable

    leaf(tag, text; attributes=Dict{String,String}()) = CoreElement(tag, attributes, text, CoreElement[])
    declare(name, domain) = GenericVariable(name, :real,
        leaf("var", domain; attributes=Dict("id" => name, "type" => "real")))
    function authored(variables, children)
        element = CoreElement("element", Dict{String,String}(), "", collect(children))
        constraint = CoreConstraint(nothing, :element, (; element))
        return Instance(; type = "NCOP", variables, constraints = [constraint],
            objectives = [MinimizeObjective("cost", "z")])
    end
    lower(model) = XCSP3._polynomial_model(model; max_variables=8, max_rows=128)

    z = declare("z", "[0,2]")
    a = declare("a", "[1/2,1/2]")
    b = declare("b", "[3/2,3/2]")
    c = declare("c", "[3/4,3/4]")
    d = declare("d", "[1/4,1/4]")
    i = IntegerVariable("i", [(-2, 0)])
    j = IntegerVariable("j", [(4, 6)])
    value = leaf("value", "z")
    condition = leaf("condition", "(lt,z)")
    shifted = leaf("list", "a b"; attributes=Dict("startIndex" => "-1"))
    offsets = Dict("startRowIndex" => "-2", "startColIndex" => "5")
    matrix = leaf("matrix", "(a,b)(c,d)"; attributes=offsets)
    ragged = leaf("matrix", "(a,b)(c)"; attributes=offsets)
    index = leaf("index", "i j")
    cases = (
        ([z, a], (leaf("list", "1/3 a"), value), (leaf("list", "a"), value),
            ArgumentError, "<list>1/3 a</list>", :optimal, 1//3, Dict("a" => 1//2, "z" => 1//3)),
        (AbstractVariable[z, a, b, i], (shifted, leaf("index", "i"), condition),
            (shifted, leaf("index", "a"), condition), ArgumentError, "startIndex=\"-1\"",
            :infimum, 1//2, Dict("a" => 1//2, "b" => 3//2, "i" => -1, "z" => 1//2)),
        (AbstractVariable[z, a, b, c, d, i, j], (matrix, index, value), (ragged, index, value),
            DimensionMismatch, "startRowIndex=\"-2\"", :optimal, 1//4,
            Dict("a" => 1//2, "b" => 3//2, "c" => 3//4, "d" => 1//4, "i" => -1, "j" => 6, "z" => 1//4)),
    )
    for (variables, children, malformed, error_type, fragment, status, bound, boundary) in cases
        source = authored(variables, children)
        model = lower(source)
        xml = write_instance(source; preserve_structure=false)
        @test occursin(fragment, xml)
        parsed = parse_instance(xml)
        @test XCSP3._polynomial_smtlib(lower(parsed)) == XCSP3._polynomial_smtlib(model)
        @test_throws error_type lower(authored(variables, malformed))
        result = solve_real(parsed; time_limit_sec=60)
        @test result.status === status && result.bound_proven && result.objective_bound == bound
        @test result.optimality_proven == (status === :optimal)
        @test verify_real_solution(source, result.assignment).feasible
        @test verify_real_solution(source, boundary).feasible == (status === :optimal)
    end
end

@testitem "XCSP3 real element certifies mixed indexed selection" tags=[:real_affine, :real_polynomial] begin
    function fixture(body; optimize=true, index_domain="-2..1", real_index=false, flag=false)
        framework = optimize ? "NCOP" : "NCSP"
        objective = optimize ? "<objectives><minimize>z</minimize></objectives>" : ""
        index_type = real_index ? " type=\"real\"" : ""
        flag_declaration = flag ? "<var id=\"b\">0..1</var>" : ""
        parse_instance("""
            <instance format="XCSP3" type="$framework">
              <variables>
                <var id="i"$index_type>$index_domain</var>$flag_declaration
                <var id="x" type="real">[1/2,1/2]</var><var id="y" type="real">[3/2,3/2]</var>
                <var id="z" type="real">[0,2]</var>
              </variables>
              <constraints>$body</constraints>
              $objective
            </instance>
            """)
    end
    element = "<element><list startIndex=\"-1\">x y</list><index>i</index><value>z</value></element>"
    source = fixture(element)
    assignment = Dict("i" => -1, "x" => 1//2, "y" => 3//2, "z" => 1//2)
    second_choice = merge(assignment, Dict("i" => 0, "z" => 3//2))
    wrong_value = merge(assignment, Dict("z" => 3//2))
    outside_list = merge(assignment, Dict("i" => -2))
    generated = parse_instance(write_instance(source; preserve_structure=false))
    replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
    for model in (source, replay, fixture(replace(element, "<value>z</value>" => "<condition>(le,z)</condition>")))
        result = solve_real(model; time_limit_sec=60)
        @test result.optimality_proven && result.bound_proven
        @test result.objective_value == result.objective_bound == 1//2
        @test result.assignment == assignment
    end
    @test verify_real_solution(source, second_choice).feasible
    @test !verify_real_solution(source, wrong_value).feasible
    @test !verify_real_solution(source, outside_list).feasible
    claim = RealSolution(:optimum, ["i", "x", "y", "z"], [-1, 1//2, 3//2, 1//2]; cost=1//2)
    @test verify_solution(source, claim; require_optimality=true, time_limit_sec=60).optimality === :proven
    impossible = fixture(element; optimize=false, index_domain="1")
    @test solve_real(impossible; time_limit_sec=60).infeasibility_proven
    reified = fixture(replace(element, "<element>" => "<element reifiedBy=\"b\">"); optimize=false, flag=true)
    @test verify_real_solution(reified, merge(outside_list, Dict("b" => 0))).feasible
    @test !verify_real_solution(reified, merge(outside_list, Dict("b" => 1))).feasible
    @test_throws ArgumentError solve_real(fixture(element; real_index=true, index_domain="[-2,1]"); time_limit_sec=60)

    begin
        import z3_jll
        result = solve_polynomial_real(replay; time_limit_sec=60)
        @test result.optimality_proven && result.assignment == assignment
        @test result.objective_value == result.objective_bound == 1//2
        @test verify_polynomial_real_solution(source, result.assignment;
            objective_value=1//2, require_optimality=true, time_limit_sec=60)
        @test verify_polynomial_real_solution(source, second_choice; time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, wrong_value; time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, outside_list; time_limit_sec=60)
        @test solve_polynomial_real(fixture(element; optimize=false); time_limit_sec=60).status === :feasible
        @test solve_polynomial_real(impossible; time_limit_sec=60).infeasibility_proven
        strict = fixture(replace(element, "<value>z</value>" => "<condition>(lt,z)</condition>"))
        limit = solve_polynomial_real(strict; time_limit_sec=60)
        @test limit.status === :infimum && limit.bound_proven && !limit.optimality_proven
        @test limit.objective_bound == 1//2
        @test verify_polynomial_real_solution(strict, limit.assignment; time_limit_sec=60)
        @test !verify_polynomial_real_solution(strict, assignment; time_limit_sec=60)
        @test verify_polynomial_real_solution(reified, merge(outside_list, Dict("b" => 0)); time_limit_sec=60)
        @test !verify_polynomial_real_solution(reified, merge(outside_list, Dict("b" => 1)); time_limit_sec=60)
    end
    entry = coverage_entry(:element, :real_indexed_selection)
    @test entry.verify_assignment && all(in(entry.execution_profiles),
        (:exact_rational_affine, :z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
end

@testitem "XCSP3 real nValues certifies distinct values with integer counts" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(target; operator="eq", objective=nothing, count_variable="", list="x y z")
            framework = isnothing(objective) ? "NCSP" : "NCOP"
            objectives = isnothing(objective) ? "" : "<objectives><minimize>$objective</minimize></objectives>"
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables>
                    <var id="x" type="real">[0,1]</var><var id="y" type="real">[0,1]</var>
                    <var id="z" type="real">[1/2,1/2]</var>$count_variable
                  </variables>
                  <constraints>
                    <intension>eq(add(x,y),1)</intension>
                    <nValues><list>$list</list><condition>($operator,$target)</condition></nValues>
                  </constraints>
                  $objectives
                </instance>
                """)
        end
        single = fixture(1; objective="x")
        xml = parse_instance(write_instance(single; preserve_structure=false))
        replay = parse_instance_json(write_instance_json(xml; preserve_structure=false))
        equal = Dict("x" => 1//2, "y" => 1//2, "z" => 1//2)
        distinct = Dict("x" => 0, "y" => 1, "z" => 1//2)
        proof = solve_real(replay; polynomial_fallback=true, time_limit_sec=60)
        @test proof.profile === :polynomial && proof.optimality_proven && proof.bound_proven
        @test proof.objective_value == proof.objective_bound == 1//2
        @test proof.assignment == equal
        @test verify_polynomial_real_solution(single, equal;
            objective_value=1//2, require_optimality=true, time_limit_sec=60)
        @test !verify_polynomial_real_solution(single, distinct; time_limit_sec=60)
        claim = RealSolution(:optimum, ["x", "y", "z"], fill(1//2, 3); cost=1//2)
        @test verify_solution(single, claim; require_optimality=true, time_limit_sec=60).optimality === :proven

        double = fixture(2)
        @test solve_polynomial_real(double; time_limit_sec=60).infeasibility_proven
        triple = fixture(3; list="x y z z")
        witness = solve_polynomial_real(triple; time_limit_sec=60)
        @test witness.status === :feasible && length(Set(values(witness.assignment))) == 3
        @test verify_polynomial_real_solution(triple, distinct; time_limit_sec=60)
        @test !verify_polynomial_real_solution(triple, equal; time_limit_sec=60)
        less_than_three = solve_polynomial_real(fixture(3; operator="lt"); time_limit_sec=60)
        @test less_than_three.status === :feasible && less_than_three.assignment == equal
        @test solve_polynomial_real(fixture(4; list="x y z z"); time_limit_sec=60).infeasibility_proven

        variable = fixture("k"; objective="k", count_variable="<var id=\"k\">1..3</var>")
        proof = solve_real(variable; polynomial_fallback=true, time_limit_sec=60)
        @test proof.optimality_proven && proof.assignment == merge(equal, Dict("k" => 1))
        @test proof.objective_value == proof.objective_bound == 1
        @test verify_polynomial_real_solution(variable, merge(distinct, Dict("k" => 3));
            objective_value=3, time_limit_sec=60)
        @test !verify_polynomial_real_solution(variable, merge(distinct, Dict("k" => 2)); time_limit_sec=60)
        @test solve_polynomial_real(fixture("k"; count_variable="<var id=\"k\">2</var>");
            time_limit_sec=60).infeasibility_proven
        @test_throws ArgumentError solve_polynomial_real(
            fixture("k"; count_variable="<var id=\"k\" type=\"real\">[1,3]</var>"); time_limit_sec=60)

        entry = coverage_entry(:nvalues, :real_distinct_scalar_values)
        @test entry.verify_assignment && all(in(entry.execution_profiles),
            (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
    end
end

@testitem "XCSP3 real minimum and maximum constraints preserve exact bounds" tags=[:real_affine, :real_polynomial] begin
    function fixture(kind; nonlinear=false, optimize=true, domain="[0,1]")
        sense, comparison = kind == "maximum" ? ("minimize", "le") : ("maximize", "ge")
        operands = nonlinear ? "sqr(x) sqr(y)" : "x y"
        framework = optimize ? "NCOP" : "NCSP"
        objective = optimize ? "<objectives><$sense>z</$sense></objectives>" : ""
        parse_instance("""
            <instance format="XCSP3" type="$framework">
              <variables>
                <var id="x" type="real">[0,1]</var><var id="y" type="real">[0,1]</var>
                <var id="z" type="real">$domain</var>
              </variables>
              <constraints>
                <intension>eq(add(x,y),1)</intension>
                <$kind><list>$operands</list><condition>($comparison,z)</condition></$kind>
              </constraints>
              $objective
            </instance>
            """)
    end
    for kind in ("minimum", "maximum")
        source = fixture(kind)
        result = solve_real(source; time_limit_sec=60)
        @test result.optimality_proven && result.bound_proven
        @test result.objective_value == result.objective_bound == 1//2
        @test result.assignment == Dict("x" => 1//2, "y" => 1//2, "z" => 1//2)
        @test !verify_real_solution(source, Dict("x" => 0, "y" => 1, "z" => 1//2)).feasible
        entry = coverage_entry(Symbol(kind), :real_scalar_extremum)
        @test entry.verify_assignment && all(in(entry.execution_profiles),
            (:exact_rational_affine, :z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
    end

    begin
        import z3_jll
        for kind in ("minimum", "maximum")
            source = fixture(kind; nonlinear=true)
            xml = parse_instance(write_instance(source; preserve_structure=false))
            replay = parse_instance_json(write_instance_json(xml; preserve_structure=false))
            proof = solve_real(replay; polynomial_fallback=true, time_limit_sec=60)
            @test proof.profile === :polynomial && proof.optimality_proven && proof.bound_proven
            @test proof.objective_value == proof.objective_bound == 1//4
            @test proof.assignment == Dict("x" => 1//2, "y" => 1//2, "z" => 1//4)
            @test verify_polynomial_real_solution(source, proof.assignment;
                objective_value=1//4, require_optimality=true, time_limit_sec=60)
            @test !verify_polynomial_real_solution(source, Dict("x" => 0, "y" => 1, "z" => 1//4);
                time_limit_sec=60)
            feasible = fixture(kind; nonlinear=true, optimize=false, domain="[1/4,1/4]")
            @test solve_polynomial_real(feasible; time_limit_sec=60).assignment == proof.assignment
            excluded = kind == "maximum" ? "[0,0]" : "[1,1]"
            infeasible = fixture(kind; nonlinear=true, optimize=false, domain=excluded)
            @test solve_polynomial_real(infeasible; time_limit_sec=60).infeasibility_proven
        end
    end
end

@testitem "XCSP3 real ordered chains certify lengths and strict bounds" tags=[:real_affine, :real_polynomial] begin
    function fixture(operator; optimize=true, end_domain="[0,4]")
        framework = optimize ? "NCOP" : "NCSP"
        sense = operator in ("ge", "gt") ? "maximize" : "minimize"
        objective = optimize ? "<objectives><$sense>c</$sense></objectives>" : ""
        parse_instance("""
            <instance format="XCSP3" type="$framework">
              <variables>
                <var id="a" type="real">[0,0]</var><var id="b" type="real">[0,4]</var>
                <var id="c" type="real">$end_domain</var><var id="d" type="real">[1/2,1/2]</var>
              </variables>
              <constraints>
                <ordered><list>a b c</list><lengths>d 1</lengths><operator>$operator</operator></ordered>
              </constraints>
              $objective
            </instance>
            """)
    end
    boundary = Dict("a" => 0, "b" => 1//2, "c" => 3//2, "d" => 1//2)
    wrong = merge(boundary, Dict("b" => 1//4))
    for (closed, strict, status, excluded_domain) in (("le", "lt", :infimum, "[0,3/2]"),
            ("ge", "gt", :supremum, "[3/2,4]"))
        source = fixture(closed)
        xml = parse_instance(write_instance(source; preserve_structure=false))
        replay = parse_instance_json(write_instance_json(xml; preserve_structure=false))
        result = solve_real(replay; time_limit_sec=60)
        @test result.optimality_proven && result.assignment == boundary
        @test result.objective_value == result.objective_bound == 3//2
        @test !verify_real_solution(source, wrong).feasible
        open = fixture(strict)
        proof = solve_real(open; time_limit_sec=60)
        @test proof.status === status && proof.bound_proven && !proof.optimality_proven
        @test proof.objective_bound == 3//2 && verify_real_solution(open, proof.assignment).feasible
        @test !verify_real_solution(open, boundary).feasible
        @test solve_real(fixture(strict; optimize=false, end_domain=excluded_domain);
            time_limit_sec=60).infeasibility_proven
    end

    begin
        import z3_jll
        for (closed, strict, status, excluded_domain) in (("le", "lt", :infimum, "[0,3/2]"),
                ("ge", "gt", :supremum, "[3/2,4]"))
            source = fixture(closed)
            result = solve_polynomial_real(source; time_limit_sec=60)
            @test result.optimality_proven && result.assignment == boundary
            @test result.objective_value == result.objective_bound == 3//2
            @test !verify_polynomial_real_solution(source, wrong; time_limit_sec=60)
            open = fixture(strict)
            proof = solve_polynomial_real(open; time_limit_sec=60)
            @test proof.status === status && proof.bound_proven && !proof.optimality_proven
            @test proof.objective_bound == 3//2
            @test verify_polynomial_real_solution(open, proof.assignment;
                objective_value=proof.objective_value, time_limit_sec=60)
            @test !verify_polynomial_real_solution(open, boundary; time_limit_sec=60)
            @test solve_polynomial_real(fixture(closed; optimize=false); time_limit_sec=60).status === :feasible
            @test solve_polynomial_real(fixture(strict; optimize=false, end_domain=excluded_domain);
                time_limit_sec=60).infeasibility_proven
        end
    end
    entry = coverage_entry(:ordered, :real_scalar_lengths)
    @test entry.verify_assignment && all(in(entry.execution_profiles),
        (:exact_rational_affine, :z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
end

@testitem "XCSP3 real allDistant certifies pairwise spacing" tags=[:real_affine, :real_polynomial] begin
    function fixture(operator; optimize=true, end_domain="[1,1]", distance_domain="[0,1]")
        framework = optimize ? "NCOP" : "NCSP"
        objective = optimize ? "<objectives><maximize>d</maximize></objectives>" : ""
        parse_instance("""
            <instance format="XCSP3" type="$framework">
              <variables>
                <var id="a" type="real">[0,0]</var><var id="b" type="real">[0,1]</var>
                <var id="c" type="real">$end_domain</var><var id="d" type="real">$distance_domain</var>
              </variables>
              <constraints><allDistant><list>a b c</list><condition>($operator,d)</condition></allDistant></constraints>
              $objective
            </instance>
            """)
    end
    boundary = Dict("a" => 0, "b" => 1//2, "c" => 1, "d" => 1//2)
    closed = fixture("ge")
    xml = parse_instance(write_instance(closed; preserve_structure=false))
    replay = parse_instance_json(write_instance_json(xml; preserve_structure=false))
    proof = solve_real(replay; time_limit_sec=60)
    @test proof.optimality_proven && proof.assignment == boundary
    @test proof.objective_value == proof.objective_bound == 1//2
    open = fixture("gt")
    limit = solve_real(open; time_limit_sec=60)
    @test limit.status === :supremum && limit.bound_proven && !limit.optimality_proven
    @test limit.objective_bound == 1//2 && verify_real_solution(open, limit.assignment).feasible
    @test !verify_real_solution(open, boundary).feasible
    impossible = fixture("gt"; optimize=false, distance_domain="[1/2,1]")
    @test solve_real(impossible; time_limit_sec=60).infeasibility_proven

    general = fixture("ge"; optimize=false, end_domain="[0,1]")
    nonadjacent = Dict("a" => 0, "b" => 1, "c" => 1//4, "d" => 1//2)
    @test !verify_real_solution(general, nonadjacent).feasible
    element = XCSP3._symbolic_constraint_element(only(closed.constraints))
    @test_throws XCSP3._RealSearchLimit XCSP3._real_all_distant_predicate(
        element, XCSP3._solution_array_layouts(closed), 2, XCSP3._real_budget_limit)

    begin
        import z3_jll
        proof = solve_polynomial_real(replay; time_limit_sec=60)
        @test proof.optimality_proven && proof.assignment == boundary
        @test proof.objective_value == proof.objective_bound == 1//2
        @test verify_polynomial_real_solution(closed, boundary;
            objective_value=1//2, require_optimality=true, time_limit_sec=60)
        limit = solve_polynomial_real(open; time_limit_sec=60)
        @test limit.status === :supremum && limit.bound_proven && !limit.optimality_proven
        @test limit.objective_bound == 1//2
        @test verify_polynomial_real_solution(open, limit.assignment;
            objective_value=limit.objective_value, time_limit_sec=60)
        @test !verify_polynomial_real_solution(open, boundary; time_limit_sec=60)
        @test !verify_polynomial_real_solution(general, nonadjacent; time_limit_sec=60)
        @test solve_polynomial_real(general; time_limit_sec=60).status === :feasible
        @test solve_polynomial_real(impossible; time_limit_sec=60).infeasibility_proven
    end
    entry = coverage_entry(:all_distant, :real_scalar_distance)
    @test entry.verify_assignment && all(in(entry.execution_profiles),
        (:exact_rational_affine, :z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
end

@testitem "XCSP3 real extremum indices certify exact ranked ties" tags=[:real_affine, :real_polynomial] begin
    using XCSP3: AbstractVariable, IntegerVariable

    leaf(tag, text; attrs=Dict{String,String}()) = CoreElement(tag, attrs, text, CoreElement[])
    declare_real(name, domain) = GenericVariable(name, :real,
        leaf("var", domain; attrs=Dict("id" => name, "type" => "real")))
    function authored(kind, family, rank)
        variables = AbstractVariable[IntegerVariable("i", [(-1, 1)]),
            declare_real("x", "[0,1]"), declare_real("m", "[1/2,1/2]")]
        attributes = Dict("rank" => rank)
        body = CoreElement(kind, attributes, "", [
            leaf("list", "x m x"; attrs=Dict("startIndex" => "-1")), leaf("condition", "(eq,i)")])
        return Instance(; type="NCSP", variables,
            constraints=[CoreConstraint(nothing, family, (; element=body), attributes)])
    end
    function fixture(kind, rank; nonlinear=false, optimize=true, index_domain="1", real_index=false)
        framework = optimize ? "NCOP" : "NCSP"
        sense = kind == "minimumArg" ? "maximize" : "minimize"
        objective = optimize ? "<objectives><$sense>x</$sense></objectives>" : ""
        operand = nonlinear ? "sqr(x)" : "x"
        midpoint = nonlinear ? "1/4" : "1/2"
        index_type = real_index ? " type=\"real\"" : ""
        parse_instance("""
            <instance format="XCSP3" type="$framework">
              <variables>
                <var id="i"$index_type>$index_domain</var><var id="x" type="real">[0,1]</var>
                <var id="m" type="real">[$midpoint,$midpoint]</var>
              </variables>
              <constraints>
                <$kind rank="$rank"><list startIndex="-1">$operand m $operand</list><condition>(eq,i)</condition></$kind>
              </constraints>
              $objective
            </instance>
            """)
    end

    for (kind, family) in (("minimumArg", :minimum_arg), ("maximumArg", :maximum_arg))
        expected = Dict("i" => 1, "x" => 1//2, "m" => 1//2)
        for rank in ("last", "any")
            proof = solve_real(fixture(kind, rank); time_limit_sec=60)
            @test proof.optimality_proven && proof.assignment == expected
            @test proof.objective_value == proof.objective_bound == 1//2
        end
        @test solve_real(fixture(kind, "first"; optimize=false); time_limit_sec=60).infeasibility_proven
        for (rank, indices) in (("first", (-1,)), ("last", (1,)), ("any", (-1, 0, 1)))
            source = fixture(kind, rank; optimize=false, index_domain="-1..1")
            generated = authored(kind, family, rank)
            xml = write_instance(generated; preserve_structure=false)
            @test occursin("<$kind rank=\"$rank\"><list startIndex=\"-1\">x m x</list><condition>(eq,i)</condition></$kind>", xml)
            for model in (source, generated, parse_instance(xml), parse_instance_json(write_instance_json(generated)))
                for index in -1:1
                    @test verify_real_solution(model, merge(expected, Dict("i" => index))).feasible == (index in indices)
                end
            end
        end
        @test_throws ArgumentError solve_real(authored(kind, family, "middle"); time_limit_sec=60)
        @test_throws ArgumentError solve_real(
            fixture(kind, "last"; index_domain="[0,1]", real_index=true); time_limit_sec=60)
        entry = coverage_entry(family, :real_extremum_indices)
        @test entry.verify_assignment && all(in(entry.execution_profiles),
            (:exact_rational_affine, :z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
    end

    begin
        import z3_jll
        for kind in ("minimumArg", "maximumArg")
            source = fixture(kind, "last"; nonlinear=true)
            xml = parse_instance(write_instance(source; preserve_structure=false))
            replay = parse_instance_json(write_instance_json(xml; preserve_structure=false))
            expected = Dict("i" => 1, "x" => 1//2, "m" => 1//4)
            proof = solve_real(replay; polynomial_fallback=true, time_limit_sec=60)
            @test proof.profile === :polynomial && proof.optimality_proven && proof.assignment == expected
            @test proof.objective_value == proof.objective_bound == 1//2
            @test verify_polynomial_real_solution(source, expected;
                objective_value=1//2, require_optimality=true, time_limit_sec=60)
            @test solve_polynomial_real(fixture(kind, "last"; nonlinear=true, optimize=false);
                time_limit_sec=60).status === :feasible
            @test solve_polynomial_real(fixture(kind, "first"; nonlinear=true, optimize=false);
                time_limit_sec=60).infeasibility_proven
            @test solve_polynomial_real(source; max_rows=8, time_limit_sec=60).status === :row_limit
        end
    end
end

@testitem "XCSP3 real lex certifies the first differing coordinate" tags=[:real_affine, :real_polynomial] begin
    function fixture(operator; optimize=true, domain="[0,1]", left="x 0", right="t 0", extra="")
        framework = optimize ? "NCOP" : "NCSP"
        sense = operator in ("le", "lt") ? "maximize" : "minimize"
        objective = optimize ? "<objectives><$sense>x</$sense></objectives>" : ""
        parse_instance("""
            <instance format="XCSP3" type="$framework">
              <variables><var id="x" type="real">$domain</var><var id="t" type="real">[1/2,1/2]</var></variables>
              <constraints><lex><list>$left</list><list>$right</list>$extra<operator>$operator</operator></lex></constraints>
              $objective
            </instance>
            """)
    end
    boundary = Dict("x" => 1//2, "t" => 1//2)
    for (closed, strict, status, excluded) in (("le", "lt", :supremum, "[1/2,1]"),
            ("ge", "gt", :infimum, "[0,1/2]"))
        source = fixture(closed)
        xml = parse_instance(write_instance(source; preserve_structure=false))
        replay = parse_instance_json(write_instance_json(xml; preserve_structure=false))
        result = solve_real(replay; time_limit_sec=60)
        @test result.optimality_proven && result.assignment == boundary
        @test result.objective_value == result.objective_bound == 1//2
        open = fixture(strict)
        proof = solve_real(open; time_limit_sec=60)
        @test proof.status === status && proof.bound_proven && !proof.optimality_proven
        @test proof.objective_bound == 1//2 && verify_real_solution(open, proof.assignment).feasible
        @test !verify_real_solution(open, boundary).feasible
        @test solve_real(fixture(strict; optimize=false, domain=excluded); time_limit_sec=60).infeasibility_proven
    end
    prefix_control = fixture("lt"; left="x 0 1", right="t 1 0")
    result = solve_real(prefix_control; time_limit_sec=60)
    @test result.optimality_proven && result.assignment == boundary
    @test result.objective_bound == 1//2
    @test solve_real(fixture("le"; optimize=false, extra="<list>t -1</list>"); time_limit_sec=60).infeasibility_proven
    element = XCSP3._symbolic_constraint_element(only(prefix_control.constraints))
    @test_throws XCSP3._RealSearchLimit XCSP3._real_lex_predicate(
        element, XCSP3._solution_array_layouts(prefix_control), 5, XCSP3._real_budget_limit)

    begin
        import z3_jll
        for (closed, strict, status, excluded) in (("le", "lt", :supremum, "[1/2,1]"),
                ("ge", "gt", :infimum, "[0,1/2]"))
            local result = solve_polynomial_real(fixture(closed); time_limit_sec=60)
            @test result.optimality_proven && result.assignment == boundary
            @test result.objective_value == result.objective_bound == 1//2
            open = fixture(strict)
            proof = solve_polynomial_real(open; time_limit_sec=60)
            @test proof.status === status && proof.bound_proven && !proof.optimality_proven
            @test proof.objective_bound == 1//2
            @test verify_polynomial_real_solution(open, proof.assignment;
                objective_value=proof.objective_value, time_limit_sec=60)
            @test !verify_polynomial_real_solution(open, boundary; time_limit_sec=60)
            @test solve_polynomial_real(fixture(strict; optimize=false, domain=excluded);
                time_limit_sec=60).infeasibility_proven
        end
        result = solve_polynomial_real(prefix_control; time_limit_sec=60)
        @test result.optimality_proven && result.assignment == boundary
        @test result.objective_bound == 1//2
        @test solve_polynomial_real(fixture("le"; optimize=false); time_limit_sec=60).status === :feasible

        for (operator, expected) in (("le", :optimal), ("lt", :supremum))
            source = fixture(operator)
            model = XCSP3._polynomial_model(source; max_variables=2, max_rows=100)
            x, t = model.symbols
            cost = XCSP3._POLYNOMIAL_COST
            invalid = "(objectives ($cost (/ 1.0 2.0))) (($x (- 1.0)) ($t (/ 1.0 2.0)) ($cost (- 1.0)))"
            started = time_ns()
            function run(query; symbols=String[], mode=:decision)
                mode === :maximize && return (; status=:feasible, values=invalid)
                return XCSP3._polynomial_run(query, started, 60, 100000; symbols, mode)
            end
            local result = XCSP3._solve_polynomial_optimization(model, run, XCSP3._polynomial_smtlib(model),
                [model.symbols; cost])
            @test result.status === expected && result.bound_proven && result.objective_bound == 1//2
            @test result.optimality_proven == (operator == "le")
            @test result.optimality_proven ? result.objective_value == result.objective_bound : result.objective_value < result.objective_bound
            @test verify_polynomial_real_solution(source, result.assignment;
                objective_value=result.objective_value, require_optimality=result.optimality_proven, time_limit_sec=60)
        end
    end
    entry = coverage_entry(:lex_lists, :real_scalar_lists)
    @test entry.verify_assignment && all(in(entry.execution_profiles),
        (:exact_rational_affine, :z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
end

@testitem "XCSP3 real noOverlap certifies one-dimensional tasks" tags=[:real_affine, :real_polynomial] begin
    function fixture(; optimize=true, second_domain="[0,2]", duration="[3/2,3/2]",
            second_length="1", zero_ignored=nothing)
        framework = optimize ? "NCOP" : "NCSP"
        objective = optimize ? "<objectives><minimize>b</minimize></objectives>" : ""
        attributes = isnothing(zero_ignored) ? "" : " zeroIgnored=\"$zero_ignored\""
        parse_instance("""
            <instance format="XCSP3" type="$framework">
              <variables>
                <var id="a" type="real">[0,0]</var><var id="b" type="real">$second_domain</var>
                <var id="d" type="real">$duration</var>
              </variables>
              <constraints>
                <noOverlap$attributes><origins>a b</origins><lengths>d $second_length</lengths></noOverlap>
              </constraints>
              $objective
            </instance>
            """)
    end
    source = fixture()
    xml = parse_instance(write_instance(source; preserve_structure=false))
    replay = parse_instance_json(write_instance_json(xml; preserve_structure=false))
    expected = Dict("a" => 0, "b" => 3//2, "d" => 3//2)
    inside = merge(expected, Dict("b" => 1//2))
    proof = solve_real(replay; time_limit_sec=60)
    @test proof.optimality_proven && proof.bound_proven && proof.assignment == expected
    @test proof.objective_value == proof.objective_bound == 3//2
    @test !verify_real_solution(source, inside).feasible
    cap = fixture(; optimize=false, second_domain="[0,1]")
    @test solve_real(cap; time_limit_sec=60).infeasibility_proven

    zero_ignored = fixture(; optimize=false, second_domain="[1/2,1/2]", second_length="0")
    zero_counted = fixture(; optimize=false, second_domain="[1/2,1/2]", second_length="0", zero_ignored=false)
    negative = fixture(; optimize=false, duration="[-1/2,-1/2]", second_length="0")
    @test verify_real_solution(zero_ignored, inside).feasible
    @test solve_real(zero_counted; time_limit_sec=60).infeasibility_proven
    @test solve_real(negative; time_limit_sec=60).infeasibility_proven
    fractional = solve_real(fixture(; second_length="0.50000000000000001"); time_limit_sec=60)
    @test fractional.optimality_proven && fractional.objective_bound == 3//2
    element = XCSP3._symbolic_constraint_element(only(source.constraints))
    @test_throws XCSP3._RealSearchLimit XCSP3._real_no_overlap_predicate(
        element, XCSP3._solution_array_layouts(source), 2, XCSP3._real_budget_limit)

    begin
        import z3_jll
        proof = solve_polynomial_real(replay; time_limit_sec=60)
        @test proof.optimality_proven && proof.bound_proven && proof.assignment == expected
        @test proof.objective_value == proof.objective_bound == 3//2
        @test verify_polynomial_real_solution(source, expected;
            objective_value=3//2, require_optimality=true, time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, inside; time_limit_sec=60)
        @test solve_polynomial_real(cap; time_limit_sec=60).infeasibility_proven
        @test solve_polynomial_real(zero_ignored; time_limit_sec=60).status === :feasible
        @test solve_polynomial_real(zero_counted; time_limit_sec=60).infeasibility_proven
        @test solve_polynomial_real(negative; time_limit_sec=60).infeasibility_proven
    end
    entry = coverage_entry(:no_overlap, :real_scalar_tasks)
    @test entry.verify_assignment && all(in(entry.execution_profiles),
        (:exact_rational_affine, :z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
end

@testitem "XCSP3 real cumulative certifies half-open event loads" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(capacity; optimize=true, b_domain="[0,2]", a_domain="[0,0]", d="3/2",
                heights="h h", explicit_ends=false)
            framework = optimize ? "NCOP" : "NCSP"
            objective = optimize ? "<objectives><minimize>b</minimize></objectives>" : ""
            end_vars = explicit_ends ? "<var id=\"e\" type=\"real\">[3/2,3/2]</var><var id=\"f\" type=\"real\">[1,3]</var>" : ""
            ends = explicit_ends ? "<ends>e f</ends>" : ""
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables>
                    <var id="a" type="real">$a_domain</var><var id="b" type="real">$b_domain</var>
                    <var id="d" type="real">[$d,$d]</var><var id="h" type="real">[3/4,3/4]</var>
                    <var id="cap" type="real">[$capacity,$capacity]</var>$end_vars
                  </variables>
                  <constraints>
                    <cumulative><origins>a b</origins><lengths>d 1</lengths>$ends<heights>$heights</heights>
                      <condition>(le,cap)</condition></cumulative>
                  </constraints>
                  $objective
                </instance>
                """)
        end
        for (capacity, optimum) in (("1", 3//2), ("3/2", 0))
            source = fixture(capacity; explicit_ends=true)
            xml = parse_instance(write_instance(source; preserve_structure=false))
            replay = parse_instance_json(write_instance_json(xml; preserve_structure=false))
            proof = solve_real(replay; polynomial_fallback=true, time_limit_sec=60)
            @test proof.profile === :polynomial && proof.optimality_proven && proof.bound_proven
            @test proof.assignment["b"] == proof.objective_value == proof.objective_bound == optimum
            @test proof.assignment["e"] == 3//2 && proof.assignment["f"] == optimum + 1
            @test verify_polynomial_real_solution(source, proof.assignment;
                objective_value=optimum, require_optimality=true, time_limit_sec=60)
            @test !verify_polynomial_real_solution(source, merge(proof.assignment, Dict("f" => optimum + 3//2));
                time_limit_sec=60)
        end
        @test solve_polynomial_real(fixture("1"; optimize=false, b_domain="[0,1]"); time_limit_sec=60).infeasibility_proven

        ends_first = fixture("1"; optimize=false, b_domain="[0,0]", d="1/2", heights="-1 2")
        ends_together = fixture("1"; optimize=false, b_domain="[0,0]", d="1", heights="-1 2")
        @test solve_polynomial_real(ends_first; time_limit_sec=60).infeasibility_proven
        @test solve_polynomial_real(ends_together; time_limit_sec=60).status === :feasible

        entirely_before_zero = fixture("1"; optimize=false, a_domain="[-2,-2]", d="1", heights="2 0")
        crosses_zero = fixture("1"; optimize=false, a_domain="[-1/2,-1/2]", d="1", heights="2 0")
        @test solve_polynomial_real(entirely_before_zero; time_limit_sec=60).status === :feasible
        @test solve_polynomial_real(crosses_zero; time_limit_sec=60).infeasibility_proven
        @test solve_polynomial_real(fixture("1"; optimize=false, d="-1/2"); time_limit_sec=60).infeasibility_proven
        @test solve_polynomial_real(fixture("1"); max_rows=7, time_limit_sec=60).status === :row_limit
        entry = coverage_entry(:cumulative, :real_single_resource_tasks)
        @test entry.verify_assignment && all(in(entry.execution_profiles),
            (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
    end
end

@testitem "XCSP3 real count certifies occurrence multiplicities" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(target; objective=nothing, list="x y", counter="")
            framework = isnothing(objective) ? "NCSP" : "NCOP"
            objectives = isnothing(objective) ? "" : "<objectives><minimize>$objective</minimize></objectives>"
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables>
                    <var id="x" type="real">[0,1]</var><var id="y" type="real">[0,1]</var>
                    <var id="a" type="real">[1/4,1/4]</var><var id="b" type="real">[3/4,3/4]</var>$counter
                  </variables>
                  <constraints>
                    <intension>eq(add(x,y),1)</intension>
                    <count><list>$list</list><values>a a b</values><condition>(eq,$target)</condition></count>
                  </constraints>
                  $objectives
                </instance>
                """)
        end
        source = fixture(2; objective="x")
        xml = parse_instance(write_instance(source; preserve_structure=false))
        replay = parse_instance_json(write_instance_json(xml; preserve_structure=false))
        expected = Dict("x" => 1//4, "y" => 3//4, "a" => 1//4, "b" => 3//4)
        unmatched = merge(expected, Dict("x" => 0, "y" => 1))
        proof = solve_real(replay; polynomial_fallback=true, time_limit_sec=60)
        @test proof.profile === :polynomial && proof.optimality_proven && proof.bound_proven
        @test proof.assignment == expected && proof.objective_value == proof.objective_bound == 1//4
        @test verify_polynomial_real_solution(source, expected;
            objective_value=1//4, require_optimality=true, time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, unmatched; time_limit_sec=60)
        @test solve_polynomial_real(fixture(1); time_limit_sec=60).infeasibility_proven
        @test solve_polynomial_real(fixture(3); time_limit_sec=60).infeasibility_proven
        @test solve_polynomial_real(fixture(0); time_limit_sec=60).status === :feasible
        @test verify_polynomial_real_solution(fixture(0), unmatched; time_limit_sec=60)

        repeated = fixture(3; objective="x", list="x x y")
        repeated_proof = solve_polynomial_real(repeated; time_limit_sec=60)
        @test repeated_proof.optimality_proven && repeated_proof.assignment == expected
        @test repeated_proof.objective_bound == 1//4
        @test !verify_polynomial_real_solution(fixture(2; list="x x y"), expected; time_limit_sec=60)

        variable = fixture("k"; objective="k", counter="<var id=\"k\">1..2</var>")
        proof = solve_polynomial_real(variable; time_limit_sec=60)
        @test proof.optimality_proven && proof.objective_value == proof.objective_bound == 2
        @test verify_polynomial_real_solution(variable, proof.assignment;
            objective_value=2, require_optimality=true, time_limit_sec=60)
        @test_throws ArgumentError solve_polynomial_real(
            fixture("k"; counter="<var id=\"k\" type=\"real\">[1,2]</var>"); time_limit_sec=60)
        entry = coverage_entry(:count, :real_scalar_occurrences)
        @test entry.verify_assignment && all(in(entry.execution_profiles),
            (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
    end
end

@testitem "XCSP3 real binPacking certifies exact occupied-bin loads" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(; sizes="s 5/4", limit_domain="[0,2]", operator="le", optimize=true, real_bin=false)
            framework = optimize ? "NCOP" : "NCSP"
            objective = optimize ? "<objectives><minimize>cap</minimize></objectives>" : ""
            bin = real_bin ? "<var id=\"j\" type=\"real\">[0,1]</var>" : "<var id=\"j\">0..1</var>"
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables>
                    <var id="i">0</var>$bin
                    <var id="s" type="real">[3/4,3/4]</var><var id="cap" type="real">$limit_domain</var>
                  </variables>
                  <constraints>
                    <binPacking><list>i j</list><sizes>$sizes</sizes><condition>($operator,cap)</condition></binPacking>
                  </constraints>
                  $objective
                </instance>
                """)
        end
        source = fixture()
        generated = parse_instance(write_instance(source; preserve_structure=false))
        replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
        separated = Dict("i" => 0, "j" => 1, "s" => 3//4, "cap" => 5//4)
        together = merge(separated, Dict("j" => 0))
        result = solve_real(replay; polynomial_fallback=true, time_limit_sec=60)
        @test result.profile === :polynomial && result.optimality_proven && result.bound_proven
        @test result.assignment == separated
        @test result.objective_value == result.objective_bound == 5//4
        @test verify_polynomial_real_solution(source, separated;
            objective_value=5//4, require_optimality=true, time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, together; time_limit_sec=60)
        @test solve_polynomial_real(fixture(; optimize=false, limit_domain="[0,1]"); time_limit_sec=60).infeasibility_proven

        open = fixture(; operator="lt")
        bound = solve_polynomial_real(open; time_limit_sec=60)
        @test bound.status === :infimum && bound.bound_proven && !bound.optimality_proven
        @test bound.objective_value > bound.objective_bound == 5//4
        @test !verify_polynomial_real_solution(open, separated; time_limit_sec=60)
        occupied = fixture(; optimize=false, operator="gt", limit_domain="[0,0]")
        @test verify_polynomial_real_solution(occupied, merge(together, Dict("cap" => 0)); time_limit_sec=60)
        @test solve_polynomial_real(occupied; time_limit_sec=60).status === :feasible

        precise = fixture(; sizes="s 1.2500000000000000001")
        exact = big"12500000000000000001" // big"10000000000000000000"
        precise_replay = parse_instance_json(write_instance_json(precise; preserve_structure=false))
        proof = solve_polynomial_real(precise_replay; time_limit_sec=60)
        @test proof.optimality_proven && proof.objective_value == proof.objective_bound == exact
        @test !verify_polynomial_real_solution(precise, separated; time_limit_sec=60)
        @test verify_polynomial_real_solution(precise, merge(separated, Dict("cap" => exact));
            objective_value=exact, require_optimality=true, time_limit_sec=60)
        @test_throws ArgumentError solve_polynomial_real(fixture(; real_bin=true); time_limit_sec=60)
        entry = coverage_entry(:bin_packing, :real_uniform_condition)
        @test entry.verify_assignment && all(in(entry.execution_profiles),
            (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
    end
end

@testitem "XCSP3 real cumulative certifies indexed resources" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(machine_domain; optimize=true, b_domain="[0,2]", operator="le", real_machine=false)
            framework = optimize ? "NCOP" : "NCSP"
            objective = optimize ? "<objectives><minimize>b</minimize></objectives>" : ""
            machine_type = real_machine ? " type=\"real\"" : ""
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables>
                    <var id="a" type="real">[0,0]</var><var id="b" type="real">$b_domain</var>
                    <var id="d" type="real">[3/2,3/2]</var><var id="cap" type="real">[3/4,3/4]</var>
                    <var id="m1">-1</var><var id="m2"$machine_type>$machine_domain</var>
                  </variables>
                  <constraints>
                    <cumulative>
                      <origins>a b</origins><lengths>d 1</lengths><heights>cap cap</heights>
                      <machines>m1 m2</machines><conditions startIndex="-1">($operator,cap)($operator,cap)</conditions>
                    </cumulative>
                  </constraints>
                  $objective
                </instance>
                """)
        end
        for (domain, optimum, machine) in (("-1..0", 0, 0), ("-1", 3//2, -1))
            source = fixture(domain)
            xml = parse_instance(write_instance(source; preserve_structure=false))
            model = parse_instance_json(write_instance_json(xml; preserve_structure=false))
            proof = solve_real(model; polynomial_fallback=true, time_limit_sec=60)
            @test proof.profile === :polynomial && proof.optimality_proven && proof.bound_proven
            @test proof.assignment["b"] == proof.objective_value == proof.objective_bound == optimum
            @test proof.assignment["m2"] == machine
            @test verify_polynomial_real_solution(source, proof.assignment;
                objective_value=optimum, require_optimality=true, time_limit_sec=60)
            @test !verify_polynomial_real_solution(source, merge(proof.assignment, Dict("m2" => 1));
                time_limit_sec=60)
        end
        inactive = fixture("-1"; optimize=false, b_domain="[3/2,3/2]", operator="ge")
        witness = solve_polynomial_real(inactive; time_limit_sec=60)
        @test witness.status === :feasible && verify_polynomial_real_solution(inactive, witness.assignment; time_limit_sec=60)
        @test solve_polynomial_real(fixture("1"; optimize=false); time_limit_sec=60).infeasibility_proven
        @test solve_polynomial_real(fixture("-1"; optimize=false, b_domain="[0,1]");
            time_limit_sec=60).infeasibility_proven
        @test solve_polynomial_real(fixture("-1..0"); max_rows=15, time_limit_sec=60).status === :row_limit
        @test_throws ArgumentError solve_polynomial_real(fixture("[-1,0]"; real_machine=true); time_limit_sec=60)
        entry = coverage_entry(:cumulative, :real_indexed_machines)
        @test entry.verify_assignment && all(in(entry.execution_profiles),
            (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
    end
end

@testitem "XCSP3 real knapsack certifies weighted integer quantities" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(capacity; profits="5/4 1/2", optimize=true, profit_domain="[0,2]", real_quantity=false)
            framework = optimize ? "NCOP" : "NCSP"
            objective = optimize ? "<objectives><maximize>p</maximize></objectives>" : ""
            quantity = real_quantity ? "<var id=\"x\" type=\"real\">[0,1]</var>" : "<var id=\"x\">0..1</var>"
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables>
                    $quantity<var id="y">0..2</var><var id="w" type="real">[3/4,3/4]</var>
                    <var id="cap" type="real">[$capacity,$capacity]</var><var id="p" type="real">$profit_domain</var>
                  </variables>
                  <constraints>
                    <knapsack><list>x y</list><weights>w 1/2</weights><condition>(le,cap)</condition>
                      <profits>$profits</profits><condition>(eq,p)</condition></knapsack>
                  </constraints>
                  $objective
                </instance>
                """)
        end
        source = fixture("1")
        generated = parse_instance(write_instance(source; preserve_structure=false))
        replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
        optimum = Dict("x" => 1, "y" => 0, "w" => 3//4, "cap" => 1, "p" => 5//4)
        proof = solve_real(replay; polynomial_fallback=true, time_limit_sec=60)
        @test proof.profile === :polynomial && proof.optimality_proven && proof.bound_proven
        @test proof.assignment == optimum && proof.objective_value == proof.objective_bound == 5//4
        @test verify_polynomial_real_solution(source, optimum;
            objective_value=5//4, require_optimality=true, time_limit_sec=60)
        multiple = merge(optimum, Dict("x" => 0, "y" => 2, "p" => 1))
        @test verify_polynomial_real_solution(source, multiple; objective_value=1, time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, merge(optimum, Dict("y" => 1, "p" => 7//4)); time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, merge(optimum, Dict("p" => 1)); time_limit_sec=60)
        @test solve_polynomial_real(fixture("1/2"); time_limit_sec=60).objective_bound == 1//2
        @test solve_polynomial_real(fixture("1/2"; optimize=false, profit_domain="[1,2]");
            time_limit_sec=60).infeasibility_proven
        @test solve_polynomial_real(fixture("1"; optimize=false); time_limit_sec=60).status === :feasible

        precise = fixture("1"; profits="1.2500000000000000001 1/2")
        exact = big"12500000000000000001" // big"10000000000000000000"
        precise_replay = parse_instance_json(write_instance_json(precise; preserve_structure=false))
        proof = solve_polynomial_real(precise_replay; time_limit_sec=60)
        @test proof.optimality_proven && proof.objective_value == proof.objective_bound == exact
        @test !verify_polynomial_real_solution(precise, optimum; time_limit_sec=60)
        @test verify_polynomial_real_solution(precise, merge(optimum, Dict("p" => exact));
            objective_value=exact, require_optimality=true, time_limit_sec=60)
        @test_throws ArgumentError solve_polynomial_real(fixture("1"; real_quantity=true); time_limit_sec=60)
        entry = coverage_entry(:knapsack, :real_weighted_quantities)
        @test entry.verify_assignment && all(in(entry.execution_profiles),
            (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
    end
end

@testitem "XCSP3 certifies logarithms with power-related real bases" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(predicate; domain="[-2,2]", objective=nothing)
            framework = isnothing(objective) ? "NCSP" : "NCOP"
            objectives = isnothing(objective) ? "" : "<objectives><$objective>x</$objective></objectives>"
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables><var id="b" type="real">$domain</var><var id="x" type="real">[0,4]</var></variables>
                  <constraints><intension>$predicate</intension></constraints>
                  $objectives
                </instance>
                """)
        end
        for (predicate, domain, sense, expected) in (
                ("ge(log(x,b),log(4,sqr(b)))", "[2,2]", "minimize", 2),
                ("le(log(x,b),log(4,sqr(b)))", "[1/2,1/2]", "minimize", 2),
                ("eq(log(x,sqr(b)),log(4,pow(b,4)))", "[-2,-2]", "minimize", 2),
                ("eq(log(x,sqr(b)),log(4,sqr(sqr(b))))", "[-2,-2]", "minimize", 2),
                ("ge(log(x,pow(b,-1)),log(4,sqr(b)))", "[2,2]", "maximize", 1//2),
                ("eq(log(x,pow(b,-2)),log(4,pow(b,-4)))", "[-2,-2]", "minimize", 2))
            source = fixture(predicate; domain, objective=sense)
            xml = parse_instance(write_instance(source; preserve_structure=false))
            model = parse_instance_json(write_instance_json(xml; preserve_structure=false))
            proof = solve_real(model; polynomial_fallback=true, time_limit_sec=60)
            @test proof.profile === :polynomial && proof.optimality_proven && proof.bound_proven
            @test proof.assignment["x"] == proof.objective_value == proof.objective_bound == expected
            @test verify_polynomial_real_solution(source, proof.assignment;
                objective_value=expected, require_optimality=true, time_limit_sec=60)
        end
        even = fixture("eq(log(x,sqr(b)),log(4,pow(b,4)))")
        for (b, x, feasible) in ((-2, 2, true), (2, 2, true), (-1, 2, false), (0, 2, false),
                (1, 2, false), (-2, 0, false), (-2, 1, false))
            @test verify_polynomial_real_solution(even, Dict("b" => b, "x" => x); time_limit_sec=60) == feasible
        end
        guarded = fixture("eq(log(x,sqr(fdiv(1,b))),log(4,pow(fdiv(1,b),4)))")
        @test verify_polynomial_real_solution(guarded, Dict("b" => -2, "x" => 2); time_limit_sec=60)
        @test !verify_polynomial_real_solution(guarded, Dict("b" => 0, "x" => 2); time_limit_sec=60)
        @test solve_polynomial_real(fixture("eq(log(x,b),log(4,sqr(b)))"; domain="[-2,-2]");
            time_limit_sec=60).infeasibility_proven
        @test solve_polynomial_real(even; time_limit_sec=60).status === :feasible
        entry = coverage_entry(:intension, :real_logarithm_power_related_bases)
        @test entry.verify_assignment && all(in(entry.execution_profiles),
            (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
    end
end

@testitem "XCSP3 certifies trigonometric branches near exact rational endpoints" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(kind, comparison, domain, threshold; sense=nothing)
            framework = isnothing(sense) ? "NCSP" : "NCOP"
            objective = isnothing(sense) ? "" : "<objectives><$sense>x</$sense></objectives>"
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables><var id="x" type="real">$domain</var></variables>
                  <constraints><intension>$comparison($kind(x),$kind($threshold))</intension></constraints>
                  $objective
                </instance>
                """)
        end
        # Independent rational enclosures certify which side of the pole the
        # test intervals lie on, and the parity of the large cosine branch.
        @test XCSP3._exact_real("1.57079632") < 103993//66204
        @test XCSP3._exact_real("1.57079633") > 104348//66430
        period = big(10)^18
        pi_lower = big"314159265358979323846" // big(10)^20
        pi_upper = big"314159265358979323847" // big(10)^20
        @test period * pi_upper < XCSP3._exact_real("3141592653589793239.0") <
            XCSP3._exact_real("3141592653589793239.1") < (period + 1) * pi_lower

        for (kind, comparison, domain, threshold, sense, status) in (
                ("tan", "lt", "[1.57079630,1.57079632]", "1.57079631", "maximize", :supremum),
                ("tan", "gt", "[1.57079633,1.57079635]", "1.57079634", "minimize", :infimum),
                ("cos", "gt", "[3.14159264,3.14159265]", "3.141592645", "maximize", :supremum),
                ("cos", "gt", "[3141592653589793239.0,3141592653589793239.1]",
                    "3141592653589793239.05", "maximize", :supremum))
            source = fixture(kind, comparison, domain, threshold; sense)
            replay = parse_instance_json(write_instance_json(source; preserve_structure=false))
            proof = solve_real(replay; polynomial_fallback=true, time_limit_sec=60)
            bound = XCSP3._exact_real(threshold)
            @test proof.status === status && proof.bound_proven && !proof.optimality_proven
            @test proof.objective_bound == bound
            @test (sense == "maximize" ? proof.objective_value < bound : proof.objective_value > bound)
            @test verify_polynomial_real_solution(source, proof.assignment;
                objective_value=proof.objective_value, time_limit_sec=60)
            @test !verify_polynomial_real_solution(source, Dict("x" => bound); time_limit_sec=60)
        end
        impossible = fixture("tan", "lt", "[1.57079631,1.57079632]", "1.57079631")
        @test solve_polynomial_real(impossible; time_limit_sec=60).infeasibility_proven
        crossing = fixture("tan", "lt", "[1.57079632,1.57079634]", "1.57079633")
        @test_throws ArgumentError solve_polynomial_real(crossing; time_limit_sec=60)
        entry = coverage_entry(:intension, :real_certified_trig_branch_endpoints)
        @test entry.verify_assignment && all(in(entry.execution_profiles),
            (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
    end
end

@testitem "XCSP3 real equality families certify scalar exceptions" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(kind; optimize=true, exceptions="<except>0 -1</except>",
                x_domain="[1/4,1]", y_domain="[1/2,1/2]", operand="x")
            framework = optimize ? "NCOP" : "NCSP"
            objective = optimize ? "<objectives><minimize>x</minimize></objectives>" : ""
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables>
                    <var id="x" type="real">$x_domain</var><var id="y" type="real">$y_domain</var>
                    <var id="z" type="real">[0,0]</var><var id="w" type="real">[0,0]</var>
                    <var id="u" type="real">[-1,-1]</var>
                  </variables>
                  <constraints><$kind><list>$operand z y w u</list>$exceptions</$kind></constraints>
                  $objective
                </instance>
                """)
        end
        for (kind, family, optimum, invalid) in (("allEqual", :all_equal, 1//2, 1//4),
                ("allDifferent", :all_different, 1//4, 1//2))
            source = fixture(kind)
            xml = parse_instance(write_instance(source; preserve_structure=false))
            model = parse_instance_json(write_instance_json(xml; preserve_structure=false))
            local proof = solve_real(model; polynomial_fallback=true, time_limit_sec=60)
            @test proof.profile === :polynomial && proof.optimality_proven && proof.bound_proven
            @test proof.assignment["x"] == proof.objective_value == proof.objective_bound == optimum
            @test verify_polynomial_real_solution(source, proof.assignment;
                objective_value=optimum, require_optimality=true, time_limit_sec=60)
            @test !verify_polynomial_real_solution(source, merge(proof.assignment, Dict("x" => invalid));
                time_limit_sec=60)
            impossible = fixture(kind; optimize=false, exceptions="")
            @test solve_polynomial_real(impossible; time_limit_sec=60).infeasibility_proven
            vacuous = fixture(kind; optimize=false, x_domain="[0,0]", y_domain="[0,0]")
            @test solve_polynomial_real(vacuous; time_limit_sec=60).status === :feasible
            entry = coverage_entry(family, :real_scalar_exceptions)
            @test entry.verify_assignment && all(in(entry.execution_profiles),
                (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
        end
        nonlinear = fixture("allEqual"; y_domain="[1/4,1/4]", operand="sqr(x)")
        @test solve_polynomial_real(nonlinear; time_limit_sec=60).objective_bound == 1//2
        guarded = fixture("allEqual"; x_domain="[0,1]", y_domain="[1,1]", operand="fdiv(1,x)")
        proof = solve_polynomial_real(guarded; time_limit_sec=60)
        @test proof.optimality_proven && proof.objective_bound == 1
        @test !verify_polynomial_real_solution(guarded, merge(proof.assignment, Dict("x" => 0));
            time_limit_sec=60)
        @test solve_polynomial_real(fixture("allDifferent"); max_rows=20, time_limit_sec=60).status === :row_limit
    end
end

@testitem "XCSP3 real cardinality proves separate occurrence counts" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(occurs; closed=true, optimize=true, b="3/4",
                count_domain="<var id=\"k\">0..2</var>")
            framework = optimize ? "NCOP" : "NCSP"
            objective = optimize ? "<objectives><minimize>x</minimize></objectives>" : ""
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables>
                    <var id="x" type="real">[0,1]</var><var id="y" type="real">[0,1]</var>
                    <var id="a" type="real">[1/4,1/4]</var><var id="b" type="real">[$b,$b]</var>
                    $count_domain
                  </variables>
                  <constraints>
                    <intension>eq(add(x,y),1)</intension>
                    <cardinality><list>x y</list><values closed="$closed">a b</values><occurs>$occurs</occurs></cardinality>
                  </constraints>
                  $objective
                </instance>
                """)
        end
        source = fixture("k 1..1")
        xml = parse_instance(write_instance(source; preserve_structure=false))
        model = parse_instance_json(write_instance_json(xml; preserve_structure=false))
        proof = solve_real(model; polynomial_fallback=true, time_limit_sec=60)
        @test proof.profile === :polynomial && proof.optimality_proven && proof.bound_proven
        @test proof.objective_value == proof.objective_bound == 1//4
        @test proof.assignment == Dict("x" => 1//4, "y" => 3//4, "a" => 1//4, "b" => 3//4, "k" => 1)
        @test verify_polynomial_real_solution(source, proof.assignment;
            objective_value=1//4, require_optimality=true, time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, merge(proof.assignment, Dict("k" => 0)); time_limit_sec=60)

        open_source = fixture("0 0"; closed=false, optimize=false)
        endpoint = merge(proof.assignment, Dict("x" => 0, "y" => 1))
        @test verify_polynomial_real_solution(open_source, endpoint; time_limit_sec=60)
        @test solve_polynomial_real(open_source; time_limit_sec=60).status === :feasible
        @test solve_polynomial_real(fixture("0 0"; optimize=false); time_limit_sec=60).infeasibility_proven
        @test solve_polynomial_real(fixture("k k"; b="1/4", closed=false, optimize=false);
            time_limit_sec=60).infeasibility_proven
        @test_throws ArgumentError solve_polynomial_real(
            fixture("k 1"; count_domain="<var id=\"k\" type=\"real\">[0,2]</var>"); time_limit_sec=60)

        entry = coverage_entry(:cardinality, :real_scalar_occurrences)
        @test entry.verify_assignment && all(in(entry.execution_profiles),
            (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
    end
end

@testitem "XCSP3 real element matrix preserves shifted coordinates" tags=[:real_affine, :real_polynomial] begin
    function fixture(row_domain="-3..-1"; optimize=true, column_type="", column_domain="4..6")
        framework = optimize ? "NCOP" : "NCSP"
        objective = optimize ? "<objectives><minimize>x</minimize></objectives>" : ""
        parse_instance("""
            <instance format="XCSP3" type="$framework">
              <variables>
                <var id="i">$row_domain</var><var id="j"$column_type>$column_domain</var>
                <var id="a" type="real">[3/4,3/4]</var><var id="b" type="real">[1/4,1/4]</var>
                <var id="c" type="real">[1,1]</var><var id="d" type="real">[7/8,7/8]</var>
                <var id="x" type="real">[0,1]</var>
              </variables>
              <constraints>
                <element><matrix startRowIndex="-2" startColIndex="5">(a,b)(c,d)</matrix>
                  <index>i j</index><value>x</value></element>
              </constraints>
              $objective
            </instance>
            """)
    end
    source = fixture()
    xml = parse_instance(write_instance(source; preserve_structure=false))
    model = parse_instance_json(write_instance_json(xml; preserve_structure=false))
    affine = solve_real(model; time_limit_sec=60)
    @test affine.optimality_proven && affine.bound_proven
    @test affine.objective_value == affine.objective_bound == 1//4
    @test affine.assignment["i"] == -2 && affine.assignment["j"] == 6
    @test solve_real(fixture("-3"; optimize=false); time_limit_sec=60).infeasibility_proven
    @test_throws ArgumentError solve_real(fixture(; column_type=" type=\"real\"", column_domain="[4,6]"))
    begin
        import z3_jll
        proof = solve_polynomial_real(model; time_limit_sec=60)
        @test proof.optimality_proven && proof.objective_value == proof.objective_bound == 1//4
        @test proof.assignment == affine.assignment
        @test verify_polynomial_real_solution(source, proof.assignment;
            objective_value=1//4, require_optimality=true, time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, merge(proof.assignment, Dict("i" => -3)); time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, merge(proof.assignment, Dict("j" => 5)); time_limit_sec=60)
        @test solve_polynomial_real(fixture(; optimize=false); time_limit_sec=60).status === :feasible
        @test solve_polynomial_real(fixture("-3"; optimize=false); time_limit_sec=60).infeasibility_proven
    end
    entry = coverage_entry(:element, :real_indexed_matrix_selection)
    @test entry.verify_assignment && all(in(entry.execution_profiles),
        (:exact_rational_affine, :z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
end

@testitem "XCSP3 real precedence certifies first occurrences of explicit values" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(; covered=true, optimize=true, x_domain="[0,1]", values="0 1")
            framework = optimize ? "NCOP" : "NCSP"
            objective = optimize ? "<objectives><minimize>y</minimize></objectives>" : ""
            tracked = isempty(values) ? "" : "<values covered=\"$covered\">$values</values>"
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables>
                    <var id="x" type="real">$x_domain</var><var id="y" type="real">[1/2,1]</var>
                    <var id="z" type="real">[0,0]</var>
                  </variables>
                  <constraints><precedence><list>x y z</list>$tracked</precedence></constraints>
                  $objective
                </instance>
                """)
        end
        source = fixture()
        generated = parse_instance(write_instance(source; preserve_structure=false))
        replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
        proof = solve_real(replay; polynomial_fallback=true, time_limit_sec=60)
        @test proof.profile === :polynomial && proof.optimality_proven && proof.bound_proven
        @test proof.objective_value == proof.objective_bound == 1
        @test proof.assignment == Dict("x" => 0, "y" => 1, "z" => 0)
        @test verify_polynomial_real_solution(source, proof.assignment;
            objective_value=1, require_optimality=true, time_limit_sec=60)
        reversed = merge(proof.assignment, Dict("x" => 1//2))
        @test !verify_polynomial_real_solution(source, reversed; time_limit_sec=60)
        impossible = fixture(; optimize=false, x_domain="[1/2,1]")
        @test solve_polynomial_real(impossible; time_limit_sec=60).infeasibility_proven

        uncovered = fixture(; covered=false)
        proof = solve_polynomial_real(uncovered; time_limit_sec=60)
        @test proof.optimality_proven && proof.objective_value == proof.objective_bound == 1//2
        @test verify_polynomial_real_solution(uncovered, Dict("x" => 1//2, "y" => 1//2, "z" => 0);
            objective_value=1//2, require_optimality=true, time_limit_sec=60)
        @test !verify_polynomial_real_solution(uncovered, reversed; time_limit_sec=60)

        @test_throws ArgumentError solve_polynomial_real(fixture(; values=""); time_limit_sec=60)
        entry = coverage_entry(:precedence, :real_explicit_integer_values)
        @test entry.verify_assignment && all(in(entry.execution_profiles),
            (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
    end
end

@testitem "XCSP3 real extension certifies rational points and wildcard tuples" tags=[:real_affine, :real_polynomial] begin
    function fixture(; supports="(0.25,*)(3/4,1/2)", conflicts="(1/4,*)", list="x y", optimize=true)
        framework = optimize ? "NCOP" : "NCSP"
        objective = optimize ? "<objectives><minimize>x</minimize></objectives>" : ""
        parse_instance("""
            <instance format="XCSP3" type="$framework">
              <variables>
                <var id="x" type="real">[0,1]</var><var id="y" type="real">[0,1]</var>
              </variables>
              <constraints>
                <extension><list>$list</list><supports>$supports</supports></extension>
                <extension><list>$list</list><conflicts>$conflicts</conflicts></extension>
              </constraints>
              $objective
            </instance>
            """)
    end
    source = fixture()
    generated = parse_instance(write_instance(source; preserve_structure=false))
    replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
    affine = solve_real(replay; time_limit_sec=60)
    @test affine.optimality_proven && affine.objective_value == affine.objective_bound == 3//4
    @test affine.assignment == Dict("x" => 3//4, "y" => 1//2)
    @test solve_real(fixture(; conflicts="(*,*)", optimize=false); time_limit_sec=60).infeasibility_proven
    @test solve_real(fixture(; supports="", conflicts="", optimize=false); time_limit_sec=60).infeasibility_proven
    @test solve_real(fixture(; list="x", supports="1/8 3/8", conflicts="0.125"); time_limit_sec=60).objective_bound == 3//8
    @test_throws ArgumentError solve_real(fixture(; list="x unknown", supports="(*,*)", conflicts=""))
    begin
        import z3_jll
        proof = solve_polynomial_real(replay; time_limit_sec=60)
        @test proof.optimality_proven && proof.objective_value == proof.objective_bound == 3//4
        @test proof.assignment == affine.assignment
        @test verify_polynomial_real_solution(source, proof.assignment;
            objective_value=3//4, require_optimality=true, time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, Dict("x" => 1//4, "y" => 1//2); time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, Dict("x" => 3//4, "y" => 0); time_limit_sec=60)
        @test solve_polynomial_real(fixture(; conflicts="", optimize=false); time_limit_sec=60).status === :feasible
        @test solve_polynomial_real(fixture(; conflicts="(*,*)", optimize=false); time_limit_sec=60).infeasibility_proven
    end
    entry = coverage_entry(:extension, :real_rational_point_tables)
    @test entry.verify_assignment && all(in(entry.execution_profiles),
        (:exact_rational_affine, :z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
end

@testitem "XCSP3 real spread and deviation preserve exact dispersion bounds" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(kind, threshold; total="1", optimize=true)
            framework = optimize ? "NCOP" : "NCSP"
            objective = optimize ? "<objectives><maximize>y</maximize></objectives>" : ""
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables>
                    <var id="x" type="real">[0,1]</var><var id="y" type="real">[0,1/2]</var>
                    <var id="s" type="real">[$total,$total]</var>
                    <var id="t" type="real">[$threshold,$threshold]</var>
                  </variables>
                  <constraints>
                    <$kind><list>x y</list><total>s</total><condition>(ge,t)</condition></$kind>
                  </constraints>
                  $objective
                </instance>
                """)
        end
        for (kind, family, threshold, too_high) in (("spread", :spread, "1/4", "2"),
                ("deviation", :deviation, "1", "3"))
            source = fixture(kind, threshold)
            generated = parse_instance(write_instance(source; preserve_structure=false))
            replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
            proof = solve_real(replay; polynomial_fallback=true, time_limit_sec=60)
            @test proof.profile === :polynomial && proof.optimality_proven && proof.bound_proven
            @test proof.objective_value == proof.objective_bound == 1//4
            @test proof.assignment["x"] == 3//4 && proof.assignment["y"] == 1//4 && proof.assignment["s"] == 1
            @test verify_polynomial_real_solution(source, proof.assignment;
                objective_value=1//4, require_optimality=true, time_limit_sec=60)
            @test !verify_polynomial_real_solution(source,
                merge(proof.assignment, Dict("x" => 1//2, "y" => 1//2)); time_limit_sec=60)
            @test !verify_polynomial_real_solution(source,
                merge(proof.assignment, Dict("x" => 1)); time_limit_sec=60)
            @test solve_polynomial_real(fixture(kind, too_high; optimize=false); time_limit_sec=60).infeasibility_proven
            @test solve_polynomial_real(fixture(kind, threshold; optimize=false); time_limit_sec=60).status === :feasible
            entry = coverage_entry(family, :real_scalar_dispersion)
            @test entry.verify_assignment && all(in(entry.execution_profiles),
                (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
        end
    end
end

@testitem "XCSP3 real instantiation preserves exact rational assignments" tags=[:real_affine, :real_polynomial] begin
    function fixture(values="1/3x2 0.125"; domain="[0,1]", optimize=true)
        framework = optimize ? "NCOP" : "NCSP"
        objective = optimize ? "<objectives><minimize>add(x,y,z)</minimize></objectives>" : ""
        parse_instance("""
            <instance format="XCSP3" type="$framework">
              <variables>
                <var id="x" type="real">$domain</var><var id="y" type="real">[0,1]</var>
                <var id="z" type="real">[0,1]</var>
              </variables>
              <constraints><instantiation><list>x y z</list><values>$values</values></instantiation></constraints>
              $objective
            </instance>
            """)
    end
    source = fixture()
    generated = parse_instance(write_instance(source; preserve_structure=false))
    replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
    expected = Dict("x" => 1//3, "y" => 1//3, "z" => 1//8)
    affine = solve_real(replay; time_limit_sec=60)
    @test affine.optimality_proven && affine.objective_value == affine.objective_bound == 19//24
    @test affine.assignment == expected
    @test solve_real(fixture(; domain="[1/2,1]", optimize=false); time_limit_sec=60).infeasibility_proven
    @test_throws DimensionMismatch solve_real(fixture("1/3x4"))
    @test_throws ArgumentError solve_real(fixture("1/3x2 *"))
    begin
        import z3_jll
        proof = solve_polynomial_real(replay; time_limit_sec=60)
        @test proof.optimality_proven && proof.objective_value == proof.objective_bound == 19//24
        @test proof.assignment == expected
        @test verify_polynomial_real_solution(source, expected;
            objective_value=19//24, require_optimality=true, time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, merge(expected, Dict("y" => 333//1000)); time_limit_sec=60)
        @test solve_polynomial_real(fixture(; optimize=false); time_limit_sec=60).status === :feasible
        @test solve_polynomial_real(fixture(; domain="[1/2,1]", optimize=false); time_limit_sec=60).infeasibility_proven
    end
    entry = coverage_entry(:instantiation, :real_rational_values)
    @test entry.verify_assignment && all(in(entry.execution_profiles),
        (:exact_rational_affine, :z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
end

@testitem "XCSP3 real allDifferent certifies tuple exceptions" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(; exceptions="", optimize=true, domain="[0,1]")
            framework = optimize ? "NCOP" : "NCSP"
            objective = optimize ? "<objectives><minimize>y</minimize></objectives>" : ""
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables>
                    <var id="a" type="real">[1,1]</var><var id="b" type="real">[0,0]</var>
                    <var id="c" type="real">[1,1]</var><var id="y" type="real">$domain</var>
                  </variables>
                  <constraints><allDifferent><list>a b</list><list>c y</list>$exceptions</allDifferent></constraints>
                  $objective
                </instance>
                """)
        end
        source = fixture(; exceptions="<except>(1,0)</except>")
        generated = parse_instance(write_instance(source; preserve_structure=false))
        replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
        proof = solve_real(replay; polynomial_fallback=true, time_limit_sec=60)
        @test proof.profile === :polynomial && proof.optimality_proven && proof.bound_proven
        @test proof.assignment == Dict("a" => 1, "b" => 0, "c" => 1, "y" => 0)
        @test proof.objective_value == proof.objective_bound == 0
        @test verify_polynomial_real_solution(source, proof.assignment;
            objective_value=0, require_optimality=true, time_limit_sec=60)

        restricted = fixture(; optimize=false)
        @test !verify_polynomial_real_solution(restricted, proof.assignment; time_limit_sec=60)
        @test verify_polynomial_real_solution(restricted, merge(proof.assignment, Dict("y" => 1//3)); time_limit_sec=60)
        @test solve_polynomial_real(restricted; time_limit_sec=60).status === :feasible
        @test solve_polynomial_real(fixture(; optimize=false, domain="[0,0]");
            time_limit_sec=60).infeasibility_proven
        @test solve_polynomial_real(fixture(; optimize=false, domain="[0,0]", exceptions="<except>(0,1)</except>");
            time_limit_sec=60).infeasibility_proven
        entry = coverage_entry(:all_different_lists, :real_tuple_exceptions)
        @test entry.verify_assignment && all(in(entry.execution_profiles),
            (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
    end
end

@testitem "XCSP3 real balance certifies equality of observed frequencies" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(; low="1/4", high="3/4", allowed="", objective=true,
                threshold="<var id=\"k\">0</var>", domain="[0,1]")
            framework = objective ? "NCOP" : "NCSP"
            objectives = objective ? "<objectives><minimize>x</minimize></objectives>" : ""
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables>
                    <var id="a" type="real">[$low,$low]</var><var id="b" type="real">[$high,$high]</var>
                    <var id="x" type="real">$domain</var>$threshold
                  </variables>
                  <constraints>
                    <balance><list>a a b x</list>$allowed<condition>(eq,k)</condition></balance>
                  </constraints>
                  $objectives
                </instance>
                """)
        end
        source = fixture()
        generated = parse_instance(write_instance(source; preserve_structure=false))
        replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
        proof = solve_real(replay; polynomial_fallback=true, time_limit_sec=60)
        @test proof.profile === :polynomial && proof.optimality_proven && proof.bound_proven
        @test proof.objective_value == proof.objective_bound == 3//4
        @test proof.assignment == Dict("a" => 1//4, "b" => 3//4, "x" => 3//4, "k" => 0)
        @test verify_polynomial_real_solution(source, proof.assignment;
            objective_value=3//4, require_optimality=true, time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, merge(proof.assignment, Dict("x" => 1//2)); time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, merge(proof.assignment, Dict("x" => 1//4)); time_limit_sec=60)
        @test solve_polynomial_real(fixture(; objective=false, domain="[0,1/2]"); time_limit_sec=60).infeasibility_proven
        @test solve_polynomial_real(fixture(; objective=false); time_limit_sec=60).status === :feasible
        @test solve_polynomial_real(fixture(; low="0", high="1", allowed="<values>0 1 2</values>");
            time_limit_sec=60).objective_bound == 1
        @test solve_polynomial_real(fixture(; low="0", high="1", allowed="<values>0</values>", objective=false);
            time_limit_sec=60).infeasibility_proven
        @test_throws ArgumentError solve_polynomial_real(fixture(;
            threshold="<var id=\"k\" type=\"real\">[0,0]</var>"))
        entry = coverage_entry(:balance, :real_occurrence_frequencies)
        @test entry.verify_assignment && all(in(entry.execution_profiles),
            (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
    end
end

@testitem "XCSP3 constructs real noOverlap from Julia declarations" tags=[:real_affine, :generation] begin
    leaf(tag, text) = CoreElement(tag, Dict{String,String}(), text, CoreElement[])
    declare(name, domain) = GenericVariable(name, :real,
        CoreElement("var", Dict("id" => name, "type" => "real"), domain, CoreElement[]))
    function authored(variables, origins, lengths)
        attributes = Dict("zeroIgnored" => "false")
        element = CoreElement("noOverlap", attributes, "",
            [leaf("origins", origins), leaf("lengths", lengths)])
        constraint = CoreConstraint(nothing, :no_overlap, (; element), attributes)
        return Instance(; type = "NCOP", variables, constraints = [constraint],
            objectives = [MinimizeObjective("cost", "y")])
    end
    lower(model) = XCSP3._polynomial_model(model; max_variables=3, max_rows=128)

    coordinates = [declare("a", "[0,0]"), declare("y", "[1/20,1]")]
    variable_lengths = [coordinates..., declare("h", "[3/4,3/4]")]
    literal_bound = 10000000000000001//100000000000000000
    cases = (
        (variable_lengths, "a y", "h h", "h", 3//4),
        (variable_lengths, "(a,a)(a,y)", "(1,h)(1,1)", "(1,h)(1)", 3//4),
        (coordinates, "a y", "0.10000000000000001 1/4", "0.10000000000000001", literal_bound),
        (coordinates, "(a,a)(a,y)", "(1/3,0.10000000000000001)(0.25,1/4)",
            "(1/3,0.10000000000000001)(0.25)", literal_bound),
    )
    for (variables, origins, lengths, malformed, bound) in cases
        source = authored(variables, origins, lengths)
        model = lower(source)
        xml = write_instance(source; preserve_structure=false)
        @test occursin("<lengths>$lengths</lengths>", xml)
        replay = parse_instance(xml)
        @test XCSP3._polynomial_smtlib(lower(replay)) == XCSP3._polynomial_smtlib(model)
        @test_throws DimensionMismatch lower(authored(variables, origins, malformed))
        solved = solve_real(replay; time_limit_sec=60)
        @test solved.status === :optimal && solved.optimality_proven && solved.bound_proven
        @test solved.assignment["y"] == solved.objective_value == solved.objective_bound == bound
        @test verify_real_solution(source, solved.assignment).feasible
        @test !verify_real_solution(source, merge(solved.assignment, Dict("y" => bound - 1//big(10)^17))).feasible
    end
end

@testitem "XCSP3 real noOverlap certifies separation along one box axis" tags=[:real_affine, :real_polynomial] begin
    function fixture(; zero_ignored=false, width="1", domain="[1/4,1]", optimize=true)
        framework = optimize ? "NCOP" : "NCSP"
        objective = optimize ? "<objectives><minimize>y</minimize></objectives>" : ""
        parse_instance("""
            <instance format="XCSP3" type="$framework">
              <variables>
                <var id="a" type="real">[0,0]</var><var id="b" type="real">[1/4,1/4]</var>
                <var id="h" type="real">[3/4,3/4]</var><var id="y" type="real">$domain</var>
              </variables>
              <constraints>
                <noOverlap zeroIgnored="$zero_ignored">
                  <origins>(a,a)(b,y)</origins><lengths>(1,h)($width,1)</lengths>
                </noOverlap>
              </constraints>
              $objective
            </instance>
            """)
    end
    source = fixture()
    generated = parse_instance(write_instance(source; preserve_structure=false))
    replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
    affine = solve_real(replay; time_limit_sec=60)
    @test affine.optimality_proven && affine.objective_value == affine.objective_bound == 3//4
    @test affine.assignment["y"] == 3//4
    @test solve_real(fixture(; width="0", zero_ignored=true); time_limit_sec=60).objective_bound == 1//4
    @test solve_real(fixture(; width="0"); time_limit_sec=60).objective_bound == 3//4
    @test solve_real(fixture(; width="-1", zero_ignored=true, optimize=false); time_limit_sec=60).infeasibility_proven
    begin
        import z3_jll
        proof = solve_polynomial_real(replay; time_limit_sec=60)
        @test proof.optimality_proven && proof.objective_value == proof.objective_bound == 3//4
        @test verify_polynomial_real_solution(source, proof.assignment;
            objective_value=3//4, require_optimality=true, time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, merge(proof.assignment, Dict("y" => 1//2)); time_limit_sec=60)
        @test solve_polynomial_real(fixture(; domain="[1/4,1/2]", optimize=false); time_limit_sec=60).infeasibility_proven
        @test solve_polynomial_real(fixture(; optimize=false); time_limit_sec=60).status === :feasible
    end
    entry = coverage_entry(:no_overlap, :real_boxes)
    @test entry.verify_assignment && all(in(entry.execution_profiles),
        (:exact_rational_affine, :z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
end

@testitem "XCSP3 constructs real flow and permutation constraints from Julia declarations" tags=[:real_polynomial, :generation] begin
    import XCSP3: IntegerVariable

    leaf(tag, text; attributes=Dict{String,String}()) = CoreElement(tag, attributes, text, CoreElement[])
    function authored(semantic, variables, children)
        element = CoreElement(string(semantic), Dict{String,String}(), "", collect(children))
        constraint = CoreConstraint(nothing, semantic, (; element))
        return Instance(; type = "NCSP", variables, constraints = [constraint])
    end
    function lower(model)
        references = Set{String}()
        prepared = XCSP3._polynomial_model(model; max_variables=8, max_rows=128, references)
        return XCSP3._polynomial_smtlib(prepared), references
    end

    declare(name, domain) = GenericVariable(name, :real,
        leaf("var", domain; attributes=Dict("id" => name, "type" => "real")))
    flow_variables = [declare("x", "[0,1]"), declare("y", "[0,1]")]
    cost_variables = [flow_variables...,
        declare("p", "[1,1]"), declare("q", "[-1,-1]"),
        declare("w", "[1/4,1/4]"), declare("c", "[0,1]")]
    permutation_variables = [declare("a", "[1/4,1/4]"), declare("b", "[3/4,3/4]"), declare("x", "[0,1]"),
        IntegerVariable("i", [(-2, 0)]), IntegerVariable("j", [(-2, 0)]), IntegerVariable("k", [(-2, 0)])]
    flow_scope = leaf("list", "x y")
    arcs = leaf("arcs", "(0,1)(0,1)")
    cost = (leaf("weights", "w w"), leaf("condition", "(eq,c)"))
    cost_head = (flow_scope, leaf("balance", "p q"), arcs)
    interval_head = (flow_scope, leaf("balance", "1 -1"), arcs)
    first_list = leaf("list", "a a b")
    shifted = leaf("list", "x a b"; attributes=Dict("startIndex" => "-2", "restriction" => "increasing"))
    cases = (
        (:flow, cost_variables,
            (cost_head..., leaf("capacities", "0..1 0..1"), cost...),
            (cost_head..., leaf("capacities", "0..1 0..1"), leaf("weights", "w"), cost[2]),
            DimensionMismatch, ["x", "y", "p", "q", "w", "c"], "<weights>w w</weights>"),
        (:flow, flow_variables,
            (interval_head..., leaf("capacities", "[0,3/4[ [0,1]")),
            (interval_head..., leaf("capacities", "3/4..1/4 0..1")),
            ArgumentError, ["x", "y"], "<capacities>[0,3/4[ [0,1]</capacities>"),
        (:permutation, permutation_variables,
            (first_list, shifted, leaf("mapping", "i j k")), (first_list, shifted, leaf("mapping", "i x k")),
            ArgumentError, ["a", "b", "x", "i", "j", "k"], "<mapping>i j k</mapping>"),
    )
    for (semantic, variables, children, malformed, error_type, expected_references, fragment) in cases
        model = authored(semantic, variables, children)
        compiled, references = lower(model)
        @test references == Set(expected_references)
        xml = write_instance(model; preserve_structure=false)
        @test occursin(fragment, xml)
        @test lower(parse_instance(xml)) == (compiled, references)
        @test_throws error_type lower(authored(semantic, variables, malformed))
    end
end

@testitem "XCSP3 real permutation certifies multiplicities and shifted mappings" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(; target="x a b", increasing=false, mapping=false, optimize=true,
                first_index_var="<var id=\"i\">-2</var>")
            framework = optimize ? "NCOP" : "NCSP"
            objective = optimize ? "<objectives><minimize>x</minimize></objectives>" : ""
            indices = mapping ? "$first_index_var<var id=\"j\">-2..0</var><var id=\"k\">-2..0</var>" : ""
            start = mapping ? " startIndex=\"-2\"" : ""
            order = increasing ? " restriction=\"increasing\"" : ""
            index_map = mapping ? "<mapping>i j k</mapping>" : ""
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables>
                    <var id="a" type="real">[1/4,1/4]</var><var id="b" type="real">[3/4,3/4]</var>
                    <var id="x" type="real">[0,1]</var>$indices
                  </variables>
                  <constraints>
                    <permutation><list>a a b</list><list$start$order>$target</list>$index_map</permutation>
                  </constraints>
                  $objective
                </instance>
                """)
        end
        for mapping in (false, true)
            source = fixture(; increasing=true, mapping)
            generated = parse_instance(write_instance(source; preserve_structure=false))
            replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
            proof = solve_real(replay; polynomial_fallback=true, time_limit_sec=60)
            @test proof.profile === :polynomial && proof.optimality_proven && proof.bound_proven
            @test proof.objective_value == proof.objective_bound == 1//4
            @test verify_polynomial_real_solution(source, proof.assignment;
                objective_value=1//4, require_optimality=true, time_limit_sec=60)
            @test !verify_polynomial_real_solution(source, merge(proof.assignment, Dict("x" => 3//4)); time_limit_sec=60)
            if mapping
                @test (proof.assignment["i"], proof.assignment["j"], proof.assignment["k"]) == (-2, -1, 0)
                @test !verify_polynomial_real_solution(source, merge(proof.assignment, Dict("j" => -2)); time_limit_sec=60)
            end
        end
        unsorted = fixture(; target="b a x", optimize=false)
        @test solve_polynomial_real(unsorted; time_limit_sec=60).status === :feasible
        unsorted_required = fixture(; target="b a x", increasing=true, optimize=false)
        @test solve_polynomial_real(unsorted_required; time_limit_sec=60).infeasibility_proven
        @test_throws ArgumentError solve_polynomial_real(fixture(; mapping=true,
            first_index_var="<var id=\"i\" type=\"real\">[-2,-2]</var>"))
        entry = coverage_entry(:permutation, :real_multiset_and_mapping)
        @test entry.verify_assignment && all(in(entry.execution_profiles),
            (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
    end
end

@testitem "XCSP3 real flow certifies balances capacities and rational cost" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(; demand="-3/2", optimize=true)
            framework = optimize ? "NCOP" : "NCSP"
            objective = optimize ? "<objectives><minimize>c</minimize></objectives>" : ""
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables>
                    <var id="x" type="real">[0,2]</var><var id="y" type="real">[0,2]</var>
                    <var id="z" type="real">[0,2]</var><var id="c" type="real">[0,4]</var>
                    <var id="p" type="real">[3/2,3/2]</var><var id="q" type="real">[0,0]</var>
                    <var id="r" type="real">[$demand,$demand]</var>
                    <var id="w" type="real">[1/4,1/4]</var><var id="v" type="real">[2,2]</var>
                  </variables>
                  <constraints>
                    <flow><list>x y z</list><balance>p q r</balance><arcs>(20,30)(10,30)(10,20)</arcs>
                      <capacities>0..1 0..2 0..2</capacities><weights>w v w</weights>
                      <condition>(eq,c)</condition></flow>
                  </constraints>
                  $objective
                </instance>
                """)
        end
        source = fixture()
        generated = parse_instance(write_instance(source; preserve_structure=false))
        replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
        proof = solve_real(replay; polynomial_fallback=true, time_limit_sec=60)
        @test proof.profile === :polynomial && proof.optimality_proven && proof.bound_proven
        @test proof.objective_value == proof.objective_bound == 3//2
        @test (proof.assignment["x"], proof.assignment["y"], proof.assignment["z"]) == (1, 1//2, 1)
        @test verify_polynomial_real_solution(source, proof.assignment;
            objective_value=3//2, require_optimality=true, time_limit_sec=60)
        over_capacity = merge(proof.assignment, Dict("x" => 3//2, "y" => 0, "z" => 3//2, "c" => 3//4))
        @test !verify_polynomial_real_solution(source, over_capacity; time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, merge(proof.assignment, Dict("c" => 1)); time_limit_sec=60)
        @test solve_polynomial_real(fixture(; optimize=false); time_limit_sec=60).status === :feasible
        @test solve_polynomial_real(fixture(; demand="-1", optimize=false); time_limit_sec=60).infeasibility_proven
        entry = coverage_entry(:flow, :real_balances_capacities_and_costs)
        @test entry.verify_assignment && all(in(entry.execution_profiles),
            (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
    end
end

@testitem "XCSP3 real lex matrix certifies both row and column order" tags=[:real_affine, :real_polynomial] begin
    function fixture(b, c; domain="[0,1]", operator="le", optimize=true)
        framework = optimize ? "NCOP" : "NCSP"
        objective = optimize ? "<objectives><minimize>x</minimize></objectives>" : ""
        parse_instance("""
            <instance format="XCSP3" type="$framework">
              <variables>
                <var id="a" type="real">[1/4,1/4]</var><var id="b" type="real">[$b,$b]</var>
                <var id="c" type="real">[$c,$c]</var><var id="x" type="real">$domain</var>
              </variables>
              <constraints><lex><matrix>(a,b)(c,x)</matrix><operator>$operator</operator></lex></constraints>
              $objective
            </instance>
            """)
    end
    for (b, c, bound) in (("3/4", "1/4", 3//4), ("1/4", "1/2", 1//2))
        source = fixture(b, c)
        generated = parse_instance(write_instance(source; preserve_structure=false))
        replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
        affine = solve_real(replay; time_limit_sec=60)
        @test affine.optimality_proven && affine.objective_value == affine.objective_bound == bound
        @test affine.assignment["x"] == bound
        strict = fixture(b, c; domain=bound == 3//4 ? "[3/4,3/4]" : "[1/2,1/2]", operator="lt", optimize=false)
        @test solve_real(strict; time_limit_sec=60).infeasibility_proven
        begin
            import z3_jll
            proof = solve_polynomial_real(replay; time_limit_sec=60)
            @test proof.optimality_proven && proof.objective_value == proof.objective_bound == bound
            @test verify_polynomial_real_solution(source, proof.assignment;
                objective_value=bound, require_optimality=true, time_limit_sec=60)
            @test !verify_polynomial_real_solution(source, merge(proof.assignment, Dict("x" => 1//4)); time_limit_sec=60)
            @test solve_polynomial_real(strict; time_limit_sec=60).infeasibility_proven
            @test solve_polynomial_real(fixture(b, c; optimize=false); time_limit_sec=60).status === :feasible
        end
    end
    entry = coverage_entry(:lex_matrix, :real_row_and_column_order)
    @test entry.verify_assignment && all(in(entry.execution_profiles),
        (:exact_rational_affine, :z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
end

@testitem "XCSP3 real sumCosts certifies explicit lookups and default costs" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(scope, groups; domain="[0,1]", optimize=true)
            framework = optimize ? "NCOP" : "NCSP"
            objective = optimize ? "<objectives><minimize>x</minimize></objectives>" : ""
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables>
                    <var id="x" type="real">$domain</var><var id="y" type="real">[1/2,1/2]</var>
                  </variables>
                  <constraints>
                    <sumCosts defaultCost="2">$scope$groups<condition>(eq,3)</condition></sumCosts>
                  </constraints>
                  $objective
                </instance>
                """)
        end
        groups = "<values cost=\"3\">0</values><values cost=\"1\">1</values>"
        source = fixture("<list>x y</list>", groups)
        generated = parse_instance(write_instance(source; preserve_structure=false))
        replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
        proof = solve_real(replay; polynomial_fallback=true, time_limit_sec=60)
        @test proof.profile === :polynomial && proof.optimality_proven && proof.bound_proven
        @test proof.objective_value == proof.objective_bound == 1
        @test proof.assignment == Dict("x" => 1, "y" => 1//2)
        @test verify_polynomial_real_solution(source, proof.assignment;
            objective_value=1, require_optimality=true, time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, Dict("x" => 1//2, "y" => 1//2); time_limit_sec=60)

        literals = "<literals cost=\"3\">(x,0)</literals><literals cost=\"1\">(x,1)</literals>"
        @test solve_polynomial_real(fixture("<list>x y</list>", literals); time_limit_sec=60).objective_bound == 1
        @test solve_polynomial_real(fixture("<set>x y y</set>", groups); time_limit_sec=60).objective_bound == 1
        @test solve_polynomial_real(fixture("<list>x y y</list>", groups; optimize=false);
            time_limit_sec=60).infeasibility_proven
        @test solve_polynomial_real(fixture("<list>x y</list>", groups; optimize=false);
            time_limit_sec=60).status === :feasible
        @test solve_polynomial_real(fixture("<list>x y</list>", groups; domain="[0,3/4]", optimize=false);
            time_limit_sec=60).infeasibility_proven
        entry = coverage_entry(:sum_costs, :real_explicit_cost_groups)
        @test entry.verify_assignment && all(in(entry.execution_profiles),
            (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
    end
end

@testitem "XCSP3 real stretch certifies maximal rational runs and directed transitions" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(; list="a x y b", patterns="(0.25,3/4)", optimize=true)
            framework = optimize ? "NCOP" : "NCSP"
            objective = optimize ? "<objectives><maximize>x</maximize></objectives>" : ""
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables>
                    <var id="a" type="real">[1/4,1/4]</var><var id="b" type="real">[3/4,3/4]</var>
                    <var id="x" type="real">[0,1]</var><var id="y" type="real">[0,1]</var>
                  </variables>
                  <constraints>
                    <stretch><list>$list</list><values>1/4 0.75</values>
                      <widths>2..2 2..2</widths><patterns>$patterns</patterns></stretch>
                  </constraints>
                  $objective
                </instance>
                """)
        end
        source = fixture()
        generated = parse_instance(write_instance(source; preserve_structure=false))
        replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
        proof = solve_real(replay; polynomial_fallback=true, time_limit_sec=60)
        @test proof.profile === :polynomial && proof.optimality_proven && proof.bound_proven
        @test proof.objective_value == proof.objective_bound == 1//4
        @test proof.assignment == Dict("a" => 1//4, "b" => 3//4, "x" => 1//4, "y" => 3//4)
        @test verify_polynomial_real_solution(source, proof.assignment;
            objective_value=1//4, require_optimality=true, time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, merge(proof.assignment, Dict("x" => 3//4)); time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, merge(proof.assignment, Dict("x" => 1//2)); time_limit_sec=60)
        @test solve_polynomial_real(fixture(; list="b x y a", optimize=false); time_limit_sec=60).infeasibility_proven
        @test solve_polynomial_real(fixture(; list="b x y a", patterns="(3/4,1/4)", optimize=false);
            time_limit_sec=60).status === :feasible
        entry = coverage_entry(:stretch, :real_rational_runs)
        @test entry.verify_assignment && all(in(entry.execution_profiles),
            (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
    end
end

@testitem "XCSP3 real allIncomparable certifies strict product order" tags=[:real_affine, :real_polynomial] begin
    function fixture(; domain="[3/4,1]", optimize=true)
        framework = optimize ? "NCOP" : "NCSP"
        objective = optimize ? "<objectives><minimize>x</minimize></objectives>" : ""
        parse_instance("""
            <instance format="XCSP3" type="$framework">
              <variables>
                <var id="a" type="real">[1/2,1/2]</var><var id="b" type="real">[3/4,3/4]</var>
                <var id="c" type="real">[1/4,1/4]</var><var id="x" type="real">$domain</var>
              </variables>
              <constraints><allIncomparable><list>a b</list><list>x c</list></allIncomparable></constraints>
              $objective
            </instance>
            """)
    end
    source = fixture()
    generated = parse_instance(write_instance(source; preserve_structure=false))
    replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
    affine = solve_real(replay; time_limit_sec=60)
    @test affine.optimality_proven && affine.objective_value == affine.objective_bound == 3//4
    strict = fixture(; domain="[0,1]")
    limit = solve_real(strict; time_limit_sec=60)
    @test limit.status === :infimum && limit.bound_proven && !limit.optimality_proven && limit.objective_bound == 1//2
    impossible = fixture(; domain="[0,1/2]", optimize=false)
    @test solve_real(impossible; time_limit_sec=60).infeasibility_proven
    begin
        import z3_jll
        proof = solve_polynomial_real(replay; time_limit_sec=60)
        @test proof.optimality_proven && proof.objective_value == proof.objective_bound == 3//4
        @test verify_polynomial_real_solution(source, proof.assignment;
            objective_value=3//4, require_optimality=true, time_limit_sec=60)
        @test !verify_polynomial_real_solution(strict, merge(proof.assignment, Dict("x" => 1//2)); time_limit_sec=60)
        limit = solve_polynomial_real(strict; time_limit_sec=60)
        @test limit.status === :infimum && limit.bound_proven && !limit.optimality_proven && limit.objective_bound == 1//2
        @test solve_polynomial_real(impossible; time_limit_sec=60).infeasibility_proven
        @test solve_polynomial_real(fixture(; optimize=false); time_limit_sec=60).status === :feasible
    end
    entry = coverage_entry(:all_incomparable, :real_product_order_lists)
    @test entry.verify_assignment && all(in(entry.execution_profiles),
        (:exact_rational_affine, :z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
end

@testitem "XCSP3 real allDistant lists certify exact Hamming distance" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(count; optimize=true, domain="[0,1]", count_type="")
            framework = optimize ? "NCOP" : "NCSP"
            objective = optimize ? "<objectives><minimize>x</minimize></objectives>" : ""
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables>
                    <var id="a" type="real">[1/3,1/3]</var><var id="b" type="real">[2/3,2/3]</var>
                    <var id="x" type="real">$domain</var><var id="k"$count_type>$count</var>
                  </variables>
                  <constraints><allDistant><list>a b</list><list>x b</list>
                    <condition>(eq,k)</condition></allDistant></constraints>
                  $objective
                </instance>
                """)
        end
        source = fixture(1)
        generated = parse_instance(write_instance(source; preserve_structure=false))
        replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
        proof = solve_real(replay; polynomial_fallback=true, time_limit_sec=60)
        @test proof.profile === :polynomial && proof.optimality_proven && proof.bound_proven
        @test proof.objective_value == proof.objective_bound == 0
        @test proof.assignment == Dict("a" => 1//3, "b" => 2//3, "x" => 0, "k" => 1)
        @test verify_polynomial_real_solution(source, proof.assignment;
            objective_value=0, require_optimality=true, time_limit_sec=60)
        @test verify_polynomial_real_solution(source, merge(proof.assignment, Dict("x" => 1//2)); time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, merge(proof.assignment, Dict("x" => 1//3)); time_limit_sec=60)
        @test solve_polynomial_real(fixture(0); time_limit_sec=60).objective_bound == 1//3
        @test solve_polynomial_real(fixture(1; optimize=false); time_limit_sec=60).status === :feasible
        @test solve_polynomial_real(fixture(2; optimize=false); time_limit_sec=60).infeasibility_proven
        @test_throws ArgumentError solve_polynomial_real(fixture("[1,1]"; count_type=" type=\"real\""))
        entry = coverage_entry(:lifted_all_distant, :real_list_hamming_distance)
        @test entry.verify_assignment && all(in(entry.execution_profiles),
            (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
    end
end

@testitem "XCSP3 real element without an index certifies rational membership" tags=[:real_affine, :real_polynomial] begin
    function fixture(; list="3/4 y", value="x", domain="[0,1]", optimize=true)
        framework = optimize ? "NCOP" : "NCSP"
        objective = optimize ? "<objectives><minimize>x</minimize></objectives>" : ""
        parse_instance("""
            <instance format="XCSP3" type="$framework">
              <variables>
                <var id="x" type="real">$domain</var><var id="y" type="real">[1/3,1/3]</var>
              </variables>
              <constraints><element><list>$list</list><value>$value</value></element></constraints>
              $objective
            </instance>
            """)
    end
    source = fixture()
    generated = parse_instance(write_instance(source; preserve_structure=false))
    replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
    affine = solve_real(replay; time_limit_sec=60)
    @test affine.optimality_proven && affine.objective_value == affine.objective_bound == 1//3
    @test affine.assignment == Dict("x" => 1//3, "y" => 1//3)
    @test solve_real(fixture(; list="x 1/2", value="0.25"); time_limit_sec=60).objective_bound == 1//4
    impossible = fixture(; domain="[0,1/4]", optimize=false)
    @test solve_real(impossible; time_limit_sec=60).infeasibility_proven
    begin
        import z3_jll
        proof = solve_polynomial_real(replay; time_limit_sec=60)
        @test proof.optimality_proven && proof.objective_value == proof.objective_bound == 1//3
        @test verify_polynomial_real_solution(source, proof.assignment;
            objective_value=1//3, require_optimality=true, time_limit_sec=60)
        @test verify_polynomial_real_solution(source, merge(proof.assignment, Dict("x" => 3//4)); time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, merge(proof.assignment, Dict("x" => 1//2)); time_limit_sec=60)
        @test solve_polynomial_real(impossible; time_limit_sec=60).infeasibility_proven
        @test solve_polynomial_real(fixture(; optimize=false); time_limit_sec=60).status === :feasible
    end
    entry = coverage_entry(:element, :real_list_membership)
    @test entry.verify_assignment && all(in(entry.execution_profiles),
        (:exact_rational_affine, :z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
end

@testitem "XCSP3 real allDifferent matrix certifies row and column distinctness" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(; exceptions="", domain="[0,1]", optimize=true)
            framework = optimize ? "NCOP" : "NCSP"
            objective = optimize ? "<objectives><minimize>x</minimize></objectives>" : ""
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables>
                    <var id="a" type="real">[3/4,3/4]</var><var id="b" type="real">[0,0]</var>
                    <var id="c" type="real">[1/4,1/4]</var><var id="x" type="real">$domain</var>
                  </variables>
                  <constraints>
                    <element><list>a b c</list><value>x</value></element>
                    <allDifferent><matrix>(a,b)(c,x)</matrix>$exceptions</allDifferent>
                  </constraints>
                  $objective
                </instance>
                """)
        end
        source = fixture()
        generated = parse_instance(write_instance(source; preserve_structure=false))
        replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
        proof = solve_real(replay; polynomial_fallback=true, time_limit_sec=60)
        @test proof.profile === :polynomial && proof.optimality_proven && proof.bound_proven
        @test proof.objective_value == proof.objective_bound == 3//4
        @test verify_polynomial_real_solution(source, proof.assignment;
            objective_value=3//4, require_optimality=true, time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, merge(proof.assignment, Dict("x" => 0)); time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, merge(proof.assignment, Dict("x" => 1//4)); time_limit_sec=60)
        @test solve_polynomial_real(fixture(; domain="[0,1/2]", optimize=false); time_limit_sec=60).infeasibility_proven

        excluded = fixture(; exceptions="<except>0</except>")
        relaxed = solve_polynomial_real(excluded; time_limit_sec=60)
        @test relaxed.optimality_proven && relaxed.objective_bound == 0
        @test verify_polynomial_real_solution(excluded, relaxed.assignment;
            objective_value=0, require_optimality=true, time_limit_sec=60)
        @test !verify_polynomial_real_solution(excluded, merge(relaxed.assignment, Dict("x" => 1//4)); time_limit_sec=60)
        @test solve_polynomial_real(fixture(; optimize=false); time_limit_sec=60).status === :feasible
        entry = coverage_entry(:all_different_matrix, :real_row_and_column_distinctness)
        @test entry.verify_assignment && all(in(entry.execution_profiles),
            (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
    end
end

@testitem "XCSP3 real regular certifies exact rational transition labels" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(; second="1/2", optimize=true)
            framework = optimize ? "NCOP" : "NCSP"
            objective = optimize ? "<objectives><minimize>x</minimize></objectives>" : ""
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables>
                    <var id="x" type="real">[0,1]</var><var id="y" type="real">[$second,$second]</var>
                  </variables>
                  <constraints>
                    <regular><list id="word">x y</list>
                      <transitions>(s,1/4,dead)(s,0.25,live)(s,3/4,live)(dead,1,f)(live,1/2,f)</transitions>
                      <start>s</start><final>f</final></regular>
                  </constraints>
                  $objective
                </instance>
                """)
        end
        source = fixture()
        generated = parse_instance(write_instance(source; preserve_structure=false))
        replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
        proof = solve_real(replay; polynomial_fallback=true, time_limit_sec=60)
        @test proof.profile === :polynomial && proof.optimality_proven && proof.bound_proven
        @test proof.objective_value == proof.objective_bound == 1//4
        @test proof.assignment == Dict("x" => 1//4, "y" => 1//2)
        @test verify_polynomial_real_solution(source, proof.assignment;
            objective_value=1//4, require_optimality=true, time_limit_sec=60)
        @test verify_polynomial_real_solution(source, merge(proof.assignment, Dict("x" => 3//4)); time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, merge(proof.assignment, Dict("x" => 1//5)); time_limit_sec=60)
        @test solve_polynomial_real(fixture(; optimize=false); time_limit_sec=60).status === :feasible
        @test solve_polynomial_real(fixture(; second="3/4", optimize=false); time_limit_sec=60).infeasibility_proven
        entry = coverage_entry(:regular, :real_rational_transition_labels)
        @test entry.verify_assignment && all(in(entry.execution_profiles),
            (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
    end
end

@testitem "XCSP3 real binPacking certifies indexed loads and limits" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(node; start=0, second_domain="$(start-1)..$(start+1)", optimize=true, x_domain="[1/4,1]")
            framework = optimize ? "NCOP" : "NCSP"
            objective = optimize ? "<objectives><maximize>x</maximize></objectives>" : ""
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables>
                    <var id="i">$start</var><var id="j">$second_domain</var>
                    <var id="x" type="real">$x_domain</var>
                    <var id="p" type="real">[3/4,3/4]</var><var id="q" type="real">[1/2,1/2]</var>
                  </variables>
                  <constraints><binPacking><list>i j</list><sizes>3/4 x</sizes>$node</binPacking></constraints>
                  $objective
                </instance>
                """)
        end
        shifted = "<conditions startIndex=\"-2\">(eq,p)(eq,q)</conditions>"
        for (start, node) in ((-2, shifted), (0, "<loads>p q</loads>"), (0, "<limits>p q</limits>"))
            source = fixture(node; start)
            generated = parse_instance(write_instance(source; preserve_structure=false))
            replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
            proof = solve_real(replay; polynomial_fallback=true, time_limit_sec=60)
            @test proof.profile === :polynomial && proof.optimality_proven && proof.bound_proven
            @test proof.objective_value == proof.objective_bound == 1//2
            @test proof.assignment["i"] == start && proof.assignment["j"] == start + 1
            @test verify_polynomial_real_solution(source, proof.assignment;
                objective_value=1//2, require_optimality=true, time_limit_sec=60)
            @test !verify_polynomial_real_solution(source, merge(proof.assignment, Dict("j" => start-1)); time_limit_sec=60)
        end
        occupied_only = fixture("<loads>p q</loads>"; second_domain="0", optimize=false, x_domain="[0,0]")
        indexed = fixture("<conditions>(eq,p)(eq,q)</conditions>"; second_domain="0", optimize=false, x_domain="[0,0]")
        @test solve_polynomial_real(occupied_only; time_limit_sec=60).status === :feasible
        @test solve_polynomial_real(indexed; time_limit_sec=60).infeasibility_proven
        entry = coverage_entry(:bin_packing, :real_indexed_load_conditions)
        @test entry.verify_assignment && all(in(entry.execution_profiles),
            (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
    end
end

@testitem "XCSP3 real grammar certifies nullable productions with rational terminals" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(; second="1/2", optimize=true, extra_rules="")
            framework = optimize ? "NCOP" : "NCSP"
            objective = optimize ? "<objectives><minimize>x</minimize></objectives>" : ""
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables>
                    <var id="x" type="real">[0,1]</var><var id="y" type="real">[$second,$second]</var>
                  </variables>
                  <constraints>
                    <grammar><list>x y</list><terminal>1/4 1/2 3/4</terminal>
                      <rules>(S,A B)(A,N 0.25)(A,3/4)(N,)(B,1/2)$extra_rules</rules>
                      <start>S</start></grammar>
                  </constraints>
                  $objective
                </instance>
                """)
        end
        source = fixture()
        generated = parse_instance(write_instance(source; preserve_structure=false))
        replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
        proof = solve_real(replay; polynomial_fallback=true, time_limit_sec=60)
        @test proof.profile === :polynomial && proof.optimality_proven && proof.bound_proven
        @test proof.objective_value == proof.objective_bound == 1//4
        @test proof.assignment == Dict("x" => 1//4, "y" => 1//2)
        @test verify_polynomial_real_solution(source, proof.assignment;
            objective_value=1//4, require_optimality=true, time_limit_sec=60)
        @test verify_polynomial_real_solution(source, merge(proof.assignment, Dict("x" => 3//4)); time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, merge(proof.assignment, Dict("x" => 1//2)); time_limit_sec=60)
        @test solve_polynomial_real(fixture(; optimize=false); time_limit_sec=60).status === :feasible
        @test solve_polynomial_real(fixture(; second="3/4", optimize=false); time_limit_sec=60).infeasibility_proven
        @test_throws ArgumentError solve_polynomial_real(fixture(; extra_rules="(A B,1/2)"); time_limit_sec=60)
        @test_throws ArgumentError solve_polynomial_real(fixture(; extra_rules="(N,1/5)"); time_limit_sec=60)
        entry = coverage_entry(:grammar, :real_context_free_rational_terminals)
        @test entry.verify_assignment && all(in(entry.execution_profiles),
            (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
    end
end

@testitem "XCSP3 real cardinality matrix certifies rational occurrences on both axes" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(; count="2", count_type="", optimize=true)
            framework = optimize ? "NCOP" : "NCSP"
            objective = optimize ? "<objectives><minimize>add(x,y)</minimize></objectives>" : ""
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables>
                    <var id="a" type="real">[1/4,1/4]</var><var id="b" type="real">[3/4,3/4]</var>
                    <var id="x" type="real">[0,1]</var><var id="y" type="real">[0,1]</var>
                    <var id="k"$count_type>$count</var>
                  </variables>
                  <constraints>
                    <cardinality><matrix>(a,x)(y,b)</matrix><values>0.25 3/4</values>
                      <rowOccurs>(1,1)(0..2,0..2)</rowOccurs>
                      <colOccurs>(k,0)(0..2,0..2)</colOccurs></cardinality>
                  </constraints>
                  $objective
                </instance>
                """)
        end
        source = fixture()
        generated = parse_instance(write_instance(source; preserve_structure=false))
        replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
        proof = solve_real(replay; polynomial_fallback=true, time_limit_sec=60)
        @test proof.profile === :polynomial && proof.optimality_proven && proof.bound_proven
        @test proof.objective_value == proof.objective_bound == 1
        @test proof.assignment == Dict("a" => 1//4, "b" => 3//4, "x" => 3//4, "y" => 1//4, "k" => 2)
        @test verify_polynomial_real_solution(source, proof.assignment;
            objective_value=1, require_optimality=true, time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, merge(proof.assignment, Dict("x" => 0)); time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, merge(proof.assignment, Dict("y" => 0)); time_limit_sec=60)
        @test solve_polynomial_real(fixture(; count="3", optimize=false); time_limit_sec=60).infeasibility_proven
        @test solve_polynomial_real(fixture(; optimize=false); time_limit_sec=60).status === :feasible
        @test_throws ArgumentError solve_polynomial_real(fixture(; count="[2,2]", count_type=" type=\"real\""))
        entry = coverage_entry(:cardinality_matrix, :real_rational_occurrences)
        @test entry.verify_assignment && all(in(entry.execution_profiles),
            (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
    end
end

@testitem "XCSP3 real allEqual certifies collection identity with rational exceptions" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(; kind="mset", middle="x b a", exception="{{0.125,1/8,1/8}}", optimize=true)
            framework = optimize ? "NCOP" : "NCSP"
            objective = optimize ? "<objectives><minimize>x</minimize></objectives>" : ""
            excluded = isempty(exception) ? "" : "<except>$exception</except>"
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables>
                    <var id="a" type="real">[1/4,1/4]</var><var id="b" type="real">[3/4,3/4]</var>
                    <var id="z" type="real">[1/8,1/8]</var><var id="x" type="real">[0,1]</var>
                  </variables>
                  <constraints><allEqual><$kind>a a b</$kind><$kind>$middle</$kind>
                    <$kind>z z z</$kind>$excluded</allEqual></constraints>
                  $objective
                </instance>
                """)
        end
        for (kind, middle, exception) in (("mset", "x b a", "{{0.125,1/8,1/8}}"),
                ("list", "x a b", "(0.125,1/8,1/8)"))
            source = fixture(; kind, middle, exception)
            generated = parse_instance(write_instance(source; preserve_structure=false))
            replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
            proof = solve_real(replay; polynomial_fallback=true, time_limit_sec=60)
            @test proof.profile === :polynomial && proof.optimality_proven && proof.bound_proven
            @test proof.objective_value == proof.objective_bound == 1//4
            @test proof.assignment == Dict("a" => 1//4, "b" => 3//4, "x" => 1//4, "z" => 1//8)
            @test verify_polynomial_real_solution(source, proof.assignment;
                objective_value=1//4, require_optimality=true, time_limit_sec=60)
            @test !verify_polynomial_real_solution(source, merge(proof.assignment, Dict("x" => 3//4)); time_limit_sec=60)
            decision = fixture(; kind, middle, exception, optimize=false)
            witness = solve_polynomial_real(decision; time_limit_sec=60)
            @test witness.status === :feasible && witness.assignment == proof.assignment
            @test verify_polynomial_real_solution(decision, witness.assignment; time_limit_sec=60)
        end
        @test solve_polynomial_real(fixture(; exception="", optimize=false); time_limit_sec=60).infeasibility_proven
        @test solve_polynomial_real(fixture(; kind="list", exception="(0.125,1/8,1/8)", optimize=false);
            time_limit_sec=60).infeasibility_proven
        entry = coverage_entry(:all_equal, :real_list_and_multiset_exceptions)
        @test entry.verify_assignment && all(in(entry.execution_profiles),
            (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
    end
end

@testitem "XCSP3 real nValues certifies rational exclusions before counting" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(; exceptions="0.25 1/4", count="1", optimize=true)
            framework = optimize ? "NCOP" : "NCSP"
            objective = optimize ? "<objectives><minimize>x</minimize></objectives>" : ""
            excluded = isempty(exceptions) ? "" : "<except>$exceptions</except>"
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables>
                    <var id="a" type="real">[1/4,1/4]</var><var id="b" type="real">[3/4,3/4]</var>
                    <var id="x" type="real">[0,1]</var><var id="k">$count</var>
                  </variables>
                  <constraints><nValues><list>a a b x</list>$excluded<condition>(eq,k)</condition></nValues></constraints>
                  $objective
                </instance>
                """)
        end
        source = fixture()
        generated = parse_instance(write_instance(source; preserve_structure=false))
        replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
        proof = solve_real(replay; polynomial_fallback=true, time_limit_sec=60)
        @test proof.profile === :polynomial && proof.optimality_proven && proof.bound_proven
        @test proof.objective_value == proof.objective_bound == 1//4
        @test proof.assignment == Dict("a" => 1//4, "b" => 3//4, "x" => 1//4, "k" => 1)
        @test verify_polynomial_real_solution(source, proof.assignment;
            objective_value=1//4, require_optimality=true, time_limit_sec=60)
        @test verify_polynomial_real_solution(source, merge(proof.assignment, Dict("x" => 3//4)); time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, merge(proof.assignment, Dict("x" => 1//2)); time_limit_sec=60)
        @test solve_polynomial_real(fixture(; exceptions="", optimize=false); time_limit_sec=60).infeasibility_proven
        @test solve_polynomial_real(fixture(; exceptions="1/4 3/4", count="0");
            time_limit_sec=60).objective_bound == 1//4
        @test solve_polynomial_real(fixture(; optimize=false); time_limit_sec=60).status === :feasible
        entry = coverage_entry(:nvalues, :real_rational_exceptions)
        @test entry.verify_assignment && all(in(entry.execution_profiles),
            (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
    end
end

@testitem "XCSP3 real mdd certifies rational paths with consistent layers" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(; second="1/2", optimize=true, extra="")
            framework = optimize ? "NCOP" : "NCSP"
            objective = optimize ? "<objectives><minimize>x</minimize></objectives>" : ""
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables>
                    <var id="x" type="real">[0,1]</var><var id="y" type="real">[$second,$second]</var>
                  </variables>
                  <constraints><mdd><list>x y</list>
                    <transitions>(root,1/4,a)(root,0.5,b)(a,0.75,end)(b,1/2,end)$extra</transitions>
                  </mdd></constraints>
                  $objective
                </instance>
                """)
        end
        source = fixture()
        generated = parse_instance(write_instance(source; preserve_structure=false))
        replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
        proof = solve_real(replay; polynomial_fallback=true, time_limit_sec=60)
        @test proof.profile === :polynomial && proof.optimality_proven && proof.bound_proven
        @test proof.objective_value == proof.objective_bound == 1//2
        @test proof.assignment == Dict("x" => 1//2, "y" => 1//2)
        @test verify_polynomial_real_solution(source, proof.assignment;
            objective_value=1//2, require_optimality=true, time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, merge(proof.assignment, Dict("x" => 1//4)); time_limit_sec=60)
        @test solve_polynomial_real(fixture(; second="3/4"); time_limit_sec=60).objective_bound == 1//4
        @test solve_polynomial_real(fixture(; optimize=false); time_limit_sec=60).status === :feasible
        @test solve_polynomial_real(fixture(; second="1/3", optimize=false); time_limit_sec=60).infeasibility_proven
        @test_throws ArgumentError solve_polynomial_real(fixture(; extra="(root,1/8,end)"))
        @test_throws ArgumentError solve_polynomial_real(fixture(; extra="(a,1/8,other)"))
        entry = coverage_entry(:mdd, :real_rational_layered_paths)
        @test entry.verify_assignment && all(in(entry.execution_profiles),
            (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
    end
end

@testitem "XCSP3 real extrema certify rational and interval conditions" tags=[:real_affine, :real_polynomial] begin
    function fixture(kind, fixed, condition; domain="[0,1]", optimize=true)
        framework = optimize ? "NCOP" : "NCSP"
        objective = optimize ? "<objectives><minimize>x</minimize></objectives>" : ""
        parse_instance("""
            <instance format="XCSP3" type="$framework">
              <variables>
                <var id="a" type="real">[$fixed,$fixed]</var><var id="x" type="real">$domain</var>
              </variables>
              <constraints><$kind><list>a x</list><condition>$condition</condition></$kind></constraints>
              $objective
            </instance>
            """)
    end
    for (kind, fixed, condition, status, bound) in (
            ("minimum", "3/4", "(in,]1/4,3/4])", :infimum, 1//4),
            ("maximum", "1/4", "(notin,[0,1/2[)", :optimal, 1//2))
        source = fixture(kind, fixed, condition)
        generated = parse_instance(write_instance(source; preserve_structure=false))
        replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
        affine = solve_real(replay; time_limit_sec=60)
        @test affine.status === status && affine.bound_proven && affine.objective_bound == bound
        @test affine.optimality_proven == (status === :optimal)
        impossible = fixture(kind, fixed, condition; domain="[0,1/4]", optimize=false)
        @test solve_real(impossible; time_limit_sec=60).infeasibility_proven
        direct = fixture(kind, fixed, "(eq,3/8)")
        @test solve_real(direct; time_limit_sec=60).objective_bound == 3//8
        begin
            import z3_jll
            proof = solve_polynomial_real(replay; time_limit_sec=60)
            @test proof.status === status && proof.bound_proven && proof.objective_bound == bound
            @test proof.optimality_proven == (status === :optimal)
            @test verify_polynomial_real_solution(source, proof.assignment; time_limit_sec=60)
            @test !verify_polynomial_real_solution(source, merge(proof.assignment, Dict("x" => 1//4)); time_limit_sec=60)
            @test solve_polynomial_real(impossible; time_limit_sec=60).infeasibility_proven
            @test solve_polynomial_real(direct; time_limit_sec=60).objective_bound == 3//8
            @test solve_polynomial_real(fixture(kind, fixed, condition; optimize=false); time_limit_sec=60).status === :feasible
        end
        entry = coverage_entry(Symbol(kind), :real_rational_conditions)
        @test entry.verify_assignment && all(in(entry.execution_profiles),
            (:exact_rational_affine, :z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
    end
end

@testitem "XCSP3 real hybrid tables certify column differences and interval cells" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(; relation="≥", domain="[0,2]", optimize=true)
            framework = optimize ? "NCOP" : "NCSP"
            objective = optimize ? "<objectives><minimize>y</minimize></objectives>" : ""
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables>
                    <var id="x" type="real">[1/4,1/4]</var><var id="y" type="real">$domain</var>
                    <var id="z" type="real">[0,2]</var>
                  </variables>
                  <constraints>
                    <extension type="hybrid-2"><list>x y z</list>
                      <supports>(*,$relation%0+1,%1-%0)</supports></extension>
                    <extension type="hybrid-1"><list>x y z</list>
                      <conflicts>(*,2..3,*)</conflicts></extension>
                  </constraints>
                  $objective
                </instance>
                """)
        end
        source = fixture()
        generated = parse_instance(write_instance(source; preserve_structure=false))
        replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
        proof = solve_real(replay; polynomial_fallback=true, time_limit_sec=60)
        @test proof.profile === :polynomial && proof.optimality_proven && proof.bound_proven
        @test proof.objective_value == proof.objective_bound == 5//4
        @test proof.assignment == Dict("x" => 1//4, "y" => 5//4, "z" => 1)
        @test verify_polynomial_real_solution(source, proof.assignment;
            objective_value=5//4, require_optimality=true, time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, merge(proof.assignment, Dict("z" => 5//4)); time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, merge(proof.assignment, Dict("y" => 2, "z" => 7//4));
            time_limit_sec=60)
        strict = solve_polynomial_real(fixture(; relation="﹥"); time_limit_sec=60)
        @test strict.status === :infimum && strict.bound_proven && !strict.optimality_proven &&
            strict.objective_bound == 5//4
        @test solve_polynomial_real(fixture(; domain="[0,1]", optimize=false); time_limit_sec=60).infeasibility_proven
        @test solve_polynomial_real(fixture(; optimize=false); time_limit_sec=60).status === :feasible
        entry = coverage_entry(:hybrid_extension, :real_column_relations)
        @test entry.verify_assignment && all(in(entry.execution_profiles),
            (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
    end
end

@testitem "XCSP3 real precedence certifies explicit rational occurrence order" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(; covered=true, values="0.75 1/4", last="1/4", optimize=true)
            framework = optimize ? "NCOP" : "NCSP"
            objective = optimize ? "<objectives><minimize>x</minimize></objectives>" : ""
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables>
                    <var id="x" type="real">[0,1]</var><var id="y" type="real">[$last,$last]</var>
                    <var id="z" type="real">[1/2,1/2]</var>
                  </variables>
                  <constraints><precedence><list>x z y</list>
                    <values covered="$covered">$values</values></precedence></constraints>
                  $objective
                </instance>
                """)
        end
        source = fixture()
        generated = parse_instance(write_instance(source; preserve_structure=false))
        replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
        proof = solve_real(replay; polynomial_fallback=true, time_limit_sec=60)
        @test proof.profile === :polynomial && proof.optimality_proven && proof.bound_proven
        @test proof.objective_value == proof.objective_bound == 3//4
        @test proof.assignment == Dict("x" => 3//4, "y" => 1//4, "z" => 1//2)
        @test verify_polynomial_real_solution(source, proof.assignment;
            objective_value=3//4, require_optimality=true, time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, merge(proof.assignment, Dict("x" => 1//4)); time_limit_sec=60)
        @test solve_polynomial_real(fixture(; values="1/4 0.75", optimize=false); time_limit_sec=60).infeasibility_proven
        @test solve_polynomial_real(fixture(; last="1/2", covered=false); time_limit_sec=60).objective_bound == 0
        @test solve_polynomial_real(fixture(; last="1/2", optimize=false); time_limit_sec=60).infeasibility_proven
        @test solve_polynomial_real(fixture(; optimize=false); time_limit_sec=60).status === :feasible
        @test_throws ArgumentError solve_polynomial_real(fixture(; values="0.75 3/4"))
        entry = coverage_entry(:precedence, :real_explicit_rational_values)
        @test entry.verify_assignment && all(in(entry.execution_profiles),
            (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
    end
end

@testitem "XCSP3 real noOverlap preserves literal dimensions without rounding" tags=[:real_affine, :real_polynomial] begin
    function fixture(; boxes=true, optimize=true, domain="[1/20,1]", height="0.10000000000000001")
        framework = optimize ? "NCOP" : "NCSP"
        objective = optimize ? "<objectives><minimize>y</minimize></objectives>" : ""
        origins = boxes ? "(a,a)(a,y)" : "a y"
        lengths = boxes ? "(1/3,$height)(0.25,1/4)" : "$height 1/4"
        parse_instance("""
            <instance format="XCSP3" type="$framework">
              <variables>
                <var id="a" type="real">[0,0]</var><var id="y" type="real">$domain</var>
              </variables>
              <constraints><noOverlap zeroIgnored="false">
                <origins>$origins</origins><lengths>$lengths</lengths></noOverlap></constraints>
              $objective
            </instance>
            """)
    end
    expected = 10000000000000001//100000000000000000
    for boxes in (false, true)
        source = fixture(; boxes)
        generated = parse_instance(write_instance(source; preserve_structure=false))
        replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
        affine = solve_real(replay; time_limit_sec=60)
        @test affine.optimality_proven && affine.objective_value == affine.objective_bound == expected
        @test affine.assignment["y"] == expected
        too_short = fixture(; boxes, domain="[1/20,1/10]", optimize=false)
        @test solve_real(too_short; time_limit_sec=60).infeasibility_proven
        begin
            import z3_jll
            proof = solve_polynomial_real(replay; time_limit_sec=60)
            @test proof.optimality_proven && proof.objective_value == proof.objective_bound == expected
            @test verify_polynomial_real_solution(source, proof.assignment;
                objective_value=expected, require_optimality=true, time_limit_sec=60)
            @test !verify_polynomial_real_solution(source, merge(proof.assignment, Dict("y" => 1//10));
                time_limit_sec=60)
            @test solve_polynomial_real(too_short; time_limit_sec=60).infeasibility_proven
            @test solve_polynomial_real(fixture(; boxes, optimize=false); time_limit_sec=60).status === :feasible
        end
    end
    @test solve_real(fixture(; height="-1/3", optimize=false); time_limit_sec=60).infeasibility_proven
    entry = coverage_entry(:no_overlap, :real_literal_dimensions)
    @test entry.verify_assignment && all(in(entry.execution_profiles),
        (:exact_rational_affine, :z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
end

@testitem "XCSP3 real flow certifies open and closed rational capacities" tags=[:real_polynomial] begin
    begin
        import z3_jll
        function fixture(capacities; optimize=true, domain="[0,1]")
            framework = optimize ? "NCOP" : "NCSP"
            objective = optimize ? "<objectives><maximize>x</maximize></objectives>" : ""
            parse_instance("""
                <instance format="XCSP3" type="$framework">
                  <variables>
                    <var id="x" type="real">$domain</var><var id="y" type="real">[0,1]</var>
                  </variables>
                  <constraints><flow><list>x y</list><balance>1 -1</balance>
                    <arcs>(0,1)(0,1)</arcs><capacities>$capacities</capacities></flow></constraints>
                  $objective
                </instance>
                """)
        end
        for (capacities, status) in (("0..3/4 0..1", :optimal), ("[0,0.75] [0,1]", :optimal),
                ("[0,3/4[ [0,1]", :supremum))
            source = fixture(capacities)
            generated = parse_instance(write_instance(source; preserve_structure=false))
            replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
            proof = solve_real(replay; polynomial_fallback=true, time_limit_sec=60)
            @test proof.profile === :polynomial && proof.status === status && proof.bound_proven
            @test proof.objective_bound == 3//4 && proof.optimality_proven == (status === :optimal)
            @test verify_polynomial_real_solution(source, proof.assignment;
                objective_value=proof.objective_value, require_optimality=status === :optimal, time_limit_sec=60)
            @test !verify_polynomial_real_solution(source, Dict("x" => 4//5, "y" => 1//5); time_limit_sec=60)
        end
        strict = fixture("[0,3/4[ [0,1]"; optimize=false)
        @test !verify_polynomial_real_solution(strict, Dict("x" => 3//4, "y" => 1//4); time_limit_sec=60)
        impossible = fixture("[0,3/4[ [0,1]"; optimize=false, domain="[3/4,1]")
        @test solve_polynomial_real(impossible; time_limit_sec=60).infeasibility_proven
        @test solve_polynomial_real(strict; time_limit_sec=60).status === :feasible
        @test_throws ArgumentError solve_polynomial_real(fixture("3/4..1/4 0..1"))
        entry = coverage_entry(:flow, :real_rational_capacity_intervals)
        @test entry.verify_assignment && all(in(entry.execution_profiles),
            (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
    end
end

@testitem "XCSP3 real ordered preserves exact fractional and decimal lengths" tags=[:real_affine, :real_polynomial] begin
    function fixture(operator)
        parse_instance("""
            <instance format="XCSP3" type="NCOP">
              <variables>
                <var id="a" type="real">[0,0]</var><var id="b" type="real">[0,1]</var>
                <var id="c" type="real">[0,1]</var><var id="d" type="real">[0,1]</var>
              </variables>
              <constraints><ordered><list>a b c d</list><lengths>1/3x2 0.10000000000000001</lengths>
                <operator>$operator</operator></ordered></constraints>
              <objectives><minimize>d</minimize></objectives>
            </instance>
            """)
    end
    fractional_length = 10000000000000001//100000000000000000
    exact = 2//3 + fractional_length
    expected = Dict("a" => 0, "b" => 1//3, "c" => 2//3, "d" => exact)
    rounded = merge(expected, Dict("d" => 2//3 + 1//10))
    source = fixture("le")
    generated = parse_instance(write_instance(source; preserve_structure=false))
    replay = parse_instance_json(write_instance_json(generated; preserve_structure=false))
    affine = solve_real(replay; time_limit_sec=60)
    @test affine.optimality_proven && affine.objective_value == affine.objective_bound == exact
    @test affine.assignment == expected
    @test !verify_real_solution(source, rounded).feasible
    strict = fixture("lt")
    open_affine = solve_real(strict; time_limit_sec=60)
    @test open_affine.status === :infimum && open_affine.bound_proven &&
        !open_affine.optimality_proven && open_affine.objective_bound == exact
    begin
        import z3_jll
        proof = solve_polynomial_real(replay; time_limit_sec=60)
        @test proof.optimality_proven && proof.objective_value == proof.objective_bound == exact
        @test verify_polynomial_real_solution(source, proof.assignment;
            objective_value=exact, require_optimality=true, time_limit_sec=60)
        @test !verify_polynomial_real_solution(source, rounded; time_limit_sec=60)
        open_proof = solve_polynomial_real(strict; time_limit_sec=60)
        @test open_proof.status === :infimum && open_proof.bound_proven &&
            !open_proof.optimality_proven && open_proof.objective_bound == exact
    end
end
