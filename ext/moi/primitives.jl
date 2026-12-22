function _moi_linear!(model, terms, constant, set)
    return MOI.Utilities.normalize_and_add_constraint(model, MOI.ScalarAffineFunction(terms, Float64(constant)), set)
end

_moi_term(coefficient, variable) = MOI.ScalarAffineTerm(Float64(coefficient), variable)

function _moi_integer_comparison!(model, terms, operator, rhs, lower, upper)
    operator in ("==", "!=", "<=", ">=", "<", ">") || return false
    if operator == "<"
        rhs -= 1
        operator = "<="
    elseif operator == ">"
        rhs += 1
        operator = ">="
    end
    if operator == "!="
        lower <= rhs <= upper || return true
        if lower == rhs
            return _moi_integer_comparison!(model, terms, ">=", rhs + 1, lower, upper)
        elseif upper == rhs
            return _moi_integer_comparison!(model, terms, "<=", rhs - 1, lower, upper)
        end
        high, low = upper - rhs + 1, rhs + 1 - lower
        max(high, low, abs(rhs - 1), abs(rhs + 1 - low)) < Int64(2)^53 || return false
        upper_branch = MOI.add_constrained_variable(model, MOI.ZeroOne())[1]
        _moi_linear!(model, [terms; _moi_term(-high, upper_branch)], 0, MOI.LessThan(Float64(rhs - 1)))
        _moi_linear!(model, [terms; _moi_term(-low, upper_branch)], 0, MOI.GreaterThan(Float64(rhs + 1 - low)))
        return true
    end
    operator == "<=" && upper <= rhs && return true
    operator == ">=" && lower >= rhs && return true
    if (operator == "==" && !(lower <= rhs <= upper)) ||
        (operator == "<=" && lower > rhs) || (operator == ">=" && upper < rhs)
        _moi_linear!(model, MOI.ScalarAffineTerm{Float64}[], 0, MOI.EqualTo(1.0))
        return true
    end
    abs(rhs) < Int64(2)^53 || return false
    value = Float64(rhs)
    set = operator == "==" ? MOI.EqualTo(value) :
        operator == "<=" ? MOI.LessThan(value) : MOI.GreaterThan(value)
    _moi_linear!(model, terms, 0, set)
    return true
end

function _moi_choice!(model, variable, values)
    choices = [MOI.add_constrained_variable(model, MOI.ZeroOne())[1] for _ in values]
    _moi_linear!(model, [_moi_term(1, choice) for choice in choices], 0, MOI.EqualTo(1.0))
    terms = [_moi_term(-value, choice) for (value, choice) in zip(values, choices) if !iszero(value)]
    push!(terms, _moi_term(1, variable))
    _moi_linear!(model, terms, 0, MOI.EqualTo(0.0))
    return choices
end

function _moi_table!(model, variables, indicators, table)
    selectors = [MOI.add_constrained_variable(model, MOI.ZeroOne())[1] for _ in table.rows]
    _moi_linear!(model, [_moi_term(1, choice) for choice in selectors], 0, MOI.EqualTo(1.0))
    for (index, name) in enumerate(table.names)
        terms = [_moi_term(-row[index], choice) for (row, choice) in zip(table.rows, selectors) if !iszero(row[index])]
        push!(terms, _moi_term(1, variables[name]))
        _moi_linear!(model, terms, 0, MOI.EqualTo(0.0))
    end
    return selectors
end

_xcsp_binary!(model) = first(MOI.add_constrained_variable(model, MOI.ZeroOne()))

function _xcsp_logic_gate!(model, semantic, children)
    output = _xcsp_binary!(model)
    if semantic in (:and, :or)
        sign = semantic === :and ? 1 : -1
        for input in children
            _moi_linear!(model, [_moi_term(sign, output), _moi_term(-sign, input)], 0, MOI.LessThan(0.0))
        end
        terms = [_moi_term(sign, input) for input in children]
        push!(terms, _moi_term(-sign, output))
        limit = semantic === :and ? Float64(length(children) - 1) : 0.0
        _moi_linear!(model, terms, 0, MOI.LessThan(limit))
    elseif semantic === :not
        _moi_linear!(model, [_moi_term(1, output), _moi_term(1, only(children))], 0, MOI.EqualTo(1.0))
    elseif semantic === :xor
        pairs = first(MOI.add_constrained_variable(model, MOI.Integer()))
        MOI.add_constraint(model, pairs, MOI.Interval(0.0, Float64(fld(length(children), 2))))
        terms = [_moi_term(1, input) for input in children]
        append!(terms, (_moi_term(-1, output), _moi_term(-2, pairs)))
        _moi_linear!(model, terms, 0, MOI.EqualTo(0.0))
    elseif semantic === :iff
        all_true = _xcsp_logic_gate!(model, :and, children)
        any_true = _xcsp_logic_gate!(model, :or, children)
        terms = [_moi_term(1, output), _moi_term(-1, all_true), _moi_term(1, any_true)]
        _moi_linear!(model, terms, 0, MOI.EqualTo(1.0))
    elseif semantic === :if_then
        premise, conclusion = children
        _moi_linear!(model, [_moi_term(1, output), _moi_term(1, premise)], 0, MOI.GreaterThan(1.0))
        _moi_linear!(model, [_moi_term(1, output), _moi_term(-1, conclusion)], 0, MOI.GreaterThan(0.0))
        terms = [_moi_term(1, output), _moi_term(1, premise), _moi_term(-1, conclusion)]
        _moi_linear!(model, terms, 0, MOI.LessThan(1.0))
    else # ifThenElse
        condition, yes, no = children
        for sign in (-1, 1)
            difference = [_moi_term(sign, output), _moi_term(-sign, yes), _moi_term(1, condition)]
            _moi_linear!(model, difference, 0, MOI.LessThan(1.0))
            difference = [_moi_term(sign, output), _moi_term(-sign, no), _moi_term(-1, condition)]
            _moi_linear!(model, difference, 0, MOI.LessThan(0.0))
        end
    end
    return output
end
