function _set_xcsp_objective!(model, objective, terms)
    return _set_xcsp_objective!(model, _xcsp_objective_sense(objective), terms)
end

_xcsp_objective_sense(objective) = XCSP3._objective_minimizes(objective) ? MOI.MIN_SENSE : MOI.MAX_SENSE

function _set_xcsp_objective!(model, sense::MOI.OptimizationSense, terms)
    MOI.set(model, MOI.ObjectiveSense(), sense)
    affine = MOI.ScalarAffineFunction(terms, 0.0)
    MOI.set(model, MOI.ObjectiveFunction{typeof(affine)}(), affine)
    return nothing
end

function _xcsp_ranked_objective_terms!(model, variables, evaluate, scope, values, limit, decode)
    # Order distinct exact costs and send only their small ranks to the optimizer.
    function cost(assignment)
        value = evaluate(assignment)
        return value isa Integer ? big(value) : value
    end
    table = _xcsp_moi_rows(cost, scope, values, limit)
    ranks = Dict(value => rank for (rank, value) in enumerate(sort!(unique(table.costs))))
    selectors = _moi_table!(model, variables, nothing, (names = scope, rows = table.rows, kind = "supports"))
    terms = [_moi_term(ranks[value], selector) for (value, selector) in zip(table.costs, selectors)]
    score = encoded -> ranks[cost(decode(encoded))]
    return (; count = table.count, score, terms, lower=1, upper=length(ranks))
end

function _xcsp_table_objective!(model, variables, objective, evaluate, scope, values, limit, decode)
    ranked = _xcsp_ranked_objective_terms!(model, variables, evaluate, scope, values, limit, decode)
    _set_xcsp_objective!(model, objective, ranked.terms)
    return ranked
end

function _xcsp_objective_vector!(model, variables, choices, objectives, domains, layouts, values, decode;
    max_table_tuples, remaining, max_domain_values)
    scanned = 0
    blocks = map(objectives) do objective
        encoding = _xcsp_objective_encoding!(model, objective, values, choices, layouts, decode, max_domain_values)
        if isnothing(encoding)
            evaluate = XCSP3._objective_evaluator(objective, layouts)
            scope = _xcsp_objective_scope(objective, layouts, domains)
            limit = min(max_table_tuples, remaining - scanned)
            encoding = _xcsp_ranked_objective_terms!(model, variables, evaluate, scope, values, limit, decode)
            scanned += encoding.count
        end
        rank = MOI.add_constrained_variable(model, MOI.Integer())[1]
        MOI.add_constraint(model, rank, MOI.Interval(Float64(encoding.lower), Float64(encoding.upper)))
        _moi_linear!(model, [encoding.terms; _moi_term(-1, rank)], 0, MOI.EqualTo(0.0))
        return (; rank, terms=[_moi_term(1, rank)], score=encoding.score, sense=_xcsp_objective_sense(objective))
    end
    _set_xcsp_objective!(model, first(blocks).sense, first(blocks).terms)
    return blocks, scanned
end

const _SUM_COMPARISONS = (eq = "==", ne = "!=", le = "<=", ge = ">=", lt = "<", gt = ">")

function _xcsp_affine_terms(coefficients, values, choices; scale = 1)
    terms = MOI.ScalarAffineTerm{Float64}[]
    constant = lower = upper = big(0)
    for (name, weight) in sort!(collect(coefficients); by = first)
        iszero(weight) && continue
        coefficient, remainder = divrem(weight, scale)
        domain = values[name]
        origin = big(first(domain))
        constant += weight * origin
        excursion = div(weight * (big(last(domain)) - origin), scale)
        lower += min(excursion, 0)
        upper += max(excursion, 0)
        upper - lower < Int64(2)^53 || return nothing
        for (value, indicator) in zip(domain, choices[name])
            delta = big(value) - origin
            offset = iszero(remainder) ? coefficient * delta : div(weight * delta, scale)
            iszero(offset) || push!(terms, _moi_term(offset, indicator))
        end
    end
    return (; terms, constant, lower, upper)
end

_xcsp_objective_weights!(weights, node::XCSP3.ExpressionLiteral, factor) = true

_xcsp_objective_weights!(weights, ::Integer, factor) = true

function _xcsp_objective_weights!(weights, name::AbstractString, factor)
    weights[name] = get(weights, name, big(0)) + factor
    return true
end

_xcsp_objective_weights!(weights, node::XCSP3.ExpressionReference, factor) =
    _xcsp_objective_weights!(weights, node.name, factor)

function _xcsp_objective_weights!(weights, node::XCSP3.ExpressionCall, factor)
    (; operator, operands) = node
    if operator === :add
        return all(operand -> _xcsp_objective_weights!(weights, operand, factor), operands)
    elseif operator === :sub
        return _xcsp_objective_weights!(weights, operands[1], factor) &&
            _xcsp_objective_weights!(weights, operands[2], -factor)
    elseif operator === :neg
        return _xcsp_objective_weights!(weights, only(operands), -factor)
    elseif operator === :mul
        literals = filter(operand -> operand isa XCSP3.ExpressionLiteral, operands)
        length(operands) - length(literals) <= 1 || return false
        length(operands) == length(literals) && return true
        operand = only(filter(operand -> !(operand isa XCSP3.ExpressionLiteral), operands))
        multiplier = prod(literal -> big(literal.value), literals; init = factor)
        return _xcsp_objective_weights!(weights, operand, multiplier)
    end
    return false
end

function _xcsp_objective_scale(weights, values)
    scale = big(0)
    for (name, weight) in weights
        iszero(weight) && continue
        domain = values[name]
        origin = big(first(domain))
        for value in Iterators.drop(domain, 1)
            scale = gcd(scale, weight * (big(value) - origin))
            scale == 1 && return scale
        end
    end
    return max(1, scale)
end

function _xcsp_affine_objective_encoding(objective, values, choices, layouts)
    weights = Dict{String, BigInt}()
    if _xcsp_functional_objective(objective)
        expression = XCSP3.parse_expression(objective.expression)
        _xcsp_objective_weights!(weights, expression, big(1)) || return nothing
    else
        (; kind, terms, coefficients) = XCSP3._specialized_objective(objective, layouts)
        kind === XCSP3.Sum || return nothing
        for (index, term) in enumerate(terms)
            coefficient = isnothing(coefficients) ? 1 : coefficients[index]
            _is_integer(coefficient) || return nothing
            _xcsp_objective_weights!(weights, term, big(coefficient)) || return nothing
        end
    end
    all(name -> haskey(values, name), keys(weights)) || return nothing
    # Fixed inputs affect only the source offset. Remaining differences
    # may share a factor even when their objective coefficients do not.
    filter!(entry -> !iszero(last(entry)) && !isempty(choices[first(entry)]), weights)
    scale = _xcsp_objective_scale(weights, values)
    affine = _xcsp_affine_terms(weights, values, choices; scale)
    if isnothing(affine)
        length(weights) == 1 || return nothing
        name, weight = only(weights)
        direction = weight < 0 ? -1 : 1
        # A monotone one-variable objective needs only ordered domain positions.
        score = encoded -> direction * (encoded[name] - 1)
        terms = [_moi_term(direction * (rank - 1), indicator)
            for (rank, indicator) in enumerate(choices[name]) if rank > 1]
        endpoint = direction * (length(choices[name]) - 1)
        return (; terms, score, lower=min(0, endpoint), upper=max(0, endpoint))
    end
    function score(encoded)
        return sum((div(weight * (big(values[name][encoded[name]]) - first(values[name])), scale)
            for (name, weight) in weights); init=big(0))
    end
    return (; affine.terms, affine.lower, affine.upper, score)
end

function _xcsp_objective_encoding!(model, objective, values, choices, layouts, decode, max_domain_values)
    affine = _xcsp_affine_objective_encoding(objective, values, choices, layouts)
    isnothing(affine) || return affine
    _xcsp_functional_objective(objective) && return nothing
    (; kind, terms, coefficients) = XCSP3._specialized_objective(objective, layouts)
    kind in (XCSP3.Minimum, XCSP3.Maximum, XCSP3.NValues) || return nothing
    isnothing(coefficients) || all(XCSP3._is_xcsp_integer, coefficients) || return nothing
    views = Tuple{Union{AbstractVector,Tuple},Union{AbstractVector,Tuple}}[]
    remaining = max_domain_values
    for (i, operand) in enumerate(terms)
        view = _xcsp_extremum_view(operand, values, choices, remaining)
        isnothing(view) && return nothing
        domain, indicators = view
        remaining -= length(domain)
        if !isnothing(coefficients)
            coefficient = big(coefficients[i])
            domain = map(value -> coefficient * value, domain)
        end
        push!(views, (domain, indicators))
    end
    evaluate = XCSP3._specialized_objective_evaluator(objective, layouts)
    if kind === XCSP3.NValues
        length(views) <= 2^18 || return nothing
        memberships = _xcsp_value_memberships!(model, views, ())
        fixed = count(member -> member === true, Base.values(memberships))
        counted = [_moi_term(1, memberships[value]) for value in sort!(collect(keys(memberships)))
            if memberships[value] !== true]
        score = encoded -> evaluate(decode(encoded)) - fixed
        return (; terms=counted, score, lower=0, upper=min(length(counted), length(views)-fixed))
    end
    alphabet = Set{XCSP3.DomainInteger}(value for (domain, _) in views for value in domain)
    width = length(alphabet)
    width <= 2^18 && big(width) * (maximum(view -> length(first(view)), views) + 1) <= 500_000_000 ||
        return nothing
    ranks = Dict(value => rank for (rank, value) in enumerate(sort!(collect(alphabet))))
    extremum, _ = _xcsp_extremum_rank!(model, views, ranks, kind === XCSP3.Minimum ? 1 : -1, :any)
    score = encoded -> ranks[evaluate(decode(encoded))]
    return (; terms=[_moi_term(1, extremum)], score, lower=1, upper=width)
end

function _xcsp_direct_objective!(model, objective, values, choices, layouts, decode, max_domain_values)
    encoding = _xcsp_objective_encoding!(model, objective, values, choices, layouts, decode, max_domain_values)
    isnothing(encoding) && return nothing
    _set_xcsp_objective!(model, objective, encoding.terms)
    return encoding.score
end

function _xcsp_lexicographic_blocks!(model, objective, choices, layouts)
    _xcsp_functional_objective(objective) && return nothing
    (; kind, terms, coefficients) = XCSP3._specialized_objective(objective, layouts)
    kind === XCSP3.Lex && all(name -> name isa AbstractString && haskey(choices, name), terms) || return nothing
    isnothing(coefficients) || all(_is_integer, coefficients) || return nothing

    # A later occurrence of the same variable cannot break a tie once an
    # earlier nonconstant coordinate has compared it.
    slots = Tuple{String, Bool}[]
    seen = Set{String}()
    for (position, name) in enumerate(terms)
        coefficient = isnothing(coefficients) ? 1 : coefficients[position]
        (iszero(coefficient) || isempty(choices[name]) || name in seen) && continue
        push!(seen, name)
        push!(slots, (name, coefficient < 0))
    end

    partitions = UnitRange{Int}[]
    start = 1
    width_product = Int64(1)
    for (position, (name, _)) in enumerate(slots)
        width = length(choices[name])
        if width_product > div(Int64(2)^53, width)
            push!(partitions, start:(position - 1))
            start = position
            width_product = Int64(1)
        end
        width_product *= width
    end
    push!(partitions, start:length(slots))
    blocks = map(partitions) do indices
        _xcsp_rank_block(view(slots, indices), choices)
    end
    _set_xcsp_objective!(model, objective, first(blocks).terms)
    return blocks
end

function _xcsp_rank_block(slots, choices)
    terms = MOI.ScalarAffineTerm{Float64}[]
    digits = Tuple{String, Bool, Int64, Int}[]
    radix = Int64(1)
    for (name, descending) in Iterators.reverse(slots)
        indicators = choices[name]
        width = length(indicators)
        # A less significant suffix cannot outweigh one step at this coordinate.
        push!(digits, (name, descending, radix, width))
        for (position, indicator) in enumerate(indicators)
            digit = descending ? width - position : position - 1
            iszero(digit) || push!(terms, _moi_term(radix * digit, indicator))
        end
        radix *= width
    end
    score = encoded -> sum(radix * (descending ? width - encoded[name] : encoded[name] - 1)
        for (name, descending, radix, width) in digits; init = 0)
    return (; terms, names = first.(slots), score)
end
