struct _WeightedTerm{F,C}
    evaluate::F
    condition::C
end

struct _RelaxedIntegerConstraint{T<:_WeightedTerm} <: AbstractConstraint
    term::T
    scope::Vector{String}
end

const _ValuedBound = Union{Nothing,BigInt}

struct _ValuedUnary{T,F} <: Function
    name::String
    intervals::Vector{Tuple{_ValuedBound,_ValuedBound,T,Int}}
    fallback::T
    evaluate::F
end

(table::_ValuedUnary)(assignment) = table.evaluate(assignment)

struct _ValuedTuples{T} <: Function
    scope::Vector{String}
    entries::Dict{Tuple{Vararg{DomainInteger}},Tuple{T,Int}}
    fallback::T
end

function (table::_ValuedTuples)(assignment)
    values = Tuple(_assigned_integer(assignment, name) for name in table.scope)
    return first(get(table.entries, values, (table.fallback, 0)))
end

struct _WeightedIntension{E<:IntegerExpression} <: Function
    expression::E
end

(cost::_WeightedIntension)(assignment) = _expression_integer(evaluate_expression(cost.expression, assignment))

struct _WeightedPenalty{C,D} <: Function
    constraint::C
    domains::D
    penalty::BigInt
end

(cost::_WeightedPenalty)(assignment) =
    _verify_core_constraint(cost.constraint, assignment, cost.domains) ? 0 : cost.penalty

struct _WeightedConjunction{C,D} <: Function
    constraints::C
    domains::D
end

(cost::_WeightedConjunction)(assignment) =
    count(constraint -> !_verify_core_constraint(constraint, assignment, cost.domains), cost.constraints)

struct _WeightedAllDifferent <: Function
    scope::Vector{String}
    by_variable::Bool
end

function (cost::_WeightedAllDifferent)(assignment)
    if cost.by_variable
        return length(cost.scope) - length(Set{DomainInteger}(_assigned_integer(assignment, name) for name in cost.scope))
    end
    counts = Dict{DomainInteger,Int}()
    pairs = big(0)
    for name in cost.scope
        value = _assigned_integer(assignment, name)
        count = get(counts, value, 0)
        pairs += count
        counts[value] = count + 1
    end
    return pairs
end

struct _WeightedSlide{A,D} <: Function
    arguments::A
    domains::D
end

function (cost::_WeightedSlide)(assignment)
    violations = 0
    _compiled_slide_windows(cost.arguments) do names, template
        projected = _SlideLookup(assignment, names)
        local_domains = isnothing(cost.domains) ? nothing : _SlideLookup(cost.domains, names)
        violations += !_verify_core_constraint(template, projected, local_domains)
    end
    return violations
end

struct _WeightedPermutation <: Function
    left::Vector{String}
    right::Vector{String}
end

(cost::_WeightedPermutation)(assignment) = _permutation_violation(cost.left, cost.right, assignment)

struct _WeightedCardinality{A} <: Function
    arguments::A
    by_value::Bool
end

(cost::_WeightedCardinality)(assignment) = _cardinality_violation(cost.arguments, assignment, cost.by_value)

struct _WeightedRegular <: Function
    scope::Vector{String}
    outgoing::Vector{Vector{Tuple{DomainInteger,Int}}}
    initial::Int
    accepting::Set{Int}
    edit::Bool
end

(cost::_WeightedRegular)(assignment) = _regular_violation(cost.outgoing, cost.initial, cost.accepting,
    [_assigned_integer(assignment, name) for name in cost.scope], cost.edit)

_weighted_scalar(element) = isempty(element.children) && isempty(element.attributes)

function _weighted_nonnegative(text)
    value = big(_parse_integer_literal(text))
    value >= 0 || throw(ArgumentError("XCSP3 weighted costs must be nonnegative"))
    return value
end

function _weighted_bounds(instance)
    source = _instance_metadata(instance, "source")
    attributes = _section_attributes(_instance_section(source, "constraints"))
    all(name -> name in ("lb", "ub"), keys(attributes)) ||
        throw(ArgumentError("unsupported XCSP3 weighted container attribute"))
    lower = _weighted_nonnegative(get(attributes, "lb", "0"))
    text = strip(get(attributes, "ub", "+infinity"))
    upper = text == "+infinity" ? nothing : _weighted_nonnegative(text)
    isnothing(upper) || 0 < upper && lower <= upper || throw(ArgumentError("invalid XCSP3 weighted bounds"))
    return lower, upper
end

function _weighted_hard(constraint, layouts, domains, rows_left; max_grammar_work = _DEFAULT_GRAMMAR_WORK)
    if isnothing(rows_left)
        prepared = _prepare_verifiable_constraint(constraint; max_grammar_work)
        validate_core_constraint(constraint)
    else
        prepared = _prepare_integer_constraint(constraint, layouts, domains, rows_left; max_grammar_work)
    end
    _validate_constraint_domains(prepared, domains)
    return prepared
end

function _weighted_parse_hard(xml, layouts, domains, rows_left; kwargs...)
    document = _parse_xml(xml; huge = false)
    return _weighted_hard(_parse_core_constraint(EzXML.root(document)::EzXML.Node, layouts), layouts, domains, rows_left;
        kwargs...)
end

_weighted_bare(element, layouts, domains, rows_left=nothing; kwargs...) =
    _weighted_parse_hard(_element_xml(element), layouts, domains, rows_left; kwargs...)

function _weighted_source_hard(source::ExtensionConstraint, layouts, domains, rows_left=nothing; kwargs...)
    xml = sprint(io -> _write_instance_constraint!(io, source))
    return _weighted_parse_hard(xml, layouts, domains, rows_left; kwargs...)
end

# A bare intension has no reification, windows or domain-specific preparation.
function _weighted_source_hard(source::IntensionConstraint, layouts, domains, rows_left=nothing;
        max_grammar_work = _DEFAULT_GRAMMAR_WORK)
    constraint = CoreConstraint(source)
    _validate_expression(constraint.arguments.expression)
    return constraint
end

_weighted_source_hard(source::Union{RegularConstraint,MDDConstraint}, layouts, domains,
    rows_left=nothing; kwargs...) = _weighted_hard(CoreConstraint(source), layouts, domains, rows_left; kwargs...)
_weighted_source_hard(source, layouts, domains, rows_left=nothing; kwargs...) =
    _weighted_hard(source, layouts, domains, rows_left; kwargs...)

function _valued_scope(text, layouts, domains)
    scope = _parsed_scalar_list(text, layouts)
    scope === nothing && throw(ArgumentError("invalid XCSP3 variable scope"))
    !isnothing(domains) && !isempty(scope) &&
        all(name -> haskey(domains, name), scope) ||
        throw(ArgumentError("invalid XCSP3 valued constraint scope"))
    return scope
end

_weighted_expression_domain(::ExpressionLiteral, domains) = nothing
function _weighted_expression_domain(expression::ExpressionReference, domains)
    !isnothing(domains) && haskey(domains, expression.name) ||
        throw(ArgumentError("unknown XCSP3 weighted variable $(expression.name)"))
    return nothing
end
_weighted_expression_domain(expression::ExpressionCall, domains) =
    foreach(operand -> _weighted_expression_domain(operand, domains), expression.operands)

function _valued_table_charge!(rows_left, used)
    used <= rows_left[] || throw(ArgumentError("XCSP3 valued table entry budget exceeded"))
    rows_left[] -= used
    return nothing
end

function _valued_unary(scope, groups, fallback::T, domain, rows_left) where {T}
    intervals = Tuple{_ValuedBound,_ValuedBound,T,Int}[]
    for (group, (text, cost)) in enumerate(groups)
        entries = _unary_table_entries(text)
        isempty(entries) && throw(ArgumentError("empty XCSP3 valued tuple group"))
        _valued_table_charge!(rows_left, length(entries))
        for entry in entries
            bounds = entry isa Integer ? (entry, entry) : entry
            lower, upper = bounds
            isnothing(lower) || isnothing(upper) || lower <= upper ||
                throw(ArgumentError("reversed XCSP3 valued interval"))
            push!(intervals, (lower, upper, cost, group))
        end
    end
    sort!(intervals; by = entry -> (!isnothing(first(entry)), something(first(entry), 0)))
    merged = empty(intervals)
    for (lower, upper, cost, group) in intervals
        if !isempty(merged)
            previous_start, previous_end, _, previous_group = last(merged)
            if isnothing(previous_end) || isnothing(lower) || lower <= previous_end
                group == previous_group || throw(ArgumentError("overlapping XCSP3 valued tuple groups"))
                upper = isnothing(upper) || isnothing(previous_end) ? nothing : max(upper, previous_end)
                merged[end] = (previous_start, upper, cost, group)
                continue
            end
        end
        push!(merged, (lower, upper, cost, group))
    end
    if domain isa _UnboundedSolutionDomain
        lowers = _ValuedBound[first(entry) for entry in merged]
        lower_precedes(left, right) = !isnothing(right) && (isnothing(left) || left < right)
        evaluate = assignment -> begin
            value = _assigned_integer(assignment, scope)
            index = searchsortedlast(lowers, value; lt = lower_precedes)
            iszero(index) && return fallback
            _, upper, cost, _ = merged[index]
            return isnothing(upper) || value <= upper ? cost : fallback
        end
        return _ValuedUnary(scope, merged, fallback, evaluate)
    end
    domain_lower = first(_domain_bounds(first(domain)))
    domain_upper = last(_domain_bounds(last(domain)))
    lowers = BigInt[]
    ends = Tuple{BigInt,T}[]
    for (lower, upper, cost, _) in merged
        lo = max(domain_lower, something(lower, domain_lower))
        hi = min(domain_upper, something(upper, domain_upper))
        lo <= hi || continue
        push!(lowers, lo)
        push!(ends, (hi, cost))
    end
    evaluate = assignment -> begin
        value = _assigned_integer(assignment, scope)
        i = searchsortedlast(lowers, value)
        i > 0 && value <= ends[i][1] ? ends[i][2] : fallback
    end
    return _ValuedUnary(scope, merged, fallback, evaluate)
end

function _valued_table(children, fallback::T, attribute, decode, layouts, domains, rows_left; references = nothing) where {T}
    length(children) >= 2 && first(children).tag == "list" && _weighted_scalar(first(children)) ||
        throw(ArgumentError("XCSP3 valued extension requires a list and tuple groups"))
    scope = _valued_scope(first(children).text, layouts, domains)
    isnothing(references) || union!(references, scope)
    groups = Tuple{String,T}[]
    for group in children[2:end]
        group.tag == "tuples" && isempty(group.children) && length(group.attributes) == 1 &&
            haskey(group.attributes, attribute) || throw(ArgumentError("invalid XCSP3 valued tuple group"))
        push!(groups, (group.text, decode(group.attributes[attribute])))
    end
    if length(scope) == 1
        name = only(scope)
        return _valued_unary(name, groups, fallback, domains[name], rows_left)
    end
    entries = Dict{Tuple{Vararg{DomainInteger}},Tuple{T,Int}}()
    for (group, (text, cost)) in enumerate(groups)
        rows = _table_rows(_parse_integer_literal, DomainInteger, text)
        isempty(rows) && throw(ArgumentError("empty XCSP3 valued tuple group"))
        _valued_table_charge!(rows_left, length(rows))
        for row in rows
            length(row) == length(scope) || throw(ArgumentError("XCSP3 valued tuple arity mismatch"))
            key = Tuple(row)
            entry = (cost, group)
            get(entries, key, entry)[2] == group || throw(ArgumentError("overlapping XCSP3 valued tuple groups"))
            entries[key] = entry
        end
    end
    return _ValuedTuples(scope, entries, fallback)
end

function _weighted_all_different(text, children, layouts, domains, measure; references = nothing)
    if !isempty(children)
        length(children) == 1 && isempty(text) && only(children).tag == "list" && _weighted_scalar(only(children)) ||
            throw(ArgumentError("XCSP3 weighted allDifferent requires one plain list"))
        text = only(children).text
    end
    scope = _valued_scope(text, layouts, domains)
    isnothing(references) || union!(references, scope)
    length(scope) >= 2 || throw(ArgumentError("XCSP3 weighted allDifferent requires at least two variables"))
    return _WeightedAllDifferent(scope, measure == "var")
end

function _weighted_slide_cost(constraint, domains)
    constraint isa CoreConstraint && constraint.semantic === :slide ||
        throw(ArgumentError("expected a weighted XCSP3 slide"))
    return _WeightedSlide(constraint.arguments, domains)
end

function _weighted_regular(bare, layouts, domains, rows_left, measure; references = nothing)
    hard = _weighted_bare(bare, layouts, domains)
    (; list, transitions, start, final) = hard.arguments
    scope = String.(list)
    all(name -> haskey(domains, name), scope) || throw(ArgumentError("invalid XCSP3 soft regular scope"))
    isnothing(references) || union!(references, scope)
    states = Set{String}()
    for (source, _, destination) in transitions
        push!(states, source, destination)
    end
    _valued_table_charge!(rows_left, (big(length(scope)) + 1) * (length(states) + big(length(transitions))))
    ids = Dict(state => index for (index, state) in enumerate(sort!(collect(states))))
    outgoing = [Tuple{DomainInteger,Int}[] for _ in states]
    for (source, label, destination) in transitions
        push!(outgoing[ids[source]], (label, ids[destination]))
    end
    initial, accepting = ids[start], Set(ids[state] for state in final)
    return _WeightedRegular(scope, outgoing, initial, accepting, measure == "edit")
end

function _weighted_permutation(text, children, layouts, domains; references = nothing)
    length(children) == 2 && isempty(text) && all(child -> child.tag == "list" && isempty(child.children), children) &&
        isempty(first(children).attributes) && all(==("startIndex"), keys(last(children).attributes)) ||
        throw(ArgumentError("XCSP3 soft permutation requires two plain lists"))
    _parse_integer_literal(get(last(children).attributes, "startIndex", "0"))
    left, right = map(child -> _valued_scope(child.text, layouts, domains), children)
    length(left) == length(right) >= 2 || throw(DimensionMismatch("soft permutation requires equally sized lists"))
    isnothing(references) || union!(references, left, right)
    return _WeightedPermutation(left, right)
end

function _weighted_function(element, children, layouts, domains, rows_left, references; max_grammar_work)
    attributes = element.attributes
    tag, text = element.tag, element.text
    bare_attributes = filter(pair -> first(pair) ∉ ("type", "violationCost", "defaultCost", "violationMeasure"), attributes)
    bare = CoreElement(tag, bare_attributes, text, children)
    if haskey(attributes, "violationCost")
        penalty = _weighted_nonnegative(attributes["violationCost"])
        hard = _weighted_bare(bare, layouts, domains, rows_left; max_grammar_work)
        _quantified_scope!(references, hard, domains, identity)
        return _WeightedPenalty(hard, domains, penalty)
    end
    if tag == "intension" && !haskey(attributes, "defaultCost") && !haskey(attributes, "violationMeasure")
        if !isempty(children)
            length(children) == 1 && isempty(text) && only(children).tag == "function" &&
                _weighted_scalar(only(children)) || throw(ArgumentError("invalid XCSP3 weighted function"))
            text = only(children).text
        end
        expression = parse_expression(text)
        _weighted_expression_domain(expression, domains)
        isnothing(references) || _quantified_scope!(references, expression, domains, identity)
        return _WeightedIntension(expression)
    elseif tag == "extension" && haskey(attributes, "defaultCost") && isempty(text)
        fallback = _weighted_nonnegative(attributes["defaultCost"])
        return _valued_table(children, fallback, "cost", _weighted_nonnegative, layouts, domains, rows_left; references)
    elseif tag == "allDifferent" && get(attributes, "violationMeasure", "") in ("var", "dec")
        return _weighted_all_different(text, children, layouts, domains, attributes["violationMeasure"]; references)
    elseif tag == "cardinality" && get(attributes, "violationMeasure", "") in ("var", "val")
        hard = _weighted_bare(bare, layouts, domains)
        hard.semantic === :cardinality && hasproperty(hard.arguments, :list) &&
            !hasproperty(hard.arguments, :increasing) || throw(ArgumentError("invalid XCSP3 soft cardinality"))
        _quantified_scope!(references, hard, domains, identity)
        return _WeightedCardinality(hard.arguments, attributes["violationMeasure"] == "val")
    elseif tag == "regular" && get(attributes, "violationMeasure", "") in ("var", "edit")
        return _weighted_regular(bare, layouts, domains, rows_left, attributes["violationMeasure"]; references)
    elseif tag == "permutation" && get(attributes, "violationMeasure", "") == "var"
        return _weighted_permutation(text, children, layouts, domains; references)
    elseif tag == "and" && length(children) >= 2 && isempty(text) &&
        !haskey(attributes, "defaultCost") && !haskey(attributes, "violationMeasure")
        hard = [_weighted_bare(child, layouts, domains, rows_left; max_grammar_work) for child in children]
        _quantified_scope!(references, hard, domains, identity)
        return _WeightedConjunction(hard, domains)
    elseif tag == "slide" && !haskey(attributes, "defaultCost") && !haskey(attributes, "violationMeasure")
        hard = _weighted_bare(bare, layouts, domains, rows_left; max_grammar_work)
        _quantified_scope!(references, hard, domains, identity)
        return _weighted_slide_cost(hard, domains)
    end
    throw(ArgumentError("unsupported XCSP3 weighted function <$tag>"))
end

function _weighted_cost_condition(cost, domains)
    _weighted_scalar(cost) || throw(ArgumentError("invalid XCSP3 weighted cost condition"))
    condition = _is_scalar_reference(cost.text) ? (operator = :eq, target = cost.text) :
        _parse_open_integer_condition(cost.text)
    _validate_counting_condition(condition; allow_unbounded = true)
    condition.target isa AbstractString && !haskey(domains, condition.target) &&
        throw(ArgumentError("unknown XCSP3 weighted cost variable $(condition.target)"))
    return condition
end

function _weighted_term(element, layouts, domains, rows_left; references = nothing,
    max_grammar_work = _DEFAULT_GRAMMAR_WORK)
    attributes = element.attributes
    isnothing(_reification(attributes)) ||
        throw(ArgumentError("reification requires an explicit XCSP3 cost condition"))
    allowed = element.tag == "slide" ? ("id", "class", "type", "circular", "violationCost") :
        ("id", "class", "type", "violationCost", "defaultCost", "violationMeasure")
    (haskey(attributes, "violationCost") || all(name -> name in allowed, keys(attributes))) &&
        count(name -> haskey(attributes, name), ("violationCost", "defaultCost", "violationMeasure")) <= 1 ||
        throw(ArgumentError("unsupported XCSP3 weighted attributes"))
    children = element.children
    condition = nothing
    if !isempty(children) && last(children).tag == "cost"
        condition = _weighted_cost_condition(last(children), domains)
        if !isnothing(references) && condition.target isa AbstractString
            push!(references, condition.target)
        end
        children = children[1:end-1]
    end
    any(child -> child.tag == "cost", children) && throw(ArgumentError("XCSP3 cost must be the last child"))
    evaluate = _weighted_function(element, children, layouts, domains, rows_left, references; max_grammar_work)
    return _WeightedTerm(evaluate, condition)
end

_valued_element(source::GenericConstraint) = source.element
_valued_element(source::CoreConstraint) = get(source.arguments, :element, nothing)
_valued_element(source) = nothing

function _is_relaxed_integer_source(source)
    element = _valued_element(source)
    return element !== nothing && get(element.attributes, "type", nothing) == "soft"
end

_has_explicit_cost(element) = !isempty(element.children) && last(element.children).tag == "cost"

function _prepare_relaxed_integer_constraint(source, layouts, domains, rows_left;
    max_grammar_work = _DEFAULT_GRAMMAR_WORK)
    element = _valued_element(source)
    _has_explicit_cost(element) ||
        throw(ArgumentError("a standalone XCSP3 cost function requires the WCSP framework"))
    reification = _reification(element.attributes)
    if !isnothing(reification)
        attributes = filter(pair -> first(pair) != first(reification), element.attributes)
        element = CoreElement(element.tag, attributes, element.text, element.children)
    end
    references = Set{String}()
    term = _weighted_term(element, layouts, domains, rows_left; references, max_grammar_work)
    body = _RelaxedIntegerConstraint(term, sort!(collect(references)))
    isnothing(reification) && return body
    constraint = _ReifiedConstraint(body, last(reification), Symbol(first(reification)))
    _validate_constraint_domains(constraint, domains)
    return constraint
end

# All referenced domains are checked by the cost parser before preparation.
_validate_constraint_domains(::_RelaxedIntegerConstraint, domains) = nothing
function _verify_core_constraint(constraint::_RelaxedIntegerConstraint, assignment, domains = nothing)
    term = constraint.term
    cost = term.evaluate(assignment)
    return cost !== nothing && _satisfies_counting_condition(term.condition, cost, assignment)
end

function _prepare_weighted(instance, max_variables, max_table_entries; domain_type = Domain, incidence = nothing,
    term_scopes = nothing, max_grammar_work = _DEFAULT_GRAMMAR_WORK)
    instance.type == "WCSP" && (isnothing(instance.objectives) || isempty(instance.objectives)) ||
        throw(ArgumentError("expected an XCSP3 WCSP with an implicit objective"))
    for limit in (max_variables, max_table_entries)
        _is_xcsp_integer(limit) && 0 <= limit <= typemax(Int) ||
            throw(ArgumentError("invalid XCSP3 weighted input budget"))
    end
    lower, upper = _weighted_bounds(instance)
    layouts = _solution_array_layouts(instance)
    names, domains = _integer_model_domains(domain_type, instance, layouts, max_variables)
    isempty(names) && throw(ArgumentError("an XCSP3 WCSP needs at least one variable"))
    hard = Union{CoreConstraint,_ReifiedConstraint,_RelaxedIntegerConstraint}[]
    terms = _WeightedTerm[]
    rows_left = Ref(Int(max_table_entries))
    scope = isnothing(incidence) && isnothing(term_scopes) ? nothing : Set{String}()
    for source in instance.constraints
        element = _valued_element(source)
        if !isnothing(element) && get(element.attributes, "type", nothing) == "soft"
            if _has_explicit_cost(element)
                push!(hard, _prepare_relaxed_integer_constraint(source, layouts, domains, rows_left; max_grammar_work))
            else
                push!(terms, _weighted_term(element, layouts, domains, rows_left; references = scope, max_grammar_work))
                if !isnothing(scope)
                    isnothing(incidence) || _record_integer_scope!(incidence, scope)
                    isnothing(term_scopes) || push!(term_scopes, collect(scope))
                    empty!(scope)
                end
            end
        else
            push!(hard, _weighted_source_hard(source, layouts, domains, rows_left; max_grammar_work))
        end
    end
    isnothing(incidence) || _record_integer_constraints!(incidence, hard, domains)
    return (; lower, upper, names, domains, hard, terms)
end

function _weighted_contribution(term::_WeightedTerm, assignment)
    cost = term.evaluate(assignment)
    cost === nothing && return nothing
    cost >= 0 || throw(ArgumentError("XCSP3 weighted functions must return nonnegative costs"))
    return cost
end

function _weighted_value(plan, assignment)
    (; lower, upper, domains, hard, terms) = plan
    for constraint in hard
        _verify_core_constraint(constraint, assignment, domains) || return nothing
    end
    total = lower
    for term in terms
        value = _weighted_contribution(term, assignment)
        isnothing(value) && return nothing
        total += value
    end
    return !isnothing(upper) && total >= upper ? nothing : total
end

function _weighted_cost_table!(tables, scope, values, cells_left)
    return get!(tables, scope) do
        rows = scope[1] == 0 ? 1 : length(values[scope[1]])
        columns = scope[2] == 0 ? 1 : length(values[scope[2]])
        rows > cells_left[] ÷ columns && return nothing
        cells_left[] -= rows * columns
        zeros(BigInt, rows, columns)
    end
end

function _weighted_cost_table!(table, scope, values, names, evaluate, expired)
    assignment = Dict{String,DomainInteger}()
    for j in axes(table, 2), i in axes(table, 1)
        expired() && return false
        scope[1] == 0 || (assignment[names[scope[1]]] = values[scope[1]][i])
        scope[2] == 0 || (assignment[names[scope[2]]] = values[scope[2]][j])
        value = try
            evaluate(assignment)
        catch failure
            failure isa KeyError || rethrow()
            return false
        end
        isnothing(value) && return false
        table[i, j] += value
    end
    return true
end

function _weighted_binary_scope(scope, indexes)
    length(scope) <= 2 || return nothing
    isempty(scope) && return (0, 0)
    first_index = indexes[first(scope)]
    return length(scope) == 1 ? (first_index, 0) : minmax(first_index, indexes[last(scope)])
end

# Preserve each complete assignment's cost while moving it between scopes.
function _weighted_simple_arc!(cost, left, right)
    for j in axes(cost, 2)
        column = @view cost[:, j]
        penalty = minimum(column)
        column .-= penalty
        right[j] += penalty
    end
    for i in axes(cost, 1)
        row = @view cost[i, :]
        penalty = minimum(row)
        row .-= penalty
        left[i] += penalty
    end
    return nothing
end

function _weighted_directional_arc!(cost, left, right)
    support = [minimum(j -> cost[i, j] + right[j], axes(cost, 2)) for i in axes(cost, 1)]
    for j in axes(cost, 2)
        # Extend only the unary cost needed by a full support. A row attaining
        # this maximum leaves a zero in the column after the row projection.
        extension = max(big(0), maximum(i -> support[i] - cost[i, j], axes(cost, 1)))
        right[j] -= extension
        for i in axes(cost, 1)
            cost[i, j] += extension - support[i]
        end
    end
    left .+= support
    return nothing
end

function _weighted_exists_full_support(cost, unary, value, from_left)
    if from_left
        return any(j -> iszero(cost[value, j]) && iszero(unary[j]), axes(cost, 2))
    end
    return any(i -> iszero(cost[i, value]) && iszero(unary[i]), axes(cost, 1))
end

function _weighted_existential_conflict(unary, edges, incidence, expired)
    for (variable, incident) in pairs(incidence)
        expired() && return nothing
        isempty(incident) && continue
        supported = false
        for value in eachindex(unary[variable])
            iszero(unary[variable][value]) || continue
            supported = all(incident) do k
                left, right, cost = edges[k]
                from_left = variable == left
                other = from_left ? right : left
                _weighted_exists_full_support(cost, unary[other], value, from_left)
            end
            supported && break
        end
        supported || return variable
    end
    return 0
end

function _weighted_close_arcs!(unary, edges, lower, cutoff, mode, expired)
    incidence = if mode === :edac
        neighbors = [Int[] for _ in eachindex(unary)]
        for (k, (left, right, _)) in pairs(edges)
            push!(neighbors[left], k)
            push!(neighbors[right], k)
        end
        neighbors
    end
    while true
        for (i, j, cost) in edges
            expired() && return nothing
            _weighted_directional_arc!(cost, unary[i], unary[j])
        end
        for costs in unary
            penalty = minimum(costs)
            costs .-= penalty
            lower += penalty
        end
        (isnothing(incidence) || lower >= cutoff) && return lower
        variable = _weighted_existential_conflict(unary, edges, incidence, expired)
        isnothing(variable) && return nothing
        iszero(variable) && return lower
        # Each neighbor contributes its minimum conditional cost once. Since
        # the variable lacks a zero-cost full support, projection raises the
        # constant strictly before the next directional sweep.
        for k in incidence[variable]
            expired() && return nothing
            left, right, cost = edges[k]
            if variable == right
                _weighted_directional_arc!(transpose(cost), unary[right], unary[left])
            else
                _weighted_directional_arc!(cost, unary[left], unary[right])
            end
        end
        costs = unary[variable]
        penalty = minimum(costs)
        costs .-= penalty
        lower += penalty
        lower >= cutoff && return lower
    end
end

function _weighted_arc_bounds(plan, term_scopes, max_cells, started, time_limit_sec, mode)
    expired() = (time_ns() - started) / 1e9 >= time_limit_sec
    indexes = Dict(name => i for (i, name) in pairs(plan.names))
    cells_left = Ref(Int(max_cells))
    values = Vector{DomainInteger}[]
    for name in plan.names
        domain = plan.domains[name]
        count = sum(_domain_cardinality, domain)
        count > cells_left[] && return nothing
        cells_left[] -= Int(count)
        entries = DomainInteger[]
        for part in domain
            lower, upper = _domain_bounds(part)
            for value in lower:upper
                expired() && return nothing
                push!(entries, value)
            end
        end
        push!(values, entries)
    end
    tables = Dict{Tuple{Int,Int},Union{Nothing,Matrix{BigInt}}}()
    for (term, names) in zip(plan.terms, term_scopes)
        scope = _weighted_binary_scope(names, indexes)
        isnothing(scope) && return nothing
        table = _weighted_cost_table!(tables, scope, values, cells_left)
        isnothing(table) && return nothing
        _weighted_cost_table!(table, scope, values, plan.names, a -> _weighted_contribution(term, a), expired) ||
            return nothing
    end
    # With a finite cap the sentinel itself violates the cap. Otherwise it
    # exceeds every possible finite cost even before the hard costs are added.
    top = isnothing(plan.upper) ? big(1) + sum(maximum, Base.values(tables); init = big(0)) : plan.upper - plan.lower
    for constraint in plan.hard
        names = Set{String}()
        _quantified_scope!(names, constraint, plan.domains, identity)
        scope = _weighted_binary_scope(collect(names), indexes)
        isnothing(scope) && return nothing
        table = _weighted_cost_table!(tables, scope, values, cells_left)
        isnothing(table) && return nothing
        evaluate(a) = _verify_core_constraint(constraint, a, plan.domains) ? big(0) : top
        _weighted_cost_table!(table, scope, values, plan.names, evaluate, expired) || return nothing
    end
    unary = [zeros(BigInt, length(domain)) for domain in values]
    lower = plan.lower
    edges = Tuple{Int,Int,Matrix{BigInt}}[]
    for ((i, j), table) in tables
        cost = table::Matrix{BigInt}
        if i == 0
            lower += only(cost)
        elseif j == 0
            unary[i] .+= vec(cost)
        else
            push!(edges, (i, j, cost))
        end
    end
    sort!(edges; by = edge -> (edge[1], edge[2]), rev = true)
    for (i, j, cost) in edges
        expired() && return nothing
        _weighted_simple_arc!(cost, unary[i], unary[j])
    end
    cutoff = isnothing(plan.upper) ? plan.lower + top : plan.upper
    lower = _weighted_close_arcs!(unary, edges, lower, cutoff, mode === :vac ? :edac : mode, expired)
    isnothing(lower) && return nothing
    ranks = [Dict(value => i for (i, value) in pairs(domain)) for domain in values]
    if mode === :vac
        rational_unary = [Rational{BigInt}.(costs) for costs in unary]
        rational_edges = [(i, j, Rational{BigInt}.(cost)) for (i, j, cost) in edges]
        lower = _weighted_vac!(rational_unary, rational_edges, lower, cutoff, expired)
        isnothing(lower) && return nothing
        return (; lower, cutoff, indexes, ranks, unary = rational_unary, edges = rational_edges)
    end
    return (; lower, cutoff, indexes, ranks, unary, edges)
end

function _weighted_branching(bounds, varying)
    depth = zeros(Int, length(bounds.ranks))
    for (i, name) in pairs(varying)
        depth[bounds.indexes[name]] = i
    end
    edges = [similar(bounds.edges, 0) for _ in 0:length(varying)]
    for (i, j, cost) in bounds.edges
        first = iszero(depth[i]) || iszero(depth[j]) ? max(depth[i], depth[j]) : min(depth[i], depth[j])
        push!(edges[first + 1], (i, j, cost))
    end
    names = Vector{String}(undef, length(depth))
    for (name, i) in bounds.indexes
        names[i] = name
    end
    return (; edges, names, depth, fixed = findall(iszero, depth))
end

function _weighted_conditioned_bound(bounds, branching, ranks, depth, lower, cutoff, mode, expired)
    free = map(index -> 0 < index < depth, branching.depth)
    unary = [free[i] ? copy(costs) : [zero(eltype(costs))] for (i, costs) in pairs(bounds.unary)]
    edges = similar(bounds.edges, 0)
    for (i, j, cost) in bounds.edges
        expired() && return nothing
        left, right = free[i], free[j]
        if left && right
            push!(edges, (i, j, copy(cost)))
        elseif left
            unary[i] .+= @view cost[:, ranks[j]]
        elseif right
            unary[j] .+= @view cost[ranks[i], :]
        end
    end
    mode === :vac && return _weighted_vac!(unary, edges, lower, cutoff, expired)
    # VAC can move costs across both directions. Restore simple supports if
    # search asks for directional consistency after VAC preprocessing.
    if bounds.lower isa Rational
        for (i, j, cost) in edges
            expired() && return nothing
            _weighted_simple_arc!(cost, unary[i], unary[j])
        end
    end
    return _weighted_close_arcs!(unary, edges, lower, cutoff, mode, expired)
end

function _weighted_pruning_depth(bounds, branching, assignment, varying, cutoff, mode, expired)
    ranks = [bounds.ranks[i][assignment[name]] for (i, name) in pairs(branching.names)]
    lower = bounds.lower + sum(i -> bounds.unary[i][ranks[i]], branching.fixed; init = big(0))
    lower += sum(edge -> edge[3][ranks[edge[1]], ranks[edge[2]]], branching.edges[1]; init = big(0))
    _weighted_bound_reaches(lower, cutoff) && return max(1, length(varying))
    for depth in length(varying):-1:1
        i = bounds.indexes[varying[depth]]
        lower += bounds.unary[i][ranks[i]]
        for (left, right, cost) in branching.edges[depth + 1]
            lower += cost[ranks[left], ranks[right]]
        end
        _weighted_bound_reaches(lower, cutoff) && return depth
        if depth > 1
            conditioned = _weighted_conditioned_bound(bounds, branching, ranks, depth, lower, cutoff, mode, expired)
            !isnothing(conditioned) && _weighted_bound_reaches(conditioned, cutoff) && return depth
        end
    end
    return 0
end

_weighted_bound_reaches(lower::Integer, cutoff) = lower >= cutoff
_weighted_bound_reaches(lower::Rational, cutoff) = ceil(BigInt, lower) >= cutoff

function _valid_valued_assignment(plan, assignment, required = plan.domains)
    all(name -> haskey(plan.domains, name), keys(assignment)) || return false
    for name in plan.names
        domain = plan.domains[name]
        value = get(assignment, name, nothing)
        if isnothing(value)
            (haskey(required, name) || isempty(domain isa Domain ? domain : domain.intervals)) && return false
        else
            _is_xcsp_integer(value) && _solution_domain_contains(domain, value) || return false
        end
    end
    return true
end

"""
    verify_weighted_solution(instance, assignment, cost; max_variables=10000, max_table_entries=100000)

Recompute an integer WCSP assignment's total from the source constraints and
verify the claimed cost, every hard or relaxed constraint, and the exclusive
upper bound. Unused variables with nonempty domains may be omitted or assigned
`nothing`. Use `require_optimality=true` to certify the cost within the
assignment, time, and affine bound projection budgets.
"""
function verify_weighted_solution(instance::Instance, assignment::AbstractDict, cost;
    max_variables::Integer = 10000, max_table_entries::Integer = 100000,
    require_optimality::Bool = false, max_assignments::Integer = 10000, time_limit_sec::Real = 1.0,
    max_bound_pairs::Integer = _DEFAULT_INTEGER_BOUND_PAIRS)
    _validate_valued_search_limits(max_assignments, time_limit_sec)
    _validate_integer_bound_pairs(max_bound_pairs)
    incidence = _integer_incidence(false)
    plan = _prepare_weighted(instance, max_variables, max_table_entries;
        domain_type = _integer_witness_domain_type(instance), incidence)
    _is_xcsp_integer(cost) && _valid_valued_assignment(plan, assignment, incidence.degrees) || return false
    value = _weighted_value(plan, assignment)
    !isnothing(value) && value == cost || return false
    (!require_optimality || cost == plan.lower) && return true
    required = filter(name -> haskey(incidence.degrees, name), plan.names)
    return _prove_weighted_optimum(plan, required, value, max_assignments; max_bound_pairs, time_limit_sec) === :proven
end

function _verify_weighted_result(instance, solution; optimality_budget, max_grammar_work, max_bound_pairs,
    smt_optimality, max_steps, time_limit_sec)
    validate_solution(solution; instance)
    incidence = _integer_incidence(false)
    plan = _prepare_weighted(instance, 10000, _DEFAULT_RELAXED_ENTRIES;
        domain_type = _integer_witness_domain_type(instance), incidence, max_grammar_work)
    assignment = solution_assignment(solution)
    required = filter(name -> haskey(incidence.degrees, name), plan.names)
    for name in required
        haskey(assignment, name) || throw(ArgumentError("solution is missing a required value for $name"))
    end
    cost = _weighted_value(plan, assignment)
    feasible = !isnothing(cost)
    cost_matches = feasible && cost == solution.cost
    optimality = solution.kind === :optimum ? :unverified : :not_claimed
    if solution.kind === :optimum && (smt_optimality || optimality_budget > 0)
        optimality = if !cost_matches
            :invalid_claim
        elseif cost == plan.lower
            :proven  # Every admissible cost term is nonnegative.
        elseif smt_optimality
            _prove_smt_weighted_optimum(plan, cost, max_steps, time_limit_sec)
        else
            _prove_weighted_optimum(plan, required, cost, optimality_budget; max_bound_pairs, time_limit_sec)
        end
    end
    return (; feasible, objective_value = cost, cost_matches, optimality)
end

function _prove_weighted_optimum(plan, required, cost, budget; max_bound_pairs, time_limit_sec)
    started = time_ns()
    check_time = _integer_bound_deadline(started, time_limit_sec)
    declared = Dict(name => plan.domains[name] for name in required)
    domains = try
        check_time()
        _finite_integer_search_domains((; names = required, domains = declared, constraints = plan.hard);
            max_bound_pairs, check_time)
    catch error
        error isa _IntegerBoundLimit || rethrow()
        return :budget_exceeded
    end
    isnothing(domains) && return :unverified
    search = (; names = required, domains)
    result = _search_lower_valued_cost(plan, search, _weighted_value, cost,
        started, min(budget, typemax(Int)), time_limit_sec)
    return _discrete_optimality_status(result, started, time_limit_sec)
end

function _search_lower_valued_cost(plan, search, evaluate, cost, started, max_assignments, time_limit_sec)
    # Keep the original source domains and make the cost cutoff exclusive.
    source = merge(plan, (; upper = cost))
    improves(_, assignment) = evaluate(source, assignment)
    return _solve_valued(nothing, search, improves, (<), started, max_assignments, time_limit_sec;
        satisfaction = true)
end

"""
    solve_weighted(instance; max_assignments=10000, max_variables=10000,
        max_table_entries=100000, time_limit_sec=1.0, seed=0)

Minimize the implicit XCSP3 WCSP cost over finite integer variables. Supported
costs include fixed penalties, integer functions, weighted tables, and the
violation measures for `and`, `slide`, `allDifferent`, `cardinality`,
`regular`, and `permutation`.
Exhaustion certifies optimality or infeasibility. A limit can return a
verified incumbent. Totals reaching a finite upper bound are inadmissible.
`FDAC`, `EDAC` and `VAC` annotations reparameterize bounded unary and binary cost tables to
derive a lower bound. Search annotations also apply this filtering under
branch assignments. The source evaluator still verifies every incumbent.
"""
function solve_weighted(instance::Instance; max_assignments::Integer = 10000, max_variables::Integer = 10000,
    max_table_entries::Integer = 100000, time_limit_sec::Real = 1.0, seed::Integer = 0)
    started = time_ns()
    _validate_valued_search_limits(max_assignments, time_limit_sec)
    advice = _integer_search_advice(instance)
    incidence = _needs_integer_degrees(advice) ? _integer_incidence(_needs_dynamic_degrees(advice)) : nothing
    annotations = try
        search_annotations(instance)
    catch error
        error isa ArgumentError || rethrow()
        nothing
    end
    maintain = isnothing(annotations) || isnothing(annotations.search) ? :none :
        _weighted_arc_mode(annotations.search.consistency)
    preprocess = isnothing(annotations) ? :none : _weighted_arc_mode(annotations.prepro)
    levels = (preprocess, maintain)
    mode = :vac in levels ? :vac : :edac in levels ? :edac : :fdac in levels ? :fdac : :none
    term_scopes = mode === :none ? nothing : Vector{String}[]
    plan = _prepare_weighted(instance, max_variables, max_table_entries; incidence, term_scopes)
    bounds = if !isnothing(term_scopes) && max_assignments > 0 && time_limit_sec > 0
        _weighted_arc_bounds(plan, term_scopes, max_table_entries, started, time_limit_sec, mode)
    end
    return _solve_valued(advice, plan, _weighted_value, (<), started, max_assignments, time_limit_sec;
        seed, incidence, bounds, maintain)
end

function _weighted_arc_mode(consistency)
    consistency == "VAC" && return :vac
    consistency == "EDAC" && return :edac
    consistency == "FDAC" && return :fdac
    return :none
end

function _validate_valued_search_limits(max_assignments, time_limit_sec)
    _is_xcsp_integer(max_assignments) && 0 <= max_assignments <= typemax(Int) ||
        throw(ArgumentError("invalid XCSP3 valued assignment budget"))
    !(time_limit_sec isa Bool) && isfinite(time_limit_sec) && time_limit_sec >= 0 ||
        throw(ArgumentError("invalid time budget"))
    return nothing
end

function _solve_valued(advice, plan, evaluate, better, started, max_assignments, time_limit_sec;
    satisfaction = false, seed = 0, incidence = nothing, bounds = nothing, maintain = :none)
    names, domains, value_orders = _integer_annotated_search_order(advice, plan.names, plan.domains, seed, incidence)
    assignment = Dict{String,DomainInteger}(
        name => _search_first(domains[name], _search_value_order(value_orders, name)) for name in names)
    space = big(1)
    varying = String[]
    for name in names
        count = sum(_domain_cardinality, domains[name])
        space *= count
        count == 1 || push!(varying, name)
    end
    positions = ones(Int, length(varying))
    best = nothing
    best_assignment = nothing
    visited = 0
    status = :assignment_limit
    cutoff = isnothing(bounds) ? nothing : bounds.cutoff
    branching = maintain !== :none && !isnothing(bounds) ? _weighted_branching(bounds, varying) : nothing
    expired() = (time_ns() - started) / 1e9 >= time_limit_sec
    while visited < max_assignments
        if expired()
            status = :time_limit
            break
        end
        if !isnothing(cutoff) && _weighted_bound_reaches(bounds.lower, cutoff)
            status = isnothing(best_assignment) ? :infeasible : :optimal
            break
        end
        if !isnothing(branching) && !isnothing(cutoff)
            skip = _weighted_pruning_depth(bounds, branching, assignment, varying, cutoff, maintain, expired)
            if expired()
                status = :time_limit
                break
            end
            if skip > 0
                if isempty(varying)
                    status = isnothing(best_assignment) ? :infeasible : :optimal
                    break
                end
                for i in 1:(skip - 1)
                    name = varying[i]
                    positions[i] = 1
                    assignment[name] = _search_first(domains[name], _search_value_order(value_orders, name))
                end
                if !_advance_search!(assignment, @view(varying[skip:end]), domains,
                        @view(positions[skip:end]), value_orders)
                    status = isnothing(best_assignment) ? :infeasible : :optimal
                    break
                end
                continue
            end
        end
        visited += 1
        value = try
            evaluate(plan, assignment)
        catch failure
            failure isa KeyError || rethrow()
            throw(ArgumentError("model references absent integer variable $(failure.key)"))
        end
        if !isnothing(value) && (isnothing(best) || better(value, best))
            best = value
            best_assignment = copy(assignment)
            if !isnothing(bounds)
                cutoff = best
                if _weighted_bound_reaches(bounds.lower, best)
                    status = :optimal
                    break
                end
            end
            if satisfaction
                status = :feasible
                break
            end
        end
        if !_advance_search!(assignment, varying, domains, positions, value_orders)
            status = isnothing(best_assignment) ? :infeasible : :optimal
            break
        end
    end
    if !isnothing(best_assignment)
        _valid_valued_assignment(plan, best_assignment) && evaluate(plan, best_assignment) == best ||
            error("invalid internal XCSP3 valued incumbent")
    end
    return (; status, assignment = best_assignment, objective_value = best, visited, search_space = space,
        optimality_proven = status === :optimal, infeasibility_proven = status === :infeasible)
end

@testitem "XCSP3 weighted FDAC preserves costs and filters branches" tags=[:annotations, :weighted] begin
    @test :exact_finite_weighted in coverage_entry(:annotations,
        :weighted_binary_full_directional_arc_consistency).execution_profiles
    using XCSP3
    source = """
        <instance format="XCSP3" type="WCSP"><variables><var id="x">0..1</var><var id="y">0..1</var></variables>
          <constraints lb="2" ub="5">
            <intension type="soft">mul(4,x)</intension><intension type="soft">mul(4,y)</intension>
            <intension type="soft">mul(3,eq(x,y))</intension>
          </constraints><annotations><prepro consistency="FDAC"/></annotations></instance>
        """
    infeasible = parse_instance(source)
    root = solve_weighted(infeasible; max_assignments = 1, time_limit_sec = 60)
    @test root.infeasibility_proven && root.visited == 0
    feasible = parse_instance(replace(source, " ub=\"5\"" => ""))
    optimum = solve_weighted(feasible; max_assignments = 1, time_limit_sec = 60)
    @test optimum.optimality_proven && optimum.visited == 1 && optimum.objective_value == 5
    @test verify_weighted_solution(feasible, optimum.assignment, 5)
    @test solve_weighted(feasible; max_assignments = 1, max_table_entries = 4,
        time_limit_sec = 60).status === :assignment_limit
    @test solve_weighted(feasible; max_assignments = 0, time_limit_sec = 60).status === :assignment_limit

    triangle = """
        <instance format="XCSP3" type="WCSP"><variables>
          <var id="x">0..1</var><var id="y">0..1</var><var id="z">0..1</var></variables>
          <constraints><intension type="soft">if(eq(x,y),1,0)</intension>
            <intension type="soft">if(eq(y,z),1,0)</intension><intension type="soft">if(eq(x,z),1,0)</intension>
          </constraints><annotations><search consistency="FDAC"/></annotations></instance>
        """
    instance = parse_instance(triangle)
    result = solve_weighted(instance; max_assignments = 8, time_limit_sec = 60)
    @test result.optimality_proven && result.objective_value == 1 && result.visited == 2 && result.search_space == 8
    @test verify_weighted_solution(instance, result.assignment, 1)
    plan = XCSP3._prepare_weighted(instance, 3, 100; term_scopes = (scopes = Vector{String}[]))
    model = XCSP3._weighted_arc_bounds(plan, scopes, 100, time_ns(), 60, :fdac)
    for (i, j, costs) in model.edges
        @test all(iszero, minimum(costs; dims = 1))
        @test all(iszero, minimum(costs .+ transpose(model.unary[j]); dims = 2))
    end
    for x in 0:1, y in 0:1, z in 0:1
        indices = (x + 1, y + 1, z + 1)
        value = model.lower + sum(model.unary[i][indices[i]] for i in 1:3) +
            sum(costs[indices[i], indices[j]] for (i, j, costs) in model.edges)
        @test value == XCSP3._weighted_value(plan, Dict("x" => x, "y" => y, "z" => z))
    end
end

@testitem "XCSP3 weighted EDAC projects conflicting existential supports" tags=[:annotations, :weighted] begin
    @test :exact_finite_weighted in coverage_entry(:annotations,
        :weighted_binary_existential_directional_arc_consistency).execution_profiles
    using XCSP3
    source = """
        <instance format="XCSP3" type="WCSP"><variables>
          <var id="x">0..1</var><var id="y">0..1</var><var id="z">0..1</var></variables>
          <constraints><intension type="soft">x</intension><intension type="soft">y</intension>
            <intension type="soft">ne(x,z)</intension><intension type="soft">eq(y,z)</intension>
          </constraints><annotations><prepro consistency="EDAC"/></annotations></instance>
        """
    instance = parse_instance(source)
    scopes = Vector{String}[]
    plan = XCSP3._prepare_weighted(instance, 3, 100; term_scopes = scopes)
    fdac = XCSP3._weighted_arc_bounds(plan, scopes, 100, time_ns(), 60, :fdac)
    edac = XCSP3._weighted_arc_bounds(plan, scopes, 100, time_ns(), 60, :edac)
    @test fdac.lower == 0 && edac.lower == 1
    for (i, j, table) in edac.edges
        @test all(iszero, minimum(table; dims = 1))
        @test all(iszero, minimum(table .+ transpose(edac.unary[j]); dims = 2))
    end
    for variable in eachindex(edac.unary)
        @test any(eachindex(edac.unary[variable])) do value
            iszero(edac.unary[variable][value]) && all(edac.edges) do (i,j,table)
                if i == variable
                    any(iszero, table[value, :] + edac.unary[j])
                elseif j == variable
                    any(iszero, table[:, value] + edac.unary[i])
                else
                    true
                end
            end
        end
    end
    for x in 0:1, y in 0:1, z in 0:1
        indices = (x + 1, y + 1, z + 1)
        reweighted = edac.lower + sum(edac.unary[i][indices[i]] for i in 1:3) +
            sum(table[indices[i], indices[j]] for (i, j, table) in edac.edges)
        @test reweighted == x + y + (x != z) + (y == z)
    end
    for phase in ("prepro", "search")
        phased = replace(source, "<prepro" => "<$phase")
        model = parse_instance(phased)
        answer = solve_weighted(model; max_assignments = 1, time_limit_sec = 60)
        @test answer.optimality_proven && answer.visited == 1 && answer.objective_value == 1
        @test verify_weighted_solution(model, answer.assignment, 1)
        infeasible = parse_instance(replace(phased, "<constraints>" => "<constraints ub=\"1\">"))
        refutation = solve_weighted(infeasible; max_assignments = 1, time_limit_sec = 60)
        @test refutation.infeasibility_proven && refutation.visited == 0
    end
    plain_fdac = parse_instance(replace(source, "EDAC" => "FDAC"))
    @test solve_weighted(plain_fdac; max_assignments = 1, time_limit_sec = 60).status === :assignment_limit

    gated = parse_instance(replace(source,
        "</variables>" => "<var id=\"t\">0..1</var></variables>",
        ">x</intension>" => ">ne(x,t)</intension>", ">y</intension>" => ">ne(y,t)</intension>",
        "<prepro" => "<search"))
    empty!(scopes)
    plan = XCSP3._prepare_weighted(gated, 4, 100; term_scopes = scopes)
    bounds = XCSP3._weighted_arc_bounds(plan, scopes, 100, time_ns(), 60, :edac)
    @test bounds.lower == 0
    branching = XCSP3._weighted_branching(bounds, plan.names)
    ranks = fill(1, 4)
    @test XCSP3._weighted_conditioned_bound(bounds, branching, ranks, 4, bounds.lower, bounds.cutoff,
        :fdac, Returns(false)) == 0
    @test XCSP3._weighted_conditioned_bound(bounds, branching, ranks, 4, bounds.lower, bounds.cutoff,
        :edac, Returns(false)) == 1
    bounded = solve_weighted(gated; max_assignments = 2, time_limit_sec = 60)
    @test bounded.optimality_proven && bounded.visited == 1 && bounded.objective_value == 1
end

@testitem "XCSP3 weighted VAC transfers exact fractional costs" tags=[:annotations, :weighted] begin
    @test :exact_finite_weighted in coverage_entry(:annotations,
        :weighted_binary_virtual_arc_consistency).execution_profiles
    using XCSP3
    source = """
        <instance format="XCSP3" type="WCSP"><variables>
          <var id="x">0..1</var><var id="y">0..1</var><var id="z">0..1</var>
          </variables><constraints><intension type="soft">x</intension>
            <intension type="soft">and(not(x),y)</intension><intension type="soft">and(not(x),not(z))</intension>
            <intension type="soft">and(not(y),z)</intension>
          </constraints><annotations><prepro consistency="VAC"/></annotations></instance>
        """
    instance = parse_instance(source)
    scopes = Vector{String}[]
    plan = XCSP3._prepare_weighted(instance, 3, 100; term_scopes = scopes)
    edac = XCSP3._weighted_arc_bounds(plan, scopes, 100, time_ns(), 60, :edac)
    vac = XCSP3._weighted_arc_bounds(plan, scopes, 100, time_ns(), 60, :vac)
    @test edac.lower == 0 && vac.lower == 1//2
    @test XCSP3._weighted_zero_closure(edac.unary, edac.edges, Returns(false)).wiped > 0
    @test XCSP3._weighted_zero_closure(vac.unary, vac.edges, Returns(false)).wiped == 0
    @test all(costs -> all(>=(0), costs), vac.unary) && all(edge -> all(>=(0), edge[3]), vac.edges)
    for x in 0:1, y in 0:1, z in 0:1
        indices = (x + 1, y + 1, z + 1)
        reweighted = vac.lower + sum(vac.unary[i][indices[i]] for i in 1:3) +
            sum(table[indices[i], indices[j]] for (i, j, table) in vac.edges)
        @test reweighted == x + (x == 0 && y == 1) + (x == 0 && z == 0) + (y == 0 && z == 1)
    end
    for phase in ("prepro", "search")
        phased = replace(source, "<prepro" => "<$phase")
        model = parse_instance(phased)
        answer = solve_weighted(model; max_assignments = 1, time_limit_sec = 60)
        @test answer.optimality_proven && answer.visited == 1 && answer.objective_value == 1
        @test verify_weighted_solution(model, answer.assignment, 1)
        capped = parse_instance(replace(phased, "<constraints>" => "<constraints ub=\"1\">"))
        proof = solve_weighted(capped; max_assignments = 1, time_limit_sec = 60)
        @test proof.infeasibility_proven && proof.visited == 0
    end

    gated = parse_instance(replace(source,
        "</variables>" => "<var id=\"t\">0..1</var></variables>",
        ">x</intension>" => ">and(not(t),x)</intension>", "<prepro" => "<search"))
    empty!(scopes)
    plan = XCSP3._prepare_weighted(gated, 4, 100; term_scopes = scopes)
    bounds = XCSP3._weighted_arc_bounds(plan, scopes, 100, time_ns(), 60, :vac)
    @test bounds.lower == 0
    branching = XCSP3._weighted_branching(bounds, plan.names)
    ranks = fill(1, 4)
    @test XCSP3._weighted_conditioned_bound(bounds, branching, ranks, 4, bounds.lower, bounds.cutoff,
        :edac, Returns(false)) == 0
    @test XCSP3._weighted_conditioned_bound(bounds, branching, ranks, 4, bounds.lower, bounds.cutoff,
        :vac, Returns(false)) == 1//2
    answer = solve_weighted(gated; max_assignments = 16, time_limit_sec = 60)
    @test answer.optimality_proven && answer.objective_value == 0 && answer.assignment["t"] == 1
    @test verify_weighted_solution(gated, answer.assignment, 0)
end

@testitem "XCSP3 valued integer search respects annotation advice and source proofs" tags=[:annotations, :weighted, :fuzzy, :distributed] begin
    using XCSP3
    variables = """<variables><var id="x">0..2</var><var id="y">0..2</var></variables>"""
    advice = """
        <annotations><varHeuristic><static>x y</static></varHeuristic>
          <valHeuristic><static order="2">x y</static></valHeuristic></annotations>
        """
    agents = """<agents varsModel="bijection" ctrsModel="TKC" commModel="scope"/>"""
    weighted = """<constraints ub="4"><intension type="soft">sub(4,add(x,y))</intension></constraints>"""
    fuzzy = """<constraints><intension type="fuzzy">fdiv(add(x,y),4)</intension></constraints>"""
    satisfaction = """<constraints><intension>and(eq(x,2),eq(y,2))</intension></constraints>"""
    expected = Dict("x" => 2, "y" => 2)
    for (framework, body, solve, optimum, profile) in (
            ("WCSP", weighted, solve_weighted, 0, :exact_finite_weighted),
            ("FCSP", fuzzy, solve_fuzzy, 1//1, :exact_finite_fuzzy),
            ("DisWCSP", weighted * agents, solve_distributed, 0, :exact_finite_distributed_simulation),
            ("DisCSP", satisfaction * agents, solve_distributed, nothing, :exact_finite_distributed_simulation))
        @test profile in coverage_entry(:annotations, :static_integer_search_order).execution_profiles
        source = """<instance format="XCSP3" type="$framework">$variables$body$advice</instance>"""
        model = parse_instance(source)
        numeric = parse_instance(replace(source, """<static order="2">x y</static>""" => """<max type="value"/>"""))
        randomized = parse_instance(replace(source, """<static order="2">x y</static>""" => "<random/>"))
        plain = parse_instance(replace(source, advice => ""))
        for instance in (model, numeric, parse_instance(write_instance(model; preserve_structure = false)),
                parse_instance_json(write_instance_json(model)))
            first_answer = solve(instance; max_assignments = 1, time_limit_sec = 60)
            @test first_answer.assignment == expected && first_answer.objective_value == optimum
            @test first_answer.visited == 1 && !first_answer.optimality_proven
            if framework == "FCSP"
                @test verify_fuzzy_solution(instance, first_answer.assignment, optimum)
            elseif framework == "WCSP"
                @test verify_weighted_solution(instance, first_answer.assignment, optimum)
            else
                @test verify_distributed_solution(instance, first_answer.assignment, first_answer.states; cost = optimum)
            end
        end
        first_plain = solve(plain; max_assignments = 1, time_limit_sec = 60)
        @test first_plain.assignment == (framework == "FCSP" ? Dict("x" => 0, "y" => 0) : nothing)
        for instance in (plain, model, numeric, randomized)
            full = solve(instance; seed = 19, max_assignments = 9, time_limit_sec = 60)
            @test full.assignment == expected && full.objective_value == optimum
            @test full.search_space == 9 &&
                (framework == "DisCSP" ? full.status === :feasible : full.optimality_proven && full.visited == 9)
        end
    end
end

@testitem "XCSP3 valued and distributed degree advice uses source cost scopes" tags=[:annotations] begin
    using XCSP3
    variables = """<variables><var id="x">0..1</var><var id="y">0..2</var></variables>"""
    advice = """<annotations><varHeuristic><max type="dom/deg"/></varHeuristic></annotations>"""
    weighted = """
        <constraints ub="4"><intension>eq(add(x,y),1)</intension>
          <intension type="soft">sub(y,y)</intension></constraints>
        """
    fuzzy = """
        <constraints><intension type="fuzzy">if(eq(add(x,y),1),1,0)</intension>
          <intension type="fuzzy">if(eq(y,y),1,0)</intension></constraints>
        """
    agents = """<agents varsModel="bijection" ctrsModel="TKC" commModel="scope"/>"""
    for (framework, body, solve, optimum) in (("WCSP", weighted, solve_weighted, 0),
            ("FCSP", fuzzy, solve_fuzzy, 1//1), ("DisWCSP", weighted * agents, solve_distributed, 0))
        annotated = parse_instance("""<instance format="XCSP3" type="$framework">$variables$body$advice</instance>""")
        prefix = solve(annotated; max_assignments = 2, time_limit_sec = 60)
        @test prefix.assignment == Dict("x" => 0, "y" => 1) && prefix.objective_value == optimum
        @test !prefix.optimality_proven && prefix.visited == 2
        complete = solve(annotated; max_assignments = 6, time_limit_sec = 60)
        @test complete.optimality_proven && complete.visited == 6 && complete.objective_value == optimum
    end
end

@testitem "XCSP3 dynamic degree uses remaining valued and distributed scopes" tags=[:annotations] begin
    using XCSP3
    variables = """<variables><var id="x">0..1</var><var id="y">0..1</var><var id="z">0..1</var></variables>"""
    advice = """<annotations><varHeuristic><static>x</static><max type="ddeg"/></varHeuristic></annotations>"""
    weighted = """
        <constraints ub="4"><intension>le(add(x,y),2)</intension><intension>ge(add(x,y),0)</intension>
          <intension>eq(add(y,z),1)</intension><intension type="soft">abs(z)</intension></constraints>
        """
    fuzzy = """
        <constraints><intension type="fuzzy">if(le(add(x,y),2),1,0)</intension>
          <intension type="fuzzy">if(ge(add(x,y),0),1,0)</intension>
          <intension type="fuzzy">if(eq(add(y,z),1),1,0)</intension>
          <intension type="fuzzy">sub(1,z)</intension></constraints>
        """
    agents = """<agents varsModel="bijection" ctrsModel="TKC" commModel="scope"/>"""
    for (framework, body, solve, optimum) in (("WCSP", weighted, solve_weighted, 0),
            ("FCSP", fuzzy, solve_fuzzy, 1//1), ("DisWCSP", weighted * agents, solve_distributed, 0))
        annotated = parse_instance("""<instance format="XCSP3" type="$framework">$variables$body$advice</instance>""")
        prefix = solve(annotated; max_assignments = 2, time_limit_sec = 60)
        @test prefix.assignment == Dict("x" => 0, "y" => 1, "z" => 0) && prefix.objective_value == optimum
        @test !prefix.optimality_proven && prefix.visited == 2
        complete = solve(annotated; max_assignments = 8, time_limit_sec = 60)
        @test complete.optimality_proven && complete.visited == 8 && complete.objective_value == optimum
    end
end

@testitem "XCSP3 valued and distributed variable heuristics change visited assignments" tags=[:annotations, :weighted, :fuzzy, :distributed] begin
    agents = """<agents varsModel="bijection" ctrsModel="TKC" commModel="scope"/>"""
    function fixture(framework, rule; widths=[1, 2], neutral=String[])
        names = ["x", "y", "z"][1:length(widths)]
        vars = join("<var id=\"$name\">0..$width</var>" for (name, width) in zip(names, widths))
        total = "add($(join(names, ',')))"
        if framework == "FCSP"
            body = """<intension type="fuzzy">fdiv($total,5)</intension>""" *
                join("""<intension type="fuzzy">if($term,1,0)</intension>""" for term in neutral)
        else
            body = """<intension type="soft">sub(5,$total)</intension>""" *
                join("<intension>$term</intension>" for term in neutral)
        end
        advice = "<annotations><varHeuristic>$rule</varHeuristic></annotations>"
        topology = framework == "DisWCSP" ? agents : ""
        return parse_instance("""
            <instance type="$framework"><variables>$vars</variables><constraints>$body</constraints>
              $topology$advice</instance>
            """)
    end
    for (framework, solve) in (("WCSP", solve_weighted), ("FCSP", solve_fuzzy), ("DisWCSP", solve_distributed))
        function second(rule; seed=0, kwargs...)
            source = fixture(framework, rule; kwargs...)
            solution = solve(source; seed, max_assignments=2, time_limit_sec=60)
            @test solution.visited == 2 && !solution.optimality_proven
            expected_cost = framework == "FCSP" ? 1//5 : 4
            @test solution.objective_value == expected_cost
            verified = if framework == "WCSP"
                verify_weighted_solution(source, solution.assignment, expected_cost)
            elseif framework == "FCSP"
                verify_fuzzy_solution(source, solution.assignment, expected_cost)
            else
                verify_distributed_solution(source, solution.assignment, solution.states; cost=expected_cost)
            end
            @test verified
            @test sum(values(solution.assignment)) == 1
            return only(name for (name, value) in solution.assignment if value == 1)
        end
        @test second("""<min type="lexico"/>""") == "y"
        @test second("""<max type="lexico"/>""") == "x"
        @test second("""<min type="dom"/>""") == "y"
        @test second("""<max type="dom"/>""") == "x"
        @test second("""<max type="deg"/>"""; neutral=["ge(x,0)"]) == "y"
        @test second("""<min type="deg"/>"""; neutral=["ge(x,0)"]) == "x"
        @test second("""<min type="deg + lexico"/>""") == "y"
        @test second("""<min type="deg"/>""") == "x"
        scopes = ["le(add(x,y),2)", "ge(add(x,y),0)", "ge(add(y,z),0)"]
        @test second("""<static>x</static><min type="dom/ddeg"/>""";
            widths=[1, 1, 1], neutral=scopes) == "y"
        @test second("""<static>x</static><min type="dom/deg"/>""";
            widths=[1, 1, 1], neutral=scopes) == "z"
        star = ["ge(add(x,y),0)", "ge(add(x,z),0)"]
        @test second("""<min type="dom+ddeg"/>"""; widths=[1, 1, 1], neutral=star) == "y"
        @test second("""<min type="dom"/>"""; widths=[1, 1, 1], neutral=star) == "x"
        random_orders = [second("<random/>"; seed) for seed in 1:8]
        @test Set(random_orders) == Set(["x", "y"])
        @test random_orders == [second("<random/>"; seed) for seed in 1:8]
    end
end

@testitem "XCSP3 weighted finite optimization" tags = [:weighted] begin
    fixture(constraints; variables = """<var id="x">0..2</var><var id="y">0..2</var><var id="z">0..3</var>""",
        bounds = """lb="2" ub="12" """) = parse_instance("""
        <instance format="XCSP3" type="WCSP"><variables>$variables</variables>
        <constraints $bounds>$constraints</constraints></instance>
        """)
    body = """
        <intension>ne(x,y)</intension>
        <intension type="soft" violationCost="3">eq(x,1)</intension>
        <intension type="soft">dist(x,y)</intension>
        <extension type="soft" defaultCost="2"><list>x y</list>
           <tuples cost="0">(1,2)</tuples><tuples cost="1">(1,0)</tuples>
        </extension>
        <extension type="soft" defaultCost="4"><list>y</list><tuples cost="0">1..2</tuples></extension>
        <intension type="soft"><function>dist(x,y)</function><cost>z</cost></intension>
        <intension type="soft" violationCost="7"><function>eq(y,2)</function><cost>(le,1)</cost></intension>
        """
    model = fixture(body)
    for (family, variant) in ((:wcsp, :finite_integer_fixed_and_tabulated_costs),
            (:soft_constraints, :fixed_violation_cost), (:soft_constraints, :integer_cost_function),
            (:soft_constraints, :default_and_tuple_costs))
        @test :exact_finite_weighted in coverage_entry(family, variant).execution_profiles
    end
    expected = Dict("x" => 1, "y" => 2, "z" => 1)
    for source in (model, parse_instance(write_instance(model; preserve_structure = false)),
            parse_instance_json(write_instance_json(model)))
        result = solve_weighted(source; time_limit_sec = 60)
        @test result.status === :optimal && result.optimality_proven
        @test result.assignment == expected && result.objective_value == 3
        @test result.visited == result.search_space == 36
        @test verify_weighted_solution(source, expected, 3)
        @test !verify_weighted_solution(source, expected, 4)
        @test !verify_weighted_solution(source, merge(expected, Dict("z" => 0)), 3)
        @test !verify_weighted_solution(source, merge(Dict{String,Any}(expected), Dict("x" => true)), 3)
    end
    @test solve_weighted(fixture(body; bounds = """lb="2" ub="3" """); time_limit_sec = 60).infeasibility_proven
    @test solve_weighted(fixture(body; bounds = """lb="2" ub="4" """); time_limit_sec = 60).objective_value == 3
    @test_throws ArgumentError solve_weighted(model; max_table_entries = 2)
    @test solve_weighted(model; time_limit_sec = 0).status === :time_limit
    @test_throws ArgumentError solve_weighted(fixture(body; bounds = """ub="0" """))
    @test_throws ArgumentError solve_weighted(fixture("""<intension type="soft">sub(x,3)</intension>"""); time_limit_sec = 60)
    @test_throws ArgumentError solve_weighted(fixture("""<intension type="soft">missing</intension>"""))
    @test_throws ArgumentError solve_weighted(fixture("""
        <extension type="soft" defaultCost="0"><list>x y</list>
        <tuples cost="1">(0,1)</tuples><tuples cost="2">(0,1)</tuples></extension>
        """))
    @test_throws ArgumentError solve_weighted(fixture("""
        <extension type="soft" defaultCost="0"><list>x</list>
        <tuples cost="1">0..2</tuples><tuples cost="1">2</tuples></extension>
        """))

    huge = big(typemax(Int)) + 1
    simple = fixture("""<intension type="soft" violationCost="$huge">eq(x,1)</intension>""";
        variables = """<var id="x">0 1</var>""", bounds = """lb="$huge" ub="+infinity" """)
    limited = solve_weighted(simple; max_assignments = 1, time_limit_sec = 60)
    @test limited.status === :assignment_limit && !limited.optimality_proven && !limited.infeasibility_proven
    @test limited.objective_value == 2huge && verify_weighted_solution(simple, limited.assignment, 2huge)
    @test solve_weighted(simple; time_limit_sec = 60).objective_value == huge
end

@testitem "XCSP3 constructs finite weighted penalties and tabulated costs" tags=[:weighted, :generation] begin
    using XCSP3: IntegerVariable

    leaf(tag, text; attrs=Dict{String,String}()) = CoreElement(tag, attrs, text, CoreElement[])
    penalty_attrs = Dict("type" => "soft", "violationCost" => "3")
    penalty = CoreConstraint(nothing, :intension,
        (; element=leaf("intension", "eq(x,1)"; attrs=penalty_attrs)), penalty_attrs)
    function tabulated(cost)
        attributes = Dict("type" => "soft", "defaultCost" => "4")
        node = CoreElement("extension", attributes, "",
            [leaf("list", "x y"), leaf("tuples", "(1,0)"; attrs=Dict("cost" => cost))])
        return CoreConstraint(nothing, :extension, (; element=node), attributes)
    end
    authored(cost) = Instance(; type="WCSP", variables=[IntegerVariable(name, [0, 1]) for name in ("x", "y")],
        constraints=[penalty, tabulated(cost)])
    original = authored("2")
    xml = write_instance(original; preserve_structure=false)
    @test occursin("<intension type=\"soft\" violationCost=\"3\">eq(x,1)</intension>", xml)
    @test occursin("<extension defaultCost=\"4\" type=\"soft\"><list>x y</list><tuples cost=\"2\">(1,0)</tuples></extension>", xml)
    expected = Dict("x" => 1, "y" => 0)
    for model in (original, parse_instance(xml), parse_instance_json(write_instance_json(original)))
        result = solve_weighted(model; time_limit_sec=60)
        @test result.optimality_proven && result.assignment == expected && result.objective_value == 2
        @test verify_weighted_solution(model, expected, 2)
        @test verify_weighted_solution(model, Dict("x" => 0, "y" => 1), 7)
        @test !verify_weighted_solution(model, expected, 3)
    end
    @test_throws ArgumentError solve_weighted(authored("-1"); time_limit_sec=60)
end

@testitem "XCSP3 constructs soft constraints with explicit costs from Julia declarations" tags=[:full, :generation] begin
    import XCSP3: IntegerVariable

    leaf(tag, text; attributes=Dict{String,String}()) = CoreElement(tag, attributes, text, CoreElement[])
    variables = [IntegerVariable(name, [(0, 3)]) for name in ("x", "y", "c")]
    function authored(kind, attributes, children)
        element = CoreElement(string(kind), attributes, "", collect(children))
        constraint = CoreConstraint(nothing, kind, (; element), attributes)
        return Instance(; type = "CSP", variables, constraints = [constraint])
    end
    function prepare(model)
        layouts = XCSP3._solution_array_layouts(model)
        domains = Dict(variable.id => variable.domain for variable in model.variables)
        return XCSP3._prepare_relaxed_integer_constraint(only(model.constraints), layouts, domains, Ref(32))
    end

    fixed = Dict("type" => "soft", "violationCost" => "3")
    formula = Dict("type" => "soft")
    table = Dict("type" => "soft", "defaultCost" => "3")
    binary_row = leaf("tuples", "(0,1)"; attributes=Dict("cost" => "1"))
    list = leaf("list", "x y")
    cases = (
        (:intension, fixed, (leaf("function", "eq(x,0)"), leaf("cost", "(le,1)")),
            merge(fixed, Dict("violationCost" => "-1")), (leaf("function", "eq(x,0)"), leaf("cost", "(le,1)")),
            XCSP3._WeightedPenalty, ["x"], (operator = :le, target = 1), "<cost>(le,1)</cost>"),
        (:intension, formula, (leaf("function", "dist(x,y)"), leaf("cost", "c")),
            formula, (leaf("function", "dist(x,y)"), leaf("cost", "missing")),
            XCSP3._WeightedIntension, ["c", "x", "y"], (operator = :eq, target = "c"), "<cost>c</cost>"),
        (:extension, table, (list, binary_row, leaf("cost", "c")),
            table, (list, leaf("tuples", "(0,1,2)"; attributes=Dict("cost" => "1")), leaf("cost", "c")),
            XCSP3._ValuedTuples, ["c", "x", "y"], (operator = :eq, target = "c"), "<tuples cost=\"1\">(0,1)</tuples>"),
    )
    witness = Dict("x" => 0, "y" => 1, "c" => 1)
    for (kind, attributes, children, bad_attributes, malformed, evaluator, scope, condition, fragment) in cases
        authored_model = authored(kind, attributes, children)
        xml = write_instance(authored_model; preserve_structure=false)
        @test occursin(fragment, xml)
        replay = parse_instance(xml)
        for model in (authored_model, replay)
            prepared = prepare(model)
            @test prepared.term.evaluate isa evaluator
            @test prepared.scope == scope && prepared.term.condition == condition
        end
        @test verify_integer_assignment(replay, witness)
        @test !verify_integer_assignment(replay, merge(witness, Dict("x" => 1)))
        invalid = authored(kind, bad_attributes, malformed)
        invalid_xml = write_instance(invalid; preserve_structure=false)
        @test_throws ArgumentError prepare(parse_instance(invalid_xml))
    end
end

@testitem "XCSP3 constructs reified and nested explicit cost predicates" tags=[:full, :generation] begin
    import XCSP3: IntegerVariable

    leaf(tag, text) = CoreElement(tag, Dict{String,String}(), text, CoreElement[])
    function soft_constraint(kind, attributes, children)
        tag = kind === :all_different ? "allDifferent" : "and"
        element = CoreElement(tag, attributes, "", children)
        return CoreConstraint(nothing, kind, (; element), attributes)
    end
    function measured(marker="reifiedBy"; cost="z")
        attributes = Dict("type" => "soft", "violationMeasure" => "var", marker => "b")
        return soft_constraint(:all_different, attributes, [leaf("list", "x y"), leaf("cost", cost)])
    end
    function authored(constraint; controller=[(0, 1)])
        variables = [IntegerVariable("x", [1]), IntegerVariable("y", [1]), IntegerVariable("b", controller),
            IntegerVariable("z", [(0, 1)]), IntegerVariable("w", [(0, 2)])]
        return Instance(; type = "CSP", variables, constraints = [constraint])
    end
    read_back(model) = parse_instance(write_instance(model; preserve_structure=false))
    prepare(model) = only(XCSP3._prepare_integer_search(model, 5).constraints)
    witness = Dict("x" => 1, "y" => 1, "b" => 0, "z" => 0, "w" => 1)

    for (marker, accepted) in (("reifiedBy", false), ("hreifiedFrom", true), ("hreifiedTo", false))
        xml = write_instance(authored(measured(marker)); preserve_structure=false)
        @test occursin("$marker=\"b\"", xml) && occursin("<cost>z</cost>", xml)
        replay = parse_instance(xml)
        reified = prepare(replay)
        @test reified isa XCSP3._ReifiedConstraint && reified.variable == "b" && reified.kind === Symbol(marker)
        @test reified.body.term.condition == (operator = :eq, target = "z")
        @test verify_integer_assignment(replay, witness)
        @test verify_integer_assignment(replay, merge(witness, Dict("z" => 1))) == accepted
    end
    @test_throws ArgumentError prepare(read_back(authored(measured(); controller=[(0, 2)])))
    @test_throws ArgumentError prepare(read_back(authored(measured(; cost="missing"))))

    negation(inner) = CoreConstraint(nothing, :not, (children = [inner],))
    disjunction(inner) = CoreConstraint(nothing, :or,
        (children = [inner, CoreConstraint(IntensionConstraint("", "ne(x,y)"))],))
    nested = read_back(authored(negation(disjunction(measured()))))
    prepared = prepare(nested)
    @test prepared.semantic === :not
    inner = first(only(prepared.arguments.children).arguments.children)
    @test inner isa XCSP3._ReifiedConstraint && inner.body.term.condition.target == "z"
    @test !verify_integer_assignment(nested, witness)
    @test verify_integer_assignment(nested, merge(witness, Dict("z" => 1)))
    @test_throws ArgumentError prepare(read_back(authored(negation(disjunction(measured(; cost="missing"))))))
    @test_throws ArgumentError write_instance(authored(
        CoreConstraint(nothing, :not, (children = [measured(), measured()],))))

    outer = soft_constraint(:and, Dict("type" => "soft"), [measured().arguments.element,
        leaf("intension", "ne(x,y)"), leaf("cost", "w")])
    conjunction = read_back(authored(outer))
    @test prepare(conjunction).term.condition == (operator = :eq, target = "w")
    @test verify_integer_assignment(conjunction, witness)
    @test !verify_integer_assignment(conjunction, merge(witness, Dict("w" => 2)))
end

@testitem "XCSP3 weighted global measures and relaxed extension" tags = [:weighted] begin
    xml = """
        <instance format="XCSP3" type="WCSP">
          <variables><array id="v" size="[3]" startIndex="1">0..1</array><var id="z">0..3</var></variables>
          <constraints lb="1">
            <group><intension type="soft" violationCost="2">eq(%0,0)</intension>
                 <args>v[1]</args><args>v[3]</args></group>
            <allDifferent type="soft" violationMeasure="dec"><list>v[]</list></allDifferent>
            <slide type="soft" circular="true"><list>v[]</list><intension>ne(%0,%1)</intension></slide>
            <and type="soft"><intension>eq(v[1],0)</intension><intension>eq(v[3],0)</intension></and>
            <extension type="soft" defaultCost="3"><list>v[1] v[2]</list>
               <tuples cost="2">(0,1)</tuples><cost>z</cost></extension>
            <intension>le(z,2)</intension>
          </constraints>
        </instance>
        """
    model = parse_instance(xml)
    best = Dict("v[1]" => 0, "v[2]" => 1, "v[3]" => 0, "z" => 2)
    result = solve_weighted(model; time_limit_sec = 60)
    @test result.optimality_proven && result.objective_value == 3
    @test result.assignment == best && verify_weighted_solution(model, best, 3)
    @test !verify_weighted_solution(model, merge(best, Dict("z" => 3)), 3)
    @test !verify_weighted_solution(model, merge(best, Dict("v[2]" => 0, "z" => 3)), 7)
    @test :exact_finite_weighted in coverage_entry(:soft_constraints, :slide_violations).execution_profiles
end

@testitem "XCSP3 constructs native finite violation measures" tags=[:weighted, :generation] begin
    using XCSP3: AbstractVariable, IntegerVariable

    leaf(tag, text; attrs=Dict{String,String}()) = CoreElement(tag, attrs, text, CoreElement[])
    node(tag, children...; attrs=Dict{String,String}()) = CoreElement(tag, attrs, "", collect(children))
    function soft(semantic, tag, children...; attrs=Dict{String,String}())
        attributes = merge(attrs, Dict("type" => "soft"))
        element = node(tag, children...; attrs=attributes)
        return CoreConstraint(nothing, semantic, (; element), attributes)
    end
    function assigned(names, values)
        return [IntegerVariable(name, [value]) for (name, value) in zip(names, values)]
    end
    names = ["a", "b", "c"]
    values = [0, 0, 2]
    list = leaf("list", "a b c")
    measure(kind) = Dict("violationMeasure" => kind)
    automaton = (leaf("transitions", "(q0,1,q1)(q1,2,q2)(q2,3,q3)"), leaf("start", "q0"), leaf("final", "q3"))
    cases = (
        (soft(:intension, "intension", leaf("function", "dist(a,c)")), names, values, 2,
            "<function>dist(a,c)</function>"),
        (soft(:all_different, "allDifferent", leaf("list", "a a b"); attrs=measure("var")), names, values, 2,
            "violationMeasure=\"var\"><list>a a b</list>"),
        (soft(:all_different, "allDifferent", leaf("list", "a a b"); attrs=measure("dec")), names, values, 3,
            "violationMeasure=\"dec\"><list>a a b</list>"),
        (soft(:cardinality, "cardinality", list, leaf("values", "0 1"; attrs=Dict("closed" => "true")),
            leaf("occurs", "1..1 1..2"); attrs=measure("var")), names, values, 2,
            "violationMeasure=\"var\"><list>a b c</list><values closed=\"true\">0 1</values>"),
        (soft(:cardinality, "cardinality", list, leaf("values", "0 1"; attrs=Dict("closed" => "true")),
            leaf("occurs", "1..1 1..2"); attrs=measure("val")), names, values, 3,
            "violationMeasure=\"val\"><list>a b c</list><values closed=\"true\">0 1</values>"),
        (soft(:permutation, "permutation", list, leaf("list", "a d d"); attrs=measure("var")),
            [names; "d"], [values; 1], 2, "<list>a b c</list><list>a d d</list>"),
        (soft(:regular, "regular", list, automaton...; attrs=measure("var")), names, [2, 3, 1], 3,
            "violationMeasure=\"var\"><list>a b c</list><transitions>"),
        (soft(:regular, "regular", list, automaton...; attrs=measure("edit")), names, [2, 3, 1], 2,
            "violationMeasure=\"edit\"><list>a b c</list><transitions>"),
        (soft(:and, "and", leaf("intension", "eq(a,1)"), leaf("intension", "eq(c,2)")), names, values, 1,
            "<and type=\"soft\"><intension>eq(a,1)</intension><intension>eq(c,2)</intension>"),
        (soft(:slide, "slide", list, leaf("intension", "gt(%0,%1)"); attrs=Dict("circular" => "true")),
            names, values, 2, "<slide circular=\"true\" type=\"soft\"><list>a b c</list>"),
    )
    for (constraint, scope, assigned_values, expected, fragment) in cases
        model = Instance(; type="WCSP", variables=assigned(scope, assigned_values), constraints=[constraint])
        xml = write_instance(model; preserve_structure=false)
        @test occursin(fragment, xml)
        assignment = Dict(zip(scope, assigned_values))
        for replay in (model, parse_instance(xml), parse_instance_json(write_instance_json(model)))
            result = solve_weighted(replay; time_limit_sec=60)
            @test result.optimality_proven && result.objective_value == expected
            @test verify_weighted_solution(replay, assignment, expected)
            @test !verify_weighted_solution(replay, assignment, expected + 1)
        end
    end
    malformed = soft(:regular, "regular", list, automaton[1:2]...; attrs=measure("var"))
    @test_throws ArgumentError solve_weighted(Instance(; type="WCSP", variables=assigned(names, values),
        constraints=[malformed]); time_limit_sec=60)

    slide_names = [names; "d"]
    slide_list = leaf("list", join(slide_names, ' '))
    slide_variables = assigned(slide_names, [0, 0, 2, 2])
    windows = (
        (leaf("intension", "ne(%0,%1)"), "false", 2, "<intension>ne(%0,%1)</intension>"),
        (leaf("intension", "gt(dist(%0,%1),1)"), "true", 2, "<intension>gt(dist(%0,%1),1)</intension>"),
        (node("sum", leaf("list", "%0 %1 %2"), leaf("condition", "(in,1..2)")), "false", 1,
            "<sum><list>%0 %1 %2</list><condition>(in,1..2)</condition></sum>"),
    )
    for (template, circular, expected, fragment) in windows
        function authored(target)
            slide = soft(:slide, "slide", slide_list, template, leaf("cost", target);
                attrs=Dict("circular" => circular))
            return Instance(; type="CSP", variables=[slide_variables; IntegerVariable("cost", [(0, 4)])],
                constraints=[slide])
        end
        model = authored("cost")
        xml = write_instance(model; preserve_structure=false)
        @test occursin(fragment, xml) && occursin("<cost>cost</cost>", xml)
        witness = Dict(zip([slide_names; "cost"], [0, 0, 2, 2, expected]))
        for replay in (model, parse_instance(xml), parse_instance_json(write_instance_json(model)))
            @test solve_integer(replay; time_limit_sec=60).assignment == witness
            @test verify_integer_assignment(replay, witness)
            @test !verify_integer_assignment(replay, merge(witness, Dict("cost" => expected + 1)))
        end
        @test_throws ArgumentError solve_integer(authored("missing"); time_limit_sec=60)
    end
end

@testitem "XCSP3 unary valued intervals over unbounded integer domains" tags=[:solution, :weighted] begin
    using XCSP3
    import XCSP3: AbstractVariable, IntegerVariable

    leaf(tag, text; attributes=Dict{String,String}()) = CoreElement(tag, attributes, text, CoreElement[])
    function authored(negative_end)
        variable = GenericVariable("x", :integer,
            leaf("var", "-infinity..+infinity"; attributes=Dict("id" => "x")))
        attributes = Dict("type" => "soft", "defaultCost" => "7")
        element = CoreElement("extension", attributes, "", [
            leaf("list", "x"),
            leaf("tuples", "-infinity..$negative_end"; attributes=Dict("cost" => "2")),
            leaf("tuples", "5..+infinity"; attributes=Dict("cost" => "4")),
            leaf("cost", "cost"),
        ])
        constraint = CoreConstraint(nothing, :extension, (; element), attributes)
        return Instance(; type = "CSP",
            variables = AbstractVariable[variable, IntegerVariable("cost", [2, 4, 7])],
            constraints = [constraint])
    end
    function prepare(model)
        layouts = XCSP3._solution_array_layouts(model)
        domain_type = XCSP3._integer_witness_domain_type(model)
        _, domains = XCSP3._integer_model_domains(domain_type, model, layouts, 2)
        return XCSP3._prepare_relaxed_integer_constraint(only(model.constraints), layouts, domains, Ref(2))
    end

    generated_xml = write_instance(authored(-3); preserve_structure=false)
    @test occursin("<tuples cost=\"2\">-infinity..-3</tuples>", generated_xml)
    @test occursin("<tuples cost=\"4\">5..+infinity</tuples>", generated_xml)
    generated = parse_instance(generated_xml)
    prepared = prepare(generated)
    @test prepared.term.evaluate isa XCSP3._ValuedUnary
    @test prepared.term.evaluate.intervals == [(nothing, -3, 2, 1), (5, nothing, 4, 2)]
    @test prepared.term.evaluate.fallback == 7
    @test prepared.term.condition == (operator = :eq, target = "cost")
    @test_throws ArgumentError prepare(parse_instance(write_instance(authored(5); preserve_structure=false)))

    huge = big(typemax(Int)) + 1
    xml = """
        <instance format="XCSP3" type="CSP">
          <variables><var id="x">-infinity..+infinity</var><var id="cost">2 4 7</var></variables>
          <constraints><extension type="soft" defaultCost="7"><list>x</list>
            <tuples cost="2">-infinity..-3</tuples>
            <tuples cost="4">5..+infinity</tuples><cost>cost</cost>
          </extension></constraints>
        </instance>
        """
    source = parse_instance(xml)
    for model in (source, parse_instance(write_instance(source; preserve_structure = false)),
            parse_instance_json(write_instance_json(source)), generated)
        for (value, cost, valid) in ((-huge, 2, true), (-3, 2, true), (-2, 7, true),
            (4, 7, true), (5, 4, true), (huge, 4, true), (huge, 7, false))
            solution = IntegerSolution(:solution, ["x", "cost"], [value, cost])
            @test verify_solution(model, solution).feasible == valid
            @test verify_integer_assignment(model, solution_assignment(solution)) == valid
        end
    end
    no_negative = parse_instance(replace(xml, "<tuples cost=\"2\">-infinity..-3</tuples>" => ""))
    @test verify_integer_assignment(no_negative, Dict("x" => -huge, "cost" => 7))
    overlap = parse_instance(replace(xml, "-infinity..-3" => "-infinity..5"))
    @test_throws ArgumentError verify_integer_assignment(overlap, Dict("x" => 5, "cost" => 4))
    weighted_xml = replace(xml, "type=\"CSP\"" => "type=\"WCSP\"",
        "<var id=\"cost\">2 4 7</var>" => "", "<cost>cost</cost>" => "")
    weighted = parse_instance(weighted_xml)
    @test verify_weighted_solution(weighted, Dict("x" => -huge), 2)
    @test verify_weighted_solution(weighted, Dict("x" => huge), 4)
    @test verify_weighted_solution(weighted, Dict("x" => 0), 7)
    @test !verify_weighted_solution(weighted, Dict("x" => huge), 7)
    bounded_cost = parse_instance(replace(weighted_xml, "<constraints>" => "<constraints ub=\"7\">"))
    @test verify_weighted_solution(bounded_cost, Dict("x" => huge), 4)
    @test !verify_weighted_solution(bounded_cost, Dict("x" => 0), 7)
    @test_throws ArgumentError verify_weighted_solution(weighted, Dict("x" => huge), 4;
        max_table_entries = 1)
    @test_throws ArgumentError solve_weighted(weighted)
end

@testitem "XCSP3 weighted XML results verify source costs and optimum claims" tags=[:solution, :weighted] begin
    using XCSP3
    offset = big(typemax(Int)) + 20
    xml = """
        <instance format="XCSP3" type="WCSP">
          <variables><array id="a" size="[2]" startIndex="3">0..3</array>
            <var id="unused">-infinity..+infinity</var></variables>
          <constraints lb="$offset" ub="$(offset + 10)">
            <intension>ge(a[3],1)</intension>
            <intension type="soft">add(a[3],1)</intension>
            <extension type="soft" defaultCost="8"><list>a[4]</list>
              <tuples cost="1">1</tuples>
            </extension>
          </constraints>
        </instance>
        """
    source = parse_instance(xml)
    result(cost, values; kind = "optimum", names = "a[] unused") = """
        <instantiation type="$kind" $(isnothing(cost) ? "" : "cost=\"$cost\"")>
          <list>$names</list><values>$values</values>
        </instantiation>
        """
    for model in (source, parse_instance(write_instance(source; preserve_structure = false)),
            parse_instance_json(write_instance_json(source)))
        candidate = parse_solution(result(offset + 3, "1 1 *"); instance = model)
        @test parse_solution(write_solution(candidate); instance = model) == candidate
        @test verify_solution(model, candidate) ==
            (; feasible = true, objective_value = offset + 3, cost_matches = true, optimality = :unverified)
        @test verify_solution(model, candidate; optimality_budget = 1).optimality === :budget_exceeded
        @test verify_solution(model, candidate; optimality_budget = 16, time_limit_sec = 0) ==
            (; feasible = true, objective_value = offset + 3, cost_matches = true, optimality = :budget_exceeded)
        @test verify_solution(model, candidate; optimality_budget = 16).optimality === :proven
        omitted = parse_solution(result(offset + 3, "1x2"; names = "a[]"); instance = model)
        @test verify_solution(model, omitted; optimality_budget = 16).optimality === :proven
        projected = solution_assignment(omitted)
        @test verify_weighted_solution(model, projected, offset + 3; require_optimality = true,
            max_assignments = 16, time_limit_sec = 60)
        @test verify_weighted_solution(model, merge(projected, Dict("unused" => nothing)), offset + 3)
        @test !verify_weighted_solution(model, merge(projected, Dict("unknown" => nothing)), offset + 3)
        @test !verify_weighted_solution(model, Dict(first(projected)), offset + 3)
        @test !verify_weighted_solution(model, projected, offset + 3; require_optimality = true, max_assignments = 1)
        concrete = parse_solution(result(offset + 3, "1 1 $offset"); instance = model)
        @test verify_solution(model, concrete).cost_matches
        for (names, values) in ((["a[3]", "a[4]", "unused"], [1, 1, offset]),
                (["a[3]", "a[4]"], [1, 1]))
            generated = IntegerSolution(:optimum, names, values; cost=offset+3)
            @test validate_solution(generated; instance=model)
            @test parse_solution(write_solution(generated); instance=model) == generated
            @test verify_solution(model, generated; optimality_budget=16).optimality === :proven
        end
        higher = parse_solution(result(offset + 4, "2 1 *"); instance = model)
        @test verify_solution(model, higher; optimality_budget = 16).optimality === :refuted
        @test verify_weighted_solution(model, solution_assignment(higher), offset + 4)
        @test !verify_weighted_solution(model, solution_assignment(higher), offset + 4;
            require_optimality = true, max_assignments = 16, time_limit_sec = 60)
        wrong = parse_solution(result(offset + 4, "1 1 *"); instance = model)
        @test verify_solution(model, wrong; optimality_budget = 16) ==
            (; feasible = true, objective_value = offset + 3, cost_matches = false, optimality = :invalid_claim)
        for values in ("0 1 *", "1 0 *")  # Hard violation and equality with the exclusive cap.
            invalid = parse_solution(result(offset + 10, values); instance = model)
            @test verify_solution(model, invalid; optimality_budget = 16) ==
                (; feasible = false, objective_value = nothing, cost_matches = false, optimality = :invalid_claim)
        end
        for values in ("* 1 *", "1 * *")
            incomplete = parse_solution(result(offset + 3, values); instance = model)
            @test_throws ArgumentError verify_solution(model, incomplete)
        end
        ordinary = parse_solution(result(offset + 3, "1 1 *"; kind = "solution"); instance = model)
        @test verify_solution(model, ordinary; optimality_budget = 16).optimality === :not_claimed
        @test_throws ArgumentError parse_solution(result(nothing, "1 1 *"; kind = "solution"); instance = model)
        @test_throws ArgumentError parse_solution(result(offset + 3, "1 4 *"); instance = model)
    end

    unbounded_source = """
        <instance format="XCSP3" type="WCSP"><variables><var id="x">0..+infinity</var></variables>
          <constraints lb="5"><intension>le(x,3)</intension><intension type="soft">add(x,1)</intension>
          </constraints>
        </instance>
        """
    bounded = parse_instance(unbounded_source)
    unbounded = parse_instance(replace(unbounded_source, "<intension>le(x,3)</intension>" => ""))
    candidate = parse_solution(result(6, "0"; names = "x"); instance = bounded)
    @test verify_solution(bounded, candidate; optimality_budget = 4).optimality === :proven
    @test verify_weighted_solution(bounded, Dict("x" => 0), 6;
        require_optimality = true, max_assignments = 4, time_limit_sec = 60)
    @test !verify_weighted_solution(unbounded, Dict("x" => 0), 6;
        require_optimality = true, max_assignments = 4, time_limit_sec = 60)
    @test verify_solution(bounded, candidate; optimality_budget = 4, time_limit_sec = 0).optimality === :budget_exceeded
    @test verify_solution(unbounded, candidate; optimality_budget = 4).optimality === :unverified
    lower_bound = parse_instance(replace(unbounded_source, "<intension>le(x,3)</intension>" => "",
        "add(x,1)" => "x"))
    candidate = parse_solution(result(5, "0"; names = "x"); instance = lower_bound)
    @test verify_solution(lower_bound, candidate; optimality_budget = 1).optimality === :proven
    @test verify_solution(lower_bound, candidate; optimality_budget = 1, time_limit_sec = 0).optimality === :proven
end

@testitem "XCSP3 SMT checks weighted XML optima over infinite domains" tags=[:solution, :weighted, :integer_smt] begin
    using XCSP3
    n = big(10)^25
    xml = """
        <instance format="XCSP3" type="WCSP">
          <variables><var id="x">$n..+infinity</var><var id="unused">-infinity..+infinity</var></variables>
          <constraints lb="$n" ub="$(n+20)">
            <intension>ne(x,$n)</intension>
            <intension type="soft">sub(x,$n)</intension>
            <extension type="soft" defaultCost="1"><list>x</list>
              <tuples cost="3">$(n+1)</tuples>
            </extension>
          </constraints>
        </instance>
        """
    model = parse_instance(xml)
    report(value, cost; kind = "optimum") = """
        <instantiation type="$kind" cost="$cost">
          <list>x unused</list><values>$value *</values>
        </instantiation>
        """
    optimum = parse_solution(report(n+2, n+3); instance = model)
    @test verify_solution(model, optimum; optimality_budget = 20, time_limit_sec = 60).optimality === :unverified
    @test verify_solution(model, optimum; smt_optimality = true, max_steps = 0).optimality === :budget_exceeded
    @test verify_solution(model, optimum; smt_optimality = true, time_limit_sec = 0).optimality === :budget_exceeded
    @test_throws ArgumentError verify_solution(model, optimum; smt_optimality = true, max_steps = -1)
    @test_throws ArgumentError verify_solution(model, optimum; smt_optimality = true, time_limit_sec = Inf)
    mismatch = parse_solution(report(n+2, n+4); instance = model)
    @test verify_solution(model, mismatch; smt_optimality = true).optimality === :invalid_claim
    invalid = parse_solution(report(n, n+1); instance = model)
    @test verify_solution(model, invalid; smt_optimality = true).optimality === :invalid_claim
    ordinary = parse_solution(report(n+2, n+3; kind = "solution"); instance = model)
    @test verify_solution(model, ordinary; smt_optimality = true).optimality === :not_claimed
    if isnothing(Base.get_extension(XCSP3, :XCSP3Z3Ext))
        @test_throws ArgumentError verify_solution(model, optimum; smt_optimality = true, time_limit_sec = 60)
    else
        import z3_jll
        for instance in (model, parse_instance(write_instance(model; preserve_structure = false)),
                parse_instance_json(write_instance_json(model)))
            roundtrip = parse_solution(write_solution(optimum); instance)
            @test verify_solution(instance, roundtrip; smt_optimality = true, time_limit_sec = 60) ==
                (; feasible = true, objective_value = n+3, cost_matches = true, optimality = :proven)
            worse = parse_solution(report(n+1, n+4); instance)
            @test verify_solution(instance, worse; smt_optimality = true, time_limit_sec = 60) ==
                (; feasible = true, objective_value = n+4, cost_matches = true, optimality = :refuted)
        end
    end
end

@testitem "XCSP3 valued unary lowers accept open bounds over unbounded domains" tags=[:solution, :weighted] begin
    using XCSP3

    interval(lo, hi) = Tuple{XCSP3._IntegerEndpoint,XCSP3._IntegerEndpoint}[(lo, hi)]
    domain = XCSP3._UnboundedSolutionDomain([interval(nothing, big(-3)); interval(big(5), nothing)])
    groups = Tuple{String,BigInt}[("-infinity..-3", big(2)), ("5..+infinity", big(4))]
    table = XCSP3._valued_unary("x", groups, big(7), domain, Ref(100))
    @test table isa XCSP3._ValuedUnary
    @test table.intervals == [(nothing, big(-3), big(2), 1), (big(5), nothing, big(4), 2)]
    @test table.fallback == big(7)
    for (value, cost) in ((big(-10), big(2)), (big(-3), big(2)), (big(0), big(7)),
        (big(4), big(7)), (big(5), big(4)), (big(100), big(4)))
        @test table.evaluate(Dict("x" => value)) == cost
    end
    all_open = XCSP3._valued_unary("x", Tuple{String,BigInt}[("-infinity..+infinity", big(3))], big(7),
        XCSP3._UnboundedSolutionDomain(interval(nothing, nothing)), Ref(100))
    @test all_open.evaluate(Dict("x" => big(-100))) == big(3)
    @test all_open.evaluate(Dict("x" => big(100))) == big(3)
end
