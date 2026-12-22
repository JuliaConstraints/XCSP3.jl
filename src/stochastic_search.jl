const _StochasticDistribution = Vector{Tuple{DomainInteger,DomainInteger,_RealNumber}}

struct _StochasticStage
    random::Bool
    names::Vector{String}
end

const _StochasticValue = Union{DomainInteger,String}

"""A policy node whose branches can contain symbolic observations."""
struct SymbolicStochasticNode
    choices::Vector{Vector{_StochasticValue}}
    children::Vector{SymbolicStochasticNode}
end

SymbolicStochasticNode() = SymbolicStochasticNode(Vector{_StochasticValue}[], SymbolicStochasticNode[])

"""An observation-contingent finite policy and its exact source probabilities."""
struct StochasticPolicy
    root::Union{QuantifiedNode,SymbolicStochasticNode}
    probabilities::Vector{_RealNumber}
    objective_value::Union{Nothing,_RealNumber}
end

function _stochastic_probability(text)
    value = _exact_real(text)
    0 <= value <= 1 || throw(ArgumentError("XCSP3 probabilities and thresholds must be in [0,1]"))
    return value
end

function _stochastic_distribution(text)
    entries = _StochasticDistribution()
    mass = zero(_RealNumber)
    for token in split(text)
        parts = split(token, ':')
        length(parts) == 2 || throw(ArgumentError("expected an XCSP3 value:probability pair"))
        raw, probability = parts
        value = _open_integer_interval(raw)
        lower, upper = isnothing(value) ? (_parse_integer_literal(raw), _parse_integer_literal(raw)) : value
        !isnothing(lower) && !isnothing(upper) && lower <= upper ||
            throw(ArgumentError("XCSP3 stochastic distributions require finite ordered intervals"))
        lower = lower::DomainInteger
        upper = upper::DomainInteger
        isempty(entries) || entries[end][2] < lower ||
            throw(ArgumentError("XCSP3 stochastic distribution entries must be ordered and disjoint"))
        weight = _stochastic_probability(probability)
        mass += (big(upper) - lower + 1) * weight
        push!(entries, (lower, upper, weight))
    end
    mass == 1 || throw(ArgumentError("XCSP3 stochastic probability mass must sum to one"))
    return entries
end

_stochastic_support(entries) = DomainValue[(lower, upper) for (lower, upper, _) in entries]

function _stochastic_symbolic_distribution(text)
    labels = String[]
    entries = _StochasticDistribution()
    seen = Set{String}()
    mass = zero(_RealNumber)
    for token in split(text)
        parts = split(token, ':')
        length(parts) == 2 || throw(ArgumentError("expected an XCSP3 symbol:probability pair"))
        raw, probability = parts
        label = _symbolic_atom(raw)
        label in seen && throw(ArgumentError("duplicate XCSP3 stochastic symbol $label"))
        push!(seen, label)
        push!(labels, label)
        weight = _stochastic_probability(probability)
        mass += weight
        index = length(labels)
        push!(entries, (index, index, weight))
    end
    mass == 1 || throw(ArgumentError("XCSP3 stochastic probability mass must sum to one"))
    return labels, entries
end

function _stochastic_declarations(instance, layouts, max_variables)
    converted = AbstractVariable[]
    labels = Dict{String,Vector{String}}()
    array_labels = Dict{String,_SolutionArrayDomains{Vector{String}}}()
    specifications = Dict{String,Tuple{String,Union{_StochasticDistribution,_SolutionArrayDomains{_StochasticDistribution}}}}()
    for variable in instance.variables
        if !(variable isa GenericVariable && variable.kind in (:stochastic, :symbolic_stochastic))
            push!(converted, variable)
            continue
        end
        id, element = variable.id, variable.element
        array = element.tag == "array"
        symbolic = variable.kind === :symbolic_stochastic
        (array || element.tag == "var") &&
            all(name -> name in (array ? ("id", "type", "size", "startIndex", "as") : ("id", "type", "as")),
                keys(element.attributes)) || throw(ArgumentError("invalid XCSP3 stochastic declaration"))
        alias = get(element.attributes, "as", nothing)
        if !isnothing(alias)
            haskey(specifications, alias) ||
                throw(ArgumentError("invalid XCSP3 stochastic alias $id"))
            prior = specifications[alias]
            prior[1] == alias && isempty(element.text) && isempty(element.children) &&
                symbolic == haskey(array ? array_labels : labels, alias) &&
                (array == (prior[2] isa _SolutionArrayDomains)) ||
                throw(ArgumentError("invalid XCSP3 stochastic alias $id"))
            attributes = copy(element.attributes)
            attributes["type"] = "integer"
            push!(converted, GenericVariable(id, :integer, CoreElement(element.tag, attributes, "", CoreElement[])))
            specifications[id] = prior
            if symbolic && !array
                labels[id] = labels[alias]
            end
        elseif !array
            isempty(element.children) || throw(ArgumentError("a stochastic scalar requires a distribution"))
            distribution = if symbolic
                symbols, coded = _stochastic_symbolic_distribution(element.text)
                labels[id] = symbols
                coded
            else
                _stochastic_distribution(element.text)
            end
            push!(converted, IntegerVariable(id, _stochastic_support(distribution)))
            specifications[id] = (id, distribution)
        else
            layout = get(layouts, id, nothing)
            isnothing(layout) && throw(ArgumentError("a stochastic array requires a layout"))
            mapped = Dict{String,_StochasticDistribution}()
            mapped_labels = Dict{String,Vector{String}}()
            parse_distribution(text) = symbolic ? _stochastic_symbolic_distribution(text) :
                                       (nothing, _stochastic_distribution(text))
            for child in element.children
                child.tag == "domain" && isempty(child.children) && length(child.attributes) == 1 &&
                    haskey(child.attributes, "for") || throw(ArgumentError("invalid XCSP3 stochastic array domain"))
                selector = child.attributes["for"]
                haskey(mapped, selector) && throw(ArgumentError("duplicate XCSP3 stochastic array selector"))
                symbols, distribution = parse_distribution(child.text)
                mapped[selector] = distribution
                isnothing(symbols) || (mapped_labels[selector] = symbols)
            end
            default_labels, default = isempty(element.text) ? (nothing, nothing) :
                                      parse_distribution(element.text)
            isnothing(default) && isempty(mapped) && throw(ArgumentError("stochastic array requires a distribution"))
            supports = Dict(selector => _stochastic_support(distribution) for (selector, distribution) in mapped)
            push!(converted, VariableArray(id, layout.dimensions, supports,
                isnothing(default) ? nothing : _stochastic_support(default)))
            specifications[id] = (id, _solution_array_domains(id, mapped, default, layout))
            if symbolic
                array_labels[id] = _solution_array_domains(id, mapped_labels, default_labels, layout)
            end
        end
    end
    projected = Instance(; type = instance.type, variables = converted, annotations = instance.annotations)
    names, domains = _integer_search_domains(projected, layouts, max_variables; allow_empty = true)
    distributions = Dict{String,_StochasticDistribution}()
    for name in names
        index = findfirst('[', name)
        id = isnothing(index) ? name : name[begin:prevind(name, index)]
        specification = get(specifications, id, nothing)
        isnothing(specification) && continue
        owner, data = specification
        if isnothing(index)
            distributions[name] = data::_StochasticDistribution
        else
            indices = [parse(BigInt, only(match.captures)::AbstractString)
                for match in eachmatch(r"\[(-?[0-9]+)\]", SubString(name, index))]
            source_layout = layouts[owner]
            target_layout = layouts[id]
            actual = [Int(indices[i] - target_layout.starts[i] + source_layout.starts[i]) for i in eachindex(indices)]
            distribution = _solution_cell_domain(data::_SolutionArrayDomains{_StochasticDistribution}, actual, owner)
            distributions[name] = distribution::_StochasticDistribution
            if haskey(array_labels, owner)
                labels[name] = _solution_cell_domain(array_labels[owner], actual, owner)::Vector{String}
            end
        end
    end
    return names, domains, distributions, labels
end

function _stochastic_symbolic_logic(constraint)
    if constraint isa CoreConstraint && constraint.semantic in _LOGICAL_CONSTRAINTS
        children = get(constraint.arguments, :children, nothing)
        if !isnothing(children)
            resolved = CoreConstraint[_stochastic_symbolic_logic(child) for child in children]
            return CoreConstraint(constraint.id, constraint.semantic, (; children = resolved), constraint.attributes)
        end
    end
    if constraint isa CoreConstraint && constraint.semantic === :intension &&
            hasproperty(constraint.arguments, :expression)
        expression = constraint.arguments.expression
        if expression isa ExpressionCall && expression.operator in (:and, :or, :xor, :iff, :not, :imp)
            semantic = expression.operator === :imp ? :if_then : expression.operator
            children = CoreConstraint[_stochastic_symbolic_logic(
                CoreConstraint(nothing, :intension, (expression = operand,))) for operand in expression.operands]
            return CoreConstraint(constraint.id, semantic, (; children), constraint.attributes)
        end
    end
    return constraint
end

function _stochastic_events(instance, source, layouts, domains, labels)
    section = _instance_section(source, "constraints")
    attributes = _section_attributes(section)
    all(==("threshold"), keys(attributes)) || throw(ArgumentError("invalid XCSP3 stochastic constraints attributes"))
    global_threshold = get(attributes, "threshold", nothing)
    references = Set{String}()
    rows_left = Ref(_DEFAULT_RELAXED_ENTRIES)
    symbolic = isempty(labels) ? nothing : labels
    constraints, thresholds = _stochastic_event_rows(instance, global_threshold, layouts, domains, symbolic,
        rows_left, references)
    isempty(constraints) && throw(ArgumentError("an XCSP3 stochastic instance requires constraints"))
    if !isnothing(global_threshold)
        return [constraints], [_stochastic_probability(global_threshold)], references
    end
    return [[constraint] for constraint in constraints], thresholds, references
end

function _stochastic_event_rows(instance, global_threshold, layouts, domains,
    labels::Dict{String,Vector{String}}, rows_left, references)
    constraints = _SourcePredicate[]
    thresholds = _RealNumber[]
    function prepare(raw)
        normalized = if raw isa ExtensionConstraint
            xml = sprint(io -> _write_instance_constraint!(io, raw))
            _parse_core_constraint(EzXML.root(_parse_xml(xml; huge = false)), layouts)
        elseif raw isa Union{IntensionConstraint,RegularConstraint,MDDConstraint}
            CoreConstraint(raw)
        else
            raw
        end
        constraint = _symbolic_scope(normalized, layouts, labels) ?
                     _stochastic_symbolic_logic(normalized) : normalized
        _prepare_source_predicate(constraint, layouts, labels, domains; rows_left)
    end
    for raw in instance.constraints
        element = _valued_element(raw)
        local_threshold = isnothing(element) ? nothing : get(element.attributes, "threshold", nothing)
        if isnothing(local_threshold)
            isnothing(global_threshold) && instance.type == "SCSP" &&
                throw(ArgumentError("XCSP3 SCSP requires a global or per-constraint threshold"))
            constraint = prepare(raw)
            push!(thresholds, one(_RealNumber))
        else
            isnothing(global_threshold) || throw(ArgumentError("XCSP3 cannot mix global and local probability thresholds"))
            attributes = copy(element.attributes)
            delete!(attributes, "threshold")
            bare = CoreElement(element.tag, attributes, element.text, element.children)
            parsed = _parse_core_constraint(EzXML.root(_parse_xml(_element_xml(bare); huge = false)), layouts)
            constraint = prepare(parsed)
            push!(thresholds, _stochastic_probability(local_threshold))
        end
        _source_predicate_scope!(references, constraint, domains)
        push!(constraints, constraint)
    end
    return constraints, thresholds
end

function _stochastic_event_rows(instance, global_threshold, layouts, domains, ::Nothing, rows_left, references)
    constraints = _QuantifiedConstraint[]
    thresholds = _RealNumber[]
    for raw in instance.constraints
        element = _valued_element(raw)
        local_threshold = isnothing(element) ? nothing : get(element.attributes, "threshold", nothing)
        if isnothing(local_threshold)
            isnothing(global_threshold) && instance.type == "SCSP" &&
                throw(ArgumentError("XCSP3 SCSP requires a global or per-constraint threshold"))
            constraint = _weighted_source_hard(raw, layouts, domains, rows_left)
            push!(thresholds, one(_RealNumber))
        else
            isnothing(global_threshold) || throw(ArgumentError("XCSP3 cannot mix global and local probability thresholds"))
            attributes = copy(element.attributes)
            delete!(attributes, "threshold")
            bare = CoreElement(element.tag, attributes, element.text, element.children)
            constraint = _weighted_bare(bare, layouts, domains, rows_left)
            push!(thresholds, _stochastic_probability(local_threshold))
        end
        _quantified_scope!(references, constraint, domains, identity)
        push!(constraints, constraint)
    end
    return constraints, thresholds
end

function _prepare_stochastic(instance, max_variables; project_unused = true)
    instance.type in ("SCSP", "SCOP") || throw(ArgumentError("expected an XCSP3 SCSP or SCOP"))
    _is_xcsp_integer(max_variables) && 0 <= max_variables <= typemax(Int) ||
        throw(ArgumentError("invalid XCSP3 stochastic variable budget"))
    source = _instance_metadata(instance, "source")
    stages = _instance_section(source, "stages")
    isnothing(stages) && throw(ArgumentError("missing XCSP3 stages section"))
    isempty(stages.attributes) &&
        isempty(stages.text) && !isempty(stages.children) && count(c -> c.tag == "stages", source.children) == 1 ||
        throw(ArgumentError("XCSP3 requires one nonempty stages section"))
    layouts = _solution_array_layouts(instance)
    names, domains, distributions, labels = _stochastic_declarations(instance, layouts, max_variables)
    stages_parsed = _StochasticStage[]
    seen = Set{String}()
    for stage in stages.children
        stage.tag in ("decision", "stochastic") && _weighted_scalar(stage) ||
            throw(ArgumentError("invalid XCSP3 stochastic stage"))
        random = stage.tag == "stochastic"
        isempty(stages_parsed) || last(stages_parsed).random != random ||
            throw(ArgumentError("XCSP3 decision and stochastic stages must alternate"))
        variables = _quantified_variables(stage.text, layouts, domains)
        for name in variables
            haskey(domains, name) && !(name in seen) && random == haskey(distributions, name) ||
                throw(ArgumentError("unknown, repeated or mistyped XCSP3 stage variable $name"))
            push!(seen, name)
        end
        push!(stages_parsed, _StochasticStage(random, variables))
    end
    length(seen) == length(names) || throw(ArgumentError("XCSP3 stages do not cover the variable declarations"))
    choices = copy(domains)
    positive = Dict{String,_StochasticDistribution}()
    for (name, distribution) in distributions
        positive[name] = filter(entry -> !iszero(last(entry)), distribution)
        choices[name] = _stochastic_support(positive[name])
    end
    source_domains = isempty(labels) ? domains : filter(pair -> !haskey(labels, first(pair)), domains)
    events, thresholds, references = _stochastic_events(instance, source, layouts, source_domains, labels)
    objectives = instance.objectives
    evaluate = nothing
    minimize = false
    if instance.type == "SCOP"
        isnothing(objectives) && throw(ArgumentError("missing SCOP objective"))
        length(objectives) == 1 ||
            throw(ArgumentError("finite XCSP3 SCOP expectation requires one scalar objective"))
        objective = only(objectives)
        _objective_uses_names(objective, layouts, labels) &&
            throw(ArgumentError("XCSP3 SCOP requires an integer scenario objective"))
        evaluate = _objective_evaluator(objective, layouts)
        minimize = objective isa MinimizeObjective || (objective isa GenericObjective && objective.sense === :minimize)
        union!(references, _integer_witness_scope((), objectives, layouts, source_domains, Returns(nothing)))
    else
        isnothing(objectives) || isempty(objectives) || throw(ArgumentError("XCSP3 SCSP has no objective"))
    end
    # Even an observation absent from the source expressions can distinguish
    # branches that use different decisions and meet a probability threshold.
    search_choices = if project_unused
        decisions = (name for stage in stages_parsed if !stage.random for name in stage.names)
        _project_quantified_domains(choices, decisions, references)
    else
        choices
    end
    return (; stages = stages_parsed, domains = source_domains, choices, search_choices, positive, events, thresholds,
        evaluate, minimize, labels)
end

function _stochastic_mass(plan, stage, cursor)
    mass = one(_RealNumber)
    for (name, position) in zip(stage.names, cursor.positions)
        mass *= last(plan.positive[name][position])
    end
    return mass
end

struct _StochasticCandidate{N}
    node::N
    values::Vector{_RealNumber}
end

_stochastic_value(plan, name, value) = haskey(plan.labels, name) ? plan.labels[name][value] : value

_stochastic_choice(plan, stage, assignment, ::Type{QuantifiedNode}) =
    DomainInteger[assignment[name] for name in stage.names]
_stochastic_choice(plan, stage, assignment, ::Type{SymbolicStochasticNode}) =
    _StochasticValue[_stochastic_value(plan, name, assignment[name]) for name in stage.names]

function _stochastic_leaf(plan, assignment, ::Type{N}) where {N}
    values = if isempty(plan.labels)
        _RealNumber[_quantified_holds(event, assignment, plan.domains) for event in plan.events]
    else
        decoded = Dict{String,_StochasticValue}(name => _stochastic_value(plan, name, value)
            for (name, value) in assignment)
        _RealNumber[all(predicate -> _predicate_truth(predicate, decoded, plan.domains), event)
            for event in plan.events]
    end
    if !isnothing(plan.evaluate)
        cost = plan.evaluate(assignment)
        _is_xcsp_integer(cost) || throw(ArgumentError("XCSP3 SCOP requires a scalar integer scenario objective"))
        push!(values, plan.minimize ? -big(cost) : big(cost))
    end
    return _StochasticCandidate(N(), values)
end

function _stochastic_insert!(frontier, node, values, visit!)
    visit!()
    any(candidate -> all(candidate.values .>= values), frontier) && return nothing
    filter!(candidate -> !all(values .>= candidate.values), frontier)
    push!(frontier, _StochasticCandidate(node, values))
    return nothing
end

struct _StochasticFrame{N,T}
    cursor::_QuantifiedCursor
    choices::Vector{Vector{T}}
    frontier::Vector{_StochasticCandidate{N}}
end

_stochastic_choice_type(::Type{QuantifiedNode}) = DomainInteger
_stochastic_choice_type(::Type{SymbolicStochasticNode}) = _StochasticValue

function _stochastic_frame(stage, dimensions, ::Type{N}, ::Type{T}) where {N,T}
    frontier = _StochasticCandidate{N}[]
    if stage.random
        push!(frontier, _StochasticCandidate(N(), zeros(_RealNumber, dimensions)))
    end
    return _StochasticFrame(_QuantifiedCursor(stage), Vector{T}[], frontier)
end

function _stochastic_merge!(frame::_StochasticFrame{N}, children, choice, mass, visit!) where {N}
    next = _StochasticCandidate{N}[]
    push!(frame.choices, choice)
    for prior in frame.frontier, child in children
        values = prior.values + mass * child.values
        node = N(frame.choices, [prior.node.children; child.node])
        _stochastic_insert!(next, node, values, visit!)
    end
    empty!(frame.frontier)
    append!(frame.frontier, next)
    return nothing
end

_stochastic_node_type(plan) = isempty(plan.labels) ? QuantifiedNode : SymbolicStochasticNode

_search_stochastic(plan, visit!, record! = Returns(nothing)) =
    _search_stochastic(plan, visit!, _stochastic_node_type(plan), record!)

function _search_stochastic(plan, visit!, ::Type{N}, record!) where {N}
    (; stages, search_choices) = plan
    dimensions = length(plan.events) + !isnothing(plan.evaluate)
    T = _stochastic_choice_type(N)
    frames = Vector{_StochasticFrame{N,T}}(undef, length(stages))
    frames[1] = _stochastic_frame(first(stages), dimensions, N, T)
    assignment = Dict{String,DomainInteger}()
    level = 1
    children = nothing
    while level > 0
        stage, frame = stages[level], frames[level]
        if isnothing(children)
            if !_advance_quantified!(frame.cursor, stage, search_choices, assignment)
                children = frame.frontier
                record!(children)
                _clear_quantified!(assignment, stage)
                level -= 1
                continue
            end
            visit!()
            if level < length(stages)
                level += 1
                frames[level] = _stochastic_frame(stages[level], dimensions, N, T)
                continue
            end
            children = [_stochastic_leaf(plan, assignment, N)]
        end
        if stage.random && isempty(children) && record! isa Returns
            _clear_quantified!(assignment, stage)
            level -= 1
            continue
        end
        choice = _stochastic_choice(plan, stage, assignment, N)
        if stage.random
            _stochastic_merge!(frame, children, choice, _stochastic_mass(plan, stage, frame.cursor), visit!)
        else
            for child in children
                _stochastic_insert!(frame.frontier, N([choice], [child.node]), child.values, visit!)
            end
        end
        children = nothing
    end
    return children::Vector{_StochasticCandidate{N}}
end

function _stochastic_evaluate(plan, root::N, visit!) where {N}
    N === _stochastic_node_type(plan) || return nothing
    (; stages, choices) = plan
    dimensions = length(plan.events) + !isnothing(plan.evaluate)
    totals = zeros(_RealNumber, dimensions)
    assignment = Dict{String,DomainInteger}()
    cursors = _QuantifiedCursor.(stages)
    nodes = N[root]
    consumed = zeros(Int, length(stages))
    prefix_mass = ones(_RealNumber, length(stages))
    while !isempty(nodes)
        level = length(nodes)
        node, stage = nodes[level], stages[level]
        index = consumed[level] + 1
        length(node.choices) == length(node.children) || return nothing
        if stage.random
            if !_advance_quantified!(cursors[level], stage, choices, assignment)
                index == length(node.choices) + 1 || return nothing
                _clear_quantified!(assignment, stage)
                pop!(nodes)
                continue
            end
            index <= length(node.choices) || return nothing
            decision = node.choices[index]
            length(decision) == length(stage.names) &&
                all(value == _stochastic_value(plan, name, assignment[name])
                    for (value, name) in zip(decision, stage.names)) || return nothing
            weight = prefix_mass[level] * _stochastic_mass(plan, stage, cursors[level])
        else
            length(node.choices) == 1 || return nothing
            if index == 2
                _clear_quantified!(assignment, stage)
                pop!(nodes)
                continue
            end
            decision = only(node.choices)
            length(decision) == length(stage.names) || return nothing
            for (value, name) in zip(decision, stage.names)
                _is_xcsp_integer(value) && _solution_domain_contains(choices[name], value) || return nothing
                assignment[name] = value
            end
            weight = prefix_mass[level]
        end
        visit!()
        consumed[level] = index
        child = node.children[index]
        if level == length(stages)
            isempty(child.choices) && isempty(child.children) || return nothing
            totals += weight * _stochastic_leaf(plan, assignment, N).values
        else
            push!(nodes, child)
            consumed[level + 1] = 0
            prefix_mass[level + 1] = weight
            _reset_quantified!(cursors[level + 1])
        end
    end
    return totals
end

function _stochastic_policy(plan, root, values)
    n = length(plan.thresholds)
    score = isnothing(plan.evaluate) ? nothing : (plan.minimize ? -last(values) : last(values))
    return StochasticPolicy(root, values[1:n], score)
end

_stochastic_feasible(plan, values) = all(values[i] >= threshold for (i, threshold) in enumerate(plan.thresholds))

"""
    verify_stochastic_policy(instance, policy; require_optimality=false,
        max_variables=10000, max_nodes=100000, time_limit_sec=1.0)

Re-evaluate each positive-probability scenario of a policy against the source,
including its mandatory observation branches, chance thresholds and expected
objective. With `require_optimality=true`, also replay the finite SCOP search
to rule out a strictly better feasible policy. Each pass has its own
`max_nodes` budget and both share the same deadline. Return false for an
invalid policy, on budget exhaustion, or when optimality is requested for SCSP.
"""
function verify_stochastic_policy(instance::Instance, policy::StochasticPolicy;
    require_optimality::Bool = false,
    max_variables::Integer = 10000, max_nodes::Integer = 100000, time_limit_sec::Real = 1.0)
    started = time_ns()
    _, visit! = _quantified_visit_counter(started, max_nodes, time_limit_sec)
    plan = _prepare_stochastic(instance, max_variables)
    require_optimality && isnothing(plan.evaluate) && return false
    try
        values = _stochastic_evaluate(plan, policy.root, visit!)
        isnothing(values) && return false
        expected = _stochastic_policy(plan, policy.root, values)
        _stochastic_feasible(plan, values) && expected.probabilities == policy.probabilities &&
            expected.objective_value == policy.objective_value || return false
        if require_optimality
            _, search! = _quantified_visit_counter(started, max_nodes, time_limit_sec)
            for candidate in _search_stochastic(plan, search!)
                if last(candidate.values) > last(values) && _stochastic_feasible(plan, candidate.values)
                    return false
                end
            end
        end
        return (time_ns() - started) / 1e9 < time_limit_sec
    catch failure
        failure isa _QuantifiedSearchLimit || rethrow()
        return false
    end
end

"""
    solve_stochastic(instance; max_variables=10000, max_nodes=100000, time_limit_sec=1.0,
        project_unused=true, certify_infeasibility=false)

Solve a finite SCSP or single-integer-objective SCOP with independent
distributions over integer or symbolic observations, integer decisions, and
exact rational probabilities. Symbolic observations extend the integer stage
grammar in XCSP3 Full §11.5. SCOP uses
the expectation of its source objective. Keep nondominated probability and
objective vectors until the root thresholds can be tested. Decisions unused by
the events and objective use one representative unless `project_unused=false`.
Set `certify_infeasibility=true` to retain probability frontiers for
independent verification when no policy meets the thresholds.
"""
function solve_stochastic(instance::Instance; max_variables::Integer = 10000,
    max_nodes::Integer = 100000, time_limit_sec::Real = 1.0, project_unused::Bool = true,
    certify_infeasibility::Bool = false)
    started = time_ns()
    visited, visit! = _quantified_visit_counter(started, max_nodes, time_limit_sec)
    checked, check! = _quantified_visit_counter(started, max_nodes, time_limit_sec)
    plan = _prepare_stochastic(instance, max_variables; project_unused)
    stages = [(kind = stage.random ? :stochastic : :decision, variables = copy(stage.names)) for stage in plan.stages]
    result(status, policy = nothing, proof = nothing) = (; status, policy, proof, stages, thresholds = plan.thresholds,
        objective_value = isnothing(policy) ? nothing : policy.objective_value,
        visited = visited[], policy_nodes_checked = checked[], optimality_proven = status === :optimal,
        infeasibility_proven = status === :infeasible)
    try
        trace = Vector{Vector{_RealNumber}}[]
        event_count = length(plan.thresholds)
        record! = certify_infeasibility ?
            (frontier -> push!(trace, [candidate.values[1:event_count] for candidate in frontier])) : Returns(nothing)
        frontier = _search_stochastic(plan, visit!, record!)
        best = nothing
        for candidate in frontier
            _stochastic_feasible(plan, candidate.values) || continue
            if isnothing(best) || (!isnothing(plan.evaluate) && last(candidate.values) > last(best.values))
                best = candidate
            end
        end
        if isnothing(best)
            (time_ns()-started)/1e9 < time_limit_sec || throw(_QuantifiedSearchLimit(:time_limit))
            proof = certify_infeasibility ? StochasticInfeasibilityProof(project_unused, trace) : nothing
            return result(:infeasible, nothing, proof)
        end
        values = _stochastic_evaluate(plan, best.node, check!)
        values == best.values || error("invalid internal XCSP3 stochastic policy")
        (time_ns()-started)/1e9 < time_limit_sec || throw(_QuantifiedSearchLimit(:time_limit))
        return result(isnothing(plan.evaluate) ? :feasible : :optimal, _stochastic_policy(plan, best.node, values))
    catch failure
        failure isa _QuantifiedSearchLimit || rethrow()
        return result(failure.status)
    end
end

@testitem "XCSP3 stochastic policies use only observed outcomes" tags=[:stochastic] begin
    for (family, variant) in ((:stochastic, :finite_integer_distribution),
            (:scsp, :stages), (:scsp, :finite_global_threshold), (:scsp, :finite_integer_policy))
        entry = coverage_entry(family, variant)
        @test entry.verify_assignment && :exact_finite_stochastic in entry.execution_profiles
    end
    xml = """
        <instance format="XCSP3" type="SCSP">
          <variables><var id="x">0..1</var><var id="r" type="stochastic">0:2/3 1:1/3 2:0</var></variables>
          <constraints threshold="2/3"><intension>eq(x,r)</intension></constraints>
          <stages><decision>x</decision><stochastic>r</stochastic></stages>
        </instance>
        """
    source = parse_instance(xml)
    for model in (source, parse_instance(write_instance(source; preserve_structure=false)),
            parse_instance_json(write_instance_json(source; preserve_structure=false)))
        solved = solve_stochastic(model; time_limit_sec=60)
        @test solved.status === :feasible && solved.policy.probabilities == [2//3]
        @test solved.policy.root.choices == [[0]]
        @test only(solved.policy.root.children).choices == [[0], [1]]
        @test verify_stochastic_policy(model, solved.policy; time_limit_sec=60)
        @test !verify_stochastic_policy(model, solved.policy; require_optimality=true, time_limit_sec=60)
        @test !verify_stochastic_policy(model, solved.policy; max_nodes=1, time_limit_sec=60)
        tampered = deepcopy(solved.policy)
        pop!(only(tampered.root.children).choices)
        @test !verify_stochastic_policy(model, tampered; time_limit_sec=60)
    end
    certain = replace(xml, "threshold=\"2/3\"" => "threshold=\"1\"")
    solved = solve_stochastic(parse_instance(certain); time_limit_sec=60)
    @test solved.infeasibility_proven && isnothing(solved.policy)
    adaptive = replace(certain, "<decision>x</decision><stochastic>r</stochastic>" =>
        "<stochastic>r</stochastic><decision>x</decision>")
    solved = solve_stochastic(parse_instance(adaptive); time_limit_sec=60)
    @test solved.policy.probabilities == [1]
    @test [only(child.choices) for child in solved.policy.root.children] == [[0], [1]]
    @test solve_stochastic(source; max_nodes=1, time_limit_sec=60).status === :node_limit
    @test solve_stochastic(source; time_limit_sec=0).status === :time_limit
    @test_throws ArgumentError solve_stochastic(parse_instance(replace(xml, "1:1/3" => "1:1/2")))
end

@testitem "XCSP3 local probabilities and expected values preserve policy tradeoffs" tags=[:stochastic] begin
    for variant in (:stages, :single_integer_expected_objective)
        entry = coverage_entry(:scop, variant)
        @test entry.verify_assignment && :exact_finite_stochastic in entry.execution_profiles
    end
    xml = """
        <instance format="XCSP3" type="SCOP">
          <variables><var id="x">0..1</var><array id="r" size="[1]" type="stochastic">0..1:1/2</array></variables>
          <constraints>
            <intension threshold="1/2">eq(x,0)</intension>
            <intension threshold="1/2">eq(x,1)</intension>
          </constraints>
          <stages><stochastic>r[]</stochastic><decision>x</decision></stages>
          <objectives><minimize>add(x,ne(x,r[0]))</minimize></objectives>
        </instance>
        """
    source = parse_instance(xml)
    for model in (source, parse_instance(write_instance(source; preserve_structure=false)),
            parse_instance_json(write_instance_json(source; preserve_structure=false)))
        solved = solve_stochastic(model; time_limit_sec=60)
        @test solved.optimality_proven && solved.objective_value == 1//2
        @test solved.policy.probabilities == [1//2, 1//2]
        @test [only(child.choices) for child in solved.policy.root.children] == [[0], [1]]
        @test verify_stochastic_policy(model, solved.policy; time_limit_sec=60)
        @test verify_stochastic_policy(model, solved.policy; require_optimality=true, time_limit_sec=60)
    end
    maximization = parse_instance(replace(xml, "minimize" => "maximize"))
    maximize = solve_stochastic(maximization; time_limit_sec=60)
    @test maximize.optimality_proven && maximize.objective_value == 3//2
    @test verify_stochastic_policy(maximization, maximize.policy; require_optimality=true, time_limit_sec=60)
    @test verify_stochastic_policy(source, maximize.policy; time_limit_sec=60)
    @test !verify_stochastic_policy(source, maximize.policy; require_optimality=true, time_limit_sec=60)

    minimize = solve_stochastic(source; time_limit_sec=60)
    @test minimize.policy_nodes_checked < minimize.visited
    @test verify_stochastic_policy(source, minimize.policy;
        max_nodes=minimize.policy_nodes_checked, time_limit_sec=60)
    @test !verify_stochastic_policy(source, minimize.policy; require_optimality=true,
        max_nodes=minimize.policy_nodes_checked, time_limit_sec=60)
    @test !verify_stochastic_policy(source, minimize.policy; require_optimality=true, time_limit_sec=0)
    conjunction = replace(xml, "<constraints>" => "<constraints threshold=\"1/2\">",
        " threshold=\"1/2\">eq" => ">eq")
    @test solve_stochastic(parse_instance(conjunction); time_limit_sec=60).infeasibility_proven
    mixed = replace(xml, "<constraints>" => "<constraints threshold=\"1/2\">")
    @test_throws ArgumentError solve_stochastic(parse_instance(mixed))
end

@testitem "XCSP3 constructs stochastic satisfaction policies and probability refutations" tags=[:stochastic, :generation] begin
    using XCSP3: AbstractVariable, IntegerVariable

    leaf(tag, text; attrs=Dict{String,String}()) = CoreElement(tag, attrs, text, CoreElement[])
    stages(first, second) = CoreElement("stages", Dict{String,String}(), "", [first, second])
    decision, observation = leaf("decision", "x"), leaf("stochastic", "r")
    function distribution(mass)
        attributes = Dict("id" => "r", "type" => "stochastic")
        return GenericVariable("r", :stochastic, leaf("var", mass; attrs=attributes))
    end
    variables = AbstractVariable[IntegerVariable("x", [0, 1]), distribution("0:2/3 1:1/3 2:0")]
    equality = IntensionConstraint("match", "eq(x,r)")
    function event(expression)
        attributes = Dict("threshold" => "1/2")
        return CoreConstraint(nothing, :intension, (; element=leaf("intension", expression; attrs=attributes)), attributes)
    end
    attributes = Dict("type" => "soft")
    cost = CoreConstraint(nothing, :intension, (; element=CoreElement("intension", attributes, "",
        [leaf("function", "dist(x,r)"), leaf("cost", "(eq,0)")])), attributes)
    fair = AbstractVariable[variables[1], distribution("0..1:1/2")]
    cases = (
        (stages(decision, observation), variables, [equality], Dict("threshold" => "2/3"),
            "<constraints threshold=\"2/3\">", [2//3], [[0]]),
        (stages(observation, decision), fair, [event("eq(x,0)"), event("eq(x,1)")], Dict{String,String}(),
            "<intension threshold=\"1/2\">eq(x,0)</intension>", [1//2, 1//2], [[0], [1]]),
        (stages(observation, decision), variables, [cost], Dict("threshold" => "1"),
            "<function>dist(x,r)</function><cost>(eq,0)</cost>", [1], [[0], [1]]),
    )
    for (stage, vars, constraints, constraint_attributes, fragment, probabilities, choices) in cases
        authored = generate_framework_instance("SCSP", stage; variables=vars, constraints, constraint_attributes)
        xml = write_instance(authored; preserve_structure=false)
        ordering = first(stage.children).tag == "decision" ?
            "<stages><decision>x</decision><stochastic>r</stochastic></stages>" :
            "<stages><stochastic>r</stochastic><decision>x</decision></stages>"
        @test occursin(ordering, xml) && occursin(fragment, xml)
        @test occursin(vars[2].element.text, xml)
        for model in (authored, parse_instance(xml), parse_instance_json(write_instance_json(authored)))
            result = solve_stochastic(model; time_limit_sec=60)
            @test result.status === :feasible && result.policy.probabilities == probabilities
            @test result.policy.root.choices == choices
            @test verify_stochastic_policy(model, result.policy; time_limit_sec=60)
            altered = deepcopy(result.policy)
            empty!(altered.root.children)
            @test !verify_stochastic_policy(model, altered; time_limit_sec=60)
        end
    end

    impossible = generate_framework_instance("SCSP", stages(decision, observation);
        variables, constraints=[equality], constraint_attributes=Dict("threshold" => "1"))
    xml = write_instance(impossible; preserve_structure=false)
    @test occursin("<constraints threshold=\"1\">", xml)
    for model in (impossible, parse_instance(xml), parse_instance_json(write_instance_json(impossible)))
        result = solve_stochastic(model; certify_infeasibility=true, time_limit_sec=60)
        @test result.infeasibility_proven && isnothing(result.policy)
        @test only(last(result.proof.frontiers)) == [2//3]
        @test verify_stochastic_infeasibility(model, result.proof; time_limit_sec=60)
        altered = deepcopy(result.proof)
        only(last(altered.frontiers))[1] = 1//3
        @test !verify_stochastic_infeasibility(model, altered; time_limit_sec=60)
    end
    @test_throws ArgumentError generate_framework_instance("SCSP", stages(decision, observation);
        variables=AbstractVariable[variables[1], distribution("0:2/3 1:1/2")],
        constraints=[equality], constraint_attributes=Dict("threshold" => "1"))
    @test_throws ArgumentError generate_framework_instance("SCSP", stages(observation, observation);
        variables, constraints=[equality], constraint_attributes=Dict("threshold" => "1"))
    @test_throws ArgumentError generate_framework_instance("SCSP", stages(decision, observation);
        variables, constraints=[event("eq(x,r)")], constraint_attributes=Dict("threshold" => "1"))
end

@testitem "XCSP3 stochastic proof projects unused decisions and preserves observation branches" tags=[:stochastic] begin
    wide = big(typemax(Int)) + 1
    xml = """
        <instance format="XCSP3" type="SCOP">
          <variables>
            <var id="x">0..1</var><var id="padding">0..$wide</var>
            <var id="coin" type="stochastic">0..1:1/2</var>
          </variables>
          <constraints>
            <intension threshold="1/2">eq(x,0)</intension>
            <intension threshold="1/2">eq(x,1)</intension>
          </constraints>
          <stages><stochastic>coin</stochastic><decision>x padding</decision></stages>
          <objectives><minimize>x</minimize></objectives>
        </instance>
        """
    source = parse_instance(xml)
    for model in (source, parse_instance_json(write_instance_json(source)))
        solved = solve_stochastic(model; max_nodes = 64, time_limit_sec = 60)
        @test solved.optimality_proven && solved.objective_value == 1//2
        @test solved.policy.probabilities == [1//2, 1//2]
        @test solved.policy.root.choices == [[0], [1]]
        @test Set(only(child.choices)[1] for child in solved.policy.root.children) == Set([0, 1])
        @test all(child -> only(child.choices)[2] == 0, solved.policy.root.children)
        @test verify_stochastic_policy(model, solved.policy; max_nodes = 4, time_limit_sec = 60)
        @test verify_stochastic_policy(model, solved.policy; require_optimality = true, max_nodes = 64,
            time_limit_sec = 60)
        @test solve_stochastic(model; project_unused = false, max_nodes = 64, time_limit_sec = 60).status === :node_limit
        legacy = deepcopy(solved.policy)
        only(legacy.root.children[1].choices)[2] = wide
        @test verify_stochastic_policy(model, legacy; require_optimality = true, max_nodes = 64, time_limit_sec = 60)
        only(legacy.root.children[1].choices)[2] = wide + 1
        @test !verify_stochastic_policy(model, legacy; time_limit_sec = 60)
        incomplete = deepcopy(solved.policy)
        pop!(incomplete.root.children)
        pop!(incomplete.root.choices)
        @test !verify_stochastic_policy(model, incomplete; time_limit_sec = 60)
    end
    referenced = parse_instance(replace(xml, "0..$wide" => "0..2", "<minimize>x</minimize>" =>
        "<maximize>padding</maximize>"))
    solved = solve_stochastic(referenced; max_nodes = 200, time_limit_sec = 60)
    @test solved.optimality_proven && solved.objective_value == 2
    @test all(child -> only(child.choices)[2] == 2, solved.policy.root.children)
    @test verify_stochastic_policy(referenced, solved.policy; require_optimality = true, max_nodes = 200,
        time_limit_sec = 60)
end

@testitem "XCSP3 constructs stochastic optimization models and verifies exact policies" tags=[:stochastic, :generation] begin
    using XCSP3: AbstractVariable, IntegerVariable, MinimizeObjective

    leaf(tag, text; attrs=Dict{String,String}()) = CoreElement(tag, attrs, text, CoreElement[])
    stages(scope) = CoreElement("stages", Dict{String,String}(), "",
        [leaf("stochastic", "r"), leaf("decision", scope)])
    declaration = leaf("var", "0:2/3 1:1/3"; attrs=Dict("id" => "r", "type" => "stochastic"))
    variables = AbstractVariable[IntegerVariable("x", [0, 1]), GenericVariable("r", :stochastic, declaration)]
    wide = big(typemax(Int)) + 1
    projected = [variables; IntegerVariable("padding", [(0, wide)])]
    cost_attrs = Dict("type" => "soft")
    cost = CoreConstraint(nothing, :intension, (; element=CoreElement("intension", cost_attrs, "",
        [leaf("function", "dist(x,r)"), leaf("cost", "(eq,0)")])), cost_attrs)
    objectives = [MinimizeObjective("value", "x")]
    cases = (
        (variables, "x", [IntensionConstraint("match", "eq(x,r)")],
            r"<intension id=\"match\">\s*eq\(x,r\)\s*</intension>", [[0], [1]]),
        (projected, "x padding", [cost], "<function>dist(x,r)</function><cost>(eq,0)</cost>", [[0,0], [1,0]]),
    )
    for (vars, scope, constraints, fragment, choices) in cases
        authored = generate_framework_instance("SCOP", stages(scope); variables=vars, constraints,
            objectives, constraint_attributes=Dict("threshold" => "1"))
        xml = write_instance(authored; preserve_structure=false)
        @test occursin("<stages><stochastic>r</stochastic><decision>$scope</decision></stages>", xml)
        @test occursin(fragment, xml) && occursin("<minimize id=\"value\">x</minimize>", xml)
        for model in (authored, parse_instance(xml), parse_instance_json(write_instance_json(authored)))
            result = solve_stochastic(model; max_nodes=64, time_limit_sec=60)
            @test result.optimality_proven && result.objective_value == 1//3 && result.policy.probabilities == [1]
            @test result.policy.root.choices == [[0], [1]]
            @test [only(child.choices) for child in result.policy.root.children] == choices
            @test verify_stochastic_policy(model, result.policy; require_optimality=true, max_nodes=64, time_limit_sec=60)
            if scope == "x padding"
                @test solve_stochastic(model; project_unused=false, max_nodes=64, time_limit_sec=60).status === :node_limit
                altered = deepcopy(result.policy)
                only(altered.root.children[1].choices)[2] = wide + 1
                @test !verify_stochastic_policy(model, altered; time_limit_sec=60)
            end
        end
    end

    function event(expression)
        attributes = Dict("threshold" => "1")
        return CoreConstraint(nothing, :intension,
            (; element=leaf("intension", expression; attrs=attributes)), attributes)
    end
    impossible = generate_framework_instance("SCOP", stages("x"); variables, objectives,
        constraints=[event("eq(x,0)"), event("eq(x,1)")])
    xml = write_instance(impossible; preserve_structure=false)
    @test occursin("<intension threshold=\"1\">eq(x,0)</intension>", xml)
    @test occursin("<intension threshold=\"1\">eq(x,1)</intension>", xml)
    for model in (impossible, parse_instance(xml), parse_instance_json(write_instance_json(impossible)))
        result = solve_stochastic(model; certify_infeasibility=true, max_nodes=128, time_limit_sec=60)
        @test result.infeasibility_proven && isnothing(result.policy)
        @test Set(Tuple.(last(result.proof.frontiers))) == Set([(1, 0), (2//3, 1//3), (1//3, 2//3), (0, 1)])
        @test verify_stochastic_infeasibility(model, result.proof; time_limit_sec=60)
        altered = deepcopy(result.proof)
        pop!(last(altered.frontiers))
        @test !verify_stochastic_infeasibility(model, altered; time_limit_sec=60)
    end
    @test_throws ArgumentError generate_framework_instance("SCOP", stages("x"); variables,
        constraints=[event("eq(x,0)")])
end

@testitem "XCSP3 stochastic array selectors and shifted aliases preserve their distributions" tags=[:stochastic] begin
    xml = """
        <instance format="XCSP3" type="SCSP">
          <variables>
            <array id="a" size="[2]" startIndex="2" type="stochastic">
              <domain for="a[2]">0:1/3 1:2/3</domain><domain for="others">4:1</domain>
            </array>
            <array id="b" size="[2]" startIndex="5" type="stochastic" as="a"/>
          </variables>
          <constraints threshold="5/9">
            <intension>and(eq(a[2],b[5]),eq(a[3],4),eq(b[6],4))</intension>
          </constraints>
          <stages><stochastic>a[] b[]</stochastic></stages>
        </instance>
        """
    source = parse_instance(xml)
    result = solve_stochastic(source; time_limit_sec=60)
    @test result.status === :feasible && result.policy.probabilities == [5//9]
    @test length(result.policy.root.choices) == 4
    @test verify_stochastic_policy(source, result.policy; time_limit_sec=60)
end

@testitem "XCSP3 stochastic policies preserve symbolic outcome labels" tags=[:stochastic] begin
    import XCSP3: AbstractVariable
    entry = coverage_entry(:stochastic, :finite_scalar_symbolic_distribution)
    @test entry.generate && entry.verify_assignment && :exact_finite_stochastic in entry.execution_profiles
    xml = """
        <instance format="XCSP3" type="SCSP">
          <variables><var id="coin" type="symbolic stochastic">heads:2/3 tails:1/3 unknown:0</var><var id="b">0..1</var></variables>
          <constraints threshold="1"><intension>or(and(eq(coin,heads),eq(b,1)),and(eq(coin,tails),eq(b,0)))</intension></constraints>
          <stages><stochastic>coin</stochastic><decision>b</decision></stages>
        </instance>
        """
    source = parse_instance(xml)
    for model in (source, parse_instance(write_instance(source; preserve_structure=false)),
            parse_instance_json(write_instance_json(source; preserve_structure=false)))
        solved = solve_stochastic(model; time_limit_sec=60)
        @test solved.status === :feasible && solved.policy.probabilities == [1]
        @test solved.policy.root isa SymbolicStochasticNode
        @test solved.policy.root.choices == [["heads"], ["tails"]]
        @test [only(child.choices) for child in solved.policy.root.children] == [[1], [0]]
        @test verify_stochastic_policy(model, solved.policy; time_limit_sec=60)
        tampered = deepcopy(solved.policy)
        tampered.root.choices[1][1] = "unknown"
        @test !verify_stochastic_policy(model, tampered; time_limit_sec=60)
    end
    declaration = CoreElement("var", Dict("id" => "coin", "type" => "symbolic stochastic"),
        "heads:2/3 tails:1/3 unknown:0", CoreElement[])
    generated = Instance(; type=source.type,
        variables=AbstractVariable[GenericVariable("coin", :symbolic_stochastic, declaration), source.variables[2]],
        constraints=source.constraints, annotations=source.annotations)
    @test solve_stochastic(generated; time_limit_sec=60).policy.probabilities == [1]
    @test solve_stochastic(parse_instance(write_instance(generated; preserve_structure=false));
        time_limit_sec=60).policy.probabilities == [1]
    reversed = parse_instance(replace(xml, "<stochastic>coin</stochastic><decision>b</decision>" =>
        "<decision>b</decision><stochastic>coin</stochastic>"))
    @test solve_stochastic(reversed; time_limit_sec=60).infeasibility_proven
    table = ExtensionConstraint(; list=["b"], supports=[1])
    direct = Instance(; type=source.type, variables=source.variables,
        constraints=AbstractConstraint[only(source.constraints), table], annotations=source.annotations)
    @test solve_stochastic(direct; time_limit_sec=60).infeasibility_proven
    serialized = parse_instance(write_instance(direct; preserve_structure=false))
    @test solve_stochastic(serialized; time_limit_sec=60).infeasibility_proven
    optimum = parse_instance(replace(xml, "SCSP" => "SCOP",
        "</instance>" => "<objectives><minimize>b</minimize></objectives></instance>"))
    solved = solve_stochastic(optimum; time_limit_sec=60)
    @test solved.optimality_proven && solved.objective_value == 2//3
    @test verify_stochastic_policy(optimum, solved.policy; require_optimality=true, time_limit_sec=60)
    @test !verify_stochastic_policy(optimum, solved.policy;
        require_optimality=true, max_nodes=1, time_limit_sec=60)
    @test_throws ArgumentError solve_stochastic(parse_instance(replace(xml, "unknown:0" => "heads:0")))
    @test_throws ArgumentError solve_stochastic(parse_instance(replace(xml, "tails:1/3" => "tails:0")))
end

@testitem "XCSP3 symbolic stochastic arrays preserve shifted selectors and aliases" tags=[:stochastic] begin
    import XCSP3: AbstractVariable
    entry = coverage_entry(:stochastic, :finite_symbolic_array_distribution)
    @test entry.generate && entry.verify_assignment && :exact_finite_stochastic in entry.execution_profiles
    xml = """
        <instance format="XCSP3" type="SCOP">
          <variables>
            <array id="coin" type="symbolic stochastic" size="[2]" startIndex="2">
              <domain for="coin[2]">heads:2/3 tails:1/3 unknown:0</domain>
              <domain for="others">sun:1</domain>
            </array>
            <array id="copy" type="symbolic stochastic" size="[2]" startIndex="5" as="coin"/>
            <var id="r" type="stochastic">7:1</var><var id="b">0..1</var>
          </variables>
          <constraints threshold="1"><intension>
            and(eq(coin[3],sun),eq(copy[6],sun),eq(r,7),iff(eq(b,1),and(eq(coin[2],heads),eq(copy[5],tails))))
          </intension></constraints>
          <stages><stochastic>coin[] copy[] r</stochastic><decision>b</decision></stages>
          <objectives><minimize>b</minimize></objectives>
        </instance>
        """
    source = parse_instance(xml)
    declaration = CoreElement("array", Dict("id" => "coin", "type" => "symbolic stochastic",
        "size" => "[2]", "startIndex" => "2"), "", [
        CoreElement("domain", Dict("for" => "coin[2]"), "heads:2/3 tails:1/3 unknown:0", CoreElement[]),
        CoreElement("domain", Dict("for" => "others"), "sun:1", CoreElement[])])
    alias = CoreElement("array", Dict("id" => "copy", "type" => "symbolic stochastic",
        "size" => "[2]", "startIndex" => "5", "as" => "coin"), "", CoreElement[])
    variables = AbstractVariable[GenericVariable("coin", :symbolic_stochastic, declaration),
        GenericVariable("copy", :symbolic_stochastic, alias), source.variables[3:end]...]
    generated = Instance(; type=source.type, variables, constraints=source.constraints,
        objectives=source.objectives, annotations=source.annotations)
    for model in (source, generated, parse_instance(write_instance(generated; preserve_structure=false)),
            parse_instance_json(write_instance_json(generated; preserve_structure=false)))
        solved = solve_stochastic(model; time_limit_sec=60)
        @test solved.optimality_proven && solved.objective_value == 2//9
        @test solved.policy.probabilities == [1]
        @test solved.stages[1].variables == ["coin[2]", "coin[3]", "copy[5]", "copy[6]", "r"]
        root = solved.policy.root
        expected = Dict((a, "sun", c, "sun", 7) => Int(a == "heads" && c == "tails")
            for a in ("heads", "tails") for c in ("heads", "tails"))
        @test Dict(Tuple(choice) => only(only(child.choices))
            for (choice, child) in zip(root.choices, root.children)) == expected
        @test verify_stochastic_policy(model, solved.policy; require_optimality=true, time_limit_sec=60)
        tampered = deepcopy(solved.policy)
        tampered.root.choices[1][4] = "unknown"
        @test !verify_stochastic_policy(model, tampered; time_limit_sec=60)
    end
    wrong_type = replace(xml, "id=\"copy\" type=\"symbolic stochastic\"" => "id=\"copy\" type=\"stochastic\"")
    @test_throws ArgumentError solve_stochastic(parse_instance(wrong_type))
    duplicate = replace(xml, "for=\"others\"" => "for=\"coin[2]\"")
    @test_throws ArgumentError solve_stochastic(parse_instance(duplicate))
end

@testitem "XCSP3 mixed stochastic stages preserve alias probabilities and local thresholds" tags=[:stochastic] begin
    xml = """
        <instance format="XCSP3" type="SCSP">
          <variables>
            <var id="coin" type="symbolic stochastic">heads:2/3 tails:1/3</var>
            <var id="echo" type="symbolic stochastic" as="coin"/>
            <var id="r" type="stochastic">0:1/2 1:1/2</var>
            <var id="b">0..1</var>
          </variables>
          <constraints>
            <intension threshold="5/9">eq(coin,echo)</intension>
            <intension threshold="1/6">and(eq(echo,tails),eq(r,1))</intension>
            <intension threshold="1">eq(b,r)</intension>
          </constraints>
          <stages><stochastic>coin echo r</stochastic><decision>b</decision></stages>
        </instance>
        """
    source = parse_instance(xml)
    replay = parse_instance_json(write_instance_json(source; preserve_structure=false))
    for model in (source, replay)
        solved = solve_stochastic(model; time_limit_sec=60)
        @test solved.status === :feasible
        @test solved.policy.probabilities == [5//9, 1//6, 1]
        @test length(solved.policy.root.choices) == 8
        @test all(choice[3] == only(only(child.choices))
            for (choice, child) in zip(solved.policy.root.choices, solved.policy.root.children))
        @test verify_stochastic_policy(source, solved.policy; time_limit_sec=60)
    end
    stricter = parse_instance(replace(xml, "threshold=\"5/9\"" => "threshold=\"2/3\""))
    @test solve_stochastic(stricter; time_limit_sec=60).infeasibility_proven
end
