_domain_bounds(value::Integer) = (value, value)
_domain_bounds(value::Tuple) = value

function _validate_search_domain(domain; allow_empty = false)
    isempty(domain) && !allow_empty && throw(ArgumentError("cannot search an empty integer domain"))
    previous = nothing
    for entry in domain
        lower, upper = _domain_bounds(entry)
        lower <= upper && (isnothing(previous) || previous < lower) ||
            throw(ArgumentError("search domains must increase without overlap"))
        previous = upper
    end
    return nothing
end

_integer_search_domains(instance, layouts, max_variables; allow_empty = false) =
    _integer_model_domains(Domain, instance, layouts, max_variables; allow_empty)

function _integer_model_domains(::Type{D}, instance, layouts, max_variables; allow_empty = false) where {D}
    allow_unbounded = _UnboundedSolutionDomain <: D
    declarations = Dict(variable.id => (variable, i) for (i, variable) in enumerate(instance.variables))
    length(declarations) == length(instance.variables) ||
        throw(ArgumentError("duplicate XCSP3 variable declaration"))
    source_declarations = _alias_source_declarations(instance)
    names = String[]
    domains = Dict{String,D}()
    function add(name, domain)
        _is_scalar_reference(name) || throw(ArgumentError("invalid integer variable reference $name"))
        domain isa Domain && _validate_search_domain(domain; allow_empty)
        push!(names, name)
        domains[name] = domain
    end
    remaining = max_variables
    for (position, variable) in enumerate(instance.variables)
        source = _solution_domain_source(variable, declarations, position, source_declarations)
        if source isa IntegerVariable || (allow_unbounded && _is_concrete_generic_integer(source, "var"))
            remaining > 0 || throw(ArgumentError("XCSP3 variable budget exceeded"))
            domain = source isa IntegerVariable ? source.domain : _solution_integer_domain(source.element)
            add(variable.id, domain)
            remaining -= 1
            continue
        end
        (source isa VariableArray || (allow_unbounded && _is_concrete_generic_integer(source, "array"))) ||
            throw(ArgumentError("XCSP3 search requires declared finite integer domains"))
        layout = get(layouts, variable.id) do
            throw(ArgumentError("missing array layout for $(variable.id)"))
        end
        source_layout = layouts[source.id]
        layout.dimensions == source_layout.dimensions ||
            throw(ArgumentError("array alias shape differs from its target"))
        count = prod(big, layout.dimensions)
        count <= remaining || throw(ArgumentError("XCSP3 variable budget exceeded"))
        remaining -= Int(count)
        rules = _solution_array_domains(source, source_layout)
        for indices in CartesianIndices(Tuple(layout.dimensions))
            source_indices = ntuple(i -> Base.Checked.checked_add(source_layout.starts[i], indices[i] - 1),
                length(indices))
            domain = _solution_cell_domain(rules, source_indices, source.id)
            isnothing(domain) && continue # XCSP3 arrays can have undefined cells.
            name = variable.id * join("[$(big(start) + index - 1)]" for (start, index) in zip(layout.starts, Tuple(indices)))
            add(name, domain)
        end
    end
    return names, domains
end

function _integer_witness_domain_type(instance)
    generic = any(instance.variables) do variable
        variable isa GenericVariable && variable.kind === :integer && !_is_integer_alias(variable)
    end
    return generic ? _IntegerWitnessDomain : Domain
end

mutable struct _RandomIntegerOrder
    cumulative::Vector{BigInt}
    start::BigInt
    stride::BigInt
    rank::BigInt
end

function _RandomIntegerOrder(domain, rng)
    cumulative = cumsum(BigInt[_domain_cardinality(part) for part in domain])
    width = last(cumulative)
    start = rand(rng, big(0):(width - 1))
    stride = big(1)
    if width > 1
        stride = rand(rng, big(1):(width - 1))
        while !isone(gcd(stride, width))
            stride = rand(rng, big(1):(width - 1))
        end
    end
    return _RandomIntegerOrder(cumulative, start, stride, start)
end

_search_value_order(::Nothing, name) = false
_search_value_order(orders, name) = get(orders, name, false)

struct _ConflictIntegerOrder
    maximize::Bool
end

_search_first(domain, ::_ConflictIntegerOrder) = _search_first(domain, false)

function _search_first(domain, descending::Bool)
    return descending ? last(_domain_bounds(last(domain))) : first(_domain_bounds(first(domain)))
end

function _random_integer_value(domain, order::_RandomIntegerOrder)
    index = searchsortedlast(order.cumulative, order.rank) + 1
    preceding = index == 1 ? 0 : order.cumulative[index - 1]
    value = first(_domain_bounds(domain[index])) + (order.rank - preceding)
    return typemin(Int) <= value <= typemax(Int) ? Int(value) : value
end

function _search_first(domain, order::_RandomIntegerOrder)
    order.rank = order.start
    return _random_integer_value(domain, order)
end

function _advance_search!(assignment, names, domains, positions, value_orders = nothing)
    for (i, name) in enumerate(names)
        domain = domains[name]
        order = _search_value_order(value_orders, name)
        if order isa _RandomIntegerOrder
            # A coprime stride visits every rank exactly once before returning to the start.
            order.rank = mod(order.rank + order.stride, last(order.cumulative))
            assignment[name] = _random_integer_value(domain, order)
            order.rank == order.start && continue
            return true
        end
        backward = order
        index = backward ? length(domain) - positions[i] + 1 : positions[i]
        lower, upper = _domain_bounds(domain[index])
        value = assignment[name]
        if backward && value > lower
            assignment[name] = value isa Int && value > typemin(Int) ? value - 1 : big(value) - 1
            return true
        elseif !backward && value < upper
            assignment[name] = value isa Int && value < typemax(Int) ? value + 1 : big(value) + 1
            return true
        elseif positions[i] < length(domain)
            positions[i] += 1
            assignment[name] = backward ? last(_domain_bounds(domain[index - 1])) :
                first(_domain_bounds(domain[index + 1]))
            return true
        end
        positions[i] = 1
        assignment[name] = _search_first(domain, backward)
    end
    return false
end

function _static_integer_domain_order(domain, order)
    preferred = filter(value -> _solution_domain_contains(domain, value), order)
    isempty(preferred) && return domain
    remaining = sort(preferred)
    ordered = Domain(preferred)
    index = 1
    for part in domain
        lower, upper = _domain_bounds(part)
        while index <= length(remaining) && remaining[index] <= upper
            value = remaining[index]
            lower < value && push!(ordered, (lower, big(value) - 1))
            lower = big(value) + 1
            index += 1
        end
        lower <= upper && push!(ordered, (lower, upper))
    end
    return ordered
end

const _VARIABLE_CRITERIA = ("lexico", "dom", "deg", "ddeg")
const _DYNAMIC_DEGREE_CRITERIA = ("ddeg",)
const _WEIGHTED_DEGREE_CRITERIA = ("wdeg",)
const _LEARNED_VARIABLE_CRITERIA = ("impact", "activity")
const _ADAPTIVE_VARIABLE_CRITERIA = (_WEIGHTED_DEGREE_CRITERIA..., _LEARNED_VARIABLE_CRITERIA...)
_criterion_atoms(criterion::AbstractString) = (criterion,)
_criterion_atoms(criterion::Tuple) = criterion
_criteria_use(parts, options) = any(part -> any(in(options), _criterion_atoms(part)), parts)
_criteria_supported(parts, options) = all(part -> all(in(options), _criterion_atoms(part)), parts)
_is_adaptive_order(parts) = _criteria_use(parts, _ADAPTIVE_VARIABLE_CRITERIA) &&
    _criteria_supported(parts, (_VARIABLE_CRITERIA..., _ADAPTIVE_VARIABLE_CRITERIA...))

function _variable_order_part(part)
    atoms = Tuple(atom == "immpact" ? "impact" : atom for atom in split(part, '/'))
    length(atoms) == 1 && return only(atoms)
    "lexico" in atoms && return part
    return atoms
end

_variable_order_criteria(criterion::Nothing) = ()
function _variable_order_criteria(criterion::AbstractString)
    criterion in _VARIABLE_CRITERIA && return (criterion,)
    return [_variable_order_part(part) for part in split(replace(criterion, r"\s+" => ""), '+')]
end
_needs_integer_degrees(advice::Nothing) = false
_needs_integer_degrees(advice) = any(advice.variable_order) do rule
    criteria = _variable_order_criteria(rule.criterion)
    _criteria_supported(criteria, _VARIABLE_CRITERIA) && _criteria_use(criteria, ("deg", _DYNAMIC_DEGREE_CRITERIA...))
end
_needs_dynamic_degrees(advice::Nothing) = false
_needs_dynamic_degrees(advice) = any(advice.variable_order) do rule
    criteria = _variable_order_criteria(rule.criterion)
    _criteria_supported(criteria, _VARIABLE_CRITERIA) && _criteria_use(criteria, _DYNAMIC_DEGREE_CRITERIA)
end

function _integer_incidence(dynamic)
    return (; degrees = Dict{String,Int}(), scopes = dynamic ? Vector{String}[] : nothing)
end

function _record_integer_scope!(incidence, scope)
    for name in scope
        incidence.degrees[name] = get(incidence.degrees, name, 0) + 1
    end
    isnothing(incidence.scopes) || push!(incidence.scopes, collect(String, scope))
    return nothing
end

function _record_integer_constraints!(incidence, constraints, domains)
    scope = Set{String}()
    for constraint in constraints
        empty!(scope)
        _quantified_scope!(scope, constraint, domains, identity)
        _record_integer_scope!(incidence, scope)
    end
    return incidence
end

function _integer_dynamic_degrees(scopes, domains)
    free = Set(name for (name, domain) in pairs(domains) if
        length(domain) > 1 || (length(domain) == 1 && _domain_cardinality(only(domain)) > 1))
    members = [filter(in(free), scope) for scope in scopes]
    remaining = length.(members)
    degrees = Dict{String,Int}()
    incident = Dict{String,Vector{Int}}()
    for (index, scope) in pairs(members)
        length(scope) > 1 || continue
        for name in scope
            degrees[name] = get(degrees, name, 0) + 1
            push!(get!(Vector{Int}, incident, name), index)
        end
    end
    return (; free, members, remaining, degrees, incident)
end

function _bind_degree_variable!(update, dynamic, name)
    delete!(dynamic.free, name)
    for index in get(dynamic.incident, name, ())
        dynamic.remaining[index] -= 1
        dynamic.remaining[index] == 1 || continue
        for other in dynamic.members[index]
            other in dynamic.free || continue
            dynamic.degrees[other] -= 1
            update(other)
            break
        end
    end
    return nothing
end

function _integer_search_advice(instance)
    element = _instance_metadata(instance, "element")
    element isa CoreElement || return nothing
    try
        return _variable_annotations(instance; include_output = false)
    catch error
        error isa ArgumentError || rethrow()
        return nothing
    end
end

function _integer_filtering_rules(instance; observe_propagation = false)
    rules = try
        filtering_annotations(instance)
    catch error
        error isa ArgumentError || rethrow()
        []
    end
    advice = try
        search_annotations(instance)
    catch error
        error isa ArgumentError || rethrow()
        (; prepro = nothing, search = nothing, restarts = nothing)
    end
    level = isnothing(advice.search) ? nothing : advice.search.consistency
    if isnothing(level) && observe_propagation
        level = "FC"
    end
    binary = !isnothing(advice.search) && advice.search.branching == "2-way"
    restarts = advice.restarts
    if !isnothing(restarts) && (restarts.cutoff <= 0 ||
            (!isnothing(restarts.factor) && restarts.factor < 1))
        restarts = nothing
    end
    isnothing(advice.prepro) && isnothing(level) && isempty(rules) && !binary && isnothing(restarts) && return nothing
    kinds = Dict("FC"=>:domain, "AC"=>:domain, "SAC"=>:domain, "BC"=>:bounds_domain,
        "boundsD"=>:bounds_domain, "boundsZ"=>:bounds_integer, "boundsR"=>:bounds_real)
    explicit = Dict(id => rule for rule in rules for id in rule.constraints)
    default = !isempty(rules) && isempty(last(rules).constraints) ? last(rules) : nothing
    preprocessing = Tuple{Int,Symbol,Union{Nothing,BigInt}}[]
    filters = similar(preprocessing, 0)
    arc = similar(preprocessing, 0)
    for (index, constraint) in pairs(instance.constraints)
        if !isnothing(advice.prepro) && haskey(kinds, advice.prepro)
            push!(preprocessing, (index, kinds[advice.prepro], advice.prepro == "FC" ? big(2) : nothing))
        end
        if advice.prepro == "SAC" || level == "SAC"
            push!(arc, (index, :domain, nothing))
        end
        id = hasproperty(constraint, :id) ? constraint.id : nothing
        rule = get(explicit, id, default)
        mode = isnothing(rule) ? level : rule.type
        isnothing(mode) && continue
        kind = get(kinds, mode, nothing)
        isnothing(kind) && continue
        delay = mode == "FC" ? (isnothing(rule) ? big(2) : something(rule.delay, big(2))) : nothing
        push!(filters, (index, kind, delay))
    end
    relational_preprocessing = advice.prepro in ("PC", "FPWC", "CDC") ? advice.prepro : nothing
    relational_search = level in ("PC", "FPWC", "CDC") ? level : nothing
    isempty(filters) && isempty(preprocessing) && isempty(arc) && !binary && isnothing(restarts) &&
        isnothing(relational_preprocessing) && isnothing(relational_search) && return nothing
    return (; preprocessing, search = filters, arc, singleton_preprocessing = advice.prepro == "SAC",
        singleton_search = level == "SAC", binary, restarts, relational_preprocessing, relational_search)
end

_integer_heuristic_score(score, criterion::AbstractString) = score(criterion)

function _integer_heuristic_score(score, criterion::Tuple)
    numerator = score(first(criterion))
    denominator = prod(Base.tail(criterion)) do atom
        value = score(atom)
        return value isa Integer ? big(value) : value
    end
    iszero(denominator) && return big(1) // 0
    return numerator isa Integer && denominator isa Integer ? big(numerator) // denominator : numerator / denominator
end

function _integer_variable_score(criterion, name, domains, degrees, dynamic = nothing)
    score(atom) = _integer_variable_atom(atom, name, domains, degrees, dynamic)
    return _integer_heuristic_score(score, criterion)
end

function _integer_variable_atom(criterion, name, domains, degrees, dynamic)
    criterion == "lexico" && return name
    if criterion in _DYNAMIC_DEGREE_CRITERIA
        degrees = dynamic.degrees
    end
    degree = isnothing(degrees) ? 0 : get(degrees, name, 0)
    criterion in ("deg", "ddeg") && return degree
    return sum(_domain_cardinality, domains[name]; init = big(0))
end

function _append_dynamic_group!(ordered, group, parts, domains, incidence, dynamic, maximize)
    # With no propagation, each depth has the same free variables in every branch.
    # Maintain the changing degree once while constructing that depth order.
    positions = Dict(name => i for (i, name) in enumerate(group))
    brelaz = !maximize && length(parts) >= 2 && parts[1] == "dom" && parts[2] == "ddeg"
    function priority(name)
        scores = ntuple(length(parts)) do i
            score = _integer_variable_score(parts[i], name, domains, incidence.degrees, dynamic)
            return brelaz && i == 2 ? -score : score
        end
        position = positions[name]
        return (scores..., maximize ? -position : position)
    end
    order = maximize ? Base.Order.Reverse : Base.Order.Forward
    queue = DataStructures.PriorityQueue(order, [name => priority(name) for name in group])
    while !isempty(queue)
        entry = applicable(popfirst!, queue) ? popfirst!(queue) : DataStructures.dequeue_pair!(queue)
        name = first(entry)
        push!(ordered, name)
        _bind_degree_variable!(dynamic, name) do other
            haskey(queue, other) && (queue[other] = priority(other))
        end
    end
    return nothing
end

function _integer_annotated_search_order(advice, names, domains, seed, incidence;
    adaptive_rules = nothing, conflict_values = false)
    isnothing(advice) && return names, domains, nothing
    rules = map(advice.variable_order) do rule
        parts = _variable_order_criteria(rule.criterion)
        supported = rule.kind in (:static, :random) || (!isempty(parts) && _criteria_supported(parts, _VARIABLE_CRITERIA))
        return (; rule, parts, supported)
    end

    random = any(rule -> rule.kind === :random, Iterators.flatten((advice.variable_order, advice.value_order)))
    rng = random ? Random.Xoshiro(seed) : nothing
    dynamic = isnothing(incidence) || isnothing(incidence.scopes) ? nothing :
        _integer_dynamic_degrees(incidence.scopes, domains)
    if any(r -> r.supported || (!isnothing(adaptive_rules) && _is_adaptive_order(r.parts)), rules)
        # The exhaustive cursor increments the innermost variable first.
        default = reverse(names)
        assigned = Set{String}()
        groups = isnothing(dynamic) ? nothing : Tuple{Vector{String},Any,Bool}[]
        ordered = String[]
        degrees = isnothing(incidence) ? nothing : incidence.degrees
        for (; rule, parts, supported) in rules
            scope = Set(rule.variables)
            group = if isempty(scope)
                filter(name -> name ∉ assigned, default)
            elseif rule.kind === :static
                rule.variables
            else
                filter(name -> name in scope, default)
            end
            if !isnothing(adaptive_rules) && _is_adaptive_order(parts)
                prepared_rule = (; group, parts = Tuple(parts), maximize = rule.kind === :max)
                for name in group
                    adaptive_rules[name] = prepared_rule
                end
            end
            if rule.kind === :random
                Random.shuffle!(rng::Random.Xoshiro, group)
            elseif supported && _criteria_use(parts, _DYNAMIC_DEGREE_CRITERIA)
                push!(something(groups), (group, parts, rule.kind === :max))
                union!(assigned, group)
                continue
            elseif supported && !isempty(parts)
                scores = Dict(name => Tuple(_integer_variable_score(part, name, domains, degrees)
                    for part in parts) for name in group)
                sort!(group; by = name -> scores[name], rev = rule.kind === :max)
            end
            if isnothing(groups)
                append!(ordered, group)
            else
                push!(groups, (group, (), false))
            end
            union!(assigned, group)
        end
        remaining = filter(name -> name ∉ assigned, default)
        if isnothing(groups)
            append!(ordered, remaining)
        else
            push!(groups, (remaining, (), false))
            decisions = Set(advice.decision)
            passes = 0 < length(decisions) < length(names) ? (true, false) : (nothing,)
            for decision in passes, (group, parts, maximize) in groups
                scope = isnothing(decision) ? group : filter(name -> (name in decisions) == decision, group)
                isempty(scope) && continue
                if isempty(parts)
                    append!(ordered, scope)
                    foreach(name -> _bind_degree_variable!(Returns(nothing), dynamic, name), scope)
                else
                    _append_dynamic_group!(ordered, scope, parts, domains, incidence, dynamic, maximize)
                end
            end
        end
        names = reverse!(ordered)
    end

    if isnothing(dynamic) && 0 < length(advice.decision) < length(names)
        decisions = Set(advice.decision)
        # Decision variables occupy the outer levels of the exhaustive cursor.
        names = [filter(name -> name ∉ decisions, names); filter(name -> name in decisions, names)]
    end

    if any(rule -> rule.kind === :static, advice.value_order)
        domains = copy(domains)
        for rule in advice.value_order
            rule.kind === :static || continue
            for name in rule.variables
                domains[name] = _static_integer_domain_order(domains[name], rule.order)
            end
        end
    end
    value_orders = nothing
    for rule in advice.value_order
        random_values = rule.kind === :random
        conflicts = conflict_values && rule.criterion == "conflicts"
        random_values || conflicts || (rule.kind === :max && rule.criterion == "value") || continue
        if isnothing(value_orders)
            value_orders = Dict{String,Union{Bool,_RandomIntegerOrder,_ConflictIntegerOrder}}()
        end
        scope = if isempty(rule.variables)
            assigned = Set(Iterators.flatten(previous.variables for previous in advice.value_order))
            filter(name -> name ∉ assigned, names)
        else
            rule.variables
        end
        for name in scope
            domain = domains[name]
            isempty(domain) && continue
            value_orders[name] = if random_values
                _RandomIntegerOrder(domain, rng::Random.Xoshiro)
            elseif conflicts
                _ConflictIntegerOrder(rule.kind === :max)
            else
                true
            end
        end
    end
    return names, domains, value_orders
end

_proof_domain_intervals(domain::Domain) = (_domain_bounds(entry) for entry in domain)
_proof_domain_intervals(domain::_UnboundedSolutionDomain) = domain.intervals

_integer_resource_hull(value::Integer, domains) = (value, value)
_integer_resource_hull(name::AbstractString, domains) = _integer_hull(domains[name])

function _integer_resource_upper(condition, domains)
    condition.operator in (:eq, :le, :lt) || return nothing
    _, upper = _integer_resource_hull(condition.target, domains)
    isnothing(upper) && return nothing
    return big(upper) - Int(condition.operator === :lt)
end

function _integer_proof_interval_possible(lower, upper, domain, step!)
    for (from, to) in _proof_domain_intervals(domain)
        step!()
        (isnothing(upper) || isnothing(from) || from <= upper) &&
            (isnothing(lower) || isnothing(to) || lower <= to) && return true
    end
    return false
end

function _integer_proof_stepper(max_relation_work, check_time)
    work = max_relation_work
    return function ()
        check_time()
        work > 0 || throw(_IntegerBoundLimit(:resource_limit))
        work -= 1
        return nothing
    end
end

"""
    solve_integer(instance; max_assignments=10000, max_variables=10000,
        time_limit_sec=1.0, max_grammar_work=100000, max_bound_pairs=100000, seed=0)

Exhaustive reference search for supported integer CSP/COP instances with finite
domains or finite bounds implied by affine constraints. The
variable limit also counts undefined array cells. The cooperative time limit
is checked during affine bound preparation and between assignments. An exhausted domain
product proves infeasibility, a lexicographic optimum or a nondominated Pareto
point. Objective vectors follow declaration order. A limit may return an incumbent.
General grammar membership checks have a per-word rewrite budget. If a derivation
remains unresolved at that limit, the search reports `:resource_limit`.
The same status reports exhaustion of the affine projection pair budget.
Decision scopes, static advice, lexical order, domain size, numeric value
order and seeded random advice change traversal order
without removing assignments or relaxing proof requirements.
Plain scalar `allDifferent` constraints can yield a Hall certificate before
enumeration. This check uses `max_relation_work`; set `check_hall=false` to skip it.
An extension table required to match and with no possible support row can
also yield a certificate under `max_relation_work`; set `check_table_supports=false` to skip it.
A `regular` or `mdd` cut certificate checks domain-compatible accepting paths;
set `check_language_paths=false` to skip the bounded check.
Affine sum equalities can be refuted by domain congruence before affine
bound inference; set `check_sum_congruence=false` to skip it.
A negative cycle can refute source integer difference bounds before affine
bound inference; set `check_difference_cycles=false` to skip it.
Element equalities with no reachable supporting cell can yield a refutation;
set `check_element_supports=false` to skip the bounded check.
Unit propagation on source clauses can yield a refutation;
set `check_unit_clauses=false` to skip the bounded check.
Binary clauses can also yield a contradictory implication cycle;
set `check_implication_cycles=false` to skip that check.
Scalar counts with fixed values can certify an unreachable occurrence total;
closed cardinality can certify a demand exceeding a network cut's capacity.
Set `check_count_supports=false` to skip these bounded checks.
Mandatory resource overloads can refute `cumulative`; set
`check_cumulative_load=false` to skip the bounded check.
Source `noOverlap` can be refuted by an inseparable pair or overloaded window;
set `check_no_overlap=false` to skip the bounded check.
An indexed `binPacking` can certify insufficient capacity by a cut;
set `check_bin_packing_capacity=false` to skip the bounded check.
Knapsack weight or fractional profit bounds can certify infeasibility;
set `check_knapsack_bound=false` to skip the bounded check.
A forced cycle refutes `circuit` if an outside node must be active or the size
excludes its length. Set `check_circuit_cycles=false` to skip the bounded check.
Required scalar `allEqual` positions can refute feasibility through disjoint
common domains. Set `check_all_equal_domains=false` to skip this check.
Covered `precedence` can certify a missing ordered subsequence. Set
`check_precedence_prefix=false` to skip this check.
Inverse or involution `channel` can certify a position with no reciprocal
support. Set `check_channel_supports=false` to skip this check.
These checks use simple predicates that are required, including predicates
whose reification controller's domain forces the appropriate truth value.
With last-conflict, weighted degree, conflict-based value advice or a
supported hard `seqbin` window, the assignment budget counts complete
assignments and rejected prefixes. The deadline also covers hard-window
preparation and the neighbor checks used to rank candidate values.
Restart advice counts new conflicts. A restart retains the incumbent,
learned weights and explored regions. Revisiting an explored region does
not consume the assignment budget.
"""
function solve_integer(instance::Instance; max_assignments::Integer = 10000,
    max_variables::Integer = 10000, time_limit_sec::Real = 1.0, max_grammar_work::Integer = _DEFAULT_GRAMMAR_WORK,
    max_bound_pairs::Integer = _DEFAULT_INTEGER_BOUND_PAIRS, max_relation_work::Integer = 100000, seed::Integer = 0,
    check_hall::Bool = true, check_table_supports::Bool = true, check_language_paths::Bool = true,
    check_sum_congruence::Bool = true, check_difference_cycles::Bool = true,
    check_element_supports::Bool = true, check_unit_clauses::Bool = true, check_implication_cycles::Bool = true,
    check_count_supports::Bool = true, check_cumulative_load::Bool = true, check_no_overlap::Bool = true,
    check_bin_packing_capacity::Bool = true, check_knapsack_bound::Bool = true, check_circuit_cycles::Bool = true, check_all_equal_domains::Bool = true, check_precedence_prefix::Bool = true, check_channel_supports::Bool = true)
    return _solve_integer(instance, Returns(true); max_assignments, max_variables, time_limit_sec,
        max_grammar_work, max_bound_pairs, max_relation_work, seed, check_hall, check_table_supports,
        check_language_paths, check_sum_congruence, check_difference_cycles, check_element_supports,
        check_unit_clauses, check_implication_cycles, check_count_supports, check_cumulative_load,
        check_no_overlap, check_bin_packing_capacity, check_knapsack_bound, check_circuit_cycles, check_all_equal_domains,
        check_precedence_prefix, check_channel_supports)
end

function _integer_certificate_result(plan, proof)
    result = (; status = :infeasible, assignment = nothing, objective_value = nothing,
        visited = 0, search_space = nothing, optimality_proven = false, infeasibility_proven = true)
    certificate = if proof isa AllDifferentHallProof
        (; hall_certificate = proof)
    elseif proof isa TableSupportRefutation
        (; table_certificate = proof)
    elseif proof isa LanguageCutProof
        (; language_certificate = proof)
    elseif proof isa AffineCongruenceProof
        (; congruence_certificate = proof)
    elseif proof isa IntegerDifferenceProof
        (; difference_certificate = proof)
    elseif proof isa ElementSupportRefutation
        (; element_certificate = proof)
    elseif proof isa UnitClauseRefutation
        (; clause_certificate = proof)
    elseif proof isa BooleanImplicationRefutation
        (; implication_certificate = proof)
    elseif proof isa CountSupportRefutation
        (; count_certificate = proof)
    elseif proof isa CardinalityCutRefutation
        (; cardinality_certificate = proof)
    elseif proof isa CumulativeLoadRefutation
        (; cumulative_certificate = proof)
    elseif proof isa _NoOverlapRefutation
        (; no_overlap_certificate = proof)
    elseif proof isa BinPackingCutRefutation
        (; bin_packing_certificate = proof)
    elseif proof isa CircuitRefutation
        (; circuit_certificate = proof)
    elseif proof isa AllEqualDomainRefutation
        (; all_equal_certificate = proof)
    elseif proof isa CoveredPrecedenceRefutation
        (; precedence_certificate = proof)
    elseif proof isa ChannelSupportRefutation
        (; channel_certificate = proof)
    else
        (; knapsack_certificate = proof)
    end
    return _integer_combined_result(merge(result, certificate), plan.objectives.combination)
end

function _first_integer_refutation(plan, checks, max_relation_work, check_time)
    for (enabled, find_proof) in checks
        enabled || continue
        proof = try
            check_time()
            find_proof(plan, max_relation_work, check_time)
        catch error
            error isa _IntegerBoundLimit || rethrow()
            error.status === :time_limit && return nothing
            nothing
        end
        isnothing(proof) || return proof
    end
    return nothing
end

function _solve_integer(instance::Instance, accept; max_assignments, max_variables, time_limit_sec,
    max_grammar_work=_DEFAULT_GRAMMAR_WORK, max_bound_pairs=_DEFAULT_INTEGER_BOUND_PAIRS,
    max_relation_work=100000, seed=0, check_hall=false, check_table_supports=false, check_language_paths=false,
    check_sum_congruence=false, check_difference_cycles=false, check_element_supports=false, check_unit_clauses=false,
    check_implication_cycles=false, check_count_supports=false, check_cumulative_load=false, check_no_overlap=false,
    check_bin_packing_capacity=false, check_knapsack_bound=false, check_circuit_cycles=false, check_all_equal_domains=false, check_precedence_prefix=false, check_channel_supports=false)
    started = time_ns()
    _validate_valued_search_limits(max_assignments, time_limit_sec)
    _validate_integer_bound_pairs(max_bound_pairs)
    _is_xcsp_integer(max_relation_work) && 0 <= max_relation_work <= typemax(Int) ||
        throw(ArgumentError("invalid relational filtering work budget"))
    plan = _prepare_integer_search(instance, max_variables; max_grammar_work,
        domain_type = _integer_witness_domain_type(instance))
    check_time = _integer_bound_deadline(started, time_limit_sec)
    before_bounds = ((check_sum_congruence, _find_affine_congruence_refutation),
        (check_difference_cycles, _find_integer_difference_refutation),
        (check_element_supports, _find_element_refutation), (check_unit_clauses, _find_unit_clause_refutation),
        (check_implication_cycles, _find_boolean_implication_refutation), (check_count_supports, _find_count_refutation),
        (check_count_supports, _find_cardinality_cut_refutation), (check_cumulative_load, _find_cumulative_load_refutation),
        (check_no_overlap, _find_no_overlap_refutation), (check_bin_packing_capacity, _find_bin_packing_cut_refutation),
        (check_knapsack_bound, _find_knapsack_bound_refutation), (check_circuit_cycles, _find_circuit_refutation),
        (check_all_equal_domains, _find_all_equal_refutation), (check_precedence_prefix, _find_covered_precedence_refutation),
        (check_channel_supports, _find_channel_support_refutation))
    proof = _first_integer_refutation(plan, before_bounds, max_relation_work, check_time)
    isnothing(proof) || return _integer_certificate_result(plan, proof)
    domains = try
        _finite_integer_search_domains(plan; max_bound_pairs, check_time)
    catch error
        error isa _IntegerBoundLimit || rethrow()
        result = (; status = error.status, assignment = nothing, objective_value = nothing,
            visited = 0, search_space = nothing, optimality_proven = false, infeasibility_proven = false,
            bound_preparation_diagnostic = sprint(showerror, error))
        return _integer_combined_result(result, plan.objectives.combination)
    end
    isnothing(domains) && throw(ArgumentError("XCSP3 search requires finite integer domains or finite bounds implied by affine constraints"))
    advice = _integer_search_advice(instance)
    incidence = if _needs_integer_degrees(advice)
        _record_integer_constraints!(_integer_incidence(_needs_dynamic_degrees(advice)), plan.constraints, plan.domains)
    end
    adaptive_rules = if !isnothing(advice) && any(rule ->
            _is_adaptive_order(_variable_order_criteria(rule.criterion)), advice.variable_order)
        Dict{String,NamedTuple}()
    end
    observe_propagation = !isnothing(advice) && any(advice.variable_order) do rule
        criteria = _variable_order_criteria(rule.criterion)
        _is_adaptive_order(criteria) && _criteria_use(criteria, _LEARNED_VARIABLE_CRITERIA)
    end
    search_names, search_domains, value_orders =
        _integer_annotated_search_order(advice, plan.names, domains, seed, incidence;
            adaptive_rules, conflict_values = true)
    last_conflict = isnothing(advice) || isnothing(advice.last_conflict) ? 0 :
        Int(min(advice.last_conflict, length(search_names)))
    after_bounds = ((check_hall, _find_hall_refutation), (check_table_supports, _find_table_support_refutation),
        (check_language_paths, _find_language_refutation))
    proof = _first_integer_refutation(plan, after_bounds, max_relation_work, check_time)
    isnothing(proof) || return _integer_certificate_result(plan, proof)
    result = _search_integer(plan, accept, started, max_assignments, time_limit_sec;
        search_names, search_domains, value_orders, last_conflict, adaptive_rules,
        decisions = isnothing(adaptive_rules) ? nothing : Set(advice.decision),
        filtering = _integer_filtering_rules(instance; observe_propagation), max_bound_pairs, max_relation_work)
    if any(domain -> domain isa _UnboundedSolutionDomain, values(plan.domains))
        result = merge(result, (; search_domains_derived = true))
    end
    return _integer_combined_result(result, plan.objectives.combination)
end

_integer_better(minimize, left, right) = minimize ? isless(left, right) : isless(right, left)

function _integer_priority_less(directions, left, right)
    for (minimize, a, b) in zip(directions, left, right)
        a == b || return _integer_better(minimize, a, b)
    end
    return false
end

function _integer_dominates(directions, candidate, witness)
    strict = false
    for (minimize, a, b) in zip(directions, candidate, witness)
        a == b && continue
        _integer_better(minimize, a, b) || return false
        strict = true
    end
    return strict
end

function _integer_objectives(instance, layouts)
    objectives = instance.objectives
    combination = _objective_combination(instance)
    if instance.type == "CSP"
        isnothing(objectives) || isempty(objectives) || throw(ArgumentError("a CSP cannot declare objectives"))
        return (; combination, evaluate=nothing, better=(<), improves=(<))
    end
    !isnothing(objectives) && !isempty(objectives) || throw(ArgumentError("a COP requires objectives"))
    if combination === :scalar
        objective = only(objectives)
        evaluate = _objective_evaluator(objective, layouts)
        better = _objective_minimizes(objective) ? (<) : (>)
        return (; combination, evaluate, better, improves=better)
    end
    evaluators = [_objective_evaluator(objective, layouts) for objective in objectives]
    directions = _objective_minimizes.(objectives)
    evaluate = assignment -> [evaluator(assignment) for evaluator in evaluators]
    # A strict dominator precedes its witness in this total priority order.
    # Thus its minimum over the finite search space is a Pareto witness.
    better = (a, b) -> _integer_priority_less(directions, a, b)
    improves = combination === :pareto ? (a, b) -> _integer_dominates(directions, a, b) : better
    return (; combination, evaluate, better, improves)
end

function _integer_combined_result(result, combination)
    combination === :scalar && return result
    pareto = combination === :pareto && result.optimality_proven
    return (; result..., status=pareto ? :pareto_optimal : result.status,
        objective_combination=combination, pareto_proven=pareto)
end

_integer_cost_matches(score, value) = _is_xcsp_integer(value) && score == value
_integer_cost_matches(score::Tuple, value::Tuple) =
    length(score) == length(value) && all(_integer_cost_matches(a, b) for (a, b) in zip(score, value))
_integer_cost_matches(score::AbstractVector, value::AbstractVector) =
    length(score) == length(value) && all(_integer_cost_matches(a, b) for (a, b) in zip(score, value))

function _prepare_integer_constraint(constraint, layouts, domains, rows_left; max_grammar_work = _DEFAULT_GRAMMAR_WORK)
    if _is_relaxed_integer_source(constraint)
        return _prepare_relaxed_integer_constraint(constraint, layouts, domains, rows_left; max_grammar_work)
    end
    prepare_logical_child(child) = _prepare_integer_constraint(child, layouts, domains, rows_left; max_grammar_work)
    prepare_windows(semantic, arguments) = _prepare_integer_windows(semantic, arguments, layouts, domains, rows_left;
        max_grammar_work)
    prepared = _prepare_verifiable_constraint(constraint; max_grammar_work, prepare_logical_child, prepare_windows)
    validate_core_constraint(constraint)
    return prepared
end

function _window_has_relaxed_cost(constraint)
    if _is_relaxed_integer_source(constraint)
        _has_explicit_cost(_valued_element(constraint)) || throw(ArgumentError("a window predicate requires an explicit XCSP3 cost condition"))
        return true
    end
    if constraint.semantic in _LOGICAL_CONSTRAINTS && hasproperty(constraint.arguments, :children)
        return any(map(_window_has_relaxed_cost, constraint.arguments.children))
    end
    return false
end

function _prepare_integer_windows(semantic, arguments, layouts, domains, rows_left; max_grammar_work)
    templates = semantic === :slide ? (arguments.compiled,) : (arguments.hard.compiled, arguments.soft.compiled)
    contextual = any(map(_window_has_relaxed_cost, templates))
    if contextual
        # A fixed penalty can depend on the declared domain of the variable in this window.
        windows = Tuple[]
        visit = semantic === :slide ? _slide_windows : _seqbin_windows
        visit(arguments) do names
            local_domains = isnothing(domains) ? nothing : _SlideLookup(domains, copy(names))
            children = map(templates) do template
                child = _prepare_integer_constraint(template, layouts, local_domains, rows_left; max_grammar_work)
                _validate_constraint_domains(child, local_domains)
                child
            end
            push!(windows, children)
        end
        return merge(arguments, (; prepared_windows = windows))
    end
    compiled = map(template -> _prepare_verifiable_constraint(template; max_grammar_work), templates)
    semantic === :slide && return merge(arguments, (; compiled = only(compiled)))
    return merge(arguments, (; hard = merge(arguments.hard, (; compiled = first(compiled))),
        soft = merge(arguments.soft, (; compiled = last(compiled)))))
end

const _DEFAULT_RELAXED_ENTRIES = 100_000

function _prepare_integer_constraints(instance, layouts, domains;
    max_grammar_work = _DEFAULT_GRAMMAR_WORK, max_relaxed_entries = _DEFAULT_RELAXED_ENTRIES)
    rows_left = Ref(Int(max_relaxed_entries))
    return [_prepare_integer_constraint(constraint, layouts, domains, rows_left; max_grammar_work)
            for constraint in instance.constraints]
end

function _prepare_integer_search(instance, max_variables; max_grammar_work=_DEFAULT_GRAMMAR_WORK,
    domain_type=Domain)
    instance.type in ("CSP", "COP") || throw(ArgumentError("integer search requires a CSP or COP"))
    _is_xcsp_integer(max_variables) && 0 <= max_variables <= typemax(Int) ||
        throw(ArgumentError("invalid variable budget"))
    layouts = _solution_array_layouts(instance)
    objectives = _integer_objectives(instance, layouts)
    names, domains = _integer_model_domains(domain_type, instance, layouts, max_variables)
    constraints = _prepare_integer_constraints(instance, layouts, domains; max_grammar_work)
    foreach(constraint -> _validate_constraint_domains(constraint, domains), constraints)
    return (; names, domains, objectives, constraints)
end

function _integer_constraints_hold(plan, assignment)
    feasible = true
    for constraint in plan.constraints
        feasible &= _verify_core_constraint(constraint, assignment, plan.domains)
    end
    return feasible
end

_integer_affine_operand(value::Integer) = big(value) // 1
_integer_affine_operand(value::AbstractString) = String(value)
_integer_affine_operand(value::ExpressionLiteral) = _integer_affine_operand(value.value)
_integer_affine_operand(value::ExpressionReference) = value.name
_integer_affine_operand(value::ExpressionCall) =
    _RealCall(value.operator, _integer_affine_operand.(value.operands))

function _collect_integer_bounds!(rows, expression::ExpressionCall, slots)
    (; operator, operands) = expression
    if operator === :and
        for child in operands
            child isa ExpressionCall && _collect_integer_bounds!(rows, child, slots)
        end
    elseif operator in (:le, :lt, :ge, :gt, :eq)
        try
            first_operand = _affine_real(_integer_affine_operand(first(operands)), slots)
            for operand in Iterators.drop(operands, 1)
                difference = _real_sub(first_operand, _affine_real(_integer_affine_operand(operand), slots))
                append!(rows, only(_real_comparison(operator, difference)))
            end
        catch error
            error isa Union{_NonAffineReal,ArgumentError} || rethrow()
        end
    end
    return nothing
end

function _integer_bound_rows(constraints, names, check_time)
    slots = Dict(name => index for (index, name) in enumerate(names))
    rows = _RealRow[]
    function collect_rows(constraint)
        check_time()
        constraint isa CoreConstraint || return nothing
        (; semantic, arguments) = constraint
        if semantic === :and
            foreach(collect_rows, arguments.children)
        elseif semantic === :intension && arguments.expression isa ExpressionCall
            _collect_integer_bounds!(rows, arguments.expression, slots)
        elseif semantic === :instantiation
            for (name, value) in zip(arguments.list, arguments.values)
                isnothing(value) && continue
                difference = _real_sub(_affine_real(name, slots), _real_constant(value))
                append!(rows, only(_real_comparison(:eq, difference)))
            end
        elseif semantic === :sum
            (; operator, target) = arguments.condition
            operator in (:le, :lt, :ge, :gt, :eq, :in) || return nothing
            operands = _integer_affine_operand.(arguments.list)
            if !isnothing(arguments.coeffs)
                operands = [_RealCall(:mul, [operand, _integer_affine_operand(coefficient)])
                    for (operand, coefficient) in zip(operands, arguments.coeffs)]
            end
            try
                affine = foldl(_real_add, (_affine_real(operand, slots) for operand in operands);
                    init = _real_constant(0))
                if operator === :in
                    target isa Tuple{Integer,Integer} || return nothing
                    interval = _RealInterval(first(target), last(target), false, false)
                    append!(rows, only(_real_interval_rows(affine, interval)))
                else
                    difference = _real_sub(affine, _affine_real(_integer_affine_operand(target), slots))
                    append!(rows, only(_real_comparison(operator, difference)))
                end
            catch error
                error isa Union{_NonAffineReal,ArgumentError} || rethrow()
            end
        end
        return nothing
    end
    foreach(collect_rows, constraints)
    return rows
end

_integer_hull(domain::Domain) = (first(_domain_bounds(first(domain))), last(_domain_bounds(last(domain))))
_integer_hull(domain::_UnboundedSolutionDomain) = (first(domain.intervals)[1], last(domain.intervals)[2])

function _tighten_integer_hulls!(lower, upper, row)
    minimum = zero(_RealNumber)
    missing = 0
    for (index, coefficient) in row.terms
        endpoint = coefficient > 0 ? lower[index] : upper[index]
        if isnothing(endpoint)
            missing += 1
        else
            minimum += coefficient * endpoint
        end
    end
    new_bound = false
    for (index, coefficient) in row.terms
        positive = coefficient > 0
        endpoint = positive ? lower[index] : upper[index]
        missing == Int(isnothing(endpoint)) || continue
        other_minimum = isnothing(endpoint) ? minimum : minimum - coefficient * endpoint
        threshold = (row.upper - other_minimum) / coefficient
        if positive
            bound = row.strict ? ceil(BigInt, threshold) - 1 : floor(BigInt, threshold)
            new_bound |= isnothing(upper[index])
            upper[index] = isnothing(upper[index]) ? bound : min(upper[index], bound)
        else
            bound = row.strict ? floor(BigInt, threshold) + 1 : ceil(BigInt, threshold)
            new_bound |= isnothing(lower[index])
            lower[index] = isnothing(lower[index]) ? bound : max(lower[index], bound)
        end
    end
    return new_bound
end

const _DEFAULT_INTEGER_BOUND_PAIRS = 100000

struct _IntegerBoundLimit <: Exception
    status::Symbol
end

function Base.showerror(io::IO, error::_IntegerBoundLimit)
    print(io, error.status === :time_limit ?
        "XCSP3 integer bound preparation reached its time limit" :
        "XCSP3 integer bound projection reached its pair limit")
end

function _validate_integer_bound_pairs(max_bound_pairs)
    _is_xcsp_integer(max_bound_pairs) && 0 <= max_bound_pairs <= typemax(Int) ||
        throw(ArgumentError("invalid integer bound pair budget"))
    return nothing
end

_integer_bound_deadline(started, seconds) =
    () -> ((time_ns() - started) / 1e9 < seconds || throw(_IntegerBoundLimit(:time_limit)))

function _project_integer_hulls!(lower, upper, rows, max_pairs, check_time)
    projection_rows = copy(rows)
    for index in eachindex(lower, upper)
        lo, hi = lower[index], upper[index]
        if !isnothing(lo)
            push!(projection_rows, _RealRow(Dict(index => -one(_RealNumber)), _RealNumber(-big(lo)), false))
        end
        if !isnothing(hi)
            push!(projection_rows, _RealRow(Dict(index => one(_RealNumber)), _RealNumber(hi), false))
        end
    end
    remaining = max_pairs
    max_rows = big(length(projection_rows)) + max_pairs
    function check_pair!()
        iszero(remaining) && throw(_IntegerBoundLimit(:resource_limit))
        check_time()
        remaining -= 1
        return true
    end
    for index in eachindex(lower, upper)
        lo, hi = lower[index], upper[index]
        isnothing(lo) || isnothing(hi) || continue
        check_time()
        projection = _project_real_rows(projection_rows, length(lower), check_time,
            check_pair!, max_rows; preserve = index)
        isnothing(projection) && return :infeasible
        for row in projection.rows
            _tighten_integer_hulls!(lower, upper, row)
        end
        lo, hi = lower[index], upper[index]
        (isnothing(lo) || isnothing(hi)) && return :undetermined
        lo <= hi || return :infeasible
    end
    return :bounded
end

function _finite_integer_search_domains(plan; max_bound_pairs = _DEFAULT_INTEGER_BOUND_PAIRS,
    check_time = Returns(nothing))
    _validate_integer_bound_pairs(max_bound_pairs)
    (; names, domains) = plan
    domains isa Dict{String,Domain} && return domains
    all(domain -> domain isa Domain, values(domains)) &&
        return Dict{String,Domain}(domains)
    for constraint in plan.constraints
        check_time()
        _quantified_scope!(nothing, constraint, domains, identity)
    end
    check_time()
    hulls = [_integer_hull(domains[name]) for name in names]
    lower = _IntegerEndpoint[first(bounds) for bounds in hulls]
    upper = _IntegerEndpoint[last(bounds) for bounds in hulls]
    rows = _integer_bound_rows(plan.constraints, names, check_time)
    # A new pass is necessary only when an infinite endpoint acquired a bound.
    # Numeric cycles cannot cause repeated tightening after all endpoints are known.
    while true
        new_bound = false
        for row in rows
            check_time()
            new_bound |= _tighten_integer_hulls!(lower, upper, row)
        end
        new_bound || break
    end
    for (lo, hi) in zip(lower, upper)
        if !isnothing(lo) && !isnothing(hi) && lo > hi
            return Dict(name => Domain() for name in names)
        end
    end
    if any(isnothing, lower) || any(isnothing, upper)
        # Project the exact affine relaxation, then round its bounds inward for integers.
        status = _project_integer_hulls!(lower, upper, rows, max_bound_pairs, check_time)
        status === :infeasible && return Dict(name => Domain() for name in names)
        status === :bounded || return nothing
    end

    result = Dict{String,Domain}()
    for (index, name) in enumerate(names)
        check_time()
        domain = domains[name]
        if domain isa Domain
            result[name] = domain
            continue
        end
        lo, hi = lower[index], upper[index]
        reduced = Domain()
        for (from, to) in domain.intervals
            left = max(lo, something(from, lo))
            right = min(hi, something(to, hi))
            left <= right && push!(reduced, (left, right))
        end
        result[name] = reduced
    end
    return result
end

function _integer_window_scope!(scope, constraint::_ReifiedConstraint, domains, rename)
    _quantified_scope!(scope, constraint.variable, domains, rename)
    return _integer_window_scope!(scope, constraint.body, domains, rename)
end

function _integer_window_scope!(scope, constraint::CoreConstraint, domains, rename)
    # These verifiers read only the named table columns or expression references.
    arguments = constraint.arguments
    reads = if constraint.semantic === :extension && hasproperty(arguments, :list)
        arguments.list
    elseif constraint.semantic === :intension && hasproperty(arguments, :expression)
        arguments.expression
    else
        return false
    end
    _quantified_scope!(scope, reads, domains, rename)
    return true
end

_integer_window_scope!(scope, constraint, domains, rename) = false

function _integer_hard_windows(plan, check_time)
    windows = NamedTuple[]
    for constraint in plan.constraints
        constraint isa CoreConstraint && constraint.semantic === :seqbin || continue
        _compiled_seqbin_windows(constraint.arguments) do names, hard, _
            check_time()
            scope = Set{String}()
            rename(name) = get(names, name, name)
            _integer_window_scope!(scope, hard, plan.domains, rename) || return
            push!(windows, (; scope, hard, names = copy(names)))
        end
    end
    return windows
end

function _integer_hard_windows_hold(windows, assignment, declared_domains, check_time)
    for window in windows
        check_time()
        all(name -> haskey(assignment, name), window.scope) || continue
        _verify_core_constraint(window.hard, _SlideLookup(assignment, window.names),
            _SlideLookup(declared_domains, window.names)) || return false
    end
    return true
end

function _integer_branch_cursor(plan, variables, assignment, limit, domains, adaptive_rules, decisions,
    filtering, max_bound_pairs, max_relation_work = 100000; hard_windows = NamedTuple[])
    incident = Dict{String,Vector{Int}}()
    scopes = [Set{String}() for _ in plan.constraints]
    for (index, constraint) in pairs(plan.constraints)
        scope = scopes[index]
        try
            _quantified_scope!(scope, constraint, plan.domains, identity)
        catch error
            error isa ArgumentError || rethrow()
            union!(scope, plan.names)
        end
        for name in scope
            push!(get!(Vector{Int}, incident, name), index)
        end
    end
    for name in variables
        delete!(assignment, name)
    end
    fixed_windows = NamedTuple[]
    window_incident = Dict{String,Vector{NamedTuple}}()
    for window in hard_windows
        fixed = true
        for name in window.scope
            haskey(assignment, name) && continue
            fixed = false
            push!(get!(Vector{NamedTuple}, window_incident, name), window)
        end
        fixed && push!(fixed_windows, window)
    end
    uses(criterion) = !isnothing(adaptive_rules) &&
        any(rule -> _criteria_use(rule.parts, (criterion,)), values(adaptive_rules))
    weights = any(uses, _WEIGHTED_DEGREE_CRITERIA) ? fill(big(1), length(scopes)) : nothing
    widths = isnothing(adaptive_rules) ? nothing :
        Dict(name => sum(_domain_cardinality, domains[name]; init = big(0)) for name in variables)
    activity = uses("activity") ? Dict(name => 0.0 for name in variables) : nothing
    impact = uses("impact") ? Dict{String,Dict{DomainInteger,Tuple{Float64,Int}}}() : nothing
    propagation = isnothing(filtering) ? nothing :
        (; rules = filtering, preprocessed = Ref(false), trail = Tuple{String,Domain}[], marks = Int[],
            real_formulas = Dict{Int,Union{Nothing,Tuple{Vector{String},Vector{Vector{_RealRow}}}}}(),
            bound_pairs_left = Ref(Int(max_bound_pairs)), relation_work_left = Ref(Int(max_relation_work)),
            preprocessed_relations = _IntegerFilterRelation[])
    restarts = isnothing(filtering) || isnothing(filtering.restarts) ? nothing :
        _IntegerRestartState(filtering.restarts)
    return (; order = reverse(variables), scopes, incident, fixed_windows, window_incident,
        limit, testing = String[],
        stack = String[], positions = Int[], weights, widths, adaptive_rules, decisions,
        tried = Union{Nothing,Set{DomainInteger}}[], propagation,
        refuted = isnothing(filtering) || !filtering.binary ? nothing : Bool[], restarts, activity, impact)
end

function _observe_integer_propagation!(cursor, assignment, domains, marker, failed)
    isnothing(cursor.activity) && isnothing(cursor.impact) && return nothing
    isempty(cursor.stack) && return nothing
    reductions = Dict{String,Domain}()
    for (name, previous) in @view cursor.propagation.trail[(marker + 1):end]
        get!(reductions, name, previous)
    end
    if !isnothing(cursor.activity)
        for name in cursor.order
            haskey(assignment, name) && continue
            if haskey(reductions, name) || sum(_domain_cardinality, domains[name]) > 1
                cursor.activity[name] *= 0.999
            end
            haskey(reductions, name) && (cursor.activity[name] += 1)
        end
    end
    name = last(cursor.stack)
    if !isnothing(cursor.impact) && haskey(assignment, name)
        residual = failed ? 0.0 : inv(Float64(sum(_domain_cardinality, domains[name])))
        if !failed
            for (other, previous) in reductions
                residual *= Float64(big(sum(_domain_cardinality, domains[other])) //
                    sum(_domain_cardinality, previous))
            end
        end
        values = get!(Dict{DomainInteger,Tuple{Float64,Int}}, cursor.impact, name)
        value = assignment[name]
        mean, count = get(values, value, (0.0, 0))
        values[value] = (mean + (residual - mean)/(count + 1), count + 1)
    end
    return nothing
end

const _IntegerRestartRegion = Vector{Pair{String,Union{DomainInteger,Domain}}}

mutable struct _IntegerRestartState
    cutoff::BigInt
    factor::Union{Nothing,Rational{BigInt}}
    next_geometric::Rational{BigInt}
    limit::BigInt
    failures::BigInt
    count::Int
    explored::Vector{_IntegerRestartRegion}
end

function _IntegerRestartState(advice)
    return _IntegerRestartState(advice.cutoff, advice.factor, advice.cutoff // 1,
        advice.cutoff, big(0), 0, _IntegerRestartRegion[])
end

function _integer_luby(index)
    n = big(index)
    while !ispow2(n + 1)
        n -= prevpow(2, n) - 1
    end
    return (n + 1) >> 1
end

function _record_integer_region!(cursor, assignment, domains, original_domains)
    region = _IntegerRestartRegion()
    for name in cursor.order
        if haskey(assignment, name)
            push!(region, name => assignment[name])
        elseif domains[name] !== original_domains[name]
            # The trail replaces domain vectors instead of modifying them.
            push!(region, name => domains[name])
        end
    end
    push!(cursor.restarts.explored, region)
    return nothing
end

_integer_restart_contains(value::Integer, candidate::Integer) = value == candidate
_integer_restart_contains(domain::Domain, candidate::Integer) = _solution_domain_contains(domain, candidate)
_integer_restart_contains(value::Integer, domain::Domain) =
    length(domain) == 1 && _domain_bounds(only(domain)) == (value, value)

function _integer_restart_contains(outer::Domain, inner::Domain)
    outer === inner && return true
    for part in inner
        lo, hi = _domain_bounds(part)
        covered = big(0)
        for segment in outer
            a, b = _domain_bounds(segment)
            lower, upper = max(lo, a), min(hi, b)
            lower <= upper && (covered += big(upper) - lower + 1)
        end
        covered == _domain_cardinality(part) || return false
    end
    return true
end

function _integer_restart_covered(cursor, assignment, domains, check_time)
    isnothing(cursor.restarts) && return false
    for region in cursor.restarts.explored
        check_time()
        all(region) do (name, previous)
            current = haskey(assignment, name) ? assignment[name] : domains[name]
            _integer_restart_contains(previous, current)
        end && return true
    end
    return false
end

function _restart_integer_search!(cursor, assignment, domains)
    state = cursor.restarts
    state.count += 1
    state.failures = 0
    if isnothing(state.factor)
        state.limit = state.cutoff * _integer_luby(state.count + 1)
    else
        state.next_geometric *= state.factor
        state.limit = ceil(BigInt, state.next_geometric)
    end
    _restore_integer_filtering!(cursor.propagation, domains, first(cursor.propagation.marks))
    empty!(cursor.stack)
    empty!(cursor.positions)
    empty!(cursor.tried)
    empty!(cursor.propagation.marks)
    isnothing(cursor.refuted) || empty!(cursor.refuted)
    foreach(name -> delete!(assignment, name), cursor.order)
    return nothing
end

function _integer_filter_supports(constraint, plan, assignment, domains, free, check_time)
    supports = [Set{DomainInteger}() for _ in free]
    widths = [sum(_domain_cardinality, domains[name]) for name in free]
    positions = ones(Int, length(free))
    feasible = false
    try
        for name in free
            assignment[name] = _search_first(domains[name], false)
        end
        while true
            check_time()
            if _verify_core_constraint(constraint, assignment, plan.domains)
                feasible = true
                for (name, supported) in zip(free, supports)
                    push!(supported, assignment[name])
                end
                all(i -> length(supports[i]) == widths[i], eachindex(free)) && break
            end
            _advance_search!(assignment, free, domains, positions) || break
        end
    finally
        for name in free
            delete!(assignment, name)
        end
    end
    return feasible ? supports : nothing
end

function _integer_supported_domain(domain, supports, check_time)
    sorted = DomainInteger[value for value in supports]
    sort!(sorted)
    result = Domain()
    for part in domain
        check_time()
        lo, hi = _domain_bounds(part)
        first_index = searchsortedfirst(sorted, lo)
        last_index = searchsortedlast(sorted, hi)::Int
        first_index > last_index && continue
        first_value = previous = sorted[first_index]
        for index in (first_index + 1):last_index
            value = sorted[index]
            if big(value) - previous != 1
                push!(result, (first_value, previous))
                first_value = value
            end
            previous = value
        end
        push!(result, (first_value, previous))
    end
    return result
end

function _integer_has_filter_support(constraint, plan, assignment, domains, names, check_time)
    positions = ones(Int, length(names))
    try
        for name in names
            assignment[name] = _search_first(domains[name], false)
        end
        while true
            check_time()
            supported = try
                _verify_core_constraint(constraint, assignment, plan.domains)
            catch error
                # An integer hull may contain values for which a source
                # expression or a domain-indexed cost is undefined.
                error isa Union{ArgumentError,DivideError,DomainError} &&
                    any(name -> !_solution_domain_contains(plan.domains[name], assignment[name]), names) || rethrow()
                false
            end
            supported === true && return true
            _advance_search!(assignment, names, domains, positions) || break
        end
    finally
        foreach(name -> delete!(assignment, name), names)
    end
    return false
end

function _integer_supported_bound(constraint, plan, assignment, source, neighbors, name, domain, descending, check_time)
    scan = Dict(name => domain)
    orders = Dict(name => descending)
    assignment[name] = _search_first(domain, descending)
    position = [1]
    try
        while true
            if _integer_has_filter_support(constraint, plan, assignment, source, neighbors, check_time)
                return assignment[name]
            end
            _advance_search!(assignment, (name,), scan, position, orders) || return nothing
        end
    finally
        delete!(assignment, name)
    end
end

function _integer_bounds_filter(constraint, plan, assignment, domains, free, kind, check_time)
    sorted = Dict(name => sort(domains[name]; by = first ∘ _domain_bounds) for name in free)
    source = kind === :bounds_integer ?
        Dict(name => DomainValue[_integer_hull(domain)] for (name, domain) in sorted) : sorted
    # The selected variable's bound must remain an actual value of its domain.
    result = Domain[]
    if isempty(free) && !_verify_core_constraint(constraint, assignment, plan.domains)
        return nothing
    end
    for name in free
        check_time()
        neighbors = filter(!=(name), free)
        domain = sorted[name]
        lo = _integer_supported_bound(constraint, plan, assignment, source, neighbors, name, domain, false, check_time)
        isnothing(lo) && return nothing
        hi = _integer_supported_bound(constraint, plan, assignment, source, neighbors, name, domain, true, check_time)
        if (lo, hi) == _integer_hull(domain)
            push!(result, domains[name])
            continue
        end
        push!(result, _clip_integer_domain(domains[name], lo, hi))
    end
    return result
end

function _clip_integer_domain(domain, lo, hi)
    result = Domain()
    for part in domain
        a, b = _domain_bounds(part)
        a, b = max(a, lo), min(b, hi)
        a <= b && push!(result, a == b ? a : (a, b))
    end
    return result
end

function _exclude_integer_value(domain, value)
    result = Domain()
    for part in domain
        lo, hi = _domain_bounds(part)
        if lo <= value <= hi
            lo < value && push!(result, (lo, big(value) - 1))
            value < hi && push!(result, (big(value) + 1, hi))
        else
            push!(result, part)
        end
    end
    return result
end

_integer_real_filter_rows(constraint, slots, inverted) = throw(_NonAffineReal("unsupported boundsR constraint"))

function _integer_real_filter_rows(constraint::CoreConstraint, slots, inverted)
    (; semantic, arguments) = constraint
    if semantic === :intension
        return _real_boolean(_integer_affine_operand(arguments.expression), slots, inverted, 10000)
    elseif semantic === :not
        return _integer_real_filter_rows(only(arguments.children), slots, !inverted)
    elseif semantic in (:and, :or)
        parts = [_integer_real_filter_rows(child, slots, inverted) for child in arguments.children]
        return _real_combine_branches(parts, (semantic === :and) != inverted, 10000)
    elseif semantic === :instantiation
        sense = inverted ? :ne : :eq
        parts = [_real_comparison(sense, _real_sub(_affine_real(name, slots), _real_constant(value)))
            for (name, value) in zip(arguments.list, arguments.values) if !isnothing(value)]
        return _real_combine_branches(parts, !inverted, 10000)
    elseif semantic === :sum
        (; operator, target) = arguments.condition
        terms = _affine_real.(_integer_affine_operand.(arguments.list), Ref(slots))
        if !isnothing(arguments.coeffs)
            factors = _affine_real.(_integer_affine_operand.(arguments.coeffs), Ref(slots))
            terms = map(terms, factors) do term, factor
                isempty(factor.terms) && return _real_scale(term, factor.constant)
                isempty(term.terms) && return _real_scale(factor, term.constant)
                throw(_NonAffineReal("boundsR sum has variable products"))
            end
        end
        expression = foldl(_real_add, terms; init = _real_constant(0))
        if operator === :in && target isa Tuple{Integer,Integer}
            interval = _RealInterval(first(target), last(target), false, false)
            return _real_interval_rows(expression, interval; complement = inverted)
        end
        operator in keys(_REAL_OPPOSITE) || throw(_NonAffineReal("unsupported boundsR condition"))
        sense = inverted ? getproperty(_REAL_OPPOSITE, operator) : operator
        return _real_comparison(sense, _real_sub(expression, _affine_real(_integer_affine_operand(target), slots)))
    end
    throw(_NonAffineReal("unsupported boundsR constraint"))
end

function _integer_real_filter_formula(constraint, scope)
    constraint isa CoreConstraint || return nothing
    names = sort!(collect(scope))
    slots = Dict(name => index for (index, name) in enumerate(names))
    try
        return names, _integer_real_filter_rows(constraint, slots, false)
    catch error
        error isa Union{_NonAffineReal,ArgumentError} || rethrow()
        return nothing
    end
end

function _integer_real_bounds_filter(formula, assignment, domains, free, pairs_left, check_time)
    names, branches = formula
    hulls = map(names) do name
        if haskey(assignment, name)
            return (assignment[name], assignment[name])
        end
        domain = domains[name]
        return minimum(first ∘ _domain_bounds, domain), maximum(last ∘ _domain_bounds, domain)
    end
    box = _RealRow[]
    for (i, (lo, hi)) in enumerate(hulls)
        append!(box, only(_real_interval_rows(_real_variable(i), _RealInterval(lo, hi, false, false))))
    end
    function check_pair!()
        check_time()
        pairs_left[] > 0 || throw(_IntegerBoundLimit(:resource_limit))
        pairs_left[] -= 1
        return true
    end
    result = Domain[]
    for name in free
        slot = findfirst(==(name), names)
        low = high = nothing
        for branch in branches
            check_time()
            rows = [box; branch]
            projection = _project_real_rows(rows, length(names), check_time, check_pair!,
                big(length(rows)) + pairs_left[]; preserve = slot)
            isnothing(projection) && continue
            bounds = _real_coordinate_bounds(projection.rows, slot, ())
            lower = bounds.open_lower ? floor(BigInt, bounds.lower) + 1 : ceil(BigInt, bounds.lower)
            upper = bounds.open_upper ? ceil(BigInt, bounds.upper) - 1 : floor(BigInt, bounds.upper)
            supported = _clip_integer_domain(domains[name], lower, upper)
            isempty(supported) && continue
            lo = minimum(first ∘ _domain_bounds, supported)
            hi = maximum(last ∘ _domain_bounds, supported)
            low = isnothing(low) ? lo : min(low, lo)
            high = isnothing(high) ? hi : max(high, hi)
        end
        isnothing(low) && return nothing
        push!(result, _clip_integer_domain(domains[name], low, high))
    end
    return result
end

function _filter_integer_branch!(cursor, plan, assignment, domains, rules, check_time)
    propagation = cursor.propagation
    changed = true
    while changed
        changed = false
        for (index, kind, delay) in rules
            check_time()
            free = sort!([name for name in cursor.scopes[index] if !haskey(assignment, name)])
            isnothing(delay) || length(free) < delay || continue
            constraint = plan.constraints[index]
            filtered = if kind === :domain
                supports = _integer_filter_supports(constraint, plan, assignment, domains, free, check_time)
                isnothing(supports) && return index
                [length(values) == sum(_domain_cardinality, domains[name]) ? domains[name] :
                    _integer_supported_domain(domains[name], values, check_time) for (name, values) in zip(free, supports)]
            elseif kind === :bounds_real
                formula = get!(propagation.real_formulas, index) do
                    _integer_real_filter_formula(constraint, cursor.scopes[index])
                end
                isnothing(formula) && continue
                isempty(free) && continue
                _integer_real_bounds_filter(formula, assignment, domains, free, propagation.bound_pairs_left, check_time)
            else
                _integer_bounds_filter(constraint, plan, assignment, domains, free, kind, check_time)
            end
            isnothing(filtered) && return index
            for (name, domain) in zip(free, filtered)
                old = domains[name]
                sum(_domain_cardinality, domain) == sum(_domain_cardinality, old) && continue
                push!(propagation.trail, (name, old))
                domains[name] = domain
                changed = true
            end
        end
    end
    return nothing
end

function _restore_integer_filtering!(propagation, domains, last_mark = last(propagation.marks))
    while length(propagation.trail) > last_mark
        name, domain = pop!(propagation.trail)
        domains[name] = domain
    end
    return nothing
end

function _filter_integer_singletons!(cursor, plan, assignment, domains, check_time)
    propagation = cursor.propagation
    arc = propagation.rules.arc
    changed = true
    while changed
        changed = false
        for name in cursor.order
            haskey(assignment, name) && continue
            domain = domains[name]
            supported = Set{DomainInteger}()
            position = [1]
            assignment[name] = _search_first(domain, false)
            try
                while true
                    check_time()
                    mark = length(propagation.trail)
                    failed = try
                        _filter_integer_branch!(cursor, plan, assignment, domains, arc, check_time)
                    finally
                        _restore_integer_filtering!(propagation, domains, mark)
                    end
                    isnothing(failed) && push!(supported, assignment[name])
                    _advance_search!(assignment, (name,), domains, position) || break
                end
            finally
                delete!(assignment, name)
            end
            isempty(supported) && return 0
            length(supported) == sum(_domain_cardinality, domain) && continue
            push!(propagation.trail, (name, domain))
            domains[name] = _integer_supported_domain(domain, supported, check_time)
            changed = true
        end
    end
    return nothing
end

function _integer_impact_priority(cursor, domains, name, width)
    values = get(cursor.impact, name, nothing)
    isnothing(values) && return 1.0
    baseline = inv(Float64(width))
    score = 1.0
    for (value, (residual, _)) in values
        _solution_domain_contains(domains[name], value) && (score += residual - baseline)
    end
    return max(0.0, score)
end

function _integer_adaptive_priority(cursor, assignment, domains, name, rule)
    occurrences = get(cursor.incident, name, ())
    active = 0
    weighted = big(0)
    for index in occurrences
        any(key -> key != name && !haskey(assignment, key), cursor.scopes[index]) || continue
        active += 1
        isnothing(cursor.weights) || (weighted += cursor.weights[index])
    end
    width = isnothing(cursor.refuted) && isnothing(cursor.activity) && isnothing(cursor.impact) ?
        cursor.widths[name] : sum(_domain_cardinality, domains[name])
    (; parts, maximize) = rule
    brelaz = !maximize && length(parts) >= 2 && parts[1] == "dom" && parts[2] == "ddeg"
    function score(criterion)
        criterion == "lexico" && return name
        criterion == "dom" && return width
        criterion == "activity" && return cursor.activity[name] / Float64(width)
        criterion == "impact" && return _integer_impact_priority(cursor, domains, name, width)
        criterion == "wdeg" && return weighted
        criterion == "ddeg" && return active
        return length(occurrences)
    end
    return ntuple(length(parts)) do i
        value = _integer_heuristic_score(score, parts[i])
        return brelaz && i == 2 ? -value : value
    end
end

function _integer_branch_variable(cursor, assignment, domains)
    name = cursor.order[findfirst(name -> !haskey(assignment, name), cursor.order)]
    isnothing(cursor.adaptive_rules) && return name
    rule = get(cursor.adaptive_rules, name, nothing)
    isnothing(rule) && return name
    decision = name in cursor.decisions
    best = _integer_adaptive_priority(cursor, assignment, domains, name, rule)
    for candidate in rule.group
        (candidate == name || haskey(assignment, candidate) || (candidate in cursor.decisions) != decision) && continue
        priority = _integer_adaptive_priority(cursor, assignment, domains, candidate, rule)
        if rule.maximize ? isless(best, priority) : isless(priority, best)
            name, best = candidate, priority
        end
    end
    return name
end

function _integer_conflict_checks(cursor, name, assignment)
    checks = Tuple{Int,Union{Nothing,String}}[]
    for index in get(cursor.incident, name, ())
        free = (key for key in cursor.scopes[index] if key != name && !haskey(assignment, key))
        neighbor = iterate(free)
        if isnothing(neighbor)
            push!(checks, (index, nothing))
        elseif isnothing(iterate(free, last(neighbor)))
            push!(checks, (index, first(neighbor)))
        end
    end
    return checks
end

function _integer_conflict_score(plan, checks, assignment, domains, check_time)
    score = big(0)
    for (index, neighbor) in checks
        check_time()
        constraint = plan.constraints[index]
        if isnothing(neighbor)
            score += !_verify_core_constraint(constraint, assignment, plan.domains)
            continue
        end
        assignment[neighbor] = _search_first(domains[neighbor], false)
        position = [1]
        try
            while true
                check_time()
                score += !_verify_core_constraint(constraint, assignment, plan.domains)
                _advance_search!(assignment, (neighbor,), domains, position) || break
            end
        finally
            delete!(assignment, neighbor)
        end
    end
    return score
end

function _next_integer_conflict_value!(cursor, plan, assignment, domains, name, order, tried, check_time)
    checks = _integer_conflict_checks(cursor, name, assignment)
    assignment[name] = _search_first(domains[name], false)
    position = [1]
    best = nothing
    value = nothing
    while true
        check_time()
        candidate = assignment[name]
        if candidate ∉ tried
            score = _integer_conflict_score(plan, checks, assignment, domains, check_time)
            if isnothing(best) || _integer_better(!order.maximize, score, best)
                value, best = candidate, score
            end
            iszero(score) && (!order.maximize || isempty(checks)) && break
        end
        _advance_search!(assignment, (name,), domains, position) || break
    end
    isnothing(value) && return false
    assignment[name] = value
    push!(tried, value)
    return true
end

function _integer_branch_random_value!(assignment, name, domains, original_domains, value_order, position, check_time;
    first_value = false)
    if first_value
        assignment[name] = _search_first(original_domains[name], value_order)
        _solution_domain_contains(domains[name], assignment[name]) && return true
    end
    values = Dict(name => value_order)
    while _advance_search!(assignment, (name,), original_domains, position, values)
        _solution_domain_contains(domains[name], assignment[name]) && return true
        check_time()
    end
    return false
end

function _integer_branch_frontier!(cursor, plan, assignment, domains, original_domains, value_orders, check_time)
    (; stack, positions, testing, scopes, incident, tried, propagation, refuted) = cursor
    if isempty(stack)
        _integer_hard_windows_hold(cursor.fixed_windows, assignment, plan.domains, check_time) || return false
    end
    while true
        check_time()
        _integer_restart_covered(cursor, assignment, domains, check_time) && return :covered
        marker = isnothing(propagation) ? 0 : length(propagation.trail)
        if !isempty(stack) && (isnothing(refuted) || !last(refuted))
            name = last(stack)
            windows = get(cursor.window_incident, name, ())
            _integer_hard_windows_hold(windows, assignment, plan.domains, check_time) || return false
            for index in get(incident, name, ())
                all(key -> haskey(assignment, key), scopes[index]) || continue
                _verify_core_constraint(plan.constraints[index], assignment, plan.domains) && continue
                isnothing(cursor.weights) || (cursor.weights[index] += 1)
                length(testing) < cursor.limit && name ∉ testing && push!(testing, name)
                isnothing(propagation) || _observe_integer_propagation!(cursor, assignment, domains, marker, true)
                return false
            end
        end
        if !isnothing(propagation)
            rules = propagation.rules
            if !propagation.preprocessed[]
                failed = _filter_integer_branch!(cursor, plan, assignment, domains, rules.preprocessing, check_time)
                isnothing(failed) || return false
                if rules.singleton_preprocessing
                    isnothing(_filter_integer_singletons!(cursor, plan, assignment, domains, check_time)) || return false
                end
                if !isnothing(rules.relational_preprocessing)
                    relations = _filter_integer_relational!(cursor, plan, assignment, domains,
                        rules.relational_preprocessing, check_time)
                    isnothing(relations) && return false
                    append!(propagation.preprocessed_relations, relations)
                end
                propagation.preprocessed[] = true
            end
            failed = _filter_integer_branch!(cursor, plan, assignment, domains, rules.search, check_time)
            if isnothing(failed) && rules.singleton_search
                failed = _filter_integer_singletons!(cursor, plan, assignment, domains, check_time)
            end
            if isnothing(failed) && !_integer_preprocessed_relations_hold(cursor, assignment, domains, check_time)
                failed = 0
            end
            if isnothing(failed) && !isnothing(rules.relational_search)
                relations = _filter_integer_relational!(cursor, plan, assignment, domains,
                    rules.relational_search, check_time)
                isnothing(relations) && (failed = 0)
            end
            _observe_integer_propagation!(cursor, assignment, domains, marker, !isnothing(failed))
            if !isnothing(failed)
                if !isnothing(cursor.weights) && !iszero(failed)
                    cursor.weights[failed] += 1
                end
                if !isempty(stack) && length(testing) < cursor.limit && last(stack) ∉ testing
                    push!(testing, last(stack))
                end
                return false
            end
        end
        _integer_restart_covered(cursor, assignment, domains, check_time) && return :covered
        length(assignment) == length(plan.names) && return _integer_constraints_hold(plan, assignment)
        next_conflict = findfirst(name -> !haskey(assignment, name), testing)
        name = if isnothing(next_conflict)
            # All priority decisions are consistent at this prefix.
            empty!(testing)
            _integer_branch_variable(cursor, assignment, domains)
        else
            testing[next_conflict]
        end
        value_order = _search_value_order(value_orders, name)
        seen = if value_order isa _ConflictIntegerOrder
            values = Set{DomainInteger}()
            _next_integer_conflict_value!(cursor, plan, assignment, domains, name, value_order, values, check_time)
            values
        else
            if isnothing(propagation) || !(value_order isa _RandomIntegerOrder)
                assignment[name] = _search_first(domains[name], value_order)
            else
                _integer_branch_random_value!(assignment, name, domains, original_domains, value_order, [1], check_time;
                    first_value = true)
            end
            nothing
        end
        push!(stack, name)
        push!(positions, 1)
        push!(tried, seen)
        isnothing(propagation) || push!(propagation.marks, length(propagation.trail))
        isnothing(refuted) || push!(refuted, false)
    end
end

function _advance_integer_branch!(cursor, plan, assignment, domains, original_domains, value_orders, check_time, budget_left)
    (; stack, positions, testing, tried, propagation, refuted) = cursor
    while !isempty(stack)
        name = last(stack)
        isnothing(propagation) || _restore_integer_filtering!(propagation, domains)
        seen = last(tried)
        value_order = _search_value_order(value_orders, name)
        advanced = if !isnothing(refuted)
            if !last(refuted)
                remaining = _exclude_integer_value(domains[name], assignment[name])
                if !isempty(remaining)
                    push!(propagation.trail, (name, domains[name]))
                    domains[name] = remaining
                    delete!(assignment, name)
                    refuted[end] = true
                    return true
                end
            end
            pop!(refuted)
            false
        elseif !isnothing(propagation) && value_order isa _RandomIntegerOrder
            _integer_branch_random_value!(assignment, name, domains, original_domains, value_order,
                @view(positions[end:end]), check_time)
        elseif isnothing(seen)
            _advance_search!(assignment, (name,), domains, @view(positions[end:end]), value_orders)
        elseif length(seen) == sum(_domain_cardinality, domains[name])
            false
        elseif !budget_left
            return true
        else
            _next_integer_conflict_value!(cursor, plan, assignment, domains, name,
                _search_value_order(value_orders, name), seen, check_time)
        end
        advanced && return true
        pop!(positions)
        pop!(stack)
        pop!(tried)
        isnothing(propagation) || pop!(propagation.marks)
        delete!(assignment, name)
        # After exhausting a conflict variable, test its parent as well.
        if name in testing && !isempty(stack) && length(testing) < cursor.limit
            parent = last(stack)
            parent ∉ testing && push!(testing, parent)
        end
    end
    return false
end

function _search_integer(plan, accept, started, max_assignments, time_limit_sec;
    find_first = false, search_domains = plan.domains, search_names = plan.names, value_orders = nothing,
    last_conflict = 0, adaptive_rules = nothing, decisions = nothing, filtering = nothing,
    max_bound_pairs = _DEFAULT_INTEGER_BOUND_PAIRS, max_relation_work = 100000)
    _is_xcsp_integer(max_relation_work) && 0 <= max_relation_work <= typemax(Int) ||
        throw(ArgumentError("invalid relational filtering work budget"))
    names = search_names
    domains = isnothing(filtering) ? search_domains : copy(search_domains)
    (; evaluate, better) = plan.objectives
    if any(isempty, values(domains))
        return (; status = :infeasible, assignment = nothing, objective_value = nothing,
            visited = 0, search_space = big(0), optimality_proven = false, infeasibility_proven = true)
    end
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
    conflicts = !isnothing(value_orders) && any(order -> order isa _ConflictIntegerOrder, values(value_orders))
    check_time = _integer_bound_deadline(started, time_limit_sec)
    hard_windows = try
        max_assignments > 0 && length(names) == length(plan.names) ?
            _integer_hard_windows(plan, check_time) : NamedTuple[]
    catch error
        error isa _IntegerBoundLimit || rethrow()
        return (; status = error.status, assignment = nothing, objective_value = nothing,
            visited = 0, search_space = space, optimality_proven = false, infeasibility_proven = false)
    end
    cursor = iszero(last_conflict) && isnothing(adaptive_rules) && !conflicts && isnothing(filtering) &&
        isempty(hard_windows) ? nothing :
        _integer_branch_cursor(plan, varying, assignment, last_conflict, domains, adaptive_rules, decisions,
            filtering, max_bound_pairs, max_relation_work; hard_windows)
    restarts = isnothing(cursor) ? nothing : cursor.restarts
    best = nothing
    best_assignment = nothing
    status = :assignment_limit
    visited = 0
    while visited < max_assignments
        if (time_ns() - started) / 1e9 >= time_limit_sec
            status = :time_limit
            break
        end
        visited += 1
        try
            feasible = isnothing(cursor) ? _integer_constraints_hold(plan, assignment) :
                _integer_branch_frontier!(cursor, plan, assignment, domains, search_domains, value_orders, check_time)
            if feasible === :covered
                visited -= 1
            elseif !isnothing(restarts)
                _record_integer_region!(cursor, assignment, domains, search_domains)
                if !feasible
                    restarts.failures += 1
                    if restarts.failures >= restarts.limit && !isempty(cursor.stack) && visited < max_assignments
                        _restart_integer_search!(cursor, assignment, domains)
                        continue
                    end
                end
            end
            if feasible === true && accept(assignment)
                if isnothing(evaluate) || find_first
                    best_assignment = copy(assignment)
                    status = :feasible
                    break
                end
                value = evaluate(assignment)
                if isnothing(best) || better(value, best)
                    best = value
                    best_assignment = copy(assignment)
                end
            end
            advanced = isnothing(cursor) ? _advance_search!(assignment, varying, domains, positions, value_orders) :
                _advance_integer_branch!(cursor, plan, assignment, domains, search_domains,
                    value_orders, check_time, visited < max_assignments)
            if !advanced
                status = isnothing(best_assignment) ? :infeasible : :optimal
                break
            end
        catch error
            if error isa _IntegerBoundLimit
                status = error.status
                break
            end
            if error isa _GrammarWorkLimit
                status = :resource_limit
                break
            end
            if error isa _RealSearchLimit
                status = :resource_limit
                break
            end
            error isa KeyError || rethrow()
            throw(ArgumentError("model references absent integer variable $(error.key)"))
        end
    end
    result = (; status, assignment = best_assignment, objective_value = best, visited, search_space = space,
        optimality_proven = status === :optimal, infeasibility_proven = status === :infeasible)
    return isnothing(restarts) ? result : merge(result, (; restart_count = restarts.count))
end

"""
    prepare_finite_integer_verifier(instance; max_assignments, max_variables=10000,
        max_grammar_work)

Prepare repeated feasibility checks of complete assignments to a finite integer
CSP or COP. Return scalar `variables` in declaration order, their exact integer
`values` in the same order, and a `feasible(assignment)` predicate. The predicate
checks the declared domains and all posted constraints. For a COP it checks
feasibility independently of objective values or optimality.

`local_relations()` returns the posted constraints as scoped predicates on
partial assignments. Each scope contains positions in `variables`. These
predicates use the original declared domains as context.

The product of domain sizes must fit `max_assignments` and the machine index
range before any domain is materialized.
`check_stop()` is called before preparation and during domain materialization.
"""
function prepare_finite_integer_verifier(instance::Instance; max_assignments::Integer,
    max_variables::Integer = 10000, max_grammar_work::Integer = _DEFAULT_GRAMMAR_WORK,
    check_stop = Returns(nothing))
    max_assignments > 0 || throw(ArgumentError("assignment budget must be positive"))
    prepared = prepare_integer_relations(instance; max_variables, max_grammar_work,
        max_assignments, max_domain_values=typemax(Int), check_stop)
    return (; prepared.variables, prepared.values, prepared.feasible, prepared.local_relations)
end

# Solvers that post local relations do not enumerate the Cartesian product.
# Bound the explicit domain storage separately from exhaustive verification.
"""
    prepare_integer_relations(instance; max_variables=10000, max_domain_values=1000000, ...)

Prepare a finite-domain CSP or COP for solvers that post individual relations.
The result contains ordered variable names, their values, prepared constraints,
a feasibility predicate and a `local_relations()` factory. Each relation provides
a scope of variable indices and a predicate accepting a name-to-value mapping.
The storage budget counts domain entries across variables. The optional
`max_assignments` budget bounds the Cartesian product without constructing it.
"""
function prepare_integer_relations(instance; max_variables=10000, max_grammar_work=_DEFAULT_GRAMMAR_WORK,
        max_assignments=nothing, max_domain_values=1_000_000, check_stop=Returns(nothing))
    _is_xcsp_integer(max_domain_values) && 0 <= max_domain_values <= typemax(Int) ||
        throw(ArgumentError("invalid domain storage budget"))
    check_stop()
    plan = _prepare_integer_search(instance, max_variables; max_grammar_work)
    domain(name) = plan.domains[name]
    widths = map(plan.names) do name
        check_stop()
        sum(_domain_cardinality, domain(name); init=big(0))
    end
    sum(widths; init=big(0)) <= max_domain_values ||
        throw(ArgumentError("XCSP3 domains exceed storage budget"))
    if !isnothing(max_assignments)
        prod(widths; init = big(1)) <= min(max_assignments, typemax(Int)) ||
            throw(ArgumentError("XCSP3 domains exceed assignment budget"))
    end
    values = map(plan.names) do name
        result = BigInt[]
        for entry in domain(name)
            lower, upper = _domain_bounds(entry)
            for value in big(lower):big(upper)
                check_stop()
                push!(result, value)
            end
        end
        return result
    end
    feasible(assignment) = _valid_valued_assignment(plan, assignment) &&
        _integer_constraints_hold(plan, assignment)
    function local_relations()
        positions = Dict(name => i for (i, name) in enumerate(plan.names))
        return map(plan.constraints) do constraint
            names = Set{String}()
            _quantified_scope!(names, constraint, plan.domains, identity)
            scope = Tuple(sort!([positions[name] for name in names]))
            accepts(assignment) = _verify_core_constraint(constraint, assignment, plan.domains)
            return (; scope, accepts)
        end
    end
    return (; variables = copy(plan.names), values, feasible, local_relations, plan.constraints)
end

"""
    verify_integer_assignment(instance, assignment; objective_value=nothing,
        require_optimality=false, max_assignments=10000, max_variables=10000, time_limit_sec=1.0)

Check an integer assignment and its optional scalar cost or objective vector.
Unused variables with nonempty domains may be omitted or assigned `nothing`.
With `require_optimality=true`, search a finite enclosure of the
domains for a strictly better or dominating feasible assignment. An endpoint
that remains infinite leaves the optimality claim unproved.
"""
function verify_integer_assignment(instance::Instance, assignment::AbstractDict;
    objective_value=nothing, require_optimality::Bool=false, max_assignments::Integer=10000,
    max_variables::Integer=10000, time_limit_sec::Real=1.0, max_grammar_work::Integer=_DEFAULT_GRAMMAR_WORK,
    max_bound_pairs::Integer=_DEFAULT_INTEGER_BOUND_PAIRS)
    started = time_ns()
    _validate_valued_search_limits(max_assignments, time_limit_sec)
    _validate_integer_bound_pairs(max_bound_pairs)
    plan = _prepare_integer_search(instance, max_variables; max_grammar_work,
        domain_type = _integer_witness_domain_type(instance))
    all(name -> haskey(plan.domains, name), keys(assignment)) || return false
    omitted = Set{String}()
    for name in plan.names
        domain = plan.domains[name]
        value = get(assignment, name, nothing)
        if isnothing(value)
            isempty(domain isa Domain ? domain : domain.intervals) && return false
            push!(omitted, name)
        else
            _is_xcsp_integer(value) && _solution_domain_contains(domain, value) || return false
        end
    end
    layouts = _solution_array_layouts(instance)
    if !isempty(omitted)
        scope = _integer_witness_scope(plan.constraints, instance.objectives, layouts, plan.domains, Returns(nothing))
        isdisjoint(omitted, scope) || return false
    end
    _integer_constraints_hold(plan, assignment) || return false
    (; evaluate, improves) = plan.objectives
    score = isnothing(evaluate) ? nothing : evaluate(assignment)
    isnothing(objective_value) || _integer_cost_matches(score, objective_value) || return false
    require_optimality || return true
    isnothing(score) && return false
    finite, names = try
        check_time = _integer_bound_deadline(started, time_limit_sec)
        projected = _integer_proof_domains(plan.constraints, instance.objectives, layouts, plan.domains,
            assignment, check_time)
        names = filter(name -> haskey(projected, name), plan.names)
        _finite_integer_search_domains(merge(plan, (; names, domains = projected)); max_bound_pairs, check_time), names
    catch error
        error isa _IntegerBoundLimit || rethrow()
        return false
    end
    isnothing(finite) && return false
    accept(alternative) = improves(evaluate(alternative), score)
    result = _search_integer(plan, accept, started, max_assignments, time_limit_sec;
        find_first=true, search_domains=finite, search_names=names)
    return result.infeasibility_proven
end

@testitem "XCSP3 exact search derives finite bounds for unbounded declarations" tags=[:solver] begin
    using XCSP3
    origin = big(typemax(Int)) + 10
    source = """
        <instance format="XCSP3" type="COP">
          <variables>
            <var id="x">-infinity..-10 $origin..+infinity</var>
            <var id="y">0..+infinity</var><var id="f">0</var>
          </variables>
          <constraints>
            <intension>and(ge(sqr(y),0),le(y,sub(x,$origin)))</intension>
            <sum><list>x f</list><coeffs>-2 1</coeffs><condition>(lt,$(-2origin+1))</condition></sum>
            <intension>lt(mul(2,x),$(2origin+5))</intension>
            <intension reifiedBy="f">lt(x,$origin)</intension>
            <intension>or(lt(x,$origin),ge(x,$origin))</intension>
          </constraints>
          <objectives><maximize>add(mul(3,x),y)</maximize></objectives>
        </instance>
        """
    original = parse_instance(source)
    expected = Dict("x" => origin + 2, "y" => 2, "f" => 0)
    cost = 3origin + 8
    for model in (original, parse_instance(write_instance(original; preserve_structure = false)),
            parse_instance_json(write_instance_json(original)))
        result = solve_integer(model; max_assignments = 9, time_limit_sec = 60)
        @test result.optimality_proven && result.objective_value == cost
        @test result.assignment == expected && result.search_domains_derived
        @test result.visited == result.search_space == 9
        @test verify_integer_assignment(model, expected; objective_value = cost, require_optimality = true,
            max_assignments = 9, time_limit_sec = 60)
        witness = IntegerSolution(:optimum, ["x", "y", "f"], [origin+2, 2, 0]; cost)
        @test verify_solution(model, witness; optimality_budget = 9, time_limit_sec = 60.0).optimality === :proven
        @test verify_solution(model, witness; optimality_budget = 8, time_limit_sec = 60.0).optimality === :budget_exceeded
        @test !solve_integer(model; max_assignments = 8, time_limit_sec = 60).optimality_proven
    end
    no_upper = parse_instance(replace(source, "<intension>lt(mul(2,x),$(2origin+5))</intension>" => ""))
    @test_throws ArgumentError solve_integer(no_upper; time_limit_sec = 60)
    @test !verify_integer_assignment(no_upper, expected; require_optimality = true)
    contradiction = parse_instance(replace(source,
        "lt(mul(2,x),$(2origin+5))" => "lt(mul(2,x),$(2origin-1))"))
    @test solve_integer(contradiction; time_limit_sec = 60).infeasibility_proven

    original_order = parse_instance("""
        <instance format="XCSP3" type="CSP">
          <variables><var id="x">0..+infinity</var><var id="y">0..+infinity</var></variables>
          <constraints><precedence>x y</precedence>
            <instantiation><list>x y</list><values>1 1</values></instantiation>
          </constraints>
        </instance>
        """)
    @test solve_integer(original_order; time_limit_sec = 60).infeasibility_proven
end

@testitem "XCSP3 projects coupled affine bounds for open integer domains" tags=[:solver] begin
    using XCSP3
    source = """
        <instance format="XCSP3" type="COP">
          <variables><var id="x">-infinity..+infinity</var><var id="y">-infinity..+infinity</var></variables>
          <constraints>
            <intension>and(ge(add(x,y),0),lt(add(x,y),4))</intension>
            <sum><list>x y</list><coeffs>1 -1</coeffs><condition>(in,-2..2)</condition></sum>
          </constraints>
          <objectives><maximize>add(mul(2,x),y)</maximize></objectives>
        </instance>
        """
    model = parse_instance(source)
    for (instance, space, x, cost) in ((model, 16, 2, 5),
            (parse_instance(replace(source, "lt(add(x,y),4)" => "le(add(x,y),4)")), 25, 3, 7))
        result = solve_integer(instance; max_assignments = space, time_limit_sec = 60)
        expected = Dict("x" => x, "y" => 1)
        @test result.optimality_proven && result.search_domains_derived
        @test result.assignment == expected && result.objective_value == cost
        @test result.search_space == result.visited == space
        @test verify_integer_assignment(instance, expected; objective_value = cost,
            require_optimality = true, max_assignments = space, time_limit_sec = 60)
        witness = IntegerSolution(:optimum, ["x", "y"], [x, 1]; cost)
        @test verify_solution(instance, witness; optimality_budget = space).optimality === :proven
    end
    unbounded = parse_instance(replace(source,
        "<sum><list>x y</list><coeffs>1 -1</coeffs><condition>(in,-2..2)</condition></sum>" => ""))
    @test_throws ArgumentError solve_integer(unbounded; time_limit_sec = 60)
    @test verify_solution(unbounded, IntegerSolution(:optimum, ["x", "y"], [2, 1]; cost = 5)).optimality === :unverified
    contradiction = parse_instance(replace(source,
        "<coeffs>1 -1</coeffs><condition>(in,-2..2)" => "<condition>(ge,4)"))
    result = solve_integer(contradiction; time_limit_sec = 60)
    @test result.infeasibility_proven && result.visited == 0
    limited = solve_integer(model; max_bound_pairs = 0, time_limit_sec = 60)
    @test limited.status === :resource_limit && limited.visited == 0 && isnothing(limited.search_space)
    @test !limited.optimality_proven && !limited.infeasibility_proven
    @test solve_integer(model; time_limit_sec = 0).status === :time_limit
    @test_throws ArgumentError solve_integer(model; max_bound_pairs = -1)
    point = Dict("x" => 2, "y" => 1)
    @test verify_integer_assignment(model, point; max_bound_pairs = 0)
    @test !verify_integer_assignment(model, point; require_optimality = true, max_bound_pairs = 0,
        time_limit_sec = 60)
    witness = IntegerSolution(:optimum, ["x", "y"], [2, 1]; cost = 5)
    @test verify_solution(model, witness; optimality_budget = 16, time_limit_sec = 60.0, max_bound_pairs = 0).optimality === :budget_exceeded
end

@testitem "XCSP3 finite objective combinations preserve exact costs and distinguish dominance" tags=[:integer_multiobjective] begin
    large = big(typemax(Int)) + 1
    xml = """
        <instance format="XCSP3" type="COP">
          <variables><var id="x">0..2</var><var id="y">0..2</var></variables>
          <constraints><intension>ge(add(x,y),2)</intension></constraints>
          <objectives combination="lexico">
            <minimize>add(x,$large)</minimize><maximize>neg(y)</maximize>
          </objectives>
        </instance>
        """
    original = parse_instance(xml)
    candidate = Dict("x" => 1, "y" => 1)
    for model in (original, parse_instance(write_instance(original; preserve_structure=false)),
            parse_instance_json(write_instance_json(original; preserve_structure=false)))
        result = solve_integer(model; time_limit_sec=60)
        @test result.status === :optimal && result.objective_combination === :lexico && !result.pareto_proven
        @test result.assignment == Dict("x" => 0, "y" => 2)
        @test result.optimality_proven && result.objective_value == [large, -2]
        @test verify_integer_assignment(model, result.assignment;
            objective_value=result.objective_value, require_optimality=true, time_limit_sec=60)
        @test verify_integer_assignment(model, candidate; objective_value=[large+1, -1], time_limit_sec=60)
        @test !verify_integer_assignment(model, candidate; objective_value=[large+1, missing], time_limit_sec=60)
        @test !verify_integer_assignment(model, candidate; require_optimality=true, time_limit_sec=60)
        @test !verify_integer_assignment(model, result.assignment;
            require_optimality=true, max_assignments=1, time_limit_sec=60)
    end
    for input in (replace(xml, " combination=\"lexico\"" => ""), replace(xml, "lexico" => "pareto"))
        model = parse_instance(input)
        result = solve_integer(model; time_limit_sec=60)
        @test result.status === :pareto_optimal && result.optimality_proven && result.pareto_proven
        @test result.objective_combination === :pareto
        @test verify_integer_assignment(model, candidate;
            objective_value=[large+1, -1], require_optimality=true, time_limit_sec=60)
        @test !verify_integer_assignment(model, Dict("x" => 2, "y" => 2);
            require_optimality=true, time_limit_sec=60)
        @test !verify_integer_assignment(model, Dict("x" => 1, "y" => 3); time_limit_sec=60)
        limited = solve_integer(model; max_assignments=3, time_limit_sec=60)
        @test limited.status === :assignment_limit && !limited.pareto_proven && !isnothing(limited.assignment)
    end
    impossible = parse_instance(replace(xml, "ge(add(x,y),2)" => "ge(add(x,y),5)"))
    @test solve_integer(impossible; time_limit_sec=60).infeasibility_proven
    @test_throws ArgumentError solve_integer(parse_instance(replace(xml, "lexico" => "other")))
    specialized = parse_instance(replace(xml, "<minimize>add(x,$large)</minimize>" =>
        "<maximize type=\"lex\"><list>x y</list></maximize>"))
    result = solve_integer(specialized; time_limit_sec=60)
    @test result.objective_value == [(2, 2), -2] && result.optimality_proven
    @test verify_integer_assignment(specialized, result.assignment;
        objective_value=[(2, 2), -2], require_optimality=true, time_limit_sec=60)
end

@testitem "Bounded exhaustive XCSP3 integer reference search" tags=[:core, :solver] begin
    using XCSP3

    large = big(typemax(Int)) + 1
    xml = """
        <instance format="XCSP3" type="COP">
          <variables>
            <var id="x">$large..$(large+1)</var>
            <var id="y" as="x"/>
            <array id="a" size="[2]" startIndex="1"><domain for="a[2]">1</domain></array>
          </variables>
          <constraints>
            <allDifferent>x y</allDifferent>
            <sum><list>x y a[2]</list><condition>(in,$(2large+2)..$(2large+2))</condition></sum>
          </constraints>
          <objectives><minimize>x</minimize></objectives>
        </instance>
        """
    model = parse_instance(xml)
    exact = solve_integer(model; max_assignments = 4, time_limit_sec = 60)
    @test exact.status === :optimal
    @test exact.optimality_proven && !exact.infeasibility_proven
    @test exact.objective_value == large
    @test exact.assignment == Dict("x" => large, "y" => large+1, "a[2]" => 1)
    @test exact.visited == exact.search_space == 4
    expected = IntegerSolution(:optimum, ["x","y","a[2]"], [large,large+1,1]; cost = large)
    @test verify_solution(model, expected; optimality_budget = 4, time_limit_sec = 60.0).optimality === :proven
    limited = solve_integer(model; max_assignments = 2, time_limit_sec = 60)
    @test limited.status === :assignment_limit
    @test limited.objective_value == large+1 && !limited.optimality_proven
    @test solve_integer(model; time_limit_sec = 0).status === :time_limit
    @test_throws ArgumentError solve_integer(model; max_variables = 3)
    impossible = parse_instance(replace(xml, "in,$(2large+2)..$(2large+2)" => "gt,$(2large+2)"))
    @test solve_integer(impossible; max_assignments = 4, time_limit_sec = 60).infeasibility_proven
    @test !solve_integer(impossible; max_assignments = 3, time_limit_sec = 60).infeasibility_proven
    lex = parse_instance(replace(xml, "<minimize>x</minimize>" =>
        "<maximize type=\"lex\"><list>x y</list></maximize>"))
    @test solve_integer(lex; max_assignments = 4, time_limit_sec = 60).objective_value == (large+1, large)
    wrong = parse_instance(replace(xml, "x y a[2]</list>" => "x y a[1]</list>"))
    @test_throws ArgumentError solve_integer(wrong; time_limit_sec = 60)
    csp = parse_instance(replace(xml, "type=\"COP\"" => "type=\"CSP\"",
        "<objectives><minimize>x</minimize></objectives>" => ""))
    @test solve_integer(csp; max_assignments = 2, time_limit_sec = 60).status === :feasible
    crossing = parse_instance("""
        <instance format="XCSP3" type="COP">
          <variables><var id="x">$(typemax(Int))..$large</var></variables><constraints/>
          <objectives><maximize>x</maximize></objectives>
        </instance>
        """)
    @test solve_integer(crossing; max_assignments = 2, time_limit_sec = 60).objective_value == large
end

@testitem "XCSP3 static variable and value advice directs exact search" tags=[:annotations, :static_integer_search_order] begin
    using XCSP3
    large = big(typemax(Int)) + 3
    source = """
        <instance format="XCSP3" type="CSP">
          <variables><var id="a">0..2</var><var id="b">0..2</var></variables>
          <constraints><intension>or(and(eq(a,1),eq(b,1)),and(eq(a,2),eq(b,0)))</intension></constraints>
          <annotations>
            <varHeuristic><static>a b</static></varHeuristic>
            <valHeuristic><static order="$large 2 1">a</static><static order="1">b</static></valHeuristic>
          </annotations>
        </instance>
        """
    model = parse_instance(source)
    expected = Dict("a" => 2, "b" => 0)
    for instance in (model, parse_instance(write_instance(model; preserve_structure = false)),
            parse_instance_json(write_instance_json(model)))
        answer = solve_integer(instance; max_assignments = 2, time_limit_sec = 60)
        @test answer.status === :feasible && answer.visited == 2 && answer.search_space == 9
        @test answer.assignment == expected && verify_integer_assignment(instance, expected)
    end
    flipped = parse_instance(replace(source, "<static>a b" => "<static>b a"))
    @test solve_integer(flipped; max_assignments = 2, time_limit_sec = 60).assignment == Dict("a" => 1, "b" => 1)
    unoriented = parse_instance(replace(source, r"(?s)<annotations>.*?</annotations>" => ""))
    @test solve_integer(unoriented; max_assignments = 2, time_limit_sec = 60).status === :assignment_limit
    impossible = parse_instance(replace(source, r"or\(and.*\)\)</intension>" => "lt(a,0)</intension>"))
    proof = solve_integer(impossible; max_assignments = 9, time_limit_sec = 60,
        check_difference_cycles = false)
    @test proof.infeasibility_proven && proof.visited == proof.search_space == 9

    wide = parse_instance("""
        <instance format="XCSP3" type="COP"><variables><var id="x">$(typemin(Int))..$large</var></variables>
          <constraints/><objectives><maximize>x</maximize></objectives>
          <annotations><valHeuristic><static order="$large $(typemin(Int))">x</static></valHeuristic></annotations>
        </instance>
        """)
    prefix = solve_integer(wide; max_assignments = 1, time_limit_sec = 60)
    @test prefix.objective_value == large && !prefix.optimality_proven
    @test prefix.search_space == large - typemin(Int) + 1
end

@testitem "XCSP3 lexical domain and numeric value advice orders finite search" tags=[:annotations, :integer_lexical_variable_order, :integer_domain_size_variable_order, :integer_numeric_value_order] begin
    using XCSP3
    model = """
        <instance format="XCSP3" type="CSP">
          <variables><var id="x">0..1</var><var id="y">0..2</var></variables>
          <constraints><intension>eq(add(x,y),1)</intension></constraints>
          <annotations><varHeuristic><TAG type="TYPE"/></varHeuristic></annotations>
        </instance>
        """
    for criterion in ("dom", "lexico"), direction in ("min", "max")
        instance = parse_instance(replace(model, "TAG" => direction, "TYPE" => criterion))
        expected = direction == "min" ? Dict("x" => 0, "y" => 1) : Dict("x" => 1, "y" => 0)
        result = solve_integer(parse_instance_json(write_instance_json(instance));
            max_assignments = 2, time_limit_sec = 60)
        @test result.visited == 2 && result.assignment == expected
        @test verify_integer_assignment(instance, result.assignment)
    end
    crossing = big(typemin(Int)) - 1
    source = """
        <instance format="XCSP3" type="COP"><variables>
          <var id="a">0..1</var><var id="x">$crossing..$(typemin(Int)) 5</var>
        </variables><constraints/><objectives><minimize>x</minimize></objectives>
        <annotations><varHeuristic><static>a x</static></varHeuristic>
          <valHeuristic><min type="value">a</min><max type="value"/></valHeuristic>
        </annotations></instance>
        """
    instance = parse_instance(write_instance(parse_instance(source); preserve_structure = false))
    for (budget, expected) in enumerate((5, typemin(Int), crossing))
        result = solve_integer(instance; max_assignments = budget, time_limit_sec = 60)
        @test result.visited == budget && result.search_space == 6
        @test result.assignment == Dict("a" => 0, "x" => expected)
    end
    full = solve_integer(instance; max_assignments = 6, time_limit_sec = 60)
    @test full.optimality_proven && full.visited == 6 && full.objective_value == crossing
    @test verify_integer_assignment(instance, full.assignment; require_optimality = true, time_limit_sec = 60)

    weighted = parse_instance("""
        <instance format="XCSP3" type="WCSP"><variables><var id="x">0 2..3</var></variables>
          <constraints ub="8"><intension type="soft">dist(x,3)</intension></constraints>
          <annotations><valHeuristic><max type="value"/></valHeuristic></annotations>
        </instance>
        """)
    result = solve_weighted(weighted; max_assignments = 1, time_limit_sec = 60)
    @test result.assignment == Dict("x" => 3) && result.objective_value == 0 && !result.optimality_proven
    @test verify_weighted_solution(weighted, result.assignment, result.objective_value)
    full_weighted = solve_weighted(weighted; max_assignments = 3, time_limit_sec = 60)
    @test full_weighted.optimality_proven && full_weighted.visited == 3 && full_weighted.objective_value == 0
end

@testitem "XCSP3 static degree and exact ratios honor constraint scope and tie breaks" tags=[:annotations, :integer_static_variable_degree, :integer_domain_degree_ratio, :integer_heuristic_tie_breaks] begin
    using XCSP3
    source = """
        <instance format="XCSP3" type="CSP"><variables>
          <var id="x">0..1</var><var id="y">0..2</var>
        </variables><constraints>
          <intension>eq(add(x,y),1)</intension>
          <group><intension>le(%0,%1)</intension><args>y 2</args><args>y 2</args></group>
        </constraints><annotations><varHeuristic><TAG type="TYPE"/></varHeuristic></annotations></instance>
        """
    for (direction, criterion, yfirst) in (("max", "deg", true), ("min", "deg", false),
            ("min", "dom / deg", true), ("max", "dom/deg", false))
        instance = parse_instance(replace(source, "TAG" => direction, "TYPE" => criterion))
        expected = yfirst ? Dict("x" => 1, "y" => 0) : Dict("x" => 0, "y" => 1)
        for model in (instance, parse_instance(write_instance(instance; preserve_structure = false)),
                parse_instance_json(write_instance_json(instance)))
            result = solve_integer(model; max_assignments = 2, time_limit_sec = 60)
            @test result.assignment == expected && result.visited == 2
            @test verify_integer_assignment(model, result.assignment)
        end
    end
    tied = replace(source, r"(?s)<group>.*?</group>" => "", "TAG" => "min", "TYPE" => "deg + lexico")
    tied_model = parse_instance(tied)
    result = solve_integer(tied_model; max_assignments = 2, time_limit_sec = 60)
    @test result.assignment == Dict("x" => 0, "y" => 1)
    @test verify_integer_assignment(tied_model, result.assignment)
end

@testitem "XCSP3 last-conflict advice tests failed variables before the default order" tags=[:annotations, :integer_last_conflict_search] begin
    source = """
        <instance format="XCSP3" type="CSP"><variables>
          <var id="a">0..1</var><var id="b">0..1</var><var id="c">0..1</var>
        </variables><constraints>
          <extension><list>a c</list><supports>(1,0)(1,1)</supports></extension>
          <intension>or(eq(b,1),eq(c,1))</intension>
        </constraints><annotations><varHeuristic lc="0"><static>a b c</static></varHeuristic></annotations></instance>
        """
    plain = solve_integer(parse_instance(source); time_limit_sec=60)
    @test plain.assignment == Dict("a"=>1,"b"=>0,"c"=>1)
    for size in (1, 2, big(typemax(Int)) + 1)
        instance = parse_instance(replace(source, "lc=\"0\"" => "lc=\"$size\""))
        instance = parse_instance_json(write_instance_json(instance; preserve_structure=false))
        result = solve_integer(instance; time_limit_sec=60)
        @test result.assignment == Dict("a"=>1,"b"=>1,"c"=>0)
        @test verify_integer_assignment(instance, result.assignment)
        limited = solve_integer(instance; max_assignments=1, time_limit_sec=60)
        @test limited.status == :assignment_limit && limited.visited == 1 && !limited.infeasibility_proven
    end
    cop = replace(source, "type=\"CSP\"" => "type=\"COP\"", "<annotations>" =>
        "<objectives><minimize>add(b,c)</minimize></objectives><annotations>", "lc=\"0\"" => "lc=\"2\"")
    optimum = solve_integer(parse_instance(cop); time_limit_sec=60)
    @test optimum.optimality_proven && optimum.objective_value == 1
    impossible = parse_instance(replace(source, "(1,0)(1,1)" => "(0,0)",
        "or(eq(b,1),eq(c,1))" => "eq(c,1)", "lc=\"0\"" => "lc=\"2\""))
    result = solve_integer(impossible; time_limit_sec=60)
    @test result.infeasibility_proven && result.visited < result.search_space
end

@testitem "XCSP3 weighted degree learns from failed integer decisions" tags=[:annotations, :integer_weighted_degree_search] begin
    source = """
        <instance format="XCSP3" type="CSP"><variables>
          <var id="a">0..1</var><var id="x">0..1</var><var id="y">0..1</var><var id="z">0..1</var>
        </variables><constraints>
          <intension>or(eq(a,1),ne(add(x,z),add(x,z)))</intension>
          <intension>or(eq(x,1),eq(y,1))</intension>
          <intension>ge(add(y,z),0)</intension>
        </constraints><annotations><varHeuristic><static>a</static>
          <max type="ddeg">x y</max></varHeuristic></annotations></instance>
        """
    base = solve_integer(parse_instance(source); time_limit_sec=60)
    @test base.assignment == Dict("a"=>1,"x"=>1,"y"=>0,"z"=>0)
    for rule in ("<max type=\"wdeg\">x y</max>", "<min type=\"dom/wdeg\">x y</min>",
            "<min type=\"dom+dom/wdeg\">x y</min>")
        instance = parse_instance(replace(source, "<max type=\"ddeg\">x y</max>" => rule))
        model = parse_instance_json(write_instance_json(instance; preserve_structure=false))
        result = solve_integer(model; time_limit_sec=60)
        @test result.assignment == Dict("a"=>1,"x"=>0,"y"=>1,"z"=>0)
        @test verify_integer_assignment(model, result.assignment)
        limited = solve_integer(model; max_assignments=1, time_limit_sec=60)
        @test limited.status == :assignment_limit && !limited.infeasibility_proven
    end
    cop = replace(source, "type=\"CSP\"" => "type=\"COP\"", "type=\"ddeg\"" => "type=\"wdeg\"",
        "<annotations>" => "<objectives><minimize>add(x,y)</minimize></objectives><annotations>")
    optimum = solve_integer(parse_instance(cop); time_limit_sec=60)
    @test optimum.optimality_proven && optimum.objective_value == 1
end

@testitem "XCSP3 orders integer values by conflicts with neighbors" tags=[:annotations, :integer_conflict_value_order] begin
    for candidate in (0, big(typemax(Int)) + 10)
        source = """
            <instance format="XCSP3" type="CSP"><variables>
              <var id="x">$candidate..$(candidate+1)</var><var id="y">0..2</var>
            </variables><constraints>
              <extension><list>x y</list><supports>($candidate,2)($(candidate+1),*)</supports></extension>
            </constraints><annotations>
              <varHeuristic><static>x y</static></varHeuristic>
              <valHeuristic><min type="conflicts">x</min></valHeuristic>
            </annotations></instance>
            """
        least = parse_instance(source)
        most = parse_instance(replace(source, "<min type=\"conflicts\">x</min>" => "<max type=\"conflicts\"/>"))
        first_least = solve_integer(least; max_assignments=1, time_limit_sec=60)
        @test first_least.assignment == Dict("x"=>candidate+1,"y"=>0)
        @test verify_integer_assignment(least, first_least.assignment)
        @test solve_integer(most; max_assignments=1, time_limit_sec=60).status == :assignment_limit
        replay = parse_instance_json(write_instance_json(most; preserve_structure=false))
        @test solve_integer(replay; time_limit_sec=60).assignment == Dict("x"=>candidate,"y"=>2)
        cop = parse_instance(replace(source, "type=\"CSP\"" => "type=\"COP\"", "<annotations>" =>
            "<objectives><minimize>x</minimize></objectives><annotations>"))
        best = solve_integer(cop; time_limit_sec=60)
        @test best.optimality_proven && best.objective_value == candidate
    end
end

@testitem "XCSP3 forward checking filters domains and restores sibling branches" tags=[:annotations, :integer_named_forward_checking, :integer_default_arc_consistency, :integer_forward_checking_delay] begin
    source = """
        <instance format="XCSP3" type="CSP"><variables>
          <var id="x">0..1</var><var id="y">0..2</var>
        </variables><constraints><extension id="allowed"><list>x y</list>
          <supports>(0,2)(1,*)</supports></extension></constraints><annotations>
          <varHeuristic><static>x y</static></varHeuristic>
          <filtering type="FC">allowed</filtering>
        </annotations></instance>
        """
    for rule in ("<filtering type=\"FC\">allowed</filtering>", "<filtering type=\"FC\"/>",
            "<filtering type=\"AC\"/>", "<filtering type=\"FC\" delay=\"3\">allowed</filtering>")
        instance = parse_instance(replace(source, "<filtering type=\"FC\">allowed</filtering>" => rule))
        replay = parse_instance_json(write_instance_json(instance; preserve_structure=false))
        result = solve_integer(replay; max_assignments=1, time_limit_sec=60)
        @test result.assignment == Dict("x"=>0,"y"=>2)
        @test verify_integer_assignment(replay, result.assignment)
    end
    delayed = parse_instance(replace(source, "type=\"FC\"" => "type=\"FC\" delay=\"1\""))
    @test solve_integer(delayed; max_assignments=1, time_limit_sec=60).status == :assignment_limit
    overridden = parse_instance(replace(source, "<filtering type=\"FC\">allowed</filtering>" =>
        "<filtering type=\"FC\" delay=\"1\">allowed</filtering><filtering type=\"AC\"/>"))
    @test solve_integer(overridden; max_assignments=1, time_limit_sec=60).status == :assignment_limit
    cop = parse_instance(replace(source, "type=\"CSP\"" => "type=\"COP\"", "<annotations>" =>
        "<objectives><minimize>y</minimize></objectives><annotations><valHeuristic><random>y</random></valHeuristic>"))
    for seed in 1:3
        best = solve_integer(cop; seed, time_limit_sec=60)
        @test best.optimality_proven && best.assignment == Dict("x"=>1,"y"=>0)
    end
    impossible = parse_instance(replace(source, "(0,2)(1,*)" => "(0,2)(1,2)",
        "</extension></constraints>" => "</extension><intension>ne(y,2)</intension></constraints>",
        "<filtering type=\"FC\">allowed</filtering>" => "<filtering type=\"AC\"/>"))
    result = solve_integer(impossible; max_assignments=1, time_limit_sec=60)
    @test result.infeasibility_proven && result.visited == 1
end

@testitem "XCSP3 distinguishes integer bounds consistencies across domain holes" tags=[:annotations, :integer_bounds_domain_consistency, :integer_bounds_integer_consistency] begin
    source = """
        <instance format="XCSP3" type="CSP"><variables>
          <var id="x">0 2</var><var id="y">0 2</var>
        </variables><constraints><intension id="gaps">
          or(and(ne(x,1),eq(y,1)),and(eq(x,1),ne(y,1)))</intension>
        </constraints><annotations><filtering type="boundsD">gaps</filtering></annotations></instance>
        """
    sparse = parse_instance(source)
    hull = parse_instance(replace(source, "boundsD" => "boundsZ"))
    result_d = solve_integer(sparse; max_assignments=1, time_limit_sec=60)
    @test result_d.infeasibility_proven && result_d.visited == 1
    replay = parse_instance_json(write_instance_json(hull; preserve_structure=false))
    result_z = solve_integer(replay; max_assignments=1, time_limit_sec=60)
    @test result_z.status == :assignment_limit && !result_z.infeasibility_proven
    @test solve_integer(replay; time_limit_sec=60).infeasibility_proven

    cop = """
        <instance format="XCSP3" type="COP"><variables><var id="x">0..2</var></variables>
        <constraints><intension>eq(sqr(sub(x,1)),1)</intension></constraints>
        <objectives><maximize>x</maximize></objectives>
        <annotations><filtering type="boundsD"/></annotations></instance>
        """
    bounds_model = parse_instance(cop)
    bounds = solve_integer(bounds_model; time_limit_sec=60)
    arc = solve_integer(parse_instance(replace(cop, "boundsD" => "AC")); time_limit_sec=60)
    @test bounds.optimality_proven && arc.optimality_proven
    @test bounds.objective_value == arc.objective_value == 2
    @test bounds.visited == 3 && arc.visited == 2
    @test verify_integer_assignment(bounds_model, bounds.assignment; objective_value=2)
    division = parse_instance("""
        <instance format="XCSP3" type="COP"><variables>
          <var id="x">0..1</var><var id="y">-1 1</var>
        </variables><constraints><intension>eq(div(x,y),0)</intension></constraints>
        <objectives><maximize>x</maximize></objectives>
        <annotations><filtering type="boundsZ"/></annotations></instance>
        """)
    optimum = solve_integer(division; time_limit_sec=60)
    @test optimum.optimality_proven && optimum.objective_value == 0
    @test verify_integer_assignment(division, optimum.assignment; objective_value=0)
end

@testitem "XCSP3 boundsR projects affine real supports onto integer endpoints" tags=[:annotations, :integer_affine_bounds_real_consistency] begin
    source = """
        <instance format="XCSP3" type="CSP"><variables>
          <var id="x">0..1</var><var id="y">0..1</var><var id="z">0..1</var>
        </variables><constraints><sum id="odd"><list>x y z</list><coeffs>2 2 2</coeffs>
          <condition>(eq,3)</condition></sum></constraints>
        <annotations><filtering type="boundsR">odd</filtering></annotations></instance>
        """
    model = parse_instance(source)
    replay = parse_instance_json(write_instance_json(model; preserve_structure=false))
    integer = parse_instance(replace(source, "boundsR" => "boundsZ"))
    options = (; check_sum_congruence=false, time_limit_sec=60)
    @test solve_integer(integer; options..., max_assignments=1).infeasibility_proven
    limited = solve_integer(replay; options..., max_assignments=1)
    @test limited.status == :assignment_limit && !limited.infeasibility_proven
    @test solve_integer(replay; options...).infeasibility_proven
    exhausted = solve_integer(replay; options..., max_bound_pairs=0)
    @test exhausted.status == :resource_limit && !exhausted.infeasibility_proven

    cop = """
        <instance format="XCSP3" type="COP"><variables><var id="x">0..2</var><var id="y">0..2</var></variables>
        <constraints><intension>and(eq(x,y),lt(add(x,y),3))</intension></constraints>
        <objectives><maximize>x</maximize></objectives>
        <annotations><filtering type="boundsR"/></annotations></instance>
        """
    optimum_model = parse_instance(cop)
    optimum = solve_integer(optimum_model; time_limit_sec=60)
    @test optimum.optimality_proven && optimum.objective_value == 1
    @test optimum.assignment == Dict("x"=>1,"y"=>1)
    @test verify_integer_assignment(optimum_model, optimum.assignment; objective_value=1)
    nonlinear = parse_instance(replace(cop, "and(eq(x,y),lt(add(x,y),3))" => "eq(sqr(x),1)"))
    @test solve_integer(nonlinear; time_limit_sec=60).objective_value == 1
end

@testitem "XCSP3 exact search honors preprocessing and search consistency independently" tags=[:annotations, :integer_preprocessing_fc_bc_ac_sac, :integer_search_fc_bc_ac_sac, :integer_binary_and_multiway_branching] begin
    source = """
        <instance format="XCSP3" type="CSP"><variables>
          <var id="x">0..1</var><var id="y">0..2</var>
        </variables><constraints><extension id="rows"><list>x y</list><supports>(0,2)(1,*)</supports></extension>
        </constraints><annotations><varHeuristic><static>x y</static></varHeuristic>
          <search consistency="AC" branching="d-way"/></annotations></instance>
        """
    for level in ("AC", "FC", "BC", "SAC")
        instance = parse_instance(replace(source, "consistency=\"AC\"" => "consistency=\"$level\""))
        restored = parse_instance_json(write_instance_json(instance; preserve_structure=false))
        answer = solve_integer(restored; max_assignments=1, time_limit_sec=60)
        @test answer.assignment == Dict("x"=>0,"y"=>2)
        @test verify_integer_assignment(restored, answer.assignment)
    end
    prepro = parse_instance(replace(source, "<search consistency=\"AC\" branching=\"d-way\"/>" =>
        "<prepro consistency=\"AC\"/>"))
    @test solve_integer(prepro; max_assignments=1, time_limit_sec=60).status == :assignment_limit
    unary = """
        <instance format="XCSP3" type="CSP">
          <variables><var id="x">0..2</var></variables>
          <constraints><intension>eq(x,2)</intension></constraints>
        </instance>
        """
    @test solve_integer(parse_instance(unary); max_assignments=1, time_limit_sec=60).status === :assignment_limit
    for level in ("FC", "BC", "AC", "SAC")
        model = parse_instance(replace(unary, "</instance>" =>
            "<annotations><prepro consistency=\"$level\"/></annotations></instance>"))
        replay = parse_instance_json(write_instance_json(model; preserve_structure=false))
        answer = solve_integer(replay; max_assignments=1, time_limit_sec=60)
        @test answer.assignment == Dict("x" => 2)
        @test verify_integer_assignment(model, answer.assignment)
    end
    override = parse_instance(replace(source, "</annotations>" =>
        "<filtering type=\"FC\" delay=\"1\">rows</filtering></annotations>"))
    @test solve_integer(override; max_assignments=1, time_limit_sec=60).status == :assignment_limit
    contradiction = """
        <instance format="XCSP3" type="CSP"><variables>
          <var id="a">0..1</var><var id="b">0..1</var><var id="c">0..1</var>
        </variables><constraints>
          <intension>ne(a,b)</intension><intension>ne(b,c)</intension><intension>ne(c,a)</intension>
        </constraints><annotations><prepro consistency="SAC"/></annotations></instance>
        """
    sac = solve_integer(parse_instance(contradiction); max_assignments=1, time_limit_sec=60)
    @test sac.infeasibility_proven && sac.visited == 1
    ac = solve_integer(parse_instance(replace(contradiction, "\"SAC\"" => "\"AC\"")); max_assignments=1, time_limit_sec=60)
    @test ac.status == :assignment_limit && !ac.infeasibility_proven
end

@testitem "XCSP3 binary branching refutes values and restores domains" tags=[:annotations, :integer_binary_and_multiway_branching] begin
    source = """
        <instance format="XCSP3" type="COP"><variables>
          <var id="x">0..4</var><var id="y">0..1</var>
        </variables><constraints><intension>eq(y,mod(x,2))</intension></constraints>
        <objectives><maximize>x</maximize></objectives>
        <annotations><varHeuristic><static>x y</static></varHeuristic>
          <valHeuristic><static order="2 4">x</static><random>y</random></valHeuristic>
          <search consistency="AC" branching="2-way"/></annotations></instance>
        """
    for mode in ("2-way", "d-way"), seed in (2, 7)
        model = parse_instance(replace(source, "branching=\"2-way\"" => "branching=\"$mode\""))
        binary = parse_instance_json(write_instance_json(model; preserve_structure=false))
        @test search_annotations(binary).search.branching == mode
        seen = Tuple{Int,Int}[]
        accept(values) = (push!(seen, (values["x"], values["y"])); true)
        result = XCSP3._solve_integer(binary, accept; seed, max_assignments=100, max_variables=100, time_limit_sec=60)
        @test result.optimality_proven && result.objective_value == 4
        @test length(seen) == 5 && sort(seen) == [(x, x % 2) for x in 0:4]
        @test first.(seen)[1:2] == [2, 4]
        @test verify_integer_assignment(binary, result.assignment; objective_value=4)
    end
    direct = parse_instance("""
        <instance format="XCSP3" type="CSP"><variables><var id="x">0..2</var></variables>
        <constraints><intension>eq(x,1)</intension></constraints>
        <annotations><search branching="2-way"/></annotations></instance>
        """)
    plan = XCSP3._prepare_integer_search(direct, 10)
    assignment = Dict{String,XCSP3.DomainInteger}()
    domains = copy(plan.domains)
    cursor = XCSP3._integer_branch_cursor(plan, plan.names, assignment, 0, domains, nothing, nothing,
        XCSP3._integer_filtering_rules(direct), 100)
    @test !XCSP3._integer_branch_frontier!(cursor, plan, assignment, domains, plan.domains, nothing, Returns(nothing))
    @test assignment["x"] == 0
    @test XCSP3._advance_integer_branch!(cursor, plan, assignment, domains, plan.domains, nothing, Returns(nothing), true)
    @test isempty(assignment) && !XCSP3._solution_domain_contains(domains["x"], 0)
    @test XCSP3._solution_domain_contains(domains["x"], 1) && XCSP3._solution_domain_contains(domains["x"], 2)
    @test XCSP3._integer_branch_frontier!(cursor, plan, assignment, domains, plan.domains, nothing, Returns(nothing))
    @test assignment["x"] == 1
end

@testitem "XCSP3 restarts retain incumbents and explored regions" tags=[:annotations, :integer_luby_restart_search, :integer_geometric_restart_search] begin
    @test XCSP3._integer_luby.(1:7) == [1, 1, 2, 1, 1, 2, 4]
    source = """
        <instance format="XCSP3" type="COP"><variables><var id="x">0..7</var></variables>
        <constraints><intension>or(eq(x,0),ge(x,5))</intension></constraints>
        <objectives><maximize>x</maximize></objectives>
        <annotations><search branching="2-way"/><restarts type="luby" cutoff="1"/></annotations></instance>
        """
    for (annotation, expected_restarts) in (
            ("<restarts type=\"luby\" cutoff=\"1\"/>", 3),
            ("<restarts type=\"geometric\" cutoff=\"1\" factor=\"1.5\"/>", 2))
        instance = parse_instance(replace(source, "<restarts type=\"luby\" cutoff=\"1\"/>" => annotation))
        restored = parse_instance_json(write_instance_json(instance; preserve_structure=false))
        seen = Int[]
        accept(values) = (push!(seen, values["x"]); true)
        result = XCSP3._solve_integer(restored, accept; max_assignments=100, max_variables=10, time_limit_sec=60)
        @test result.optimality_proven && result.objective_value == 7
        @test result.restart_count == expected_restarts && result.visited == 8
        @test verify_integer_assignment(restored, result.assignment; objective_value=7)
        @test seen == [0, 5, 6, 7]
        limited = solve_integer(restored; max_assignments=3, time_limit_sec=60)
        @test limited.restart_count == 1 && limited.objective_value == 0 && !limited.optimality_proven
    end
    impossible = replace(source, "type=\"COP\"" => "type=\"CSP\"", "<objectives><maximize>x</maximize></objectives>" => "",
        "or(eq(x,0),ge(x,5))" => "eq(sqr(x),-1)", "<search branching=\"2-way\"/>" => "")
    result = solve_integer(parse_instance(impossible); time_limit_sec=60)
    @test result.infeasibility_proven && result.visited == 8 && result.restart_count > 0
end

@testitem "XCSP3 activity and impact learn from domain reductions" tags=[:annotations, :integer_online_activity, :integer_online_impact] begin
    source = """
        <instance format="XCSP3" type="COP"><variables>
          <var id="a">0..1</var><var id="x">0..1</var><var id="y">0..1</var>
        </variables><constraints>
          <intension>imp(eq(a,0),eq(x,y))</intension>
          <intension>imp(eq(a,1),or(eq(x,1),eq(y,1)))</intension>
        </constraints><objectives><maximize>add(a,x,y)</maximize></objectives>
        <annotations><varHeuristic><static>a</static><max type="dom">x y</max></varHeuristic></annotations></instance>
        """
    for (criterion, first_later) in (("dom", (1,1,0)), ("activity", (1,0,1)),
            ("impact", (1,0,1)), ("immpact", (1,0,1)), ("dom+activity", (1,0,1)))
        model = parse_instance(replace(source, "type=\"dom\"" => "type=\"$criterion\""))
        replay = parse_instance_json(write_instance_json(model; preserve_structure=false))
        seen = Tuple{Int,Int,Int}[]
        accept(values) = (push!(seen, (values["a"], values["x"], values["y"])); true)
        result = XCSP3._solve_integer(replay, accept; max_assignments=100, max_variables=10, time_limit_sec=60)
        @test result.optimality_proven && result.objective_value == 3
        @test first(filter(item -> item[1] == 1, seen)) == first_later
        @test sort(seen) == [(0,0,0), (0,1,1), (1,0,1), (1,1,0), (1,1,1)]
        @test verify_integer_assignment(replay, result.assignment; objective_value=3)
    end
end

@testitem "XCSP3 relational consistency detects contradictions with arc supports" tags=[:annotations, :integer_binary_projection_path_consistency, :integer_full_pairwise_consistency] begin
    triangle = """
        <instance format="XCSP3" type="CSP"><variables>
          <var id="a">0..1</var><var id="b">0..1</var><var id="c">0..1</var>
        </variables><constraints>
          <intension>ne(a,b)</intension><intension>ne(b,c)</intension><intension>ne(c,a)</intension>
        </constraints><annotations><prepro consistency="PC"/></annotations></instance>
        """
    path = parse_instance(triangle)
    @test solve_integer(path; max_assignments=1, time_limit_sec=60).infeasibility_proven
    limited = solve_integer(path; max_relation_work=0, time_limit_sec=60)
    @test limited.status == :resource_limit && !limited.infeasibility_proven
    arc = parse_instance(replace(triangle, "\"PC\"" => "\"AC\""))
    @test !solve_integer(arc; max_assignments=1, time_limit_sec=60).infeasibility_proven

    overlap = """
        <instance format="XCSP3" type="CSP"><variables>
          <var id="x">0..1</var><var id="y">0..1</var><var id="z">0..1</var><var id="w">0..1</var>
        </variables><constraints>
          <intension>and(eq(x,y),ge(z,0))</intension><intension>and(ne(x,y),ge(w,0))</intension>
        </constraints><annotations><search consistency="FPWC"/></annotations></instance>
        """
    pairwise = parse_instance_json(write_instance_json(parse_instance(overlap); preserve_structure=false))
    @test solve_integer(pairwise; max_assignments=1, time_limit_sec=60).infeasibility_proven
    feasible = replace(overlap, "type=\"CSP\"" => "type=\"COP\"", "ne(x,y)" => "eq(x,y)",
        "<annotations>" => "<objectives><maximize>add(x,y,z,w)</maximize></objectives><annotations>")
    for advice in ("<search consistency=\"FPWC\"/>", "<prepro consistency=\"PC\"/>")
        model = parse_instance(replace(feasible, "<search consistency=\"FPWC\"/>" => advice))
        answer = solve_integer(model; time_limit_sec=60)
        @test answer.optimality_proven && answer.objective_value == 4
        @test verify_integer_assignment(model, answer.assignment; objective_value=4)
    end
end

@testitem "XCSP3 conservative dual consistency removes unsupported pairs" tags=[:annotations, :integer_conservative_dual_consistency] begin
    source = """
        <instance format="XCSP3" type="CSP"><variables>
          <var id="x">0..1</var><var id="y">0..1</var><var id="z">0..1</var>
        </variables><constraints><intension>ne(x,y)</intension><intension>ne(y,z)</intension>
          <intension>ne(x,z)</intension></constraints>
        <annotations><prepro consistency="CDC"/></annotations></instance>
        """
    model = parse_instance_json(write_instance_json(parse_instance(source); preserve_structure=false))
    result = solve_integer(model; max_assignments=1, time_limit_sec=60)
    @test result.infeasibility_proven && result.visited == 1
    pairwise = parse_instance(replace(source, "\"CDC\"" => "\"FPWC\""))
    @test !solve_integer(pairwise; max_assignments=1, time_limit_sec=60).infeasibility_proven
    limited = solve_integer(model; max_relation_work=0, time_limit_sec=60)
    @test limited.status == :resource_limit && !limited.infeasibility_proven

    feasible = parse_instance(replace(source, "ne(x,z)" => "ge(add(x,z),0)"))
    plan = XCSP3._prepare_integer_search(feasible, 10)
    assignment = Dict{String,XCSP3.DomainInteger}()
    domains = copy(plan.domains)
    cursor = XCSP3._integer_branch_cursor(plan, plan.names, assignment, 0, domains, nothing, nothing,
        XCSP3._integer_filtering_rules(feasible), 100)
    relations = XCSP3._filter_integer_relational!(cursor, plan, assignment, domains, "CDC", Returns(nothing))
    @test isempty(assignment) && domains == plan.domains
    @test only(relation.rows for relation in relations if relation.names == ["x","z"]) == [[0,0], [1,1]]
    cop = parse_instance(replace(source, "ne(x,z)" => "ge(add(x,z),0)", "type=\"CSP\"" => "type=\"COP\"",
        "<prepro consistency=\"CDC\"/>" => "<search consistency=\"CDC\"/>",
        "<annotations>" => "<objectives><maximize>add(x,y,z)</maximize></objectives><annotations>"))
    optimum = solve_integer(cop; time_limit_sec=60)
    @test optimum.optimality_proven && optimum.objective_value == 2
    @test verify_integer_assignment(cop, optimum.assignment; objective_value=2)
end

@testitem "XCSP3 dynamic degree follows the remaining constraint scopes" tags=[:annotations, :integer_dynamic_variable_degree, :integer_dynamic_domain_degree_ratio, :integer_brelaz_order] begin
    using XCSP3
    source = """
        <instance format="XCSP3" type="COP"><variables>
          <var id="x">0..1</var><var id="y">0..1</var><var id="z">0..1</var>
        </variables><constraints>
          <intension>le(add(x,y),2)</intension><intension>ge(add(x,y),0)</intension>
          <intension>eq(add(y,z),1)</intension>
        </constraints><objectives><minimize>z</minimize></objectives>
          <annotations><varHeuristic><static>x</static><max type="ddeg"/></varHeuristic></annotations>
        </instance>
        """
    original = parse_instance(source)
    conditioned = parse_instance(replace(source,
        "<varHeuristic><static>x</static>" => "<decision>x</decision><varHeuristic>"))
    ratio = parse_instance(replace(source, """<max type="ddeg"/>""" => """<min type="dom/ddeg"/>"""))
    for instance in (original, conditioned, ratio, parse_instance_json(write_instance_json(original)))
        prefix = solve_integer(instance; max_assignments = 2, time_limit_sec = 60)
        @test prefix.visited == 2 && prefix.assignment == Dict("x" => 0, "y" => 1, "z" => 0)
        @test prefix.objective_value == 0 && !prefix.optimality_proven
        @test verify_integer_assignment(instance, prefix.assignment; objective_value=0)
        complete = solve_integer(instance; max_assignments = 8, time_limit_sec = 60)
        @test complete.visited == 8 && complete.optimality_proven && complete.objective_value == 0
    end
    static = parse_instance(replace(source, "ddeg" => "deg"))
    @test solve_integer(static; max_assignments = 2, time_limit_sec = 60).objective_value == 1

    singleton = parse_instance(replace(source, "<static>x</static>" => "",
        "<var id=\"x\">0..1" => "<var id=\"x\">0"))
    @test solve_integer(singleton; max_assignments = 2, time_limit_sec = 60).objective_value == 0
    brelaz = parse_instance(replace(source, "<static>x</static>" => "",
        """<max type="ddeg"/>""" => """<min type="dom+ddeg"/>"""))
    plan = XCSP3._prepare_integer_search(brelaz, 3)
    advice = XCSP3._integer_search_advice(brelaz)
    incidence = XCSP3._record_integer_constraints!(XCSP3._integer_incidence(true), plan.constraints, plan.domains)
    order, _, _ = XCSP3._integer_annotated_search_order(advice, plan.names, plan.domains, 0, incidence)
    @test last(order) == "y"
    first_brelaz = solve_integer(brelaz; time_limit_sec=60)
    @test first_brelaz.optimality_proven && first_brelaz.objective_value == 0
    @test verify_integer_assignment(brelaz, first_brelaz.assignment; objective_value=0)

    domains = Dict(name => XCSP3.Domain([(0, 1)]) for name in ("x", "y", "z", "w"))
    incidence = XCSP3._integer_incidence(true)
    for scope in (("x", "y"), ("x", "y"), ("x", "y"), ("x", "w"), ("z", "w"), ("z", "w"))
        XCSP3._record_integer_scope!(incidence, scope)
    end
    order = String[]
    dynamic = XCSP3._integer_dynamic_degrees(incidence.scopes, domains)
    XCSP3._append_dynamic_group!(order, ["w", "z", "y", "x"], ("ddeg",), domains, incidence, dynamic, true)
    @test order == ["x", "w", "z", "y"]
end

@testitem "XCSP3 random advice is seeded and exhausts finite integer domains" tags=[:annotations, :integer_seeded_random_order] begin
    using XCSP3, Random
    source = """
        <instance format="XCSP3" type="CSP"><variables>
          <var id="x">0..2</var><var id="y">-2 -1 4..5</var>
        </variables><constraints/>
        <annotations><varHeuristic><random/></varHeuristic>
          <valHeuristic><min type="value">x</min><random/></valHeuristic>
        </annotations></instance>
        """
    instance = parse_instance(source)
    function sequence(model, seed)
        seen = Tuple{Int,Int}[]
        function record(assignment)
            push!(seen, (assignment["x"], assignment["y"]))
            return false
        end
        result = XCSP3._solve_integer(model, record; seed, max_assignments = 12,
            max_variables = 2, time_limit_sec = 60)
        @test result.visited == result.search_space == length(seen) == 12
        return seen
    end
    reference = sequence(instance, 19)
    @test Set(reference) == Set(Iterators.product(0:2, (-2, -1, 4, 5)))
    @test all(first(first(filter(pair -> last(pair) == y, reference))) == 0 for y in (-2, -1, 4, 5))
    @test sequence(parse_instance(write_instance(instance; preserve_structure = false)), 19) == reference
    @test sequence(parse_instance_json(write_instance_json(instance)), 19) == reference
    @test length(Set(Tuple(sequence(instance, seed)) for seed in 1:6)) > 1
    plain = parse_instance(replace(source, r"(?s)<annotations>.*?</annotations>" => ""))
    @test sequence(plain, 1) == sequence(plain, 2)

    upper = big(typemax(Int)) + 100
    wide = parse_instance(replace(source, "-2 -1 4..5" => "-5..$upper"))
    before = copy(Random.default_rng())
    first_answer = solve_integer(wide; seed = 27, max_assignments = 1, time_limit_sec = 60)
    @test first_answer.search_space == 3 * (upper + 6) && first_answer.visited == 1
    @test verify_integer_assignment(wide, first_answer.assignment)
    @test rand(copy(Random.default_rng()), UInt64) == rand(before, UInt64)
    @test solve_integer(wide; seed = 27, max_assignments = 1, time_limit_sec = 60).assignment ==
        first_answer.assignment
end

@testitem "XCSP3 decision scopes prioritize outer search variables" tags=[:annotations, :integer_decision_priority] begin
    using XCSP3
    import XCSP3: IntegerVariable

    function authored_decision(scope)
        decision = CoreElement("decision", Dict{String,String}(), scope, CoreElement[])
        annotations = CoreElement("annotations", Dict{String,String}(), "", [decision])
        return Instance(; type = "CSP",
            variables = [IntegerVariable(name, [0, 1]) for name in ("x", "y")],
            constraints = [IntensionConstraint("distinct", "ne(x,y)")],
            annotations = Dict{String,Any}("element" => annotations))
    end
    authored = authored_decision("x")
    @test variable_annotations(authored).decision == ["x"]
    @test_throws ArgumentError variable_annotations(authored_decision("missing"))
    generated_xml = write_instance(authored)
    @test occursin("<decision>x</decision>", generated_xml)
    generated = parse_instance(generated_xml)
    @test variable_annotations(generated).decision == ["x"]

    source = """
        <instance format="XCSP3" type="CSP">
          <variables><var id="x">0..1</var><var id="y">0..1</var></variables>
          <constraints><intension>ne(x,y)</intension></constraints>
          <annotations><decision>x</decision></annotations>
        </instance>
        """
    model = parse_instance(source)
    first_annotated = Dict("x" => 0, "y" => 1)
    first_plain = Dict("x" => 1, "y" => 0)
    for replay in (model, parse_instance(write_instance(model; preserve_structure = false)),
            parse_instance_json(write_instance_json(model)), generated)
        answer = solve_integer(replay; max_assignments = 2, time_limit_sec = 60)
        @test answer.assignment == first_annotated && answer.visited == 2 && answer.search_space == 4
        @test verify_integer_assignment(replay, answer.assignment)
    end
    plain = parse_instance(replace(source, "<decision>x</decision>" => ""))
    @test solve_integer(plain; max_assignments = 2, time_limit_sec = 60).assignment == first_plain

    weighted_source = replace(source, "type=\"CSP\"" => "type=\"WCSP\"",
        "</constraints>" => "<intension type=\"soft\">x</intension></constraints>")
    weighted = parse_instance(weighted_source)
    weighted_plain = parse_instance(replace(weighted_source, "<decision>x</decision>" => ""))
    annotated = solve_weighted(weighted; max_assignments = 2, time_limit_sec = 60)
    default = solve_weighted(weighted_plain; max_assignments = 2, time_limit_sec = 60)
    @test annotated.objective_value == 0 && annotated.assignment == first_annotated
    @test default.objective_value == 1 && default.assignment == first_plain
    @test verify_weighted_solution(weighted, annotated.assignment, annotated.objective_value)
    @test !annotated.optimality_proven && !default.optimality_proven
    for instance in (weighted, weighted_plain)
        full = solve_weighted(instance; max_assignments = 4, time_limit_sec = 60)
        @test full.optimality_proven && full.objective_value == 0 && full.visited == full.search_space == 4
    end
end

@testitem "XCSP3 composes numeric variable heuristic ratios and tie breakers" tags=[:annotations, :integer_composed_heuristic_ratios] begin
    source = """
        <instance format="XCSP3" type="COP">
          <variables><var id="x">0..1</var><var id="y">0..3</var></variables>
          <constraints><intension>ge(add(x,y),0)</intension></constraints>
          <objectives><maximize>add(x,y)</maximize></objectives>
          <annotations><varHeuristic>RULE</varHeuristic></annotations>
        </instance>
        """
    function trajectory(rule)
        model = parse_instance(replace(source, "RULE" => rule))
        forms = (model, parse_instance(write_instance(model; preserve_structure=false)),
            parse_instance_json(write_instance_json(model; preserve_structure=false)))
        return map(forms) do instance
            visited = Tuple{Int,Int}[]
            accept(values) = (push!(visited, (values["x"], values["y"])); true)
            result = XCSP3._solve_integer(instance, accept; max_assignments=8, max_variables=2, time_limit_sec=60)
            @test result.optimality_proven && result.objective_value == 4
            @test verify_integer_assignment(instance, result.assignment; objective_value = 4)
            @test length(Set(visited)) == 8
            return visited[2]
        end
    end
    @test all(==((1,0)), trajectory(""))
    @test all(==((0,1)), trajectory("<max type=\"deg / dom + lexico\"/>"))
    @test all(==((0,1)), trajectory("<min type=\"dom / ddeg / deg\"/>"))
    @test all(==((0,1)), trajectory("<max type=\"wdeg / dom\"/>"))
    @test all(==((0,1)), trajectory("<max type=\"ddeg / dom\"/>"))
    @test all(==((0,1)), trajectory("<min type=\"deg / ddeg + lexico\"/>"))
    large = typemax(Int)
    @test XCSP3._integer_heuristic_score(_ -> large, ("dom", "deg", "ddeg")) == 1 // big(large)
    @test XCSP3._integer_heuristic_score(atom -> atom == "dom" ? 4 : 0, ("dom", "deg")) == big(1) // 0
end
