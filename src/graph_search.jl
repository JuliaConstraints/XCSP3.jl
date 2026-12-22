const _GraphEdge = Tuple{_SetAtom,_SetAtom}

function _graph_label(token::AbstractString)
    text = strip(token)
    return occursin(r"\A[+-]?[0-9]+\z", text) ? _parse_integer_literal(text) : _symbolic_atom(text)
end

_graph_label(value::Integer) = _is_xcsp_integer(value) ? _domain_integer(value) :
    throw(ArgumentError("a Boolean is not an XCSP3 graph node label"))

_node_order(value::Integer) = (0, value)
_node_order(value::String) = (1, value)

_ordered_edge(directed, a, b) = !directed && _node_order(b) < _node_order(a) ? (b, a) : (a, b)

"""A projected XCSP3 graph with exact source node labels and edges or arcs."""
struct GraphValue
    directed::Bool
    nodes::Set{_SetAtom}
    edges::Set{_GraphEdge}

    function GraphValue(directed::Bool, nodes, edges)
        labels = Set{_SetAtom}(_graph_label(value) for value in nodes)
        links = Set{_GraphEdge}()
        for edge in edges
            length(edge) == 2 || throw(ArgumentError("a graph edge requires two endpoints"))
            from, to = _graph_label.(edge)
            from in labels && to in labels || throw(ArgumentError("graph edge endpoints must belong to its nodes"))
            push!(links, _ordered_edge(directed, from, to))
        end
        return new(directed, labels, links)
    end
end

Base.:(==)(left::GraphValue, right::GraphValue) =
    left.directed == right.directed && left.nodes == right.nodes && left.edges == right.edges

struct _FiniteGraphDomain
    required::GraphValue
    upper::GraphValue
    empty_domain::Bool
end

_graph_domain_size(domain::_FiniteGraphDomain) = length(domain.upper.nodes) + length(domain.upper.edges)
_is_graph_variable(variable) = variable isa GenericVariable && variable.kind in (:directed_graph, :undirected_graph)
_has_graph_variables(instance) = any(_is_graph_variable, instance.variables)

function _graph_bound(element, directed, budget)
    names = [child.tag for child in element.children]
    names == ["nodes", directed ? "arcs" : "edges"] && isempty(element.text) &&
        isempty(element.attributes) && all(child -> isempty(child.attributes) && isempty(child.children), element.children) ||
        throw(ArgumentError("invalid XCSP3 graph bound"))
    nodes = _graph_label.(split(first(element.children).text))
    rows = _table_rows(_graph_label, _SetAtom, last(element.children).text)
    length(nodes) + length(rows) <= budget || throw(ArgumentError("XCSP3 graph atom budget exceeded"))
    allunique(nodes) && all(row -> length(row) == 2, rows) || throw(ArgumentError("invalid graph nodes or edge arity"))
    edges = _GraphEdge[_ordered_edge(directed, row...) for row in rows]
    allunique(edges) || throw(ArgumentError("duplicate graph edge"))
    return (; nodes, edges)
end

function _finite_graph_domain(element, directed, budget)
    isempty(element.text) || throw(ArgumentError("expected named XCSP3 graph bounds"))
    children = element.children
    empty = GraphValue(directed, (), ())
    isempty(children) && return _FiniteGraphDomain(empty, empty, true)
    tags = [child.tag for child in children]
    tags in (["possible"], ["required", "possible"]) || throw(ArgumentError("invalid required and possible graph bounds"))
    required = empty
    if length(children) == 2
        bound = _graph_bound(first(children), directed, budget)
        required = GraphValue(directed, bound.nodes, bound.edges)
    end
    possible = _graph_bound(last(children), directed, budget - length(required.nodes) - length(required.edges))
    isdisjoint(required.nodes, possible.nodes) && isdisjoint(required.edges, possible.edges) ||
        throw(ArgumentError("required and possible XCSP3 graph bounds must be disjoint"))
    upper = GraphValue(directed, union(required.nodes, possible.nodes), union(required.edges, possible.edges))
    return _FiniteGraphDomain(required, upper, false)
end

function _finite_graph_domains(variables, layouts, max_variables, max_atoms)
    declarations = Dict{String,GenericVariable}()
    names = String[]
    domains = Dict{String,_FiniteGraphDomain}()
    function add(name, domain)
        max_atoms -= _graph_domain_size(domain)
        max_atoms >= 0 || throw(ArgumentError("XCSP3 graph atom budget exceeded"))
        domains[name] = domain
        push!(names, name)
    end
    for variable in variables
        id, kind, element = variable.id, variable.kind, variable.element
        _symbolic_atom(id)
        directed = kind === :directed_graph
        array = element.tag == "array"
        allowed = array ? ("id", "type", "size", "startIndex", "as") : ("id", "type", "as")
        (array || element.tag == "var") && get(element.attributes, "id", nothing) == id &&
            get(element.attributes, "type", nothing) == replace(String(kind), '_' => ' ') &&
            all(name -> name in allowed, keys(element.attributes)) || throw(ArgumentError("invalid graph declaration"))
        alias = get(element.attributes, "as", nothing)
        source = variable
        if !isnothing(alias)
            source = get(declarations, alias, nothing)
            !isnothing(source) && source.kind === kind && source.element.tag == element.tag &&
                !haskey(source.element.attributes, "as") && isempty(element.text) && isempty(element.children) ||
                throw(ArgumentError("graph alias $id requires an earlier matching concrete declaration"))
        end
        declarations[id] = variable
        parse_domain(value, budget) = _finite_graph_domain(value, directed, budget)
        if !array
            max_variables > 0 || throw(ArgumentError("XCSP3 variable budget exceeded"))
            max_variables -= 1
            add(id, parse_domain(source.element, max_atoms))
            continue
        end
        layout = get(layouts, id, nothing)
        original = get(layouts, source.id, nothing)
        !isnothing(layout) && !isnothing(original) && layout.dimensions == original.dimensions ||
            throw(ArgumentError("graph array $id requires a matching shape"))
        cells = prod(big, layout.dimensions)
        cells <= max_variables || throw(ArgumentError("XCSP3 variable budget exceeded"))
        max_variables -= Int(cells)
        rules = _bounded_array_domains(parse_domain, _graph_domain_size, _FiniteGraphDomain,
            source.element, source.id, original, max_atoms)
        for indices in CartesianIndices(Tuple(layout.dimensions))
            offsets = Tuple(indices) .- 1
            original_indices = Base.Checked.checked_add.(Tuple(original.starts), offsets)
            domain = _solution_cell_domain(rules, original_indices, source.id)
            isnothing(domain) && continue
            actual = Base.Checked.checked_add.(Tuple(layout.starts), offsets)
            add(id * join("[$i]" for i in actual), domain)
        end
    end
    return (; names, domains, max_variables)
end

struct _GraphEndpoint
    value::_SetAtom
    variable::Bool
end

abstract type _AbstractGraphRelation end

struct _GraphRelation <: _AbstractGraphRelation
    kind::Symbol
    name::String
    start::Union{Nothing,_GraphEndpoint}
    finish::Union{Nothing,_GraphEndpoint}
    size::Union{Nothing,DomainInteger,String}
end

const _COUNTED_GRAPH_RELATIONS = (:n_circuits, :n_paths, :n_arbos, :n_cliques)

struct _GraphCountRelation <: _AbstractGraphRelation
    kind::Symbol
    name::String
    condition::NamedTuple
end

struct _GraphConstraint <: AbstractConstraint
    relation::_AbstractGraphRelation
    reification::Union{Nothing,Pair{Symbol,String}}
end

struct _GraphLogicalRelation <: _AbstractGraphRelation
    kind::Symbol
    children::Vector{AbstractConstraint}
end

function _graph_reification(attributes, integers)
    marker = _reification(attributes)
    isnothing(marker) && return nothing
    attribute, variable = marker
    _require_binary_domain(integers, variable)
    return Symbol(attribute) => variable
end

function _graph_endpoint(text, domain, integers)
    if haskey(integers, text)
        text in domain.upper.nodes && throw(ArgumentError("ambiguous graph endpoint $text"))
        return _GraphEndpoint(text, true)
    end
    return _GraphEndpoint(_graph_label(text), false)
end

function _graph_relation(constraint, graphs, integers)
    if constraint isa CoreConstraint
        constraint.semantic in (:circuit, :path, :n_circuits, :n_paths) &&
            hasproperty(constraint.arguments, :element) || return nothing
        element = constraint.arguments.element
        kind = constraint.semantic
    elseif constraint isa GenericConstraint && constraint.semantic in (:arbo, :n_arbos, :n_cliques)
        element = constraint.element
        kind = constraint.semantic
    else
        return nothing
    end
    tags = [child.tag for child in element.children]
    "graph" in tags || return nothing
    reification = _graph_reification(element.attributes, integers)
    counted = kind in _COUNTED_GRAPH_RELATIONS
    expected = counted ? ["graph", "condition"] : kind === :path ? ["graph", "start", "final"] :
        kind === :arbo ? ["graph", "root"] : ["graph"]
    (tags == expected || (!counted && tags == [expected; "size"])) && isempty(element.text) &&
        all(name -> name in ("id", "class", _REIFICATION_ATTRIBUTES...), keys(element.attributes)) &&
        all(child -> isempty(child.attributes) && isempty(child.children), element.children) ||
        throw(ArgumentError("invalid graph constraint shape"))
    name = first(element.children).text
    domain = get(graphs, name, nothing)
    isnothing(domain) && throw(ArgumentError("unknown XCSP3 graph $name"))
    if counted
        condition = _parse_open_integer_condition(last(element.children).text)
        _validate_counting_condition(condition; allow_unbounded = true)
        target = condition.target
        target isa AbstractString && !haskey(integers, target) &&
            throw(ArgumentError("graph count requires a declared integer operand"))
        return _GraphConstraint(_GraphCountRelation(kind, name, condition), reification)
    end
    start = kind === :circuit ? nothing : _graph_endpoint(element.children[2].text, domain, integers)
    finish = kind === :path ? _graph_endpoint(element.children[3].text, domain, integers) : nothing
    size = if last(tags) == "size"
        token = last(element.children).text
        haskey(integers, token) ? token : _parse_integer_literal(token)
    else
        nothing
    end
    return _GraphConstraint(_GraphRelation(kind, name, start, finish, size), reification)
end

function _prepare_graph_constraint(constraint, context)
    (; graphs, integers, layouts, charge, used_graphs, rows_left, max_grammar_work) = context
    leaf = _graph_relation(constraint, graphs, integers)
    if !isnothing(leaf)
        name = leaf.relation.name
        charge(max(1, _graph_domain_size(graphs[name])))
        push!(used_graphs, name)
        return leaf
    end
    constraint isa CoreConstraint && constraint.semantic in _LOGICAL_CONSTRAINTS || return nothing
    children = _source_logical_children(constraint, layouts)
    prepared = map(child -> _prepare_graph_constraint(child, context), children)
    all(isnothing, prepared) && return nothing
    _logical_arity(constraint.semantic, length(children)) &&
        all(in(("id", "class", _REIFICATION_ATTRIBUTES...)), keys(constraint.attributes)) ||
        throw(ArgumentError("invalid XCSP3 logical form with graph constraints"))
    charge(length(children))
    reification = _graph_reification(constraint.attributes, integers)
    operands = map(children, prepared) do child, graph_child
        isnothing(graph_child) || return graph_child
        numeric = _prepare_integer_constraint(child, layouts, integers, rows_left; max_grammar_work)
        _validate_constraint_domains(numeric, integers)
        return numeric
    end
    return _GraphConstraint(_GraphLogicalRelation(constraint.semantic, Vector{AbstractConstraint}(operands)), reification)
end

_endpoint_value(endpoint::_GraphEndpoint, assignment) =
    endpoint.variable ? _assigned_integer(assignment, endpoint.value) : endpoint.value

function _graph_reachable(neighbors, root, size)
    visited = Set{_SetAtom}([root])
    pending = _SetAtom[root]
    while !isempty(pending)
        for node in neighbors[pop!(pending)]
            node in visited && continue
            push!(visited, node)
            push!(pending, node)
        end
    end
    return length(visited) == size
end

function _satisfies_graph_relation(relation::_GraphRelation, domain, graph, assignment)
    n = length(graph.nodes)
    expected = isnothing(relation.size) ? length(domain.upper.nodes) : _integer_operand(relation.size, assignment)
    n == expected && n >= 1 && (isnothing(relation.size) || n >= 2) || return false
    neighbors = Dict(node => _SetAtom[] for node in graph.nodes)
    indegree = Dict(node => 0 for node in graph.nodes)
    for (from, to) in graph.edges
        from == to && return false
        push!(neighbors[from], to)
        if graph.directed
            indegree[to] += 1
        else
            push!(neighbors[to], from)
        end
    end
    kind = relation.kind
    if kind === :circuit
        n >= 2 || return false
        if graph.directed
            all(node -> length(neighbors[node]) == indegree[node] == 1, graph.nodes) || return false
        else
            all(list -> length(list) == 2, values(neighbors)) || return false
        end
        root = first(graph.nodes)
    else
        root = _endpoint_value(something(relation.start), assignment)
        root in graph.nodes || return false
        if kind === :path
            finish = _endpoint_value(something(relation.finish), assignment)
            finish in graph.nodes || return false
            if graph.directed
                all(node -> indegree[node] == Int(node != root) && length(neighbors[node]) == Int(node != finish),
                    graph.nodes) || return false
            else
                all(node -> length(neighbors[node]) == Int(node != root) + Int(node != finish), graph.nodes) || return false
            end
        elseif graph.directed
            all(node -> indegree[node] == Int(node != root), graph.nodes) || return false
        else
            length(graph.edges) == n - 1 || return false
        end
    end
    return _graph_reachable(neighbors, root, n)
end

function _graph_component_count(kind, graph)
    weak = Dict(node => _SetAtom[] for node in graph.nodes)
    indegree = Dict(node => 0 for node in graph.nodes)
    outdegree = copy(indegree)
    for (from, to) in graph.edges
        from == to && return nothing
        push!(weak[from], to)
        push!(weak[to], from)
        outdegree[from] += 1
        indegree[to] += 1
    end
    if kind === :n_circuits
        if graph.directed
            all(node -> indegree[node] == outdegree[node] == 1, graph.nodes) || return nothing
        else
            all(neighbors -> length(neighbors) == 2, values(weak)) || return nothing
        end
    elseif kind in (:n_paths, :n_arbos) && graph.directed
        all(<=(1), values(indegree)) || return nothing
        kind !== :n_paths || all(<=(1), values(outdegree)) || return nothing
    elseif kind === :n_paths
        all(neighbors -> length(neighbors) <= 2, values(weak)) || return nothing
    end
    remaining = copy(graph.nodes)
    count = 0
    pending = _SetAtom[]
    while !isempty(remaining)
        size = 0
        degree_sum = 0
        arc_sum = 0
        push!(pending, pop!(remaining))
        while !isempty(pending)
            node = pop!(pending)
            size += 1
            degree_sum += length(weak[node])
            arc_sum += outdegree[node]
            for neighbor in weak[node]
                neighbor in remaining || continue
                delete!(remaining, neighbor)
                push!(pending, neighbor)
            end
        end
        if kind in (:n_paths, :n_arbos)
            degree_sum == 2 * (size - 1) || return nothing
        elseif kind === :n_cliques
            actual = graph.directed ? arc_sum : degree_sum
            actual == big(size) * (size - 1) || return nothing
        end
        count += 1
    end
    return count
end

function _satisfies_graph_relation(relation::_GraphCountRelation, domain, graph, assignment)
    count = _graph_component_count(relation.kind, graph)
    return !isnothing(count) && _satisfies_counting_condition(relation.condition, count, assignment)
end

function _prepare_graph_model(instance; max_variables, max_domain_values, max_grammar_work = _DEFAULT_GRAMMAR_WORK)
    instance.type in ("CSP", "COP") && _has_graph_variables(instance) ||
        throw(ArgumentError("expected XCSP3 CSP or COP with graph variables"))
    for budget in (max_variables, max_domain_values)
        _is_xcsp_integer(budget) && 0 <= budget <= typemax(Int) || throw(ArgumentError("invalid XCSP3 graph budget"))
    end
    allunique(variable.id for variable in instance.variables) || throw(ArgumentError("duplicate XCSP3 variable declaration"))
    layouts = _solution_array_layouts(instance)
    variables = filter(!_is_graph_variable, instance.variables)
    graph_declarations = filter(_is_graph_variable, instance.variables)
    graph_data = _finite_graph_domains(graph_declarations, layouts, max_variables, max_domain_values)
    integer_names, integer_domains = _integer_search_domains(Instance(; variables), layouts, graph_data.max_variables)
    graphs = graph_data.domains
    if !isnothing(instance.objectives) && any(objective -> _objective_uses_names(objective, layouts, graphs), instance.objectives)
        throw(ArgumentError("this XCSP3 graph profile requires integer objectives"))
    end
    relations = _GraphConstraint[]
    numeric = AbstractConstraint[]
    used_graphs = Set{String}()
    remaining_terms = max_domain_values
    function charge(count)
        count <= remaining_terms || throw(ArgumentError("XCSP3 graph relation budget exceeded"))
        remaining_terms -= count
        return nothing
    end
    context = (; graphs, integers = integer_domains, layouts, charge, used_graphs,
        rows_left = Ref(_DEFAULT_RELAXED_ENTRIES), max_grammar_work)
    for constraint in instance.constraints
        graph_constraint = _prepare_graph_constraint(constraint, context)
        if isnothing(graph_constraint)
            push!(numeric, constraint)
        else
            push!(relations, graph_constraint)
        end
    end
    source = write_instance(instance; preserve_structure = false)
    prefix = "xcspGraphMember"
    while occursin(prefix, source)
        prefix *= "X"
    end
    remaining_variables = max_variables - length(integer_names)
    constraints = copy(numeric)
    function membership(required)
        required && return 1
        remaining_variables > 0 || throw(ArgumentError("XCSP3 encoded graph variable budget exceeded"))
        remaining_variables -= 1
        name = string(prefix::String, length(variables) + 1)::String
        push!(variables, IntegerVariable(name, [(0, 1)]))
        return name
    end
    nodes = Dict{String,Dict{_SetAtom,_SetTerm}}()
    edges = Dict{String,Dict{_GraphEdge,_SetTerm}}()
    for name in graph_data.names
        domain = graphs[name]
        vertices = sort!(collect(domain.upper.nodes); by = _node_order)
        links = sort!(collect(domain.upper.edges); by = edge -> _node_order.(edge))
        nodes[name] = Dict(node => membership(node in domain.required.nodes) for node in vertices)
        edges[name] = Dict(edge => membership(edge in domain.required.edges) for edge in links)
        domain.empty_domain && _set_sum!(constraints, _SetTerm[0], :eq, 1)
        for (edge, bit) in edges[name], endpoint in unique(edge)
            member = nodes[name][endpoint]
            member == 1 || _set_sum!(constraints, _SetTerm[bit], :le, member)
        end
    end
    model = Instance(; format = instance.format, type = instance.type, variables, constraints,
        objectives = instance.objectives, annotations = instance.annotations)
    return (; model, nodes, edges, graphs, relations, numeric, integer_names, integer_domains, used_graphs)
end

_member_value(bit::Int, assignment) = bit
_member_value(bit::String, assignment) = assignment[bit]

function _project_graph_assignment(plan, assignment)
    source = Dict{String,Any}(name => assignment[name] for name in plan.integer_names)
    for (name, domain) in plan.graphs
        nodes = (node for (node, bit) in plan.nodes[name] if _member_value(bit, assignment) == 1)
        edges = (edge for (edge, bit) in plan.edges[name] if _member_value(bit, assignment) == 1)
        source[name] = GraphValue(domain.upper.directed, nodes, edges)
    end
    return source
end

function _verify_graph_child(constraint::AbstractConstraint, plan, assignment)
    return _verify_core_constraint(constraint, assignment, plan.integer_domains)
end

function _verify_graph_child(constraint::_GraphConstraint, plan, assignment)
    (; relation, reification) = constraint
    valid = if relation isa _GraphLogicalRelation
        truth = map(child -> _verify_graph_child(child, plan, assignment), relation.children)
        _logical_truth(relation.kind, truth)
    else
        name = relation.name
        _satisfies_graph_relation(relation, plan.graphs[name], assignment[name], assignment)
    end
    isnothing(reification) && return valid
    kind, variable = reification
    flag = _assigned_integer(assignment, variable) == 1
    return _reified_truth(kind, flag, valid)
end

function _graph_value_matches(value, domain)
    return !domain.empty_domain && value isa GraphValue && value.directed == domain.upper.directed &&
        issubset(domain.required.nodes, value.nodes) && issubset(value.nodes, domain.upper.nodes) &&
        issubset(domain.required.edges, value.edges) && issubset(value.edges, domain.upper.edges) &&
        all(edge -> all(node -> node in value.nodes, edge), value.edges)
end

function _verify_graphs(plan, assignment; allow_unused = false)
    for (name, domain) in plan.graphs
        value = get(assignment, name, nothing)
        domain.empty_domain && return false
        allow_unused && isnothing(value) && !(name in plan.used_graphs) && continue
        _graph_value_matches(value, domain) || return false
    end
    return all(constraint -> _verify_graph_child(constraint, plan, assignment), plan.relations)
end

function _graph_integer_scope!(scope, constraint::_GraphConstraint, domains)
    (; relation, reification) = constraint
    isnothing(reification) || _quantified_scope!(scope, last(reification), domains, identity)
    if relation isa _GraphLogicalRelation
        foreach(child -> _graph_integer_scope!(scope, child, domains), relation.children)
    elseif relation isa _GraphCountRelation
        _quantified_scope!(scope, relation.condition.target, domains, identity)
    else
        for endpoint in (relation.start, relation.finish)
            if !isnothing(endpoint) && endpoint.variable
                _quantified_scope!(scope, endpoint.value, domains, identity)
            end
        end
        _quantified_scope!(scope, relation.size, domains, identity)
    end
    return nothing
end

_graph_integer_scope!(scope, constraint, domains) = _quantified_scope!(scope, constraint, domains, identity)

"""
    verify_graph_solution(instance, assignment; objective_value=nothing,
        require_optimality=false, max_assignments=10000, max_variables=10000,
        max_domain_values=100000, time_limit_sec=1.0, max_grammar_work=_DEFAULT_GRAMMAR_WORK)

Check an assignment in the original XCSP3 graph domains and verify any supplied
objective value. An unused graph or integer variable may be omitted or assigned
`nothing` as a wildcard if its domain is nonempty. With `require_optimality=true`, search
the finite membership model for a strictly better or Pareto-dominating feasible assignment. Return
false when a better assignment is found, the proof budget runs out, or the
instance has no objective to certify.
"""
function verify_graph_solution(instance::Instance, assignment::AbstractDict;
    objective_value=nothing, require_optimality::Bool = false, max_assignments::Integer = 10000,
    max_variables::Integer = 10000, max_domain_values::Integer = 100000,
    time_limit_sec::Real = 1.0, max_grammar_work::Integer = _DEFAULT_GRAMMAR_WORK)
    started = time_ns()
    _validate_valued_search_limits(max_assignments, time_limit_sec)
    plan = _prepare_graph_model(instance; max_variables, max_domain_values, max_grammar_work)
    all(name -> haskey(plan.graphs, name) || haskey(plan.integer_domains, name), keys(assignment)) || return false
    omitted = Set{String}()
    for name in plan.integer_names
        value = get(assignment, name, nothing)
        if isnothing(value) && !isempty(plan.integer_domains[name])
            push!(omitted, name)
            continue
        end
        _is_xcsp_integer(value) && _solution_domain_contains(plan.integer_domains[name], value) || return false
    end
    used = Set{String}()
    if !isempty(omitted)
        if !isnothing(instance.objectives)
            layouts = _solution_array_layouts(instance)
            missing = Dict(name => plan.integer_domains[name] for name in omitted)
            any(objective -> _objective_uses_names(objective, layouts, missing), instance.objectives) && return false
        end
        foreach(constraint -> _graph_integer_scope!(used, constraint, plan.integer_domains), plan.relations)
        isdisjoint(used, omitted) || return false
    end
    _verify_graphs(plan, assignment; allow_unused = true) || return false
    for constraint in plan.numeric
        body = _prepare_verifiable_constraint(constraint; max_grammar_work)
        validate_core_constraint(constraint)
        _validate_constraint_domains(body, plan.integer_domains)
        if !isempty(omitted)
            _graph_integer_scope!(used, body, plan.integer_domains)
            isdisjoint(used, omitted) || return false
        end
        _verify_core_constraint(body, assignment, plan.integer_domains) || return false
    end
    isnothing(objective_value) && !require_optimality && return true
    (; evaluate, improves) = _integer_objectives(instance, _solution_array_layouts(instance))
    isnothing(evaluate) && return false
    score = evaluate(assignment)
    isnothing(objective_value) || _integer_cost_matches(score, objective_value) || return false
    require_optimality || return true
    (time_ns() - started) / 1e9 < time_limit_sec || return false

    integer_plan = _prepare_integer_search(plan.model, max_variables; max_grammar_work)
    search_domains = copy(integer_plan.domains)
    for name in omitted
        search_domains[name] = DomainValue[_search_first(search_domains[name], false)]
    end
    for name in keys(plan.graphs)
        isnothing(get(assignment, name, nothing)) || continue
        # A graph omitted from a verified witness is unused. Keeping only
        # its required nodes and edges gives a feasible representative.
        for bits in (plan.nodes[name], plan.edges[name]), bit in values(bits)
            bit isa String && (search_domains[bit] = DomainValue[0])
        end
    end
    function improves_graph(candidate)
        improves(evaluate(candidate), score) || return false
        return _verify_graphs(plan, _project_graph_assignment(plan, candidate))
    end
    result = _search_integer(integer_plan, improves_graph, started, max_assignments, time_limit_sec;
        find_first = true, search_domains)
    return result.infeasibility_proven && (time_ns() - started) / 1e9 < time_limit_sec
end

"""
Search a finite membership model of XCSP3 graphs satisfying path, circuit,
arborescence and component count relations. Connectivity is checked in the source graph. Return
graph values and original integer assignments, preserving exact labels.
"""
function solve_graph(instance::Instance; max_assignments::Integer = 10000, max_variables::Integer = 10000,
    max_domain_values::Integer = 100000, time_limit_sec::Real = 1.0,
    max_grammar_work::Integer = _DEFAULT_GRAMMAR_WORK)
    started = time_ns()
    !(time_limit_sec isa Bool) && isfinite(time_limit_sec) && time_limit_sec >= 0 ||
        throw(ArgumentError("invalid time budget"))
    plan = _prepare_graph_model(instance; max_variables, max_domain_values, max_grammar_work)
    accept(assignment) = _verify_graphs(plan, _project_graph_assignment(plan, assignment))
    remaining = max(0, time_limit_sec - (time_ns() - started) / 1e9)
    result = _solve_integer(plan.model, accept; max_assignments, max_variables, time_limit_sec=remaining, max_grammar_work)
    isnothing(result.assignment) && return result
    return merge(result, (; assignment = _project_graph_assignment(plan, result.assignment)))
end

@testitem "XCSP3 graph component counts preserve direction, shape and isolates" tags=[:graph, :solver] begin
    using XCSP3

    function fixture(tag, nodes, links, condition; directed = true, vars = "", objective = "")
        edge_tag = directed ? "arcs" : "edges"
        kind = directed ? "directed graph" : "undirected graph"
        framework = isempty(objective) ? "CSP" : "COP"
        parse_instance("""
            <instance format="XCSP3" type="$framework">
              <variables><var id="g" type="$kind">
                <required><nodes>$nodes</nodes><$edge_tag>$links</$edge_tag></required>
                <possible><nodes/><$edge_tag/></possible></var>$vars</variables>
              <constraints><$tag><graph>g</graph><condition>$condition</condition></$tag></constraints>
              $objective
            </instance>
            """)
    end
    test_cases = (
        ("nCircuits", "a b c d", "(a,b)(b,a)(c,d)(d,c)", "(eq,2)", true, true),
        ("nCircuits", "a b c d", "(a,b)(b,c)(c,d)(d,a)", "(eq,2)", true, false),
        ("nCircuits", "a b c", "(a,b)(b,a)", "(eq,1)", true, false),
        ("nPaths", "a b c", "(a,b)", "(in,2..+infinity)", true, true),
        ("nPaths", "a b c", "(a,c)(b,c)", "(ge,0)", true, false),
        ("nPaths", "a b c", "(a,b)(b,c)(a,c)", "(ge,0)", false, false),
        ("nArbos", "a b c d", "(a,b)(a,c)", "(eq,2)", true, true),
        ("nArbos", "a b c", "(a,b)(b,c)(c,a)", "(eq,0)", true, false),
        ("nCliques", "a b c d", "(a,b)(a,c)(b,c)", "(eq,2)", false, true),
        ("nCliques", "a b c", "(a,b)(b,c)", "(ge,0)", false, false),
        ("nCliques", "a b c", "(a,b)(b,a)", "(eq,2)", true, true),
        ("nCliques", "a b", "(a,b)", "(eq,1)", true, false),
        ("nPaths", "a", "(a,a)", "(eq,1)", true, false),
    )
    for (tag, nodes, links, condition, directed, valid) in test_cases
        original = fixture(tag, nodes, links, condition; directed)
        family = semantic_id(only(original.constraints))
        entry = coverage_entry(family, :graph_variable)
        @test entry.verify_assignment && :finite_graph_membership in entry.execution_profiles
        children = [CoreElement(name, Dict{String,String}(), value, CoreElement[])
            for (name, value) in (("graph", "g"), ("condition", condition))]
        element = CoreElement(tag, Dict{String,String}(), "", children)
        rule = if family in (:n_arbos, :n_cliques)
            GenericConstraint(nothing, tag, family, element)
        else
            CoreConstraint(nothing, family, (; element))
        end
        authored = Instance(; type="CSP", original.variables, constraints=[rule])
        @test length(XCSP3._prepare_graph_model(authored; max_variables=20, max_domain_values=200).relations) == 1
        expanded = write_instance(authored; preserve_structure = false)
        model = parse_instance(expanded)
        @test write_instance(model; preserve_structure = false) == expanded
        @test write_instance(model; preserve_structure=false) == write_instance(original; preserve_structure=false)
        json = write_instance_json(authored; preserve_structure = false)
        json_model = parse_instance_json(json)
        @test write_instance_json(json_model; preserve_structure = false) == json
        for replay in (authored, model, json_model)
            result = solve_graph(replay; time_limit_sec = 60)
            @test result.status === (valid ? :feasible : :infeasible)
            @test result.infeasibility_proven == !valid
            valid && @test verify_graph_solution(original, result.assignment)
        end
    end
    for kind in ("nCircuits", "nPaths", "nArbos", "nCliques")
        @test solve_graph(fixture(kind, "", "", "(eq,0)"); time_limit_sec = 60).status === :feasible
    end
    model = fixture("nArbos", "a b c d", "(a,b)(a,c)", "(eq,k)";
        vars = "<var id=\"k\">-1 0..4 20</var>", objective = "<objectives><maximize>k</maximize></objectives>")
    result = solve_graph(model; time_limit_sec = 60)
    @test result.optimality_proven && result.objective_value == result.assignment["k"] == 2
    @test !verify_graph_solution(model, merge(result.assignment, Dict("k" => 3)))
    @test_throws ArgumentError solve_graph(fixture("nArbos", "a", "", "(eq,missing)"))
end

@testitem "XCSP3 finite graph labels, bounds, paths, circuits and arborescences" tags=[:graph, :solver] begin
    using XCSP3: AbstractVariable, IntegerVariable

    leaf(tag, text="") = CoreElement(tag, Dict{String,String}(), text, CoreElement[])
    node(tag, children...; attrs=Dict{String,String}()) = CoreElement(tag, attrs, "", collect(children))
    declaration = GenericVariable("p", :directed_graph,
        node("var", node("required", leaf("nodes", "a b"), leaf("arcs", "(a,b)")),
            node("possible", leaf("nodes"), leaf("arcs")); attrs=Dict("id" => "p", "type" => "directed graph")))
    function authored_path(size)
        body = node("path", leaf("graph", "p"), leaf("start", "a"), leaf("final", "b"), leaf("size", size))
        return Instance(; type="CSP", variables=AbstractVariable[declaration, IntegerVariable("n", [1, 2])],
            constraints=[CoreConstraint(nothing, :path, (; element=body))])
    end
    native_path = authored_path("n")
    native_xml = write_instance(native_path; preserve_structure=false)
    @test occursin("<path><graph>p</graph><start>a</start><final>b</final><size>n</size></path>", native_xml)
    witness = Dict("p" => GraphValue(true, ["a", "b"], [("a", "b")]), "n" => 2)
    for replay in (native_path, parse_instance(native_xml), parse_instance_json(write_instance_json(native_path)))
        @test solve_graph(replay; time_limit_sec=60).assignment == witness
        @test verify_graph_solution(replay, witness)
        @test !verify_graph_solution(replay, merge(witness, Dict("n" => 1)))
    end
    @test_throws ArgumentError solve_graph(authored_path("missing"); time_limit_sec=60)

    for (family, variant) in ((:graph_variables, :directed_bounds), (:path, :graph_variable))
        entry = coverage_entry(family, variant)
        @test entry.verify_assignment && :finite_graph_membership in entry.execution_profiles
    end
    xml = """
        <instance format="XCSP3" type="COP">
          <variables><var id="g" type="directed graph">
            <required><nodes>0 1 2</nodes><arcs>(0,1)</arcs></required>
            <possible><nodes>3</nodes><arcs>(1,2)(1,3)(3,2)(2,0)</arcs></possible>
          </var><var id="start">-5 0 2 9</var><var id="size">2 4</var></variables>
          <constraints><path><graph>g</graph><start>start</start><final>2</final><size>size</size></path></constraints>
          <objectives><maximize>size</maximize></objectives>
        </instance>
        """
    source = parse_instance(xml)
    regenerated = write_instance(source; preserve_structure = false)
    model = parse_instance(regenerated)
    @test write_instance(model; preserve_structure = false) == regenerated
    graph = GraphValue(true, [0, 1, 2, 3], [(0,1), (1,3), (3,2)])
    expected = Dict("g" => graph, "start" => 0, "size" => 4)
    result = solve_graph(model; time_limit_sec = 60)
    @test result.optimality_proven && result.objective_value == 4
    @test result.assignment == expected
    @test verify_graph_solution(model, expected)
    json = write_instance_json(source; preserve_structure = false)
    json_model = parse_instance_json(json)
    @test write_instance_json(json_model; preserve_structure = false) == json
    json_result = solve_graph(json_model; time_limit_sec = 60)
    @test json_result.status === :optimal && json_result.optimality_proven
    @test json_result.objective_value == 4
    @test json_result.assignment == expected
    @test verify_graph_solution(source, json_result.assignment)
    vector = parse_instance(replace(xml, "<objectives>" => "<objectives combination=\"lexico\">",
        "</objectives>" => "<minimize>start</minimize></objectives>"))
    solved = solve_graph(vector; time_limit_sec=60)
    @test solved.optimality_proven && solved.objective_combination === :lexico && solved.objective_value == [4, 0]
    @test verify_graph_solution(vector, solved.assignment)
    @test verify_graph_solution(vector, solved.assignment; objective_value = [4, 0],
        require_optimality = true, time_limit_sec = 60)
    @test !verify_graph_solution(model, merge(expected, Dict("start" => 2)))
    cycle = GraphValue(true, graph.nodes, [collect(graph.edges); [(2,0)]])
    @test !verify_graph_solution(model, merge(expected, Dict("g" => cycle)))
    @test solve_graph(model; max_assignments = 1, time_limit_sec = 60).status === :assignment_limit
    @test_throws ArgumentError solve_graph(model; max_domain_values = 4)
    @test_throws ArgumentError solve_graph(parse_instance(replace(xml, "(2,0)" => "(2,42)")))

    function undirected(nodes, edges, body)
        parse_instance("""
            <instance format="XCSP3" type="CSP">
              <variables><var id="g" type="undirected graph">
                <required><nodes>$nodes</nodes><edges/></required>
                <possible><nodes/><edges>$edges</edges></possible>
              </var></variables><constraints>$body</constraints>
            </instance>
            """)
    end
    for (family, variant) in ((:graph_variables, :undirected_bounds),
            (:circuit, :graph_variable), (:arbo, :graph_variable))
        entry = coverage_entry(family, variant)
        @test entry.verify_assignment && :finite_graph_membership in entry.execution_profiles
    end
    circuit = "<circuit><graph>g</graph></circuit>"
    function authored_undirected(reference, family, children...)
        element = node(string(family), children...)
        rule = family === :arbo ? GenericConstraint(nothing, "arbo", family, element) :
            CoreConstraint(nothing, family, (; element))
        model = Instance(; type="CSP", reference.variables, constraints=[rule])
        @test length(XCSP3._prepare_graph_model(model; max_variables=20, max_domain_values=200).relations) == 1
        replay = parse_instance(write_instance(model; preserve_structure=false))
        @test write_instance(replay; preserve_structure=false) == write_instance(reference; preserve_structure=false)
        return model
    end
    triangle = authored_undirected(undirected("a b c", "(b,a)(a,c)(b,c)", circuit),
        :circuit, leaf("graph", "g"))
    expected_cycle = GraphValue(false, ["a", "b", "c"], [("a","b"), ("a","c"), ("b","c")])
    @test solve_graph(triangle; time_limit_sec = 60).assignment == Dict("g" => expected_cycle)
    disconnected = undirected("a b c d e f", "(a,b)(a,c)(b,c)(d,e)(d,f)(e,f)", circuit)
    @test solve_graph(disconnected; time_limit_sec = 60).infeasibility_proven
    tree = authored_undirected(
        undirected("a b c", "(b,a)(c,a)", "<arbo><graph>g</graph><root>a</root></arbo>"),
        :arbo, leaf("graph", "g"), leaf("root", "a"))
    @test solve_graph(tree; time_limit_sec = 60).assignment ==
        Dict("g" => GraphValue(false, ["a", "b", "c"], [("a","b"), ("a","c")]))
    singleton = undirected("a", "", "<path><graph>g</graph><start>a</start><final>a</final></path>")
    @test solve_graph(singleton; time_limit_sec = 60).assignment == Dict("g" => GraphValue(false, ["a"], []))

    for variant in (:mixed_array_domains, :domain_alias)
        entry = coverage_entry(:graph_variables, variant)
        @test entry.verify_assignment && :finite_graph_membership in entry.execution_profiles
    end
    arrays = parse_instance("""
        <instance format="XCSP3" type="CSP">
          <variables><array id="a" type="directed graph" size="[2]" startIndex="2">
            <domain for="a[2]"><required><nodes>a b</nodes><arcs>(a,b)</arcs></required><possible><nodes/><arcs/></possible></domain>
            <domain for="others"><required><nodes>x y</nodes><arcs>(x,y)(y,x)</arcs></required><possible><nodes/><arcs/></possible></domain>
          </array><array id="b" type="directed graph" size="[2]" startIndex="4" as="a"/></variables>
          <constraints><path><graph>a[2]</graph><start>a</start><final>b</final></path>
            <circuit><graph>b[5]</graph></circuit></constraints>
        </instance>
        """)
    json = write_instance_json(arrays; preserve_structure = false)
    json_arrays = parse_instance_json(json)
    @test write_instance_json(json_arrays; preserve_structure = false) == json
    for replay in (parse_instance(write_instance(arrays)), json_arrays)
        replayed = solve_graph(replay; time_limit_sec = 60)
        @test replayed.status === :feasible
        @test replayed.assignment["a[2]"] == replayed.assignment["b[4]"] == GraphValue(true, ["a","b"], [("a","b")])
        @test replayed.assignment["a[3]"] == replayed.assignment["b[5]"] == GraphValue(true, ["x","y"], [("x","y"),("y","x")])
        @test verify_graph_solution(arrays, replayed.assignment)
    end
    entry = coverage_entry(:graph_variables, :empty_domain)
    @test entry.verify_assignment && :finite_graph_membership in entry.execution_profiles
    empty = parse_instance("""<instance type="CSP"><variables><var id="g" type="directed graph"/></variables><constraints/></instance>""")
    @test solve_graph(empty; time_limit_sec = 60).infeasibility_proven
end

@testitem "XCSP3 constructs graph declarations and validates finite domains" tags=[:graph, :solver] begin
    using XCSP3

    node(tag, text=""; attrs=Dict{String,String}(), children=CoreElement[]) =
        CoreElement(tag, attrs, text, children)
    bound(tag, nodes, links, edge_tag="arcs") =
        node(tag; children=[node("nodes", nodes), node(edge_tag, links)])
    function declaration(id, kind, children=CoreElement[]; tag="var", attrs=Dict{String,String}())
        attributes = merge(attrs, Dict("id" => id, "type" => replace(string(kind), '_' => ' ')))
        return GenericVariable(id, kind, node(tag; attrs=attributes, children))
    end
    instance(vars...) = Instance(; type="CSP", variables=collect(vars))
    directed = declaration("d", :directed_graph,
        [bound("required", "a b", "(a,b)"), bound("possible", "c", "(b,c)")])
    undirected = declaration("u", :undirected_graph,
        [bound("required", "1 2", "(2,1)", "edges"), bound("possible", "3", "(3,2)", "edges")])
    empty_domain = declaration("e", :directed_graph)
    domain(selector, nodes, links) = node("domain"; attrs=Dict("for" => selector),
        children=[bound("required", nodes, links), bound("possible", "", "")])
    mixed = declaration("g", :directed_graph,
        [domain("g[2]", "a b", "(a,b)"), domain("others", "x y", "(y,x)")];
        tag="array", attrs=Dict("size" => "[2]", "startIndex" => "2"))
    alias = declaration("h", :directed_graph; tag="array",
        attrs=Dict("size" => "[2]", "startIndex" => "4", "as" => "g"))
    graph_ab = GraphValue(true, ["a", "b"], [("a", "b")])
    graph_yx = GraphValue(true, ["x", "y"], [("y", "x")])
    directed_upper = GraphValue(true, ["a", "b", "c"], [("a", "b"), ("b", "c")])
    undirected_upper = GraphValue(false, [1, 2, 3], [(1, 2), (2, 3)])

    cases = (
        (instance(directed), ("<var id=\"d\" type=\"directed graph\">",
            "<required><nodes>a b</nodes><arcs>(a,b)</arcs></required>",
            "<possible><nodes>c</nodes><arcs>(b,c)</arcs></possible>"),
            Dict("d" => directed_upper), Dict("d" => GraphValue(true, ["a", "b"], [("b", "a")]))),
        (instance(undirected), ("<var id=\"u\" type=\"undirected graph\">",
            "<required><nodes>1 2</nodes><edges>(2,1)</edges></required>",
            "<possible><nodes>3</nodes><edges>(3,2)</edges></possible>"),
            Dict("u" => undirected_upper), Dict("u" => GraphValue(false, [1, 2, 3], [(1, 2), (1, 3)]))),
        (instance(mixed), ("<domain for=\"g[2]\">", "<domain for=\"others\">"),
            Dict("g[2]" => graph_ab, "g[3]" => graph_yx),
            Dict("g[2]" => graph_yx, "g[3]" => graph_ab)),
        (instance(mixed, alias), ("<array as=\"g\" id=\"h\" size=\"[2]\" startIndex=\"4\" type=\"directed graph\"/>",),
            Dict("g[2]" => graph_ab, "g[3]" => graph_yx, "h[4]" => graph_ab, "h[5]" => graph_yx),
            Dict("g[2]" => graph_ab, "g[3]" => graph_yx, "h[4]" => graph_yx, "h[5]" => graph_ab)),
    )
    for (model, fragments, valid, invalid) in cases
        xml = write_instance(model; preserve_structure=false)
        @test all(fragment -> occursin(fragment, xml), fragments)
        json = write_instance_json(model; preserve_structure=false)
        for replay in (model, parse_instance(xml), parse_instance_json(json))
            @test verify_graph_solution(replay, valid)
            @test !verify_graph_solution(replay, invalid)
        end
    end

    model = instance(empty_domain)
    xml = write_instance(model; preserve_structure=false)
    @test occursin("<var id=\"e\" type=\"directed graph\"/>", xml)
    for replay in (model, parse_instance(xml), parse_instance_json(write_instance_json(model; preserve_structure=false)))
        @test solve_graph(replay; time_limit_sec=60).infeasibility_proven
        @test !verify_graph_solution(replay, Dict("e" => GraphValue(true, (), ())))
    end

    dangling = declaration("d", :directed_graph, [bound("possible", "a b", "(a,c)")])
    duplicate = declaration("u", :undirected_graph, [bound("possible", "1 2", "(1,2)(2,1)", "edges")])
    unnamed_empty = GenericVariable("e", :directed_graph,
        node("var", "none"; attrs=empty_domain.element.attributes))
    wrong_selector = declaration("g", :directed_graph, [domain("g[1]", "a b", "(a,b)")];
        tag="array", attrs=mixed.element.attributes)
    wrong_shape = declaration("h", :directed_graph; tag="array",
        attrs=Dict("size" => "[3]", "startIndex" => "4", "as" => "g"))
    @test_throws ArgumentError solve_graph(instance(dangling))
    @test_throws ArgumentError solve_graph(instance(duplicate))
    @test_throws ArgumentError solve_graph(instance(unnamed_empty))
    @test_throws ArgumentError solve_graph(instance(wrong_selector))
    @test_throws ArgumentError solve_graph(instance(mixed, wrong_shape))
end

@testitem "XCSP3 graph objectives certify source cost and bounded optimality" tags=[:graph, :solver] begin
    using XCSP3

    xml = """
        <instance format="XCSP3" type="COP">
          <variables>
            <var id="g" type="directed graph">
              <required><nodes>a b</nodes><arcs>(a,b)</arcs></required>
              <possible><nodes>c</nodes><arcs/></possible>
            </var><var id="k">0..3</var>
          </variables>
          <constraints><nPaths><graph>g</graph><condition>(eq,k)</condition></nPaths></constraints>
          <objectives><minimize>add(k,1)</minimize></objectives>
        </instance>
        """
    smaller = Dict("g" => GraphValue(true, ["a", "b"], [("a", "b")]), "k" => 1)
    larger = Dict("g" => GraphValue(true, ["a", "b", "c"], [("a", "b")]), "k" => 2)
    for (input, best, best_cost, worse, worse_cost) in
        ((xml, smaller, 2, larger, 3),
            (replace(xml, "minimize" => "maximize"), larger, 3, smaller, 2))
        source = parse_instance(input)
        xml_replay = parse_instance(write_instance(source; preserve_structure = false))
        json_replay = parse_instance_json(write_instance_json(source; preserve_structure = false))
        for model in (source, xml_replay, json_replay)
            solved = solve_graph(model; time_limit_sec = 60)
            @test solved.optimality_proven && solved.objective_value == best_cost
            @test solved.assignment == best
            @test verify_graph_solution(model, best; objective_value = best_cost)
            @test !verify_graph_solution(model, best; objective_value = worse_cost)
            @test !verify_graph_solution(model, best; objective_value = true)
            @test verify_graph_solution(model, best; objective_value = best_cost,
                require_optimality = true, time_limit_sec = 60)
            @test verify_graph_solution(model, worse; objective_value = worse_cost)
            @test !verify_graph_solution(model, worse; objective_value = worse_cost,
                require_optimality = true, time_limit_sec = 60)
            @test !verify_graph_solution(model, best; require_optimality = true,
                max_assignments = 0, time_limit_sec = 60)
            @test !verify_graph_solution(model, best; require_optimality = true, time_limit_sec = 0)
        end
    end
    csp = parse_instance(replace(xml, "type=\"COP\"" => "type=\"CSP\"",
        "<objectives><minimize>add(k,1)</minimize></objectives>" => ""))
    @test verify_graph_solution(csp, smaller)
    @test !verify_graph_solution(csp, smaller; objective_value = 2)
    @test !verify_graph_solution(csp, smaller; require_optimality = true, time_limit_sec = 60)
end

@testitem "XCSP3 logical constraints with graph operands" tags=[:graph, :solver, :graph_logic] begin
    using XCSP3: AbstractVariable, IntegerVariable

    leaf(tag, text="") = CoreElement(tag, Dict{String,String}(), text, CoreElement[])
    node(tag, children...; attrs=Dict{String,String}()) = CoreElement(tag, attrs, "", collect(children))
    path = node("path", leaf("graph", "g"), leaf("start", "a"), leaf("final", "b"))
    reverse_path = node("path", leaf("graph", "g"), leaf("start", "b"), leaf("final", "a"))
    arbo = node("arbo", leaf("graph", "g"), leaf("root", "a"))
    flag = leaf("intension", "eq(flag,1)")
    declaration = GenericVariable("g", :directed_graph,
        node("var", node("required", leaf("nodes", "a b"), leaf("arcs", "(a,b)")),
            node("possible", leaf("nodes"), leaf("arcs")); attrs=Dict("id" => "g", "type" => "directed graph")))
    function authored(semantic, element, value)
        constraint = CoreConstraint(nothing, semantic, (; element), element.attributes)
        return Instance(; type="CSP", variables=AbstractVariable[declaration, IntegerVariable("flag", [value])],
            constraints=[constraint])
    end
    graph = GraphValue(true, ["a", "b"], [("a", "b")])
    for (semantic, element, expected) in (
            (:not, node("not", node("and", path, flag)), (true, false)),
            (:and, node("and", arbo, flag), (false, true)),
            (:or, node("or", reverse_path, flag), (false, true)),
            (:xor, node("xor", node("not", reverse_path), flag), (true, false)),
            (:iff, node("iff", arbo, flag), (false, true)),
            (:if_then, node("ifThen", flag, reverse_path), (true, false)),
            (:if_then_else, node("ifThenElse", flag, arbo, reverse_path), (false, true)),
            (:not, node("not", reverse_path; attrs=Dict("reifiedBy" => "flag")), (false, true)))
        for value in 0:1
            source = authored(semantic, element, value)
            xml = write_instance(source; preserve_structure=false)
            @test occursin("</$(element.tag)>", xml) && occursin("<graph>g</graph>", xml)
            feasible = expected[value + 1]
            assignment = Dict("g" => graph, "flag" => value)
            for model in (source, parse_instance(xml), parse_instance_json(write_instance_json(source)))
                @test verify_graph_solution(model, assignment) == feasible
                @test !verify_graph_solution(model, Dict("flag" => value))
                result = solve_graph(model; time_limit_sec = 60)
                @test feasible ? result.assignment == assignment : result.infeasibility_proven
            end
        end
    end
    for (semantic, tag, invalid) in ((:not, "not", (path, flag)), (:and, "and", (path,)),
            (:or, "or", (path,)), (:xor, "xor", (path,)), (:iff, "iff", (path,)),
            (:if_then, "ifThen", (path,)), (:if_then_else, "ifThenElse", (path, flag)))
        @test_throws ArgumentError solve_graph(authored(semantic, node(tag, invalid...), 1); time_limit_sec=60)
    end
end

@testitem "XCSP3 projected graph witnesses may omit unused integers" tags=[:graph, :graph_projected_integers] begin
    xml = """
        <instance format="XCSP3" type="COP">
          <variables>
            <var id="g" type="directed graph">
              <required><nodes>1 2</nodes><arcs>(1,2)</arcs></required>
              <possible><nodes/><arcs/></possible>
            </var>
            <var id="spare" type="undirected graph"><possible><nodes>a</nodes><edges/></possible></var>
            <var id="start">1</var><var id="size">2</var><var id="flag">1</var>
            <var id="count">1</var><var id="score">1..3</var>
            <array id="padding" size="[2]" startIndex="5">0..1</array>
          </variables>
          <constraints>
            <path reifiedBy="flag"><graph>g</graph><start>start</start><final>2</final><size>size</size></path>
            <nPaths><graph>g</graph><condition>(eq,count)</condition></nPaths>
          </constraints>
          <objectives><maximize>score</maximize></objectives>
          <annotations><variables><output>size g score flag start count</output></variables></annotations>
        </instance>
        """
    source = parse_instance(xml)
    graph = GraphValue(true, [1, 2], [(1, 2)])
    partial = Dict{String,Any}("g" => graph, "start" => 1, "size" => 2, "flag" => 1, "count" => 1, "score" => 3)
    for model in (source, parse_instance_json(write_instance_json(source)))
        solved = solve_graph(model; time_limit_sec=60)
        @test solved.optimality_proven && solved.objective_value == 3
        reported = solution_output(model, solved.assignment)
        projected = Dict{String,Any}(record.name => record.value for record in reported)
        @test projected == partial
        @test [record.name for record in reported] == ["size", "g", "score", "flag", "start", "count"]
        @test projected["g"].nodes !== solved.assignment["g"].nodes
        @test_throws ArgumentError solution_output(model, merge(partial, Dict("g" => GraphValue(false, [1, 2], [(1, 2)]))))
        @test verify_graph_solution(model, projected; objective_value=3, require_optimality=true,
            max_assignments=3, time_limit_sec=60)
        @test !verify_graph_solution(model, projected; objective_value=3, require_optimality=true,
            max_assignments=2, time_limit_sec=60)
        wildcard = merge(projected, Dict("padding[5]" => nothing))
        @test verify_graph_solution(model, wildcard; objective_value=3, require_optimality=true,
            max_assignments=3, time_limit_sec=60)
        @test !verify_graph_solution(model, merge(projected, Dict("padding[5]" => 2)))
        @test !verify_graph_solution(model, merge(projected, Dict("score" => 2)); objective_value=2,
            require_optimality=true, time_limit_sec=60)
        for used in ("start", "size", "flag", "count", "score")
            @test !verify_graph_solution(model, merge(projected, Dict(used => nothing)))
        end
    end
    conditional = parse_instance(replace(xml, "</constraints>" =>
        "<intension>eq(if(eq(score,3),0,padding[5]),0)</intension></constraints>"))
    @test !verify_graph_solution(conditional, partial)
    @test verify_graph_solution(conditional, merge(partial, Dict("padding[5]" => 1)))
    logical = parse_instance(replace(xml, "</constraints>" =>
        """<or><path><graph>g</graph><start>2</start><final>1</final></path>
        <intension>eq(padding[6],1)</intension></or></constraints>"""))
    @test !verify_graph_solution(logical, partial)
    @test verify_graph_solution(logical, merge(partial, Dict("padding[6]" => 1)))
end

@testitem "XCSP3 graph witnesses may omit unused graphs" tags=[:graph, :solver, :graph_partial_witness] begin
    spare = """
        <var id="spare" type="undirected graph">
          <required><nodes>c</nodes><edges/></required>
          <possible><nodes>d</nodes><edges>(c,d)</edges></possible>
        </var>
        """
    xml = """
        <instance format="XCSP3" type="COP">
          <variables>
            <var id="g" type="directed graph">
              <required><nodes>a b</nodes><arcs>(a,b)</arcs></required>
              <possible><nodes/><arcs/></possible>
            </var>
            $spare
            <var id="k">1..2</var>
          </variables>
          <constraints><nPaths><graph>g</graph><condition>(le,k)</condition></nPaths></constraints>
          <objectives><minimize>k</minimize></objectives>
        </instance>
        """
    source = parse_instance(xml)
    graph = GraphValue(true, ["a", "b"], [("a", "b")])
    partial = Dict{String,Any}("g" => graph, "k" => 1)
    for model in (source, parse_instance_json(write_instance_json(source)))
        options = (; require_optimality = true, time_limit_sec = 60)
        @test verify_graph_solution(model, partial; objective_value = 1, options...)
        @test verify_graph_solution(model, merge(partial, Dict("spare" => nothing)); objective_value = 1, options...)
        @test !verify_graph_solution(model, merge(partial, Dict("k" => 2)); objective_value = 2, options...)
        @test !verify_graph_solution(model, Dict("k" => 1))
        @test !verify_graph_solution(model, merge(partial, Dict("g" => nothing)))
        @test !verify_graph_solution(model, merge(partial, Dict("unexpected" => nothing)))
        @test !verify_graph_solution(model, merge(partial, Dict("spare" => GraphValue(false, (), ()))))
        solved = solve_graph(model; time_limit_sec=60)
        @test solved.optimality_proven && solved.objective_value == 1
        @test verify_graph_solution(model, solved.assignment; objective_value=1)
    end
    empty_domain = parse_instance(replace(xml, spare => "<var id=\"spare\" type=\"undirected graph\"/>"))
    @test !verify_graph_solution(empty_domain, partial)
end

@testitem "XCSP3 graph constraints preserve full and half reification" tags=[:graph, :solver] begin
    using XCSP3
    using XCSP3: IntegerVariable

    function fixture(tag, marker, body; flag_domain = "0..1")
        parse_instance("""
            <instance format="XCSP3" type="CSP">
              <variables><var id="g" type="directed graph">
                <required><nodes>a b</nodes><arcs>(a,b)</arcs></required>
                <possible><nodes/><arcs/></possible>
              </var><var id="flag">$flag_domain</var></variables>
              <constraints><$tag $marker><graph>g</graph>$body</$tag></constraints>
            </instance>
            """)
    end
    element(tag, text = ""; attrs = Dict{String,String}(), children = CoreElement[]) =
        CoreElement(tag, attrs, text, children)
    graph_declaration = GenericVariable("g", :directed_graph,
        element("var"; attrs = Dict("id" => "g", "type" => "directed graph"),
            children = [
                element("required"; children = [element("nodes", "a b"), element("arcs", "(a,b)")]),
                element("possible"; children = [element("nodes"), element("arcs")])]))
    function generated(tag, mode, predicate, flag)
        semantic, children = if tag == "path"
            start, finish = predicate ? ("a", "b") : ("b", "a")
            :path, [element("start", start), element("final", finish)]
        else
            :n_paths, [element("condition", predicate ? "(eq,1)" : "(eq,2)")]
        end
        attrs = Dict("id" => "relation", mode => "flag")
        node = element(tag; attrs, children = [element("graph", "g"); children])
        relation = CoreConstraint("relation", semantic, (element = node,), copy(attrs))
        return Instance(; type = "CSP",
            variables = XCSP3.AbstractVariable[graph_declaration, IntegerVariable("flag", [flag])], constraints = [relation])
    end
    function check(model, assignment, valid)
        @test verify_graph_solution(model, assignment) == valid
        result = solve_graph(model; time_limit_sec = 60)
        @test result.status === (valid ? :feasible : :infeasible)
        @test valid ? result.assignment == assignment : result.infeasibility_proven
    end
    graph = GraphValue(true, ["a", "b"], [("a", "b")])
    # Columns are (predicate, flag) = (false,0), (false,1), (true,0), (true,1).
    modes = (("reifiedBy", :graph_equivalent, (true, false, false, true)),
        ("hreifiedFrom", :graph_from_variable, (true, false, true, true)),
        ("hreifiedTo", :graph_to_variable, (true, true, false, true)))
    relations = (
        ("path", "<start>b</start><final>a</final>", "<start>a</start><final>b</final>"),
        ("nPaths", "<condition>(eq,2)</condition>", "<condition>(eq,1)</condition>"))
    for (tag, false_body, true_body) in relations, (mode, variant, expected) in modes
        entry = coverage_entry(:reification, variant)
        @test entry.full_section == "5.2 / 10.3"
        @test entry.read_xml && entry.generate && entry.validate && entry.write_xml && entry.verify_assignment
        @test entry.execution_profiles == (:finite_graph_membership,)
        marker = mode * "=\"flag\""
        for (predicate, body) in enumerate((false_body, true_body)), flag in 0:1
            valid = expected[2 * (predicate - 1) + flag + 1]
            assignment = Dict("g" => graph, "flag" => flag)
            direct = generated(tag, mode, predicate == 2, flag)
            plan = XCSP3._prepare_graph_model(direct; max_variables=8, max_domain_values=16)
            @test only(plan.relations).reification == (Symbol(mode) => "flag")
            check(direct, assignment, valid)
            source = fixture(tag, marker, body; flag_domain = string(flag))
            check(source, assignment, valid)
            xml = parse_instance(write_instance(direct))
            json = parse_instance_json(write_instance_json(direct))
            for model in (xml, json)
                @test only(model.constraints).id == "relation"
                @test only(model.constraints).attributes[mode] == "flag"
                check(model, assignment, valid)
            end
        end
    end

    body = "<start>a</start><final>b</final>"
    @test_throws ArgumentError solve_graph(fixture("path", "reifiedBy=\"flag\"", body; flag_domain = "0..2"))
    @test_throws ArgumentError solve_graph(fixture("path", "hreifiedTo=\"missing\"", body))
    @test_throws ArgumentError solve_graph(fixture("path", "reifiedBy=\"flag\" hreifiedTo=\"flag\"", body))
end
