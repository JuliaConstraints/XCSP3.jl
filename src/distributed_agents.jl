struct _DistributedAgent
    id::Union{Nothing,String}
    variables::Vector{String}
    constraints::Vector{Int}
    links::Dict{Int,_RealNumber}
end

function _distributed_child(agent, tag, required)
    children = filter(child -> child.tag == tag, agent.children)
    if isempty(children)
        required && throw(ArgumentError("XCSP3 agent requires <$tag>"))
        return nothing
    end
    length(children) == 1 && _weighted_scalar(only(children)) ||
        throw(ArgumentError("invalid XCSP3 agent <$tag>"))
    return only(children).text
end

function _distributed_links(agent, ids)
    links = Dict{Int,_RealNumber}()
    messages = filter(child -> child.tag == "comm", agent.children)
    for message in messages
        cost_text = get(message.attributes, "cost", nothing)
        isempty(message.children) && length(message.attributes) == !isnothing(cost_text) &&
            (length(messages) == 1 || !isnothing(cost_text)) ||
            throw(ArgumentError("invalid XCSP3 agent communication cost group"))
        cost = isnothing(cost_text) ? zero(_RealNumber) : _exact_real(cost_text)
        cost >= 0 || throw(ArgumentError("negative XCSP3 agent communication cost"))
        for id in split(message.text)
            target = get(ids, id, 0)
            target != 0 && !haskey(links, target) ||
                throw(ArgumentError("unknown or repeated XCSP3 communication target $id"))
            links[target] = cost
        end
    end
    return links
end

function _distributed_agents(instance, names, scopes, layouts)
    length(scopes) == length(instance.constraints) || throw(ArgumentError("missing XCSP3 constraint scopes"))
    source = _instance_metadata(instance, "source")
    section = _instance_section(source, "agents")
    isnothing(section) && throw(ArgumentError("missing XCSP3 agents section"))
    isempty(section.text) &&
        count(child -> child.tag == "agents", source.children) == 1 ||
        throw(ArgumentError("XCSP3 distributed instances require one agents section"))
    modes = ("varsModel" => "bijection", "ctrsModel" => "TKC", "commModel" => "scope")
    all(option -> option in modes, section.attributes) ||
        throw(ArgumentError("unknown XCSP3 agents model"))
    bijection, known, scope_graph = (haskey(section.attributes, option) for (option, _) in modes)
    isempty(names) && throw(ArgumentError("XCSP3 distributed instances require variables"))
    declarations = section.children
    implicit = isempty(declarations)
    implicit && !(bijection && known && scope_graph) &&
        throw(ArgumentError("implicit XCSP3 agents require bijection, TKC and scope"))

    ids = Dict{String,Int}()
    owner = Dict{String,Int}()
    declared_names = Dict(name => nothing for name in names)
    variables = Vector{String}[]
    labels = Union{Nothing,String}[]
    if implicit
        for (index, name) in enumerate(names)
            owner[name] = index
            push!(variables, [name])
            push!(labels, nothing)
        end
    else
        for (index, declaration) in enumerate(declarations)
            id = get(declaration.attributes, "id", nothing)
            declaration.tag == "agent" && isempty(declaration.text) &&
                length(declaration.attributes) == !isnothing(id) &&
                all(child -> child.tag in ("vars", "ctrs", "comm"), declaration.children) ||
                throw(ArgumentError("invalid XCSP3 agent declaration"))
            if !isnothing(id)
                !isempty(id) && !haskey(ids, id) || throw(ArgumentError("invalid or duplicate XCSP3 agent id $id"))
                ids[id] = index
            end
            owned = _quantified_variables(_distributed_child(declaration, "vars", true), layouts, declared_names)
            bijection && length(owned) != 1 && throw(ArgumentError("XCSP3 bijection requires one variable per agent"))
            for name in owned
                haskey(declared_names, name) && !haskey(owner, name) ||
                    throw(ArgumentError("unknown or multiply owned XCSP3 distributed variable $name"))
                owner[name] = index
            end
            push!(variables, owned)
            push!(labels, id)
        end
    end
    length(owner) == length(names) || throw(ArgumentError("XCSP3 agents must partition the variables"))

    constraints = Dict{String,Int}()
    inferred = [Int[] for _ in labels]
    neighbors = [Set{Int}() for _ in labels]
    for (index, (constraint, scope)) in enumerate(zip(instance.constraints, scopes))
        id = constraint.id
        if !isnothing(id)
            haskey(constraints, id) && throw(ArgumentError("duplicate XCSP3 distributed constraint id $id"))
            constraints[id] = index
        end
        agents = unique(owner[name] for name in scope)
        for agent in agents
            push!(inferred[agent], index)
            for neighbor in agents
                neighbor != agent && push!(neighbors[agent], neighbor)
            end
        end
    end

    result = _DistributedAgent[]
    for index in eachindex(labels)
        knowledge = inferred[index]
        if implicit
            links = Dict(neighbor => zero(_RealNumber) for neighbor in neighbors[index])
        else
            declaration = declarations[index]
            text = _distributed_child(declaration, "ctrs", !known)
            if !isnothing(text)
                listed = [get(constraints, id, 0) for id in split(text)]
                allunique(listed) && all(!iszero, listed) ||
                    throw(ArgumentError("unknown or repeated XCSP3 agent constraint"))
                known && Set(listed) != Set(knowledge) &&
                    throw(ArgumentError("XCSP3 agent constraints disagree with TKC"))
                knowledge = listed
            end
            if any(child -> child.tag == "comm", declaration.children)
                links = _distributed_links(declaration, ids)
                scope_graph && Set(keys(links)) != neighbors[index] &&
                    throw(ArgumentError("XCSP3 agent links disagree with scope topology"))
            else
                scope_graph || throw(ArgumentError("XCSP3 agent requires <comm> outside the scope model"))
                links = Dict(neighbor => zero(_RealNumber) for neighbor in neighbors[index])
            end
        end
        push!(result, _DistributedAgent(labels[index], variables[index], knowledge, links))
    end
    return result
end

# Traverse directed links in declaration order so repeated runs choose the same routes.
function _distributed_predecessors(agents, start)
    predecessor = zeros(Int, length(agents))
    predecessor[start] = start
    queue = [start]
    next = 1
    while next <= length(queue)
        from = queue[next]
        next += 1
        for target in sort!(collect(keys(agents[from].links)))
            predecessor[target] == 0 || continue
            predecessor[target] = from
            push!(queue, target)
        end
    end
    return predecessor
end

function _distributed_route(predecessors, origin, destination)
    route = [destination]
    while last(route) != origin
        push!(route, predecessors[last(route)])
    end
    return reverse!(route)
end

const _DistributedFactor = NamedTuple{(:agent, :routes), Tuple{Union{Nothing,Int}, Dict{String,Vector{Int}}}}

function _distributed_factors(agents, scopes)
    owner = Dict(name => index for (index, agent) in enumerate(agents) for name in agent.variables)
    predecessors = Dict{Int,Vector{Int}}()
    return map(enumerate(scopes)) do (index, scope)
        routes = Dict{String,Vector{Int}}()
        isempty(scope) && return _DistributedFactor((nothing, routes))
        starts = unique(owner[name] for name in scope)
        for origin in starts
            get!(predecessors, origin) do
                _distributed_predecessors(agents, origin)
            end
        end
        agent = findfirst(eachindex(agents)) do candidate
            index in agents[candidate].constraints &&
                all(origin -> predecessors[origin][candidate] != 0, starts)
        end
        isnothing(agent) && throw(ArgumentError("no knowledgeable XCSP3 agent can receive the scope of constraint $index"))
        for name in scope
            origin = owner[name]
            routes[name] = _distributed_route(predecessors[origin], origin, agent)
        end
        return _DistributedFactor((agent, routes))
    end
end

function _prepare_distributed(instance, max_variables, max_table_entries, max_domain_values;
    domain_type = Domain, check_time = Returns(nothing))
    instance.type in ("DisCSP", "DisWCSP") && (isnothing(instance.objectives) || isempty(instance.objectives)) ||
        throw(ArgumentError("expected an XCSP3 DisCSP or DisWCSP without explicit objectives"))
    for limit in (max_variables, max_table_entries, max_domain_values)
        _is_xcsp_integer(limit) && 0 <= limit <= typemax(Int) ||
            throw(ArgumentError("invalid XCSP3 distributed input budget"))
    end
    weighted = instance.type == "DisWCSP"
    lower, upper = weighted ? _weighted_bounds(instance) : (0, nothing)
    symbolic = nothing
    if _has_symbolic_variables(instance)
        weighted && throw(ArgumentError("the DisWCSP profile requires finite integer variables"))
        declarations = Instance(; format = instance.format, type = "CSP", variables = instance.variables,
            annotations = instance.annotations)
        symbolic = _prepare_symbolic(declarations; max_variables, max_domain_values)
        (; domains, layouts) = symbolic
        order = Dict(variable.id => i for (i, variable) in enumerate(instance.variables))
        names = sort!([symbolic.names; symbolic.integer_names]; by = name -> order[first(split(name, '['; limit=2))])
    else
        layouts = _solution_array_layouts(instance)
        names, domains = _integer_model_domains(domain_type, instance, layouts, max_variables)
    end
    isempty(instance.constraints) && throw(ArgumentError("XCSP3 distributed instances require constraints"))
    constraints = Union{_QuantifiedConstraint,_WeightedTerm,_SourcePredicate}[]
    rows_left = Ref(Int(max_table_entries))
    scopes = map(instance.constraints) do source
        check_time()
        scope = Set{String}()
        element = _valued_element(source)
        if !isnothing(symbolic)
            predicate = _prepare_source_predicate(source, layouts, symbolic.values, domains; rows_left)
            _source_predicate_scope!(scope, predicate, domains)
            push!(constraints, predicate)
        elseif !isnothing(element) && get(element.attributes, "type", nothing) == "soft" && _has_explicit_cost(element)
            constraint = _prepare_relaxed_integer_constraint(source, layouts, domains, rows_left)
            _quantified_scope!(scope, constraint, domains, identity)
            push!(constraints, constraint)
        elseif weighted && !isnothing(element) && get(element.attributes, "type", nothing) == "soft"
            push!(constraints, _weighted_term(element, layouts, domains, rows_left; references = scope))
        else
            constraint = _weighted_source_hard(source, layouts, domains, rows_left)
            _quantified_scope!(scope, constraint, domains, identity)
            push!(constraints, constraint)
        end
        sort!(collect(scope))
    end
    agents = _distributed_agents(instance, names, scopes, layouts)
    check_time()
    factors = _distributed_factors(agents, scopes)
    return (; names, domains, constraints, agents, factors, weighted, lower, upper, symbolic)
end

_distributed_local_values(assignment, factor) =
    Dict{String,valtype(assignment)}(name => assignment[name] for name in keys(factor.routes))
_distributed_full_values(assignment, factor) = assignment

_distributed_contribution(constraint::_QuantifiedConstraint, assignment, domains) =
    _verify_core_constraint(constraint, assignment, domains) ? 0 : nothing
_distributed_contribution(term::_WeightedTerm, assignment, domains) = _weighted_contribution(term, assignment)
_distributed_contribution(predicate::_SourcePredicate, assignment, domains) =
    _predicate_truth(predicate, assignment, domains) ? 0 : nothing

function _distributed_value(plan, assignment, project = _distributed_local_values)
    total = plan.lower
    for (constraint, factor) in zip(plan.constraints, plan.factors)
        local_values = project(assignment, factor)
        value = _distributed_contribution(constraint, local_values, plan.domains)
        isnothing(value) && return nothing
        total += value
    end
    return !isnothing(plan.upper) && total >= plan.upper ? nothing : total
end

function _distributed_states(plan, assignment)
    return [(; id = agent.id, assignment = Dict(name => assignment[name] for name in agent.variables
            if !isnothing(get(assignment, name, nothing))),
        known_constraints = copy(agent.constraints), links = copy(agent.links)) for agent in plan.agents]
end

_distributed_domain_value(domain::Domain) = _search_first(domain, false)
_distributed_domain_value(domain::_UnboundedSolutionDomain) = something(first(domain.intervals)..., 0)

"""
    verify_distributed_solution(instance, assignment, states; cost=nothing,
        require_optimality=false, smt_optimality=false, max_assignments=10000,
        max_steps=100000, time_limit_sec=1.0, max_variables=10000,
        max_table_entries=100000, max_domain_values=100000)

Verify distributed agent states and the exact implicit DisWCSP cost, if
applicable. Variables with nonempty domains unused by all factors may be
omitted from the global assignment and their owners' states. The global
assignment also accepts `nothing` for these variables.
With `require_optimality=true`, rule out lower costs. The default proof searches
the finite declared domains of variables used by factors within `max_assignments`.
Set `smt_optimality=true` to use the optional integer SMT profile with
`max_steps`, including for supported infinite domains. Either proof shares
the deadline with witness verification. An exhausted proof budget or a
DisCSP instance has no verified optimality.
"""
function verify_distributed_solution(instance::Instance, assignment::AbstractDict, states;
    cost = nothing, require_optimality::Bool = false, smt_optimality::Bool = false,
    max_assignments::Integer = 10000, max_steps::Integer = 100000, time_limit_sec::Real = 1.0,
    max_variables::Integer = 10000, max_table_entries::Integer = 100000, max_domain_values::Integer = 100000)
    started = time_ns()
    require_optimality && _validate_valued_search_limits(
        smt_optimality ? max_steps : max_assignments, time_limit_sec)
    check_time = require_optimality ? _smt_integer_deadline(started, time_limit_sec) : Returns(nothing)
    plan = try
        _prepare_distributed(instance, max_variables, max_table_entries, max_domain_values;
            domain_type = _integer_witness_domain_type(instance), check_time)
    catch error
        error isa _SMTPreparationTimeout || rethrow()
        return false
    end
    required = Dict(name => nothing for factor in plan.factors for name in keys(factor.routes))
    valid = if isnothing(plan.symbolic)
        _valid_valued_assignment(plan, assignment, required)
    else
        _valid_symbolic_assignment(plan.symbolic, assignment) &&
            all(name -> !isnothing(get(assignment, name, nothing)), keys(required))
    end
    valid && states == _distributed_states(plan, assignment) || return false
    value = _distributed_value(plan, assignment)
    !isnothing(value) && (plan.weighted ? _is_xcsp_integer(cost) && value == cost : isnothing(cost)) || return false
    require_optimality || return true
    plan.weighted || return false
    remaining = time_limit_sec - (time_ns() - started) / 1e9
    remaining > 0 || return false
    if smt_optimality
        complete = Dict{String,DomainInteger}(name =>
            (isnothing(get(assignment, name, nothing)) ? _distributed_domain_value(plan.domains[name]) : assignment[name])
            for name in plan.names)
        return verify_affine_integer_solution(instance, complete; objective_value = value,
            require_optimality = true, max_variables, max_table_entries, max_steps,
            time_limit_sec = remaining)
    end
    names = filter(name -> haskey(required, name), plan.names)
    all(name -> plan.domains[name] isa Domain, names) || return false
    search = (; names, domains = Dict{String,Domain}(name => plan.domains[name] for name in names))
    result = _search_lower_valued_cost(plan, search, _distributed_value, value,
        started, max_assignments, time_limit_sec)
    return result.infeasibility_proven && (time_ns() - started) / 1e9 < time_limit_sec
end

"""
    solve_distributed(instance; max_assignments=10000, max_variables=10000,
        max_table_entries=100000, max_domain_values=100000, time_limit_sec=1.0, seed=0)

Enumerate finite DisCSP or integer DisWCSP decisions in a local simulation.
A constraint evaluator reads only the variables in its scope, with a directed
route from each owner to an agent that knows the constraint. Return the source
assignment, agent states, and scope routes. DisWCSP minimizes exact source
costs and returns its verified implicit objective value.
"""
function solve_distributed(instance::Instance; max_assignments::Integer = 10000,
    max_variables::Integer = 10000, max_table_entries::Integer = 100000,
    max_domain_values::Integer = 100000, time_limit_sec::Real = 1.0, seed::Integer = 0)
    started = time_ns()
    _validate_valued_search_limits(max_assignments, time_limit_sec)
    plan = _prepare_distributed(instance, max_variables, max_table_entries, max_domain_values)
    result = if isnothing(plan.symbolic)
        advice = _integer_search_advice(instance)
        incidence = nothing
        if _needs_integer_degrees(advice)
            incidence = _integer_incidence(_needs_dynamic_degrees(advice))
            for factor in plan.factors
                _record_integer_scope!(incidence, keys(factor.routes))
            end
        end
        _solve_valued(advice, plan, _distributed_value, (<), started, max_assignments, time_limit_sec;
            satisfaction = !plan.weighted, seed, incidence)
    else
        satisfies(assignment) = !isnothing(_distributed_value(plan, assignment))
        _search_symbolic(plan.symbolic, satisfies, nothing, (<), started, max_assignments, time_limit_sec)
    end
    assignment = result.assignment
    states = isnothing(assignment) ? nothing : _distributed_states(plan, assignment)
    expected = plan.weighted ? result.objective_value : 0
    isnothing(assignment) || _distributed_value(plan, assignment, _distributed_full_values) == expected ||
        error("invalid internal XCSP3 distributed solution")
    return (; result..., objective_value = plan.weighted ? result.objective_value : nothing, states, factors = plan.factors)
end

@testitem "XCSP3 distributed agents resolve ownership, knowledge and directed costs" tags=[:distributed] begin
    xml = """
        <instance format="XCSP3" type="DisCSP">
          <variables><var id="x">0..1</var><var id="y">0..1</var></variables>
          <constraints><intension id="both">ne(x,y)</intension><intension id="local">eq(y,1)</intension></constraints>
          <agents ctrsModel="TKC" commModel="scope">
            <agent id="a"><vars>x</vars><comm cost="1/2">b</comm></agent>
            <agent id="b"><vars>y</vars><ctrs>both local</ctrs><comm cost="2">a</comm></agent>
          </agents>
        </instance>
        """
    agents(model) = XCSP3._distributed_agents(model, ["x", "y"], [["x", "y"], ["y"]], Dict())
    model = parse_instance(xml)
    declaration = XCSP3._instance_section(XCSP3._instance_metadata(model, "source"), "agents")
    authored = generate_framework_instance("DisCSP", declaration;
        variables=model.variables, constraints=model.constraints)
    for replay in (model, authored, parse_instance(write_instance(authored; preserve_structure=false)),
            parse_instance_json(write_instance_json(model; preserve_structure=false)))
        topology = agents(replay)
        @test getfield.(topology, :variables) == [["x"], ["y"]]
        @test getfield.(topology, :constraints) == [[1], [1, 2]]
        @test getfield.(topology, :links) == [Dict(2 => 1//2), Dict(1 => 2)]
        result = solve_distributed(replay; time_limit_sec=60)
        @test result.status === :feasible && result.assignment == Dict("x" => 0, "y" => 1)
        @test result.factors[1].routes == Dict("x" => [1], "y" => [2, 1])
        @test verify_distributed_solution(replay, result.assignment, result.states)
        @test !verify_distributed_solution(replay, result.assignment, result.states;
            require_optimality=true, time_limit_sec=60)
        result.states[1].assignment["x"] = 1
        @test !verify_distributed_solution(replay, result.assignment, result.states)
    end
    implicit = replace(xml, r"<agents.*?</agents>"s =>
        """<agents ctrsModel="TKC" commModel="scope" varsModel="bijection"/>""")
    @test getfield.(agents(parse_instance(implicit)), :links) == [Dict(2 => 0), Dict(1 => 0)]
    starved = solve_distributed(model; max_assignments=1, time_limit_sec=60)
    @test starved.status === :assignment_limit && isnothing(starved.states)
    impossible = parse_instance(replace(xml, "eq(y,1)" => "eq(y,2)"))
    @test solve_distributed(impossible; time_limit_sec=60).infeasibility_proven
    disconnected = parse_instance(replace(xml, " commModel=\"scope\"" => "",
        r"<comm cost=\"[^\"]+\">[^<]+" => "<comm>"))
    @test_throws ArgumentError solve_distributed(disconnected; time_limit_sec=60)
    for variant in (replace(xml, "<vars>y" => "<vars>x"),
            replace(xml, "both local</ctrs>" => "local</ctrs>"),
            replace(xml, ">b</comm>" => ">unknown</comm>"))
        @test_throws ArgumentError agents(parse_instance(variant))
    end
end

@testitem "XCSP3 distributed weighted search minimizes source costs and routes cost variables" tags=[:distributed] begin
    xml = """
        <instance format="XCSP3" type="DisWCSP">
          <variables><var id="x">0..2</var><var id="y">0..2</var><var id="z">0..2</var></variables>
          <constraints lb="2" ub="9">
            <intension id="distinct">ne(x,y)</intension>
            <intension id="preferred" type="soft" violationCost="3">eq(x,1)</intension>
            <extension id="table" type="soft" defaultCost="4">
              <list>x y</list><tuples cost="0">(1,0)</tuples><tuples cost="1">(1,2)</tuples>
            </extension>
            <intension id="defined" type="soft"><function>dist(x,y)</function><cost>z</cost></intension>
            <intension id="score" type="soft">z</intension>
          </constraints>
          <agents varsModel="bijection" ctrsModel="TKC" commModel="scope"/>
        </instance>
        """
    model = parse_instance(xml)
    wcsp = parse_instance(replace(xml, "DisWCSP" => "WCSP", r"<agents[^>]+/>" => ""))
    baseline = solve_weighted(wcsp; time_limit_sec=60)
    metadata = XCSP3._instance_metadata(model, "source")
    declaration = XCSP3._instance_section(metadata, "agents")
    authored = generate_framework_instance("DisWCSP", declaration;
        variables=model.variables, constraints=model.constraints,
        constraint_attributes=XCSP3._instance_section(metadata, "constraints").attributes)
    @test occursin("<cost>z</cost>", write_instance(authored; preserve_structure=false))
    for replay in (model, authored, parse_instance(write_instance(authored; preserve_structure=false)),
            parse_instance_json(write_instance_json(model; preserve_structure=false)))
        result = solve_distributed(replay; time_limit_sec=60)
        @test result.optimality_proven && result.objective_value == baseline.objective_value == 3
        @test result.assignment == baseline.assignment == Dict("x" => 1, "y" => 0, "z" => 1)
        @test Set(keys(result.factors[4].routes)) == Set(["x", "y", "z"])
        @test verify_distributed_solution(replay, result.assignment, result.states; cost=result.objective_value)
        @test !verify_distributed_solution(replay, result.assignment, result.states; cost=4)
        @test verify_distributed_solution(replay, result.assignment, result.states;
            cost=3, require_optimality=true, time_limit_sec=60)
        @test !verify_distributed_solution(replay, result.assignment, result.states;
            cost=3, require_optimality=true, max_assignments=0, time_limit_sec=60)
        @test !verify_distributed_solution(replay, result.assignment, result.states;
            cost=3, require_optimality=true, time_limit_sec=0)

        worse = Dict("x" => 1, "y" => 2, "z" => 1)
        worse_states = deepcopy(result.states)
        only(filter(state -> haskey(state.assignment, "y"), worse_states)).assignment["y"] = 2
        @test verify_distributed_solution(replay, worse, worse_states; cost=4)
        @test !verify_distributed_solution(replay, worse, worse_states;
            cost=4, require_optimality=true, time_limit_sec=60)
        @test !verify_distributed_solution(replay, result.assignment, worse_states;
            cost=3, require_optimality=true, time_limit_sec=60)
    end
    impossible = parse_instance(replace(xml, "ub=\"9\"" => "ub=\"3\""))
    @test solve_distributed(impossible; time_limit_sec=60).infeasibility_proven
    @test_throws ArgumentError solve_distributed(model; max_table_entries=1, time_limit_sec=60)
    partial = solve_distributed(model; max_assignments=11, time_limit_sec=60)
    @test partial.status === :assignment_limit && !partial.optimality_proven
    @test verify_distributed_solution(model, partial.assignment, partial.states; cost=partial.objective_value)

    padded = replace(xml, "</variables>" => "<var id=\"unused\">0..1</var></variables>")
    declared = parse_instance(padded)
    generated_projection = generate_framework_instance("DisWCSP", declaration;
        variables=declared.variables, constraints=model.constraints,
        constraint_attributes=XCSP3._instance_section(metadata, "constraints").attributes)
    finite = parse_instance(write_instance(generated_projection; preserve_structure=false))
    full = solve_distributed(finite; time_limit_sec=60)
    projected = filter(pair -> first(pair) != "unused", full.assignment)
    states = deepcopy(full.states)
    owner = only(state for state in states if haskey(state.assignment, "unused"))
    delete!(owner.assignment, "unused")
    open = parse_instance(replace(padded, """id="unused">0..1""" => """id="unused">-infinity..+infinity"""))
    for source in (finite, open, parse_instance_json(write_instance_json(open)))
        @test verify_distributed_solution(source, projected, states; cost=3, require_optimality=true,
            max_assignments=27, time_limit_sec=60)
        @test !verify_distributed_solution(source, projected, states; cost=3, require_optimality=true,
            max_assignments=26, time_limit_sec=60)
        @test verify_distributed_solution(source, merge(projected, Dict("unused" => nothing)), states; cost=3)
        @test !verify_distributed_solution(source, projected, full.states; cost=3)
        @test !verify_distributed_solution(source, merge(projected, Dict("z" => nothing)), states; cost=3)
    end
end

@testitem "XCSP3 distributed SMT preserves routes and exact costs on infinite domains" tags=[:distributed, :integer_smt] begin
    begin
        import z3_jll
        n = big(typemax(Int)) + 31
        source = """
            <instance format="XCSP3" type="DisWCSP">
              <variables><var id="x">$n $(n+2)..+infinity</var><var id="y">-infinity..+infinity</var></variables>
              <constraints lb="2" ub="8">
                <intension id="next">eq(y,add(x,1))</intension>
                <intension id="distance" type="soft">dist(y,$(n+3))</intension>
                <extension id="tariff" type="soft" defaultCost="5">
                  <list>x</list><tuples cost="1">$(n+2)..+infinity</tuples>
                </extension>
              </constraints>
              <agents varsModel="bijection" ctrsModel="TKC" commModel="scope"/>
            </instance>
            """
        model = parse_instance(source)
        function authored(model)
            metadata = XCSP3._instance_metadata(model, "source")
            return generate_framework_instance(model.type, XCSP3._instance_section(metadata, "agents");
                variables=model.variables, constraints=model.constraints,
                constraint_attributes=XCSP3._instance_section(metadata, "constraints").attributes)
        end
        expected = Dict("x" => n+2, "y" => n+3)
        generated = authored(model)
        for instance in (model, generated, parse_instance(write_instance(generated; preserve_structure=false)),
                parse_instance_json(write_instance_json(model; preserve_structure=false)))
            result = solve_affine_integer(instance; max_table_entries=1, time_limit_sec=60)
            @test result.optimality_proven && result.objective_value == result.objective_bound == 3
            @test result.assignment == expected
            @test result.factors[1].routes == Dict("x" => [1], "y" => [2, 1])
            @test result.factors[2].routes == Dict("y" => [2])
            @test verify_distributed_solution(instance, expected, result.states; cost=3)
            @test !verify_distributed_solution(instance, expected, result.states; cost=4)
            @test verify_affine_integer_solution(instance, expected; objective_value=3, require_optimality=true, time_limit_sec=60)
            @test !verify_distributed_solution(instance, expected, result.states;
                cost=3, require_optimality=true, time_limit_sec=60)
            @test verify_distributed_solution(instance, expected, result.states;
                cost=3, require_optimality=true, smt_optimality=true, max_table_entries=1, time_limit_sec=60)
            @test !verify_distributed_solution(instance, expected, result.states;
                cost=3, require_optimality=true, smt_optimality=true, max_steps=0, time_limit_sec=60)
            worse = Dict("x" => n+3, "y" => n+4)
            worse_states = deepcopy(result.states)
            worse_states[1].assignment["x"] = worse["x"]
            worse_states[2].assignment["y"] = worse["y"]
            @test verify_distributed_solution(instance, worse, worse_states; cost=4)
            @test !verify_distributed_solution(instance, worse, worse_states;
                cost=4, require_optimality=true, smt_optimality=true, time_limit_sec=60)
            result.states[1].assignment["x"] = n+1
            @test !verify_distributed_solution(instance, expected, result.states; cost=3)
            @test !verify_distributed_solution(instance, expected, result.states;
                cost=3, require_optimality=true, smt_optimality=true, time_limit_sec=60)
        end
        impossible = parse_instance(replace(source, "ub=\"8\"" => "ub=\"3\""))
        @test solve_affine_integer(impossible; time_limit_sec=60).infeasibility_proven
        @test_throws ArgumentError solve_affine_integer(model; max_table_entries=0, time_limit_sec=60)
        @test solve_affine_integer(model; time_limit_sec=0).status === :time_limit
        disconnected = parse_instance(replace(source, r"<agents[^>]+/>" => """
            <agents ctrsModel="TKC">
              <agent id="a"><vars>x</vars><comm/></agent>
              <agent id="b"><vars>y</vars><comm/></agent>
            </agents>
            """))
        @test_throws ArgumentError solve_affine_integer(disconnected; time_limit_sec=60)

        padded = parse_instance(replace(source, "</variables>" =>
            """<var id="unused">-infinity..-2</var></variables>"""))
        projected_model = parse_instance(write_instance(authored(padded); preserve_structure=false))
        full = solve_affine_integer(projected_model; time_limit_sec=60)
        states = deepcopy(full.states)
        owner = only(state for state in states if haskey(state.assignment, "unused"))
        delete!(owner.assignment, "unused")
        @test verify_distributed_solution(projected_model, expected, states; cost=3,
            require_optimality=true, smt_optimality=true, time_limit_sec=60)
        @test verify_distributed_solution(padded, expected, states; cost=3,
            require_optimality=true, smt_optimality=true, time_limit_sec=60)

        satisfaction = parse_instance(replace(source, "DisWCSP" => "DisCSP",
            " lb=\"2\" ub=\"8\"" => "", r"<intension id=\"distance\".*?</extension>"s =>
                "<intension id=\"pin\">eq(x,$(n+2))</intension>"))
        replay = parse_instance(write_instance(authored(satisfaction); preserve_structure=false))
        witness = solve_affine_integer(replay; time_limit_sec=60)
        @test witness.status === :feasible && witness.assignment == expected && isnothing(witness.objective_value)
        @test verify_distributed_solution(satisfaction, expected, witness.states)
        @test verify_affine_integer_solution(satisfaction, expected; time_limit_sec=60)
    end
end

@testitem "XCSP3 distributed symbolic agents solve comparisons and mixed reification" tags=[:distributed, :symbolic] begin
    xml = """
        <instance format="XCSP3" type="DisCSP">
          <variables><var id="enabled">0..1</var>
            <var id="x" type="symbolic">red blue</var><var id="y" type="symbolic">red blue</var>
          </variables>
          <constraints>
            <intension id="distinct">ne(x,y)</intension>
            <intension id="blue">eq(y,blue)</intension>
            <extension id="red" reifiedBy="enabled"><list>x</list><supports>red</supports></extension>
          </constraints>
          <agents varsModel="bijection" ctrsModel="TKC" commModel="scope"/>
        </instance>
        """
    model = parse_instance(xml)
    expected = Dict("enabled" => 1, "x" => "red", "y" => "blue")
    declaration = XCSP3._instance_section(XCSP3._instance_metadata(model, "source"), "agents")
    authored = generate_framework_instance("DisCSP", declaration;
        variables=model.variables, constraints=model.constraints)
    for replay in (model, authored, parse_instance(write_instance(authored; preserve_structure=false)),
            parse_instance_json(write_instance_json(model; preserve_structure=false)))
        result = solve_distributed(replay; time_limit_sec=60)
        @test result.status === :feasible && result.assignment == expected
        @test [only(keys(state.assignment)) for state in result.states] == ["enabled", "x", "y"]
        @test result.factors[3].routes == Dict("enabled" => [1], "x" => [2, 1])
        @test verify_distributed_solution(replay, result.assignment, result.states)
    end
    centralized = parse_instance(replace(xml, "DisCSP" => "CSP", r"<agents[^>]+/>" => ""))
    @test solve_symbolic(centralized; time_limit_sec=60).assignment == expected
    @test_throws ArgumentError solve_distributed(parse_instance(replace(xml, "ne(x,y)" => "lt(x,y)")))
    @test_throws ArgumentError solve_distributed(model; max_domain_values=5)

    padded = parse_instance(replace(xml, "</variables>" =>
        """<var id="unused" type="symbolic">green yellow</var></variables>"""))
    authored_projection = generate_framework_instance("DisCSP", declaration;
        variables=padded.variables, constraints=padded.constraints)
    projected_model = parse_instance(write_instance(authored_projection; preserve_structure=false))
    result = solve_distributed(projected_model; time_limit_sec=60)
    @test result.status === :feasible && result.assignment["unused"] in ("green", "yellow")
    states = deepcopy(result.states)
    owner = only(state for state in states if haskey(state.assignment, "unused"))
    delete!(owner.assignment, "unused")
    @test verify_distributed_solution(projected_model, expected, states)
    @test verify_distributed_solution(padded, expected, states)
    @test !verify_distributed_solution(padded, expected, result.states)
    @test !verify_distributed_solution(padded, merge(expected, Dict("enabled" => nothing)), states)
    @test !verify_distributed_solution(padded, Dict("enabled" => 1, "x" => "red"), states)
end

@testitem "XCSP3 distributed factors keep a uniform agent shape" tags=[:distributed] begin
    using XCSP3

    agents = [
        XCSP3._DistributedAgent("a1", ["x"], [1, 2], Dict{Int,XCSP3._RealNumber}()),
        XCSP3._DistributedAgent("a2", ["y"], [3], Dict{Int,XCSP3._RealNumber}()),
    ]
    factors = XCSP3._distributed_factors(agents, [String[], ["x"], ["y"]])
    @test length(factors) == 3
    @test eltype(factors) == NamedTuple{(:agent, :routes),Tuple{Union{Nothing,Int},Dict{String,Vector{Int}}}}
    @test factors[1].agent === nothing
    @test isempty(factors[1].routes)
    @test factors[2].agent == 1
    @test factors[2].routes == Dict("x" => [1])
    @test factors[3].agent == 2
    @test factors[3].routes == Dict("y" => [2])
end
