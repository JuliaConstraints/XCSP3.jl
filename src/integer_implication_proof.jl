"""Two source implication paths joining a Boolean variable and its negation."""
struct BooleanImplicationRefutation
    variable::String
    positive_to_negative::Vector{Int}
    negative_to_positive::Vector{Int}
end

_implication_opposite(vertex) = isodd(vertex) ? vertex + 1 : vertex - 1

function _integer_implication_graph(plan, step!)
    slots = Dict{String,Int}()
    names = String[]
    edges = Tuple{Int,Int}[]
    outgoing = Vector{Int}[]
    incoming = Vector{Int}[]
    function vertex(literal)
        name, positive = literal
        slot = get!(slots, name) do
            push!(names, name)
            append!(outgoing, (Int[], Int[]))
            append!(incoming, (Int[], Int[]))
            return length(names)
        end
        return 2 * slot - Int(positive)
    end
    function imply!(source, target)
        step!()
        push!(edges, (source, target))
        push!(outgoing[source], length(edges))
        push!(incoming[target], length(edges))
        return nothing
    end
    empty_bindings = Dict{String,Bool}()
    for constraint in plan.constraints
        literals = _required_clause(constraint, plan.domains, empty_bindings)
        isnothing(literals) && continue
        unique_literals = Tuple{String,Bool}[]
        for literal in literals
            step!()
            literal in unique_literals || push!(unique_literals, literal)
            length(unique_literals) > 2 && break
        end
        length(unique_literals) in (1, 2) || continue
        a = vertex(first(unique_literals))
        b = vertex(last(unique_literals))
        imply!(_implication_opposite(a), b)
        a == b || imply!(_implication_opposite(b), a)
    end
    for (slot, name) in pairs(names)
        step!()
        domain = plan.domains[name]
        has_zero = _solution_domain_contains(domain, 0)
        has_one = _solution_domain_contains(domain, 1)
        has_zero == has_one && continue
        allowed = 2 * slot - Int(has_one)
        imply!(_implication_opposite(allowed), allowed)
    end
    return (; edges, outgoing, incoming, slots, names)
end

function _implication_finish_order(graph, step!)
    seen = falses(length(graph.outgoing))
    order = Int[]
    stack = Tuple{Int,Int}[]
    for root in eachindex(seen)
        step!()
        seen[root] && continue
        seen[root] = true
        push!(stack, (root, 1))
        while !isempty(stack)
            vertex, index = last(stack)
            if index > length(graph.outgoing[vertex])
                push!(order, vertex)
                pop!(stack)
                continue
            end
            step!()
            stack[end] = (vertex, index + 1)
            target = last(graph.edges[graph.outgoing[vertex][index]])
            seen[target] && continue
            seen[target] = true
            push!(stack, (target, 1))
        end
    end
    return order
end

function _implication_components(graph, step!)
    order = _implication_finish_order(graph, step!)
    components = zeros(Int, length(order))
    stack = Int[]
    for root in Iterators.reverse(order)
        step!()
        iszero(components[root]) || continue
        components[root] = root
        push!(stack, root)
        while !isempty(stack)
            vertex = pop!(stack)
            for index in graph.incoming[vertex]
                step!()
                source = first(graph.edges[index])
                iszero(components[source]) || continue
                components[source] = root
                push!(stack, source)
            end
        end
    end
    return components
end

function _implication_path(graph, start, finish, component, step!)
    queue = [start]
    parents = zeros(Int, length(graph.outgoing))
    parents[start] = -1
    for vertex in queue
        vertex == finish && break
        for index in graph.outgoing[vertex]
            step!()
            target = last(graph.edges[index])
            component[target] == component[start] && iszero(parents[target]) || continue
            parents[target] = index
            push!(queue, target)
        end
    end
    path = Int[]
    current = finish
    while current != start
        step!()
        index = parents[current]
        push!(path, index)
        current = first(graph.edges[index])
    end
    return reverse!(path)
end

function _find_boolean_implication_refutation(plan, max_relation_work, check_time)
    step! = _integer_proof_stepper(max_relation_work, check_time)
    graph = _integer_implication_graph(plan, step!)
    components = _implication_components(graph, step!)
    for (slot, name) in pairs(graph.names)
        step!()
        positive, negative = 2 * slot - 1, 2 * slot
        components[positive] == components[negative] || continue
        return BooleanImplicationRefutation(name,
            _implication_path(graph, positive, negative, components, step!),
            _implication_path(graph, negative, positive, components, step!))
    end
    return nothing
end

function _verify_implication_path(edges, path, start, finish, step!)
    current = start
    for index in path
        step!()
        1 <= index <= length(edges) || return false
        source, target = edges[index]
        source == current || return false
        current = target
    end
    return current == finish
end

"""
    verify_boolean_implication_infeasibility(instance, proof; max_variables=10000,
        max_relation_work=100000, time_limit_sec=1.0)

Check mutually contradictory implication paths from required source clauses
with at most two distinct literals and fixed Boolean domains. Each certificate
edge is checked in the reconstructed source graph. The checker does not
search for a strongly connected component or enumerate assignments.
"""
function verify_boolean_implication_infeasibility(instance::Instance, proof::BooleanImplicationRefutation;
    max_variables::Integer = 10000, max_relation_work::Integer = 100000, time_limit_sec::Real = 1.0,
    max_grammar_work::Integer = _DEFAULT_GRAMMAR_WORK)
    started = time_ns()
    _validate_valued_search_limits(max_relation_work, time_limit_sec)
    plan = _prepare_integer_search(instance, max_variables; max_grammar_work,
        domain_type = _integer_witness_domain_type(instance))
    check_time = _integer_bound_deadline(started, time_limit_sec)
    step! = _integer_proof_stepper(max_relation_work, check_time)
    try
        graph = _integer_implication_graph(plan, step!)
        slot = get(graph.slots, proof.variable, nothing)
        isnothing(slot) && return false
        positive, negative = 2 * slot - 1, 2 * slot
        verified = _verify_implication_path(graph.edges, proof.positive_to_negative, positive, negative, step!) &&
            _verify_implication_path(graph.edges, proof.negative_to_positive, negative, positive, step!)
        check_time()
        return verified
    catch error
        error isa _IntegerBoundLimit || rethrow()
        return false
    end
end

@testitem "XCSP3 binary clause implication cycles certify refutations without any unit" tags=[:boolean_implication_proof] begin
    xml = """
        <instance type="CSP">
          <variables>
            <var id="x">0..1</var><var id="y">0..1</var><var id="unused">-infinity..+infinity</var>
          </variables>
          <constraints>
            <clause>x y</clause><clause>not(x) y</clause>
            <clause>x not(y)</clause><clause>not(x) not(y)</clause>
          </constraints>
        </instance>
        """
    reference = parse_instance(xml)
    constraints = [CoreConstraint(nothing, :clause, (; literals=[("x", a), ("y", b)], inline=true))
        for (a, b) in ((true, true), (false, true), (true, false), (false, false))]
    @test all(validate_core_constraint, constraints)
    source = Instance(; type="CSP", reference.variables, constraints)
    @test write_instance(source; preserve_structure=false) == write_instance(reference; preserve_structure=false)
    for model in (source, parse_instance_json(write_instance_json(source)),
            parse_instance(write_instance(source; preserve_structure=false)))
        result = solve_integer(model; max_assignments=0, max_bound_pairs=0, time_limit_sec=60)
        @test result.infeasibility_proven && result.visited == 0
        proof = result.implication_certificate
        @test proof.variable == "x"
        @test length(proof.positive_to_negative) == length(proof.negative_to_positive) == 2
        @test verify_boolean_implication_infeasibility(model, proof; time_limit_sec=60)
        for x in 0:1, y in 0:1
            @test !verify_integer_assignment(model, Dict("x"=>x, "y"=>y))
        end
        @test !verify_boolean_implication_infeasibility(model,
            BooleanImplicationRefutation("unused", proof.positive_to_negative, proof.negative_to_positive); time_limit_sec=60)
        @test !verify_boolean_implication_infeasibility(model,
            BooleanImplicationRefutation("x", Int[], proof.negative_to_positive); time_limit_sec=60)
        @test !verify_boolean_implication_infeasibility(model,
            BooleanImplicationRefutation("x", [0], proof.negative_to_positive); time_limit_sec=60)
        @test !verify_boolean_implication_infeasibility(model,
            BooleanImplicationRefutation("x", proof.negative_to_positive, proof.positive_to_negative); time_limit_sec=60)
        @test !verify_boolean_implication_infeasibility(model, proof; max_relation_work=0, time_limit_sec=60)
        @test !verify_boolean_implication_infeasibility(model, proof; time_limit_sec=0)
    end
    proof = solve_integer(source; time_limit_sec=60).implication_certificate
    relaxed = parse_instance(replace(xml, "<clause>not(x) not(y)</clause>" => ""))
    @test verify_integer_assignment(relaxed, Dict("x" => 1, "y" => 1))
    @test !verify_boolean_implication_infeasibility(relaxed, proof; time_limit_sec=60)
    finite = parse_instance(replace(xml, "-infinity..+infinity" => "0..1"))
    @test !solve_integer(finite; max_assignments=0, check_implication_cycles=false, time_limit_sec=60).infeasibility_proven
    guarded = replace(xml, "</variables>" => "<var id=\"flag\">1</var></variables>",
        "<clause>not(x) not(y)" => "<clause hreifiedFrom=\"flag\">not(x) not(y)")
    @test verify_boolean_implication_infeasibility(parse_instance(guarded), proof; time_limit_sec=60)
    @test !verify_boolean_implication_infeasibility(
        parse_instance(replace(guarded, "id=\"flag\">1" => "id=\"flag\">0..1")), proof; time_limit_sec=60)
    fixed = parse_instance("""
        <instance type="CSP"><variables><var id="x">0</var></variables>
          <constraints><clause>x</clause></constraints></instance>
        """)
    unary = solve_integer(fixed; max_assignments=0, check_unit_clauses=false, time_limit_sec=60)
    @test unary.infeasibility_proven && verify_boolean_implication_infeasibility(fixed,
        unary.implication_certificate; time_limit_sec=60)
end
