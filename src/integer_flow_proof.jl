_integer_flow_reverse_arc(index) = isodd(index) ? index + 1 : index - 1

function _integer_flow_residual_cut(network, step!)
    (; arcs, start, finish, demand) = network
    outgoing = [Int[] for _ in 1:finish]
    residual = Tuple{Int,Int}[]
    capacities = BigInt[]
    for (from, to, capacity) in arcs
        step!()
        push!(residual, (from, to), (to, from))
        push!(capacities, capacity, big(0))
        push!(outgoing[from], length(residual) - 1)
        push!(outgoing[to], length(residual))
    end
    remaining = demand
    parents = zeros(Int, finish)
    while remaining > 0
        step!()
        fill!(parents, 0)
        parents[start] = -1
        queue = [start]
        for node in queue
            node == finish && break
            for index in outgoing[node]
                step!()
                to = last(residual[index])
                iszero(parents[to]) && capacities[index] > 0 || continue
                parents[to] = index
                push!(queue, to)
            end
        end
        iszero(parents[finish]) && return sort!(queue)
        amount = remaining
        current = finish
        while current != start
            step!()
            index = parents[current]
            amount = min(amount, capacities[index])
            current = first(residual[index])
        end
        current = finish
        while current != start
            step!()
            index = parents[current]
            capacities[index] -= amount
            capacities[_integer_flow_reverse_arc(index)] += amount
            current = first(residual[index])
        end
        remaining -= amount
    end
    return nothing
end

function _integer_flow_cut_capacity(arcs, vertices, step!)
    capacity = big(0)
    for (from, to, amount) in arcs
        step!()
        from in vertices && to ∉ vertices && (capacity += amount)
    end
    return capacity
end

function _verify_integer_capacity_cut(instance::Instance, proof, build_network;
    max_variables::Integer = 10000, max_relation_work::Integer = 100000, time_limit_sec::Real = 1.0,
    max_grammar_work::Integer = _DEFAULT_GRAMMAR_WORK)
    started = time_ns()
    _validate_valued_search_limits(max_relation_work, time_limit_sec)
    plan = _prepare_integer_search(instance, max_variables; max_grammar_work,
        domain_type = _integer_witness_domain_type(instance))
    1 <= proof.constraint <= length(plan.constraints) || return false
    check_time = _integer_bound_deadline(started, time_limit_sec)
    step! = _integer_proof_stepper(max_relation_work, check_time)
    try
        network = build_network(plan.constraints[proof.constraint], plan.domains, step!)
        isnothing(network) && return false
        vertices = Set{Int}()
        for vertex in proof.vertices
            step!()
            1 <= vertex <= network.finish && vertex ∉ vertices || return false
            push!(vertices, vertex)
        end
        network.start in vertices && network.finish ∉ vertices || return false
        capacity = _integer_flow_cut_capacity(network.arcs, vertices, step!)
        check_time()
        return capacity == proof.capacity && network.demand == proof.demand && capacity < network.demand
    catch error
        error isa _IntegerBoundLimit || rethrow()
        return false
    end
end
