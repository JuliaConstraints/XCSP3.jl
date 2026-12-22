function _xcsp_successor_size!(model, size, outgoing, n, values, choices; terminal = true)
    isnothing(size) && return nothing
    terms = MOI.ScalarAffineTerm{Float64}[]
    constant = Int(terminal)
    for indicator in Iterators.flatten(outgoing)
        if isnothing(indicator)
            constant += 1
        else
            push!(terms, _moi_term(1, indicator))
        end
    end
    for (target, indicator) in _xcsp_successor_choices!(model, size, 1, n, values, choices)
        if isnothing(indicator)
            constant -= target
        else
            push!(terms, _moi_term(-target, indicator))
        end
    end
    _moi_linear!(model, terms, constant, MOI.EqualTo(0.0))
    return nothing
end

function _xcsp_successor_incidence!(model, list, start_index, values, choices)
    n = length(list)
    incoming = [_SuccessorChoice[] for _ in list]
    outgoing = [_SuccessorChoice[] for _ in list]
    loops = _SuccessorChoice[]
    edges = Tuple{Int,Int,_SuccessorChoice}[]
    for (i, name) in enumerate(list)
        for (j, indicator) in _xcsp_successor_choices!(model, name, start_index, n, values, choices)
            if i == j
                push!(loops, indicator)
            else
                push!(incoming[j], indicator)
                push!(outgoing[i], indicator)
                push!(edges, (i, j, indicator))
            end
        end
    end
    return (; edges, incoming, outgoing, loops)
end

function _xcsp_successor_ranks!(model, edges, n, representatives = nothing)
    ranks = [MOI.add_constrained_variable(model, MOI.Interval(0.0, Float64(n - 1)))[1] for _ in 1:n]
    for (i, j, indicator) in edges
        # Every selected arc increases rank except when it enters a cycle representative.
        terms = [_moi_term(1, ranks[i]), _moi_term(-1, ranks[j])]
        isnothing(representatives) || push!(terms, _moi_term(-n, representatives[j]))
        is_fixed = isnothing(indicator)
        is_fixed || push!(terms, _moi_term(n, indicator))
        _moi_linear!(model, terms, 0, MOI.LessThan(is_fixed ? -1.0 : Float64(n - 1)))
    end
    return nothing
end

function _xcsp_circuit_components!(model, graph, count_loops)
    (; edges, incoming, outgoing, loops) = graph
    n = length(outgoing)
    representatives = [MOI.add_constrained_variable(model, MOI.ZeroOne())[1] for _ in 1:n]
    labels = [MOI.add_constrained_variable(model, MOI.Interval(0.0, Float64(i)))[1] for i in 1:n]
    _xcsp_successor_ranks!(model, edges, n, representatives)
    for i in 1:n
        rep, label = representatives[i], labels[i]
        _xcsp_successor_row!(model, MOI.EqualTo(0.0), (outgoing[i], 1), (incoming[i], -1))
        _xcsp_successor_row!(model, MOI.LessThan(0.0), ((rep,), 1), (outgoing[i], -1))
        _moi_linear!(model, [_moi_term(1, label), _moi_term(-i, rep)], 0, MOI.GreaterThan(0.0))
        _moi_linear!(model, [_moi_term(1, label), _moi_term(-1, rep)], 0, MOI.LessThan(Float64(i - 1)))
    end
    # Vertices of a cycle share its representative's label. Different representative
    # indices cannot satisfy the same label, while ranks require at least one break.
    for (i, j, indicator) in edges
        terms = [_moi_term(1, labels[i]), _moi_term(-1, labels[j])]
        if isnothing(indicator)
            _moi_linear!(model, terms, 0, MOI.EqualTo(0.0))
        else
            _moi_linear!(model, [terms; _moi_term(i, indicator)], 0, MOI.LessThan(Float64(i)))
            _moi_linear!(model, [terms; _moi_term(-j, indicator)], 0, MOI.GreaterThan(-Float64(j)))
        end
    end
    return count_loops ? [representatives; loops] : representatives
end

function _xcsp_single_circuit!(model, arguments, values, choices)
    (; list, start_index, size) = arguments
    graph = _xcsp_successor_incidence!(model, list, start_index, values, choices)
    representatives = _xcsp_circuit_components!(model, graph, false)
    _xcsp_successor_row!(model, MOI.EqualTo(1.0), (representatives, 1))
    _xcsp_successor_size!(model, size, graph.outgoing, length(list), values, choices; terminal = false)
    return nothing
end

function _xcsp_layered_flow!(successors, accepting, model, variables, list, values,
    start, ::Type{State}, per_layer, remaining) where {State}
    frontier = Dict{State,Vector{MOI.VariableIndex}}(start => MOI.VariableIndex[])
    scanned = 0
    for (position, name) in enumerate(list)
        domain = values[name]
        limit = min(per_layer, remaining - scanned)
        length(domain) <= limit ÷ length(frontier) ||
            _fail("moi_table_limit", "The transition layer exceeds its configured tuple budget.")
        candidates = length(domain) * length(frontier)
        next = Dict{State,Vector{MOI.VariableIndex}}()
        projection = [_moi_term(1, variables[name])]
        terminal = position == length(list)
        for (state, incoming) in frontier
            balance = [_moi_term(-1, arc) for arc in incoming]
            for (rank, value) in enumerate(domain)
                destinations = successors(state, value)
                candidates += max(0, length(destinations) - 1)
                candidates <= limit ||
                    _fail("moi_table_limit", "The transition layer exceeds its configured tuple budget.")
                for target in destinations
                    terminal && !accepting(target) && continue
                    arc = MOI.add_constrained_variable(model, MOI.ZeroOne())[1]
                    push!(get!(() -> MOI.VariableIndex[], next, target), arc)
                    push!(balance, _moi_term(1, arc))
                    push!(projection, _moi_term(-rank, arc))
                end
            end
            _moi_linear!(model, balance, 0, MOI.EqualTo(position == 1 ? 1.0 : 0.0))
        end
        _moi_linear!(model, projection, 0, MOI.EqualTo(0.0))
        scanned += candidates
        isempty(next) && return scanned
        frontier = next
    end
    return scanned
end

function _xcsp_language_flow!(model, variables, prepared, values, per_layer, remaining)
    successors(state, value) = get(prepared.outgoing, (state, value), ())
    return _xcsp_layered_flow!(successors, in(prepared.accepting), model, variables,
        prepared.variables, values, prepared.start, String, per_layer, remaining)
end
