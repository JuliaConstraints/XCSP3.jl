# Virtual arc consistency on finite binary cost networks. The Boolean network
# keeps exactly the zero-cost values and pairs. Record a justification for
# every value deleted by arc consistency so its cost can be traced later.
function _weighted_zero_closure(unary, edges, expired)
    removed = [map(!iszero, costs) for costs in unary]
    deletions = Tuple{Int,Int,Int}[]
    wiped = findfirst(all, removed)
    isnothing(wiped) || return (; wiped, deletions)
    changed = true
    while changed
        changed = false
        for (k, (left, right, cost)) in pairs(edges)
            expired() && return nothing
            for (variable, neighbor, table) in ((left, right, cost), (right, left, transpose(cost)))
                for value in axes(table, 1)
                    removed[variable][value] && continue
                    any(b -> !removed[neighbor][b] && iszero(table[value, b]), axes(table, 2)) && continue
                    removed[variable][value] = true
                    push!(deletions, (variable, value, k))
                    changed = true
                end
                all(removed[variable]) && return (; wiped = variable, deletions)
            end
        end
    end
    return (; wiped = 0, deletions)
end

function _weighted_vac_requests(unary, edges, proof, expired)
    required = [zeros(BigInt, length(costs)) for costs in unary]
    fill!(required[proof.wiped], big(1))
    left_extend = [zeros(BigInt, size(cost, 1)) for (_, _, cost) in edges]
    right_extend = [zeros(BigInt, size(cost, 2)) for (_, _, cost) in edges]
    left_project = [zeros(BigInt, size(cost, 1)) for (_, _, cost) in edges]
    right_project = [zeros(BigInt, size(cost, 2)) for (_, _, cost) in edges]
    for (variable, value, k) in Iterators.reverse(proof.deletions)
        expired() && return nothing
        count = required[variable][value]
        iszero(count) && continue
        left, right, cost = edges[k]
        if variable == left
            left_project[k][value] = count
            neighbor, extension, row = right, right_extend[k], @view(cost[value, :])
        else
            right_project[k][value] = count
            neighbor, extension, row = left, left_extend[k], @view(cost[:, value])
        end
        for b in eachindex(row)
            # One extension supplies every pair for this value in the edge.
            iszero(row[b]) && count > extension[b] || continue
            required[neighbor][b] += count - extension[b]
            extension[b] = count
        end
    end
    return (; required, left_extend, right_extend, left_project, right_project)
end

function _weighted_vac_quantum(unary, edges, requests, limit, expired)
    quantum = limit
    for (i, costs) in pairs(unary)
        expired() && return nothing
        for a in eachindex(costs)
            count = requests.required[i][a]
            iszero(count) || iszero(costs[a]) || (quantum = min(quantum, costs[a] / count))
        end
    end
    for (k, (_, _, cost)) in pairs(edges)
        expired() && return nothing
        for j in axes(cost, 2), i in axes(cost, 1)
            iszero(cost[i, j]) && continue
            count = requests.left_project[k][i] + requests.right_project[k][j]
            iszero(count) || (quantum = min(quantum, cost[i, j] / count))
        end
    end
    return quantum
end

# Apply the traced transfers together. For a pair whose old cost is zero,
# any subtraction is covered by an extension from its previously deleted
# endpoint. All other subtractions are bounded by the quantum calculation.
function _weighted_vac_transfer!(unary, edges, requests, wiped, quantum, expired)
    for (k, (left, right, cost)) in pairs(edges)
        expired() && return false
        left_shift = requests.left_project[k] - requests.left_extend[k]
        right_shift = requests.right_project[k] - requests.right_extend[k]
        for j in axes(cost, 2), i in axes(cost, 1)
            cost[i, j] -= quantum * (left_shift[i] + right_shift[j])
        end
        unary[left] .+= quantum .* left_shift
        unary[right] .+= quantum .* right_shift
    end
    unary[wiped] .-= quantum
    return true
end

function _weighted_vac!(unary, edges, lower, cutoff, expired)
    # VAC can produce a sequence of diminishing gains. The threshold bounds
    # that work without rounding any individual cost or weakening a proof.
    tolerance = big(1) // 10000
    bound = convert(Rational{BigInt}, lower)
    while ceil(BigInt, bound) < cutoff
        expired() && return nothing
        proof = _weighted_zero_closure(unary, edges, expired)
        isnothing(proof) && return nothing
        iszero(proof.wiped) && break
        requests = _weighted_vac_requests(unary, edges, proof, expired)
        isnothing(requests) && return nothing
        quantum = _weighted_vac_quantum(unary, edges, requests, cutoff - bound, expired)
        isnothing(quantum) && return nothing
        quantum < tolerance && break
        _weighted_vac_transfer!(unary, edges, requests, proof.wiped, quantum, expired) || return nothing
        bound += quantum
    end
    return bound
end
