function _xcsp_no_overlap_tables!(model, variables, arguments, values, domains, per_table, remaining;
        force::Bool=false)
    (; origins, lengths, zero_ignored) = arguments
    length(origins) > 1 || return nothing
    found = Set{String}()
    if force
        budget = remaining
    else
        length(origins) > 2 || return nothing
        _xcsp_scope!(found, arguments, domains)
        global_count = _xcsp_tuple_count((length(values[name]) for name in found), min(per_table, remaining))
        # Keep the original table when it fits and costs no more than the pair tables.
        budget = isnothing(global_count) ? remaining : global_count - 1
    end
    scopes = Tuple{Int,Int,Vector{String}}[]
    scanned = 0
    for i in eachindex(origins), j in i+1:length(origins)
        empty!(found)
        _xcsp_scope!(found, (origins[i], origins[j], lengths[i], lengths[j]), domains)
        scope = sort!(collect(found))
        count = _xcsp_tuple_count((length(values[name]) for name in scope), min(per_table, budget - scanned))
        isnothing(count) && return nothing
        scanned += count
        push!(scopes, (i, j, scope))
    end
    for (i, j, scope) in scopes
        pair = (; origins = (origins[i], origins[j]), lengths = (lengths[i], lengths[j]), zero_ignored)
        table = _xcsp_moi_rows(assignment -> XCSP3._no_overlap(pair, assignment), scope, values, per_table)
        _moi_table!(model, variables, nothing, (names = scope, rows = table.rows, kind = "supports"))
    end
    return scanned
end
