struct _IntegerFilterRelation
    names::Vector{String}
    rows::Vector{Vector{DomainInteger}}
end

function _charge_relation_work!(cursor, check_time; amount = 1)
    check_time()
    remaining = cursor.propagation.relation_work_left
    amount <= remaining[] || throw(_IntegerBoundLimit(:resource_limit))
    remaining[] -= amount
    return nothing
end

function _integer_filter_relations(cursor, plan, assignment, domains, check_time)
    relations = _IntegerFilterRelation[]
    for (constraint, scope) in zip(plan.constraints, cursor.scopes)
        names = sort!([name for name in scope if !haskey(assignment, name)])
        width = prod((big(sum(_domain_cardinality, domains[name])) for name in names); init = big(1))
        _charge_relation_work!(cursor, check_time; amount = width * max(1, length(names)))
        rows = Vector{DomainInteger}[]
        positions = ones(Int, length(names))
        for name in names
            assignment[name] = _search_first(domains[name], false)
        end
        try
            while true
                check_time()
                if _verify_core_constraint(constraint, assignment, plan.domains)
                    push!(rows, DomainInteger[assignment[name] for name in names])
                end
                _advance_search!(assignment, names, domains, positions) || break
            end
        finally
            foreach(name -> delete!(assignment, name), names)
        end
        isempty(rows) && return nothing
        isempty(names) || push!(relations, _IntegerFilterRelation(names, rows))
    end
    return relations
end

_integer_relation_key(row, columns) = Tuple(row[index] for index in columns)

function _integer_pairwise_filter!(relations, cursor, check_time)
    overlaps = Tuple{Int,Int,Vector{Int},Vector{Int}}[]
    for i in eachindex(relations), j in (i + 1):length(relations)
        _charge_relation_work!(cursor, check_time)
        left, right = relations[i], relations[j]
        shared = intersect(left.names, right.names)
        isempty(shared) && continue
        a = Int[findfirst(==(name), left.names) for name in shared]
        b = Int[findfirst(==(name), right.names) for name in shared]
        push!(overlaps, (i, j, a, b), (j, i, b, a))
    end
    changed = true
    while changed
        changed = false
        for (i, j, a, b) in overlaps
            left, right = relations[i].rows, relations[j].rows
            _charge_relation_work!(cursor, check_time; amount = length(left) + length(right))
            keys = Set(_integer_relation_key(row, b) for row in right)
            before = length(left)
            filter!(row -> _integer_relation_key(row, a) in keys, left)
            isempty(left) && return false
            changed |= length(left) < before
        end
    end
    return true
end

function _integer_pair_projection(relations, left, right, cursor, check_time)
    result = nothing
    for relation in relations
        i, j = findfirst(==(left), relation.names), findfirst(==(right), relation.names)
        (isnothing(i) || isnothing(j)) && continue
        _charge_relation_work!(cursor, check_time; amount = length(relation.rows))
        rows = Set{Tuple{DomainInteger,DomainInteger}}((row[i], row[j]) for row in relation.rows)
        result = isnothing(result) ? rows : intersect!(result, rows)
    end
    return result
end

function _integer_path_neighbors(rows, reversed, cursor, check_time)
    _charge_relation_work!(cursor, check_time; amount = length(rows))
    index = Dict{DomainInteger,Set{DomainInteger}}()
    for pair in rows
        a, b = reversed ? reverse(pair) : pair
        push!(get!(Set{DomainInteger}, index, a), b)
    end
    return index
end

function _integer_path_filter(relations, names, domains, cursor, check_time)
    pairs = Dict{Tuple{Int,Int},Set{Tuple{DomainInteger,DomainInteger}}}()
    admissible = Dict(name => Set{DomainInteger}() for name in names)
    for name in names
        _charge_relation_work!(cursor, check_time; amount = sum(_domain_cardinality, domains[name]))
        for part in domains[name]
            lo, hi = _domain_bounds(part)
            union!(admissible[name], lo:hi)
        end
    end
    for relation in relations
        for (column, name) in enumerate(relation.names)
            _charge_relation_work!(cursor, check_time; amount = length(relation.rows))
            intersect!(admissible[name], Set(row[column] for row in relation.rows))
            isempty(admissible[name]) && return nothing
        end
    end
    for i in eachindex(names), j in (i + 1):length(names)
        _charge_relation_work!(cursor, check_time)
        rows = _integer_pair_projection(relations, names[i], names[j], cursor, check_time)
        left, right = admissible[names[i]], admissible[names[j]]
        if isnothing(rows)
            _charge_relation_work!(cursor, check_time; amount = big(length(left)) * length(right))
            rows = Set{Tuple{DomainInteger,DomainInteger}}((a,b) for a in left for b in right)
        else
            _charge_relation_work!(cursor, check_time; amount = length(rows))
            filter!(pair -> first(pair) in left && last(pair) in right, rows)
        end
        isempty(rows) && return nothing
        pairs[(i,j)] = rows
    end
    changed = true
    while changed
        changed = false
        for ((i,j), rows) in pairs, k in eachindex(names)
            (i == k || j == k) && continue
            left = _integer_path_neighbors(pairs[minmax(i,k)], i > k, cursor, check_time)
            right = _integer_path_neighbors(pairs[minmax(j,k)], j > k, cursor, check_time)
            before = length(rows)
            filter!(rows) do (a,b)
                _charge_relation_work!(cursor, check_time)
                x, y = get(left,a,nothing), get(right,b,nothing)
                (isnothing(x) || isnothing(y)) && return false
                return any(x) do value
                    _charge_relation_work!(cursor, check_time)
                    return value in y
                end
            end
            isempty(rows) && return nothing
            changed |= length(rows) < before
        end
    end
    for ((i,j), rows) in pairs
        push!(relations, _IntegerFilterRelation(names[[i,j]], [DomainInteger[a,b] for (a,b) in rows]))
    end
    return relations
end

function _integer_relation_arc!(relations, cursor, check_time)
    while true
        supported = Dict{String,Set{DomainInteger}}()
        for relation in relations, (column, name) in enumerate(relation.names)
            _charge_relation_work!(cursor, check_time; amount = length(relation.rows))
            values = Set{DomainInteger}(row[column] for row in relation.rows)
            haskey(supported, name) ? intersect!(supported[name], values) : (supported[name] = values)
            isempty(supported[name]) && return nothing
        end
        changed = false
        for relation in relations
            rows = relation.rows
            _charge_relation_work!(cursor, check_time; amount = length(rows) * length(relation.names))
            before = length(rows)
            filter!(rows) do row
                all(zip(relation.names, row)) do (name, value)
                    value in supported[name]
                end
            end
            isempty(rows) && return nothing
            changed |= length(rows) < before
        end
        changed || return supported
    end
end

function _integer_relation_probe(relations, name, value, cursor, check_time)
    trial = _IntegerFilterRelation[]
    for relation in relations
        _charge_relation_work!(cursor, check_time; amount = length(relation.rows))
        column = findfirst(==(name), relation.names)
        rows = isnothing(column) ? copy(relation.rows) : filter(row -> row[column] == value, relation.rows)
        isempty(rows) && return nothing
        push!(trial, _IntegerFilterRelation(relation.names, rows))
    end
    return _integer_relation_arc!(trial, cursor, check_time)
end

function _integer_conservative_dual_filter!(relations, cursor, check_time)
    while true
        supported = _integer_relation_arc!(relations, cursor, check_time)
        isnothing(supported) && return false
        cache = Dict{Tuple{String,DomainInteger},Union{Nothing,Dict{String,Set{DomainInteger}}}}()
        changed = false
        next_relations = copy(relations)
        for (i, relation) in pairs(relations)
            rows, names = relation.rows, relation.names
            length(names) > 1 || continue
            before = length(rows)
            kept = filter(rows) do row
                for (column, name) in enumerate(names)
                    _charge_relation_work!(cursor, check_time)
                    outcome = get!(cache, (name, row[column])) do
                        _integer_relation_probe(relations, name, row[column], cursor, check_time)
                    end
                    isnothing(outcome) && return false
                    for (index, other) in enumerate(names)
                        _charge_relation_work!(cursor, check_time)
                        row[index] in outcome[other] || return false
                    end
                end
                return true
            end
            isempty(kept) && return false
            if length(kept) < before
                next_relations[i] = _IntegerFilterRelation(names, kept)
                changed = true
            end
        end
        changed || return true
        copyto!(relations, next_relations)
    end
end

function _filter_integer_relational!(cursor, plan, assignment, domains, level, check_time)
    isnothing(level) && return _IntegerFilterRelation[]
    relations = _integer_filter_relations(cursor, plan, assignment, domains, check_time)
    isnothing(relations) && return nothing
    if level == "FPWC"
        _integer_pairwise_filter!(relations, cursor, check_time) || return nothing
    elseif level == "CDC"
        _integer_conservative_dual_filter!(relations, cursor, check_time) || return nothing
    else
        active = sort!(collect(Set(name for relation in relations for name in relation.names)))
        relations = _integer_path_filter(relations, active, domains, cursor, check_time)
        isnothing(relations) && return nothing
    end
    for relation in relations, (column, name) in enumerate(relation.names)
        _charge_relation_work!(cursor, check_time; amount = length(relation.rows))
        old = domains[name]
        values = Set(row[column] for row in relation.rows)
        reduced = _integer_supported_domain(old, values, check_time)
        isempty(reduced) && return nothing
        if sum(_domain_cardinality, reduced) < sum(_domain_cardinality, old)
            push!(cursor.propagation.trail, (name, old))
            domains[name] = reduced
        end
    end
    return relations
end

function _integer_preprocessed_relations_hold(cursor, assignment, domains, check_time)
    for relation in cursor.propagation.preprocessed_relations
        supported = any(relation.rows) do row
            _charge_relation_work!(cursor, check_time)
            return all(zip(relation.names, row)) do (name, value)
                haskey(assignment, name) ? assignment[name] == value :
                    _solution_domain_contains(domains[name], value)
            end
        end
        supported || return false
    end
    return true
end
