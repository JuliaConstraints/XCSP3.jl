_xcsp_table_ranks(::Nothing, domain) = Base.OneTo(length(domain))

function _xcsp_table_ranks(cell::Integer, domain)
    return _xcsp_interval_ranks(domain, cell, cell)
end

function _xcsp_table_ranks(cell::AbstractVector, domain)
    codes = Int[]
    for value in cell
        rank = searchsortedfirst(domain, value)
        rank <= length(domain) && domain[rank] == value && push!(codes, rank)
    end
    return unique!(sort!(codes))
end

function _xcsp_interval_ranks(domain, lower, upper)
    first_rank = isnothing(lower) ? 1 : searchsortedfirst(domain, lower)
    last_rank = isnothing(upper) ? length(domain) : searchsortedlast(domain, upper)
    return first_rank:last_rank
end

_xcsp_table_ranks(cell::Tuple{Integer,Integer}, domain) = _xcsp_interval_ranks(domain, cell...)

_xcsp_intersect_ranks(a, b) = intersect(a, b)
_xcsp_intersect_ranks(a::AbstractUnitRange, b::Vector{Int}) = filter(in(a), b)
_xcsp_intersect_ranks(a::Vector{Int}, b::AbstractUnitRange) = filter(in(b), a)

function _xcsp_support_size(admitted, remaining)
    count = 1
    for domain in admitted
        width = length(domain)
        width <= remaining ÷ count || return nothing
        count *= width
    end
    return count
end

function _xcsp_foreach_table_pattern(visit, names, arguments, values)
    if length(arguments.list) == 1
        domain = values[only(names)]
        for entry in arguments.entries
            if entry isa AbstractVector
                visit((_xcsp_table_ranks(entry, domain),))
            else
                lower, upper = XCSP3._unary_table_bounds(entry)
                visit((_xcsp_interval_ranks(domain, lower, upper),))
            end
        end
    else
        columns = Dict(name => Int[] for name in names)
        for (column, name) in enumerate(arguments.list)
            push!(columns[name], column)
        end
        for row in arguments.entries
            admitted = map(names) do name
                positions = columns[name]
                codes(column) = _xcsp_table_ranks(row[column], values[name])
                admitted = codes(first(positions))
                for i in 2:length(positions)
                    isempty(admitted) && break
                    admitted = _xcsp_intersect_ranks(admitted, codes(positions[i]))
                end
                return admitted
            end
            visit(admitted)
        end
    end
    return nothing
end

function _xcsp_supports!(model, variables, choices, arguments, values, limit; native)
    names = unique(arguments.list)
    patterns = Vector{AbstractVector{Int}}[]
    expanded = native ? 0 : nothing
    _xcsp_foreach_table_pattern(names, arguments, values) do admitted
        any(isempty, admitted) && return
        length(patterns) < limit || _fail("moi_table_limit", "The support table exceeds its configured pattern budget.")
        push!(patterns, AbstractVector{Int}[admitted...])
        isnothing(expanded) && return
        count = _xcsp_support_size(admitted, limit - expanded)
        expanded = isnothing(count) ? nothing : expanded + count
    end
    if isempty(patterns)
        _moi_linear!(model, MOI.ScalarAffineTerm{Float64}[], 0, MOI.EqualTo(1.0))
        return (; scanned=0, tables=0, patterns=0)
    end
    if isnothing(expanded)
        _xcsp_require_support_pattern!(model, choices, names, values, patterns)
        return (; scanned=length(patterns), tables=0, patterns=length(patterns))
    end
    rows = Set{Tuple{Vararg{Int}}}()
    for admitted in patterns, row in Iterators.product(admitted...)
        push!(rows, row)
    end
    table = [Float64(row[column]) for row in sort!(collect(rows)), column in eachindex(names)]
    MOI.add_constraint(model, MOI.VectorOfVariables([variables[name] for name in names]), MOI.Table(table))
    return (; scanned=expanded, tables=1, patterns=0)
end

function _xcsp_require_support_pattern!(model, choices, names, values, patterns)
    # The selector witnesses one matching row, even if several rows match.
    selectors = MOI.ScalarAffineTerm{Float64}[]
    for admitted in patterns
        all(length(ranks) == length(values[name]) for (name, ranks) in zip(names, admitted)) && return
    end
    for admitted in patterns
        selected = MOI.add_constrained_variable(model, MOI.ZeroOne())[1]
        push!(selectors, _moi_term(1, selected))
        for (name, ranks) in zip(names, admitted)
            length(ranks) == length(values[name]) && continue
            terms = [_moi_term(-1, choices[name][rank]) for rank in ranks]
            push!(terms, _moi_term(1, selected))
            _moi_linear!(model, terms, 0, MOI.LessThan(0.0))
        end
    end
    _moi_linear!(model, selectors, 0, MOI.EqualTo(1.0))
    return nothing
end

function _xcsp_conflict_patterns!(model, choices, arguments, values, limit)
    names = unique(arguments.list)
    scanned = 0
    _xcsp_foreach_table_pattern(names, arguments, values) do admitted
        any(isempty, admitted) && return
        scanned < limit || _fail("moi_table_limit", "The conflict table exceeds its configured pattern budget.")
        scanned += 1
        terms = MOI.ScalarAffineTerm{Float64}[]
        comparisons = 0
        for (name, ranks) in zip(names, admitted)
            # A full set always matches, including a fixed variable.
            length(ranks) == length(values[name]) && continue
            comparisons += 1
            for rank in ranks
                push!(terms, _moi_term(1, choices[name][rank]))
            end
        end
        # Every coordinate contributes either zero or one through its one-hot choices.
        _moi_linear!(model, terms, 0, MOI.LessThan(Float64(comparisons - 1)))
    end
    return scanned
end
