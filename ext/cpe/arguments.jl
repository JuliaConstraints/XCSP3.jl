function _cpe_reference(binder, value::AbstractString)
    name = String(value)
    return haskey(binder.variables, name) ? name : nothing
end
function _cpe_reference(binder, value::XCSP3.ExpressionReference)
    return haskey(binder.variables, value.name) ? value.name : nothing
end
_cpe_reference(binder, value) = nothing

function _cpe_position_index!(binder, name)
    name = String(name)
    haskey(binder.variables, name) ||
        throw(ArgumentError("unknown XCSP3 variable $name"))
    index = get(binder.positions, name, nothing)
    if isnothing(index)
        index = length(binder.positions) + 1
        binder.positions[name] = index
        isnothing(binder.scope) || push!(binder.scope, binder.variables[name])
    end
    return index
end

_cpe_position!(binder, name) = CPE.XCSP3Position(_cpe_position_index!(binder, name))
_cpe_argument!(binder, value) = value
_cpe_argument!(binder, value::AbstractString) = _cpe_position!(binder, value)
_cpe_argument!(binder, value::XCSP3.ExpressionLiteral) = value.value
_cpe_argument!(binder, value::XCSP3.ExpressionReference) = _cpe_position!(binder, value.name)
function _cpe_argument!(binder, value::XCSP3.ExpressionCall)
    arguments = map(operand -> _cpe_argument!(binder, operand), value.operands)
    return CPE.XCSP3Expression(value.operator, arguments...)
end
_cpe_argument!(binder, values::Tuple) = map(value -> _cpe_argument!(binder, value), values)
_cpe_argument!(binder, values::NamedTuple) = map(value -> _cpe_argument!(binder, value), values)
_cpe_argument!(binder, values::AbstractArray) = map(value -> _cpe_argument!(binder, value), values)

function _cpe_list!(binder, values::AbstractVector)
    if !isempty(values) && all(value -> _cpe_reference(binder, value) !== nothing, values)
        indices = Int[_cpe_position_index!(binder, _cpe_reference(binder, value)) for value in values]
        return CPE.XCSP3Positions(indices)
    end
    return _cpe_argument!(binder, values)
end
_cpe_list!(binder, values) = _cpe_argument!(binder, values)

function _cpe_matrix!(binder, rows; schedule::Bool=false)
    isempty(rows) && throw(ArgumentError("an XCSP3 matrix cannot be empty"))
    width = length(first(rows))
    all(row -> length(row) == width, rows) ||
        throw(DimensionMismatch("XCSP3 matrix rows have different lengths"))
    raw = Matrix{Any}(undef, length(rows), width)
    for i in eachindex(rows), j in 1:width
        raw[i, j] = rows[i][j]
    end
    schedule && (raw = permutedims(raw))
    if all(value -> _cpe_reference(binder, value) !== nothing, raw)
        indices = Matrix{Int}(undef, size(raw, 1), size(raw, 2))
        for i in eachindex(raw)
            indices[i] = _cpe_position_index!(binder, _cpe_reference(binder, raw[i]))
        end
        return CPE.XCSP3Positions(indices)
    end
    return map(value -> _cpe_argument!(binder, value), raw)
end

function _cpe_condition_operand!(binder, operator, target)
    if operator in (:in, :notin)
        if target isa Tuple && length(target) == 2
            lower, upper = promote(target...)
            return CPE.XCSP3Interval(lower, upper)
        elseif target isa AbstractSet
            return CPE.XCSP3ValueSet(target)
        elseif target isa AbstractVector
            return CPE.XCSP3ValueSet(Set(target))
        end
    end
    return _cpe_argument!(binder, target)
end
function _cpe_condition!(binder, condition)
    operand = _cpe_condition_operand!(binder, condition.operator, condition.target)
    return CPE.XCSP3Condition(condition.operator, operand)
end

_cpe_literal(value) = value
_cpe_literal(::Nothing) = CPE.XCSP3Star()
_cpe_instantiation_values(values) = map(_cpe_literal, values)
function _cpe_extension_tuples(entries)
    return map(entries) do row
        row isa Union{Tuple,AbstractVector} ? map(_cpe_literal, row) : (_cpe_literal(row),)
    end
end

function _cpe_args(pairs::Pair...)
    names = Symbol[]
    values = Any[]
    for pair in pairs
        isnothing(pair.second) && continue
        push!(names, pair.first)
        push!(values, pair.second)
    end
    return NamedTuple{Tuple(names)}(Tuple(values))
end

_cpe_dimension(binder) = isnothing(binder.scope) ? length(binder.positions) : length(binder.scope)
