const _HYBRID_TYPES = ("hybrid-1", "hybrid-2")
const _HYBRID_OPERATORS = (eq = "=", ne = "≠", lt = "﹤", le = "≤", gt = "﹥", ge = "≥")

struct _HybridRelation
    operator::Symbol
    reference::Int           # One-based column, or zero for a constant right operand.
    second_reference::Int    # A negative column represents subtraction.
    offset::DomainInteger
end

struct _HybridMembership
    complement::Bool
    set::Union{Vector{_TableInteger},Tuple{_TableBound,_TableBound}}
end

const _HybridCell = Union{Nothing,_HybridRelation,_HybridMembership}

Base.:(==)(a::_HybridRelation, b::_HybridRelation) =
    a.operator == b.operator && a.reference == b.reference &&
    a.second_reference == b.second_reference && a.offset == b.offset
Base.:(==)(a::_HybridMembership, b::_HybridMembership) =
    a.complement == b.complement && a.set == b.set

function _hybrid_column(text)
    external = something(tryparse(Int, text), -1)
    0 <= external < typemax(Int) ||
        throw(ArgumentError("invalid hybrid table column reference"))
    return external + 1
end

function _parse_hybrid_relation(cell::AbstractString)
    op = :eq
    for (operator, prefix) in pairs(_HYBRID_OPERATORS)
        startswith(cell, prefix) || continue
        op = operator
        cell = strip(chopprefix(cell, prefix))
        break
    end
    operand = match(r"\A%([0-9]+)(?:\s*([+-])\s*(%[0-9]+|[+-]?[0-9]+))?\z", cell)
    if isnothing(operand)
        return _HybridRelation(op, 0, 0, _parse_integer_literal(cell))
    end
    column = _hybrid_column(something(operand.captures[1]))
    sign = operand.captures[2] == "-" ? -1 : 1
    right = operand.captures[3]
    isnothing(right) && return _HybridRelation(op, column, 0, 0)
    startswith(right, '%') && return _HybridRelation(op, column, sign * _hybrid_column(right[2:end]), 0)
    return _HybridRelation(op, column, 0, _domain_integer(sign * big(_parse_integer_literal(right))))
end

function _parse_hybrid_cell(text::AbstractString)
    cell = strip(text)
    cell == "*" && return nothing
    complement = startswith(cell, '∁')
    complement && (cell = strip(chopprefix(cell, "∁")))
    if startswith(cell, '{')
        set = _table_cell(cell)
        set isa Vector{_TableInteger} || throw(ArgumentError("invalid hybrid table set"))
        return _HybridMembership(complement, set)
    elseif occursin("..", cell)
        interval = only(_unary_table_entries(cell))
        interval isa Tuple || throw(ArgumentError("invalid hybrid table interval"))
        return _HybridMembership(complement, interval)
    end
    complement && throw(ArgumentError("hybrid complement requires a set or interval"))
    return _parse_hybrid_relation(cell)
end

function _validate_hybrid_cell(cell::_HybridRelation, width, level)
    cell.operator in keys(_HYBRID_OPERATORS) &&
        0 <= cell.reference <= width && -width <= cell.second_reference <= width &&
        (iszero(cell.second_reference) || (cell.reference != 0 && iszero(cell.offset))) ||
        throw(ArgumentError("invalid hybrid table relation"))
    level == 1 && cell.reference != 0 &&
        throw(ArgumentError("hybrid-1 does not allow references to other columns"))
    return nothing
end

function _validate_hybrid_cell(cell::_HybridMembership, width, level)
    if cell.set isa Tuple
        lower, upper = cell.set
        isnothing(lower) || isnothing(upper) || lower <= upper ||
            throw(ArgumentError("invalid hybrid table interval"))
    end
    return nothing
end

_validate_hybrid_cell(::Nothing, width, level) = nothing

function _validate_hybrid_table(arguments)
    (; list, entries) = arguments
    hybrid = get(arguments, :hybrid, nothing)
    hybrid isa Int && 1 <= hybrid <= length(_HYBRID_TYPES) ||
        throw(ArgumentError("invalid hybrid table level"))
    isempty(entries) && throw(ArgumentError("a hybrid table requires at least one tuple"))
    previous_ordinary = nothing
    for row in entries
        (row isa Tuple || row isa AbstractVector) && length(row) == length(list) ||
            throw(DimensionMismatch("hybrid tuple arity must equal scope length"))
        for cell in row
            cell isa _HybridCell || throw(ArgumentError("invalid hybrid table cell"))
            _validate_hybrid_cell(cell, length(list), hybrid)
        end
        if all(cell -> cell isa _HybridRelation && cell.operator === :eq && iszero(cell.reference), row)
            ordinary = [(cell::_HybridRelation).offset for cell in row]
            (isnothing(previous_ordinary) || _table_row_precedes(previous_ordinary, ordinary)) ||
                throw(ArgumentError("ordinary extension tuples must be in strict lexicographic order"))
            previous_ordinary = ordinary
        end
    end
    return nothing
end

@testitem "XCSP3 hybrid table relations and position-scoped group references" tags=[:full, :extension] begin
    using XCSP3
    function table(level, polarity, rows; scope = "x y z")
        return only(parse_core_constraints("""
            <constraints><extension type="hybrid-$level"><list>$scope</list>
              <$polarity>$rows</$polarity></extension></constraints>
            """))
    end
    huge = big(typemax(Int)) + 3
    for (level, rows, accepted, rejected) in (
        (1, "(﹥1,∁{1,3},-infinity..2)(≠0,∁1..4,﹤0)", [(2,2,2),(1,5,-1)], [(2,3,3),(1,3,-1)]),
        (1, "(≥$huge,{1,2},≤2)", [(huge,2,2)], [(huge-1,2,2),(huge,3,2)]),
        (2, "(*,≥ %0+2,﹤ %1-%0)", [(3,5,1)], [(3,4,1),(3,5,2)]),
        (2, "(*,≠%0-2,%0+%1)", [(huge,2,huge+2)], [(huge,huge-2,2huge-2),(huge,2,huge+3)]))
        for (polarity, positive) in (("supports", true), ("conflicts", false))
            original = table(level, polarity, rows)
            @test validate_core_constraint(original)
            @test CoreConstraint(nothing, :extension, original.arguments) == original
            @test only(parse_core_constraints(write_core_constraints([original]))) == original
            for assignment in accepted
                @test satisfies_extension(original, Dict(zip(["x","y","z"], assignment))) == positive
            end
            for assignment in rejected
                @test satisfies_extension(original, Dict(zip(["x","y","z"], assignment))) != positive
            end
        end
    end

    grouped = """
        <instance format="XCSP3" type="CSP">
          <variables><array id="x" size="[3]">0..2</array></variables>
          <constraints><group>
            <extension type="hybrid-2"><list>%1 %0</list><supports>(*,%0+1)</supports></extension>
            <args>x[0] x[1]</args><args>x[2] x[1]</args>
          </group></constraints>
        </instance>
        """
    instance = parse_instance(grouped)
    @test instance.constraints == parse_core_constraints(grouped)
    @test parse_instance(write_instance(instance; preserve_structure = false)).constraints == instance.constraints
    names = ["x[0]","x[1]","x[2]"]
    @test verify_solution(instance, IntegerSolution(:solution, names, [2,1,2])).feasible
    @test !verify_solution(instance, IntegerSolution(:solution, names, [0,1,2])).feasible
    increasing = "<extension type=\"hybrid-2\"><list>%0 %1</list><supports>(*,﹥%0)</supports></extension>"
    monotone = replace(increasing, "﹥" => "≥")
    slide = "<slide><list>x[]</list>$increasing</slide>"
    seqbin = "<seqbin><list>x[]</list>$monotone" *
        replace(increasing, "<extension " => "<extension violable=\"true\" ") * "<number>1</number></seqbin>"
    for (body, accepted, rejected) in ((slide, [0,1,2], [0,1,1]), (seqbin, [0,1,1], [0,1,2]))
        source = parse_instance(replace(grouped, r"<group>.*</group>"s => body))
        xml = write_instance(source; preserve_structure = false)
        restored = parse_instance(xml)
        @test write_instance(restored; preserve_structure = false) == xml
        @test verify_solution(restored, IntegerSolution(:solution, names, accepted)).feasible
        @test !verify_solution(restored, IntegerSolution(:solution, names, rejected)).feasible
    end
    @test_throws ArgumentError table(1, "supports", "(*,%0,*)")
    @test_throws ArgumentError table(2, "supports", "(*,%3,*)")
    @test_throws ArgumentError table(2, "supports", "(*,%0-%3,*)")
    @test_throws ArgumentError table(1, "supports", "(2..1,*,*)")
    @test_throws ArgumentError table(2, "supports", "")
    @test_throws DimensionMismatch table(2, "supports", "(*,%0)")
end

function _hybrid_cell_text(cell::_HybridRelation)
    prefix = cell.operator === :eq ? "" : getproperty(_HYBRID_OPERATORS, cell.operator)
    iszero(cell.reference) && return prefix * string(cell.offset)
    operand = "%$(cell.reference-1)"
    if !iszero(cell.second_reference)
        sign = cell.second_reference < 0 ? "-" : "+"
        return prefix * operand * sign * "%$(abs(cell.second_reference)-1)"
    end
    iszero(cell.offset) && return prefix * operand
    return prefix * operand * (cell.offset > 0 ? "+" : "") * string(cell.offset)
end

_hybrid_cell_text(::Nothing) = "*"
_hybrid_cell_text(cell::_HybridMembership) = (cell.complement ? "∁" : "") *
    (cell.set isa Tuple ? _unary_table_text(cell.set) : _table_cell_text(cell.set))

_hybrid_matches(::Nothing, left, value_at) = true
_hybrid_matches(cell::_HybridMembership, left, value_at) =
    _matches_table_entry(cell.set, left) != cell.complement

function _hybrid_matches(cell::_HybridRelation, left, value_at)
    right = big(cell.offset)
    iszero(cell.reference) || (right += value_at(cell.reference))
    if !iszero(cell.second_reference)
        right += sign(cell.second_reference) * big(value_at(abs(cell.second_reference)))
    end
    return _compare_integer_condition(cell.operator, left, right)
end
