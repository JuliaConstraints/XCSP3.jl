const _TableInteger = Union{Int,BigInt}
const _TableBound = Union{_TableInteger,Nothing}
const _UnaryTableEntry = Union{_TableInteger, Tuple{_TableBound,_TableBound}}
const _TableCell = Union{_TableInteger, Nothing, Vector{_TableInteger}}

function _unary_table_entries(text)
    entries = _UnaryTableEntry[]
    for token in split(text)
        separator = findfirst("..", token)
        if isnothing(separator)
            push!(entries, _parse_integer_literal(token))
        else
            lower_text = SubString(token, firstindex(token), prevind(token, first(separator)))
            upper_text = SubString(token, nextind(token, last(separator)))
            lower = lower_text == "-infinity" ? nothing : _parse_integer_literal(lower_text)
            upper = upper_text == "+infinity" ? nothing : _parse_integer_literal(upper_text)
            push!(entries, (lower, upper))
        end
    end
    return entries
end

function _table_cell(text::AbstractString)
    cell = strip(text)
    cell == "*" && return nothing
    if startswith(cell, '{') && endswith(cell, '}')
        values = strip(chop(cell; head = 1, tail = 1))
        isempty(values) && return _TableInteger[]
        return _TableInteger[_parse_integer_literal(value) for value in split(values, ',')]
    end
    return _parse_integer_literal(cell)
end

function _table_cell_count(content, braced)
    cells = 1
    pending = 0
    for character in content
        if character == ','
            if braced
                pending += 1
            else
                cells += 1
            end
        elseif braced && character == '{'
            cells += pending
            pending = 0
        elseif braced && character == '}'
            pending = 0
        end
    end
    return cells + pending
end

# Split a tuple body into cells without an intermediate substring vector. Without
# an opening brace every comma separates two cells; otherwise a comma separates
# cells unless the next brace character after it is a closing brace, which keeps
# the former regex split semantics on malformed input as well.
function _parse_table_row(parse_cell, ::Type{T}, content) where {T}
    braced = occursin('{', content)
    row = Vector{T}(undef, _table_cell_count(content, braced))
    stop = lastindex(content)
    start = firstindex(content)
    index = 1
    if !braced
        for position in eachindex(content)
            if content[position] == ','
                row[index] = parse_cell(SubString(content, start, prevind(content, position)))
                index += 1
                start = nextind(content, position)
            end
        end
        row[index] = parse_cell(SubString(content, start, stop))
        return row
    end
    pending = Int[]
    for position in eachindex(content)
        character = content[position]
        if character == ','
            push!(pending, position)
        elseif character == '{' || character == '}'
            if character == '{'
                for comma in pending
                    row[index] = parse_cell(SubString(content, start, prevind(content, comma)))
                    index += 1
                    start = nextind(content, comma)
                end
            end
            empty!(pending)
        end
    end
    for comma in pending
        row[index] = parse_cell(SubString(content, start, prevind(content, comma)))
        index += 1
        start = nextind(content, comma)
    end
    row[index] = parse_cell(SubString(content, start, stop))
    return row
end

_table_rows(text) = _table_rows(_table_cell, _TableCell, text)

function _table_rows(parse_cell, ::Type{T}, text) where {T}
    rows = Vector{T}[]
    position = firstindex(text)
    while position <= lastindex(text)
        row = match(r"\G\s*\(([^()]*)\)", text, position)
        if isnothing(row)
            all(isspace, SubString(text, position)) && break
            throw(ArgumentError("expected a parenthesized extension tuple"))
        end
        # A comma inside a brace-delimited cell is part of its value set.
        content = something(only(row.captures))
        push!(rows, _parse_table_row(parse_cell, T, content))
        position = row.offset + ncodeunits(row.match)
    end
    return rows
end

function _parse_extension_table(node, arrays, attributes)
    untyped() = (element = _core_element(node),)
    level = findfirst(==(get(attributes, "type", "")), _HYBRID_TYPES)
    allowed = isnothing(level) ? ("id", "class") : ("id", "class", "type")
    all(name -> name in allowed, keys(attributes)) || return untyped()
    children = EzXML.elements(node)
    length(children) == 2 || return untyped()
    list_node, relation = children
    tag = EzXML.nodename(relation)
    EzXML.nodename(list_node) == "list" && tag in ("supports", "conflicts") &&
        all(child -> !EzXML.haselement(child) &&
            EzXML.countattributes(child) == Int(haskey(child, "id")), children) &&
        isempty(_direct_text(node)) || return untyped()
    list = _parsed_scalar_list(EzXML.nodecontent(list_node), arrays)
    isnothing(list) && return untyped()
    positive = tag == "supports"
    text = EzXML.nodecontent(relation)
    header = (; list, positive)
    haskey(list_node, "id") && (header = merge(header, (; list_id = String(list_node["id"]))))
    haskey(relation, "id") && (header = merge(header, (; relation_id = String(relation["id"]))))
    if !isnothing(level)
        entries = _table_rows(_parse_hybrid_cell, _HybridCell, text)
        return (; header..., entries, hybrid = level)
    end
    # Preserve tables over symbolic values for the symbolic profile.
    if occursin(r"[A-Za-z_]", text)
        length(list) == 1 || return untyped()
        occursin(r"[A-Za-z_]", replace(text, "-infinity" => "", "+infinity" => "")) &&
            return untyped()
    end
    # Keep fractional cells exact for the real profile to parse.
    occursin(r"[0-9][./][0-9]", text) && return untyped()
    entries = length(list) == 1 ? _unary_table_entries(text) : _table_rows(text)
    return (; header..., entries)
end

function _unary_table_bounds(entry)
    _is_xcsp_integer(entry) && return (entry, entry)
    entry isa Tuple{Union{Integer,Nothing},Union{Integer,Nothing}} &&
        all(bound -> isnothing(bound) || _is_xcsp_integer(bound), entry) ||
        throw(ArgumentError("invalid unary extension entry"))
    return entry
end

function _table_row_precedes(left::Union{Tuple,AbstractVector}, right::Union{Tuple,AbstractVector})
    for (a, b) in zip(left, right)
        a == b || return a < b
    end
    return false
end

function _validate_extension_table(arguments::NamedTuple)
    n = length(arguments.list)
    n > 0 && all(_is_scalar_reference, arguments.list) ||
        throw(ArgumentError("extension table requires scalar variable references"))
    arguments.positive isa Bool || throw(ArgumentError("extension table requires a Boolean polarity"))
    hasproperty(arguments, :hybrid) && return _validate_hybrid_table(arguments)

    if n == 1
        previous = nothing
        for entry in arguments.entries
            lower, upper = _unary_table_bounds(entry)
            (isnothing(lower) || isnothing(upper) || lower <= upper) ||
                throw(ArgumentError("invalid unary extension interval"))
            (isnothing(previous) ||
             (!isnothing(last(previous)) && !isnothing(lower) && last(previous) < lower)) ||
                throw(ArgumentError("unary extension values must be increasing without overlap"))
            previous = (lower, upper)
        end
    else
        previous_ordinary = nothing
        for row in arguments.entries
            (row isa Tuple || row isa AbstractVector) && length(row) == n ||
                throw(DimensionMismatch("extension tuple arity must equal scope length"))
            all(cell -> isnothing(cell) || _is_xcsp_integer(cell) ||
                        (cell isa AbstractVector && all(_is_xcsp_integer, cell)), row) ||
                throw(ArgumentError("invalid extension tuple cell"))
            if all(_is_xcsp_integer, row)
                (isnothing(previous_ordinary) || _table_row_precedes(previous_ordinary, row)) ||
                    throw(ArgumentError("ordinary extension tuples must be in strict lexicographic order"))
                previous_ordinary = row
            end
        end
    end
    return nothing
end

_unary_table_text(entry::Tuple) =
    string(something(first(entry), "-infinity"), "..", something(last(entry), "+infinity"))
_unary_table_text(entry::Integer) = string(entry)

_table_cell_text(::Nothing) = "*"
_table_cell_text(cell::Integer) = string(cell)
_table_cell_text(cell::AbstractVector) = "{" * join(cell, ',') * "}"

_print_table_cell(io, ::Nothing) = print(io, '*')
_print_table_cell(io, cell::Integer) = print(io, cell)
function _print_table_cell(io, cell::AbstractVector)
    print(io, '{')
    for (index, value) in enumerate(cell)
        index > 1 && print(io, ',')
        print(io, value)
    end
    print(io, '}')
    return nothing
end

function _ordinary_table_text(entries)
    buffer = IOBuffer()
    for row in entries
        print(buffer, '(')
        for (index, cell) in enumerate(row)
            index > 1 && print(buffer, ',')
            _print_table_cell(buffer, cell)
        end
        print(buffer, ')')
    end
    return String(take!(buffer))
end

function _write_extension_table!(io, arguments::NamedTuple)
    _write_child!(io, "list", _token_list(arguments.list); id = get(arguments, :list_id, nothing))
    text = if hasproperty(arguments, :hybrid)
        join((string('(', join(_hybrid_cell_text.(row), ','), ')') for row in arguments.entries))
    elseif length(arguments.list) == 1
        join((_unary_table_text(entry) for entry in arguments.entries), ' ')
    else
        _ordinary_table_text(arguments.entries)
    end
    _write_child!(io, arguments.positive ? "supports" : "conflicts", _xml_escape(text);
        id = get(arguments, :relation_id, nothing))
    return nothing
end

_matches_table_entry(::Nothing, value) = true
_matches_table_entry(entry::Integer, value) = entry == value
_matches_table_entry(entry::Tuple, value) =
    (isnothing(first(entry)) || first(entry) <= value) &&
    (isnothing(last(entry)) || value <= last(entry))
_matches_table_entry(entry::AbstractVector, value) = value in entry

mutable struct _TableScratch
    const values::Vector{Int}
    busy::Bool
end
const _table_scratch = Base.OncePerTask{_TableScratch}() do
    _TableScratch(Int[], false)
end

function _matches_table(arguments::NamedTuple, values::AbstractVector{<:Integer})
    if hasproperty(arguments, :hybrid)
        value_at(column) = values[column]
        return any(row -> all(pair -> _hybrid_matches(first(pair), last(pair), value_at),
            zip(row, values)), arguments.entries)
    elseif length(values) == 1
        return any(entry -> _matches_table_entry(entry, only(values)), arguments.entries)
    end
    for row in arguments.entries
        matches = true
        for (cell, value) in zip(row, values)
            if !_matches_table_entry(cell, value)
                matches = false
                break
            end
        end
        matches && return true
    end
    return false
end

"""
    satisfies_extension(constraint::CoreConstraint, assignment)

Check an integer extension table against an assignment indexed by variable name.
Unary tables preserve intervals. Non-unary tables match integer cells, wildcards
and integer sets. An empty support table rejects every assignment, while an empty
conflict table accepts every assignment.

Construct an integer table with `CoreConstraint(id, :extension, arguments)`.
The arguments are a named tuple with `list` (variable names), `positive`
(a Boolean), and `entries`. Unary entries are integers or inclusive
`(lower, upper)` pairs, with `nothing` for an infinite bound. Each non-unary
entry is a row whose cells are integers, `nothing` (a wildcard), or vectors of
integers (a set).
"""
function satisfies_extension(constraint::CoreConstraint, assignment)
    arguments = constraint.arguments
    allowed = hasproperty(arguments, :hybrid) ? ("id", "class", "type") : ("id", "class")
    if constraint.semantic !== :extension || hasproperty(arguments, :element) ||
            any(name -> !(name in allowed), keys(constraint.attributes))
        throw(ArgumentError("expected a typed integer extension table"))
    end
    validate_core_constraint(constraint)
    # Read each variable once, including wildcards and empty tables.
    if assignment isa AbstractDict{<:Any,Int}
        scratch = _table_scratch()
        if !scratch.busy
            scratch.busy = true
            try
                values = resize!(scratch.values, length(arguments.list))
                for (i, variable) in enumerate(arguments.list)
                    values[i] = _assigned_integer(assignment, variable)
                end
                return _matches_table(arguments, values) == arguments.positive
            finally
                scratch.busy = false
            end
        end
    end
    values = [_assigned_integer(assignment, variable) for variable in arguments.list]
    return _matches_table(arguments, values) == arguments.positive
end

@testitem "XCSP3 integer extension tables" tags=[:constraints, :extension, :core] begin
    using XCSP3

    @testset "tuple separators and set cells" begin
        for content in ("", ",", "x,,y", "{1,2},*,{3,4}", "α, β,{γ,δ}",
                "{a,b},{c,d},", "a,b},c", "a,{b,c", "a,{b,{c,d},e},f")
            cells = occursin('{', content) ? split(content, r",(?![^{}]*\})") : split(content, ',')
            @test XCSP3._parse_table_row(String, String, content) == cells
        end
        entries = XCSP3._table_rows("({1,2},*,{}) (3,4,-5)")
        @test XCSP3._ordinary_table_text(entries) == "({1,2},*,{})(3,4,-5)"
    end

    table(scope, tag, entries) = only(parse_core_constraints("""
    <constraints><extension id="tab" class="model"><list>$scope</list>
    <$tag>$entries</$tag></extension></constraints>
    """))
    wildcard = table("x y", "supports", "(0,*)")
    @test_throws KeyError satisfies_extension(wildcard, Dict("x" => 0))
    @test satisfies_extension(wildcard, Dict("x" => 0, "y" => 3))
    @test !satisfies_extension(wildcard, Dict("x" => 1, "y" => 3))
    huge = big(typemax(Int)) + 50
    forms = [
        ("x", "-3..-1 2 $(huge)..$(huge + 2)",
         [-3 => true, -1 => true, 0 => false, 2 => true, huge + 1 => true, huge + 3 => false],
         Any[(-3, -1), 2, (huge, huge + 2)], (:unary_positive, :unary_negative)),
        ("x y", "(-1,2) ($huge, 4)",
         [(-1, 2) => true, (huge, 4) => true, (huge - 1, 4) => false, (0, 2) => false],
         [[-1, 2], [huge, 4]], (:ordinary_positive, :ordinary_negative)),
        ("x y", "(0,*) (1,2) (*,3)",
         [(0, 0) => true, (1, 2) => true, (2, 3) => true, (1, 4) => false],
         [[0, nothing], [1, 2], [nothing, 3]], (:short_positive, :short_negative)),
        ("x", "-infinity..-1 2..+infinity",
         [-huge => true, -1 => true, 0 => false, 1 => false, huge => true],
         [(nothing, -1), (2, nothing)], (:unbounded_unary_positive, :unbounded_unary_negative)),
        ("x y", "({-1, 4},2) (1,{3,5}) (*,{})",
         [(-1, 2) => true, (4, 2) => true, (1, 5) => true, (1, 4) => false],
         [[[-1, 4], 2], [1, [3, 5]], [nothing, Int[]]], (:compressed_positive, :compressed_negative)),
    ]
    for (scope, xml, checks, entries, variants) in forms
        for (tag, variant) in zip(("supports", "conflicts"), variants)
            parsed = table(scope, tag, xml)
            positive = tag == "supports"
            generated = CoreConstraint("tab", :extension, (list = String.(split(scope)), positive = positive, entries = entries))
            @test validate_core_constraint(generated)
            @test generated.arguments == parsed.arguments
            @test only(parse_core_constraints(write_core_constraints([generated]))) == generated
            @test only(parse_core_constraints(write_core_constraints([parsed]))) == parsed
            for (values, matches) in checks
                assignment = Dict(zip(parsed.arguments.list, values isa Integer ? (values,) : values))
                @test satisfies_extension(parsed, assignment) == (matches == positive)
            end
            row = coverage_entry(:extension, variant)
            @test row.read_xml && row.generate && row.validate && row.write_xml && row.verify_assignment
            profiles = (:finite_integer_reference, :moi_bounded_table, :jump_bounded_table)
            @test row.execution_profiles == (profiles..., :z3_exact_affine_integer)
        end
    end

    for scope in ("x", "x y")
        assignment = Dict("x" => 8, "y" => 9)
        @test !satisfies_extension(table(scope, "supports", ""), assignment)
        @test satisfies_extension(table(scope, "conflicts", ""), assignment)
    end
    @test_throws ArgumentError table("x", "supports", "3..-1")
    @test_throws ArgumentError table("x", "supports", "-1..3 3")
    @test_throws ArgumentError table("x", "supports", "0..+infinity 3")
    @test_throws ArgumentError table("x", "conflicts", "0 -infinity..3")
    @test satisfies_extension(table("x", "supports", "-infinity..+infinity"), Dict("x" => huge))
    @test_throws ArgumentError table("x y", "supports", "(2,0)(1,5)")
    @test_throws ArgumentError table("x y", "conflicts", "(1,5)(1,5)")
    @test_throws ArgumentError table("x y", "conflicts", "(1,5) , (2,0)")
    @test_throws ArgumentError table("x y", "conflicts", "(1,)")
    @test_throws DimensionMismatch table("x y", "conflicts", "(1,2,3)")
    @test_throws ArgumentError satisfies_extension(table("x", "supports", "1"), Dict("x" => 1.0))

    grouped = """
    <instance format="XCSP3" type="CSP">
      <variables><array id="x" size="[2]">0..2</array></variables>
      <constraints>
        <group>
          <extension><list>%...</list><supports>(1,2)</supports></extension>
          <args>x[]</args>
        </group>
      </constraints>
    </instance>
    """
    parsed = only(parse_instance(grouped).constraints)
    @test parsed == only(parse_constraints(grouped))
    @test parsed == only(parse_core_constraints(grouped))
    @test satisfies_extension(parsed, Dict("x[0]" => 1, "x[1]" => 2))

    symbolic = table("x y", "supports", "(blue,green)")
    @test hasproperty(symbolic.arguments, :element)
    @test occursin("(blue,green)", write_core_constraints([symbolic]))
    @test_throws ArgumentError satisfies_extension(symbolic, Dict("x" => "blue", "y" => "green"))

    hybrid = only(parse_core_constraints("""
    <constraints><extension type="hybrid-2"><list>x y</list>
    <supports>(* ,%0)</supports></extension></constraints>
    """))
    @test occursin("type=\"hybrid-2\"", write_core_constraints([hybrid]))
    @test satisfies_extension(hybrid, Dict("x" => 1, "y" => 1))
end

@testitem "XCSP3 extension table arguments keep their duck-typed invariants" tags=[:constraints, :extension, :core] begin
    using XCSP3

    @testset "loosely typed user-constructed arguments" begin
        loose = CoreConstraint(nothing, :extension,
            (list = Any["x", "y"], positive = true, entries = Any[Any[1, 2], Any[3, 4]]))
        @test validate_core_constraint(loose)
        @test satisfies_extension(loose, Dict("x" => 1, "y" => 2))
        @test !satisfies_extension(loose, Dict("x" => 1, "y" => 3))
        @test occursin("(1,2)(3,4)", write_core_constraints([loose]))

        tupled = CoreConstraint(nothing, :extension,
            (list = ["x", "y"], positive = false, entries = ((1, 2), (3, 4))))
        @test validate_core_constraint(tupled)
        @test !satisfies_extension(tupled, Dict("x" => 1, "y" => 2))
        @test satisfies_extension(tupled, Dict("x" => 9, "y" => 9))
        @test occursin("(1,2)(3,4)", write_core_constraints([tupled]))

        unary = CoreConstraint(nothing, :extension,
            (list = ["x"], positive = true, entries = Any[1, (2, 3)]))
        @test validate_core_constraint(unary)
        @test satisfies_extension(unary, Dict("x" => 1))
        @test satisfies_extension(unary, Dict("x" => 3))
        @test !satisfies_extension(unary, Dict("x" => 4))
        @test occursin("1 2..3", write_core_constraints([unary]))
    end

    @testset "widened integer assignments and row precedence" begin
        huge = big(typemax(Int)) + 7
        mixed = CoreConstraint(nothing, :extension,
            (list = ["x", "y"], positive = true, entries = [[1, huge]]))
        @test validate_core_constraint(mixed)
        @test satisfies_extension(mixed, Dict("x" => 1, "y" => huge))
        @test satisfies_extension(mixed, Dict("x" => big(1), "y" => huge))
        @test !satisfies_extension(mixed, Dict("x" => 1, "y" => big(2)))

        @test XCSP3._table_row_precedes((1, 2), (1, 3))
        @test XCSP3._table_row_precedes([1, 2], [2, 0])
        @test !XCSP3._table_row_precedes((1, 2), (1, 2))
        @test !XCSP3._table_row_precedes([2, 0], [1, 9])
    end

    @testset "hybrid tables round-trip from reconstructed arguments" begin
        hybrid = only(parse_core_constraints("""
        <constraints><extension type="hybrid-2"><list>x y</list>
        <supports>(* ,%0)</supports></extension></constraints>
        """))
        rebuilt = CoreConstraint(nothing, :extension, hybrid.arguments)
        @test rebuilt == hybrid
        xml = write_core_constraints([rebuilt])
        @test occursin("(*,%0)", xml)
        @test only(parse_core_constraints(xml)) == hybrid
        @test satisfies_extension(rebuilt, Dict("x" => 1, "y" => 1))
        @test !satisfies_extension(rebuilt, Dict("x" => 1, "y" => 2))
    end
end
