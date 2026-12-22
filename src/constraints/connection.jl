const _ARG_EXTREMA = (:minimum_arg, :maximum_arg)
const _CONNECTION_CONSTRAINTS = (:minimum, :maximum, _ARG_EXTREMA..., :element)

_node_exact_index(node, name) = haskey(node, name) ? _parse_integer_literal(node[name]) : 0

function _connection_matrix(text::AbstractString, arrays, transform=_counting_atom)
    text = strip(text)
    startswith(text, '(') && return _scheduling_list(text, arrays, transform)
    compact = match(r"\A([A-Za-z_][A-Za-z0-9_.-]*)\[[^\]]*\]\[([^\]]*)\]\z", text)
    isnothing(compact) && throw(ArgumentError("expected matrix rows or a compact matrix reference"))
    id = compact.captures[1]::AbstractString
    layout = get(arrays, id, nothing)
    isnothing(layout) && throw(ArgumentError("compact matrix requires its array declaration"))
    dimensions = layout isa AbstractVector ? layout : layout.dimensions
    starts = layout isa AbstractVector ? zeros(Int, length(dimensions)) : layout.starts
    length(dimensions) == 2 || throw(ArgumentError("element matrix requires a two-dimensional array"))
    columns = _selector_range(compact.captures[2]::AbstractString, dimensions[2], starts[2])
    isnothing(columns) && throw(ArgumentError("invalid element matrix column selector"))
    entries = _expand_compact_reference(text, arrays)
    all(_is_scalar_reference, entries) ||
        throw(ArgumentError("invalid element matrix row selector"))
    return [Tuple(row) for row in Iterators.partition(entries, length(columns))]
end

function _parse_connection_arguments(node, semantic, arrays, attributes)
    untyped() = (element = _core_element(node),)
    arg = semantic in _ARG_EXTREMA
    allowed_attributes = arg ? ("id", "class", "rank") : ("id", "class")
    all(name -> name in allowed_attributes, keys(attributes)) || return untyped()
    children = EzXML.elements(node)
    tags = EzXML.nodename.(children)
    isempty(tags) && return untyped()
    isempty(_direct_text(node)) && all(child -> !EzXML.haselement(child), children) ||
        return untyped()
    all(child -> iszero(EzXML.countattributes(child)), children[2:end]) || return untyped()

    if semantic !== :element
        tags == ["list", "condition"] || return untyped()
        allowed_list = arg ? ("startIndex",) : ()
        all(name -> name in allowed_list, keys(_attributes(children[1]))) || return untyped()
        list = parse_expression.(_counting_tokens(EzXML.nodecontent(children[1]), arrays))
        condition_text = EzXML.nodecontent(children[2])
        if !arg && occursin(r"[0-9][./][0-9]|\(\s*(?:in|notin)\s*,\s*[\[\]]", condition_text)
            return untyped()
        end
        condition = _counting_condition(condition_text)
        if arg
            rank = Symbol(pop!(attributes, "rank", "any"))
            return (; list, condition, rank, start_index = _node_exact_index(children[1], "startIndex"))
        end
        return (; list, condition)
    end

    matrix = first(tags) == "matrix"
    indexed = "index" in tags
    value_form = last(tags) == "value"
    element_shape = if matrix
        tags == ["matrix", "index", "condition"] || tags == ["matrix", "index", "value"]
    elseif indexed
        tags == ["list", "index", "value"] || tags == ["list", "index", "condition"]
    else
        tags == ["list", "value"]
    end
    element_shape || return untyped()
    source = first(children)
    allowed = matrix ? ("startRowIndex", "startColIndex") : indexed ? ("startIndex",) : ()
    all(name -> name in allowed, keys(_attributes(source))) || return untyped()
    content = EzXML.nodecontent(source)
    text = EzXML.nodecontent(last(children))
    if !indexed && (occursin(r"[0-9][./][0-9]", content) || occursin(r"[0-9][./][0-9]", text))
        return untyped()
    end
    if matrix
        entries = _connection_matrix(content, arrays)
        starts = (_node_exact_index(source, "startRowIndex"), _node_exact_index(source, "startColIndex"))
    else
        entries = _counting_atom.(_counting_tokens(content, arrays))
        starts = (_node_exact_index(source, "startIndex"),)
    end
    indices = indexed ? _counting_tokens(EzXML.nodecontent(children[2]), arrays) : String[]
    value_form && (startswith(strip(text), "{") || startswith(strip(text), "set(")) && return untyped()
    condition = value_form ? (operator = :eq, target = _counting_atom(strip(text))) : _counting_condition(text)
    return (; entries, indices, starts, condition, matrix, value_form)
end

function _validate_connection_arguments(semantic, arguments)
    _validate_counting_condition(arguments.condition)
    if semantic !== :element
        length(arguments.list) >= 2 ||
            throw(ArgumentError("extremum requires at least two operands"))
        foreach(_validate_expression, arguments.list)
        if semantic in _ARG_EXTREMA
            arguments.rank in (:first, :last, :any) && _is_xcsp_integer(arguments.start_index) ||
                throw(ArgumentError("extremum index requires a valid rank and integer offset"))
        end
        return nothing
    end

    entries = arguments.entries
    length(entries) >= 2 || throw(ArgumentError("element requires at least two entries or rows"))
    all(_is_xcsp_integer, arguments.starts) && all(_is_scalar_reference, arguments.indices) ||
        throw(ArgumentError("invalid element indices"))
    if arguments.matrix
        length(arguments.indices) == length(arguments.starts) == 2 ||
            throw(DimensionMismatch("element matrix requires two indices"))
        rank = first(entries) isa Tuple ? length(first(entries)) : 0
        rank >= 2 &&
            all(row -> row isa Tuple && length(row) == rank && all(_is_counting_atom, row), entries) ||
            throw(DimensionMismatch("element matrix requires rectangular integer rows"))
    else
        length(arguments.starts) == 1 && length(arguments.indices) <= 1 ||
            throw(DimensionMismatch("element list accepts at most one index"))
        all(_is_counting_atom, entries) || throw(ArgumentError("invalid element list entries"))
        if isempty(arguments.indices)
            arguments.value_form && arguments.condition.operator === :eq ||
                throw(ArgumentError("unindexed element requires an equality value"))
        end
    end
    arguments.value_form && arguments.condition.operator !== :eq &&
        throw(ArgumentError("element value form requires equality"))
    return nothing
end

function _write_indexed_list!(io, tag, entries, attributes)
    indices = join((" $name=\"$value\"" for (name, value) in attributes if !iszero(value)))
    println(io, "    <$tag$indices>$(_token_list(entries))</$tag>")
    return nothing
end

function _write_connection!(io, semantic, arguments)
    if semantic === :element
        if arguments.matrix
            _write_indexed_list!(io, "matrix", _schedule_value_text.(arguments.entries),
                zip(("startRowIndex", "startColIndex"), arguments.starts))
        else
            _write_indexed_list!(io, "list", arguments.entries, (("startIndex", only(arguments.starts)),))
        end
        isempty(arguments.indices) || _write_child!(io, "index", _token_list(arguments.indices))
        if arguments.value_form
            _write_child!(io, "value", _xml_escape(arguments.condition.target))
            return nothing
        end
    else
        expressions = _expression_text.(arguments.list)
        start = semantic in _ARG_EXTREMA ? arguments.start_index : 0
        _write_indexed_list!(io, "list", expressions, (("startIndex", start),))
    end
    _write_child!(io, "condition", _xml_escape(_schedule_condition_text(arguments.condition)))
    return nothing
end

# The shape and scalar references have already been validated. Comparisons
# need no arithmetic, so keep the original integer precision without boxing.
_checked_integer_entry(value, assignment) =
    _is_xcsp_integer(value) ? value : _assigned_integer(assignment, value)

_extremum_operand(expr::ExpressionReference, assignment) = _assigned_integer(assignment, expr.name)
_extremum_operand(expr, assignment) = _expression_integer(evaluate_expression(expr, assignment))

function _connection_condition(condition, value, assignment)
    if condition.operator in _RELATIONAL_OPERATORS
        return _compare_integer_condition(condition.operator, value,
            _checked_integer_entry(condition.target, assignment))
    end
    return _satisfies_counting_condition(condition, value, assignment)
end

function _satisfies_extremum(semantic, arguments, assignment)
    if semantic === :minimum || semantic === :maximum
        better = semantic === :minimum ? (<) : (>)
        best = _extremum_operand(first(arguments.list), assignment)
        for i in 2:length(arguments.list)
            value = _extremum_operand(arguments.list[i], assignment)
            better(value, best) && (best = value)
        end
        return _connection_condition(arguments.condition, best, assignment)
    end
    values = [_expression_integer(evaluate_expression(expression, assignment)) for expression in arguments.list]
    value = semantic === :minimum_arg ? minimum(values) : maximum(values)
    condition = arguments.condition
    matches = findall(==(value), values)
    selected = arguments.rank === :first ? (first(matches),) :
               arguments.rank === :last ? (last(matches),) : matches
    return any(_satisfies_counting_condition(condition, big(arguments.start_index) + i - 1, assignment)
               for i in selected)
end

# Widen before subtracting opposite machine limits. Other integer types keep
# the arbitrary-precision path, including offsets outside the machine range.
_element_position(value::Int, start::Int) = widen(value) - start
_element_position(value, start) = iszero(start) ? value : big(value) - start

function _satisfies_element(arguments, assignment)
    condition = arguments.condition
    if isempty(arguments.indices)
        values = [_checked_integer_entry(entry, assignment) for entry in arguments.entries]
        return _integer_operand(condition.target, assignment) in values
    end
    index = _element_position(_assigned_integer(assignment, first(arguments.indices)), first(arguments.starts))
    selected = nothing
    # Resolve every entry in order, even on an invalid index. A missing or
    # noninteger reference must still be reported outside the selected cell.
    if arguments.matrix
        column = _element_position(_assigned_integer(assignment, last(arguments.indices)), last(arguments.starts))
        for (i, row) in enumerate(arguments.entries), (j, entry) in enumerate(row)
            value = _checked_integer_entry(entry, assignment)
            i - 1 == index && j - 1 == column && (selected = value)
        end
    else
        for (i, entry) in enumerate(arguments.entries)
            value = _checked_integer_entry(entry, assignment)
            i - 1 == index && (selected = value)
        end
    end
    return selected !== nothing && _connection_condition(condition, selected, assignment)
end

"""Check an integer extremum, argument of an extremum, or element constraint."""
function satisfies_connection(constraint::CoreConstraint, assignment)
    semantic = constraint.semantic
    arguments = constraint.arguments
    semantic in _CONNECTION_CONSTRAINTS && !hasproperty(arguments, :element) &&
        all(name -> name in ("id", "class"), keys(constraint.attributes)) ||
        throw(ArgumentError("expected a typed XCSP3 extremum or element"))
    _validate_connection_arguments(semantic, arguments)
    return semantic === :element ? _satisfies_element(arguments, assignment) :
           _satisfies_extremum(semantic, arguments, assignment)
end

@testitem "XCSP3-core constructs integer extrema and element declarations" tags=[:constraints, :core] begin
    using XCSP3: IntegerVariable

    equality(target) = (; operator=:eq, target)
    function element(id, entries, indices, target; matrix=false, value_form=false)
        starts = matrix ? (0, 0) : (0,)
        return CoreConstraint(id, :element,
            (; entries, indices, starts, condition=equality(target), matrix, value_form))
    end
    function extremum(id, semantic, names, target)
        return CoreConstraint(id, semantic, (list=parse_expression.(names), condition=equality(target)))
    end
    list = ["x", "y"]
    table = [("x", "y"), ("y", "x")]
    literals = [(1, 3), (3, 1)]
    wide = big(typemax(Int)) + 7
    variables = [IntegerVariable(name, [0, 1, 2, 3, 4, wide]) for name in ("x", "y", "t", "i", "j")]
    assignment = Dict("x" => 1, "y" => 3, "t" => 3, "i" => 0, "j" => 1)
    cases = (
        (extremum("maximum_list", :maximum, list, "t"), "<list>x y</list>", 3),
        (extremum("maximum_view", :maximum, ["add(x,3)", "y"], "t"), "<list>add(x,3) y</list>", 4),
        (extremum("minimum_view", :minimum, ["add(x,3)", "y"], "t"), "<list>add(x,3) y</list>", 3),
        (element("member", list, String[], "t"; value_form=true), "<value>t</value>", 3),
        (element("indexed_variables", list, ["i"], "t"), "<condition>(eq,t)</condition>", 1),
        (element("indexed_values", [wide, 3], ["i"], "t"), "<list>$wide 3</list>", wide),
        (element("legacy_value", list, ["i"], "t"; value_form=true), "<value>t</value>", 1),
        (element("integer_matrix", table, ["i", "j"], "t"; matrix=true),
            "<matrix>(x,y) (y,x)</matrix>", 3),
        (element("matrix_values", literals, ["i", "j"], "t"; matrix=true),
            "<matrix>(1,3) (3,1)</matrix>", 3),
        (element("legacy_matrix", table, ["i", "j"], "t"; matrix=true, value_form=true),
            "<value>t</value>", 3),
    )
    for (constraint, fragment, value) in cases
        @test validate_core_constraint(constraint)
        source = Instance(; type="CSP", variables, constraints=[constraint])
        xml = write_instance(source)
        @test occursin(fragment, xml)
        for replay in (parse_instance(xml), parse_instance_json(write_instance_json(source)))
            rule = only(replay.constraints)
            @test rule == constraint
            @test satisfies_connection(rule, merge(assignment, Dict("t" => value)))
            @test !satisfies_connection(rule, merge(assignment, Dict("t" => 2)))
        end
    end
end

@testitem "XCSP3 integer extrema and element" tags=[:constraints, :element, :extrema, :core] begin
    using XCSP3

    decode(body) = only(parse_core_constraints("<constraints>$body</constraints>"))
    limit = big(typemax(Int)) + 1
    constraints = [
        decode("<minimum><list>abs(x) y z</list><condition>(eq,t)</condition></minimum>"),
        decode("<maximum><list>abs(x) y z</list><condition>(in,1..3)</condition></maximum>"),
        decode("<maximumArg rank=\"first\"><list startIndex=\"-2\">x y z</list><condition>(eq,i)</condition></maximumArg>"),
        decode("<minimumArg rank=\"last\"><list startIndex=\"-2\">x y z</list><condition>(eq,i)</condition></minimumArg>"),
        decode("<minimumArg><list startIndex=\"-2\">x y z</list><condition>(eq,i)</condition></minimumArg>"),
        decode("<element><list>x y z</list><value>t</value></element>"),
        decode("<element><list startIndex=\"-2\">x y z</list><index>i</index><condition>(ne,t)</condition></element>"),
        decode("<element><list>6 $limit</list><index>j</index><value>v</value></element>"),
        decode("<element><matrix startRowIndex=\"-2\" startColIndex=\"5\">(8,7)($limit,9)</matrix><index>i j</index><condition>(eq,v)</condition></element>"),
    ]
    for constraint in constraints
        @test validate_core_constraint(constraint)
        @test only(parse_core_constraints(write_core_constraints([constraint]))) == constraint
    end
    legacy_matrix = decode("<element><matrix>(x,y)(z,t)</matrix><index>i j</index><value>v</value></element>")
    @test validate_core_constraint(legacy_matrix)
    @test legacy_matrix.arguments.value_form
    @test only(parse_core_constraints(write_core_constraints([legacy_matrix]))) == legacy_matrix
    @test satisfies_connection(legacy_matrix, Dict("x"=>8,"y"=>7,"z"=>limit,"t"=>9,"i"=>1,"j"=>0,"v"=>limit))
    for tag in ("minimumArg", "maximumArg"), (rank, accepted) in (
        ("first", (0,)), ("last", (2,)), ("any", (0,2)),
    )
        constraint = decode("<$tag rank=\"$rank\"><list>x y x</list><condition>(eq,i)</condition></$tag>")
        middle = tag == "minimumArg" ? 2 : 0
        @test parse_core_constraints(write_core_constraints([constraint])) == [constraint]
        for i in 0:2
            @test satisfies_connection(constraint, Dict("x"=>1,"y"=>middle,"i"=>i)) == (i in accepted)
        end
    end
    authored = CoreConstraint("lower", :minimum,
        (list = parse_expression.(["x","y"]), condition = (operator = :eq, target = -1)))
    @test only(parse_core_constraints(write_core_constraints([authored]))) == authored
    @test satisfies_connection(authored, Dict("x"=>-1,"y"=>0))
    indexed = decode("<element><list>x y</list><index>i</index><condition>(eq,t)</condition></element>")
    @test satisfies_connection(indexed, Dict("x"=>4,"y"=>5,"i"=>0,"t"=>4))
    @test !satisfies_connection(indexed, Dict("x"=>4,"y"=>5,"i"=>1,"t"=>4))
    for (x,y,z,i) in Iterators.product(-1:2,-1:2,-1:2,-3:1)
        assignment = Dict("x"=>x,"y"=>y,"z"=>z,"i"=>i,"j"=>1,"t"=>1)
        values = [x,y,z]
        expected = (
            min(abs(x),y,z) == 1,
            max(abs(x),y,z) in 1:3,
            findfirst(==(maximum(values)), values) - 3 == i,
            findlast(==(minimum(values)), values) - 3 == i,
            any(k - 3 == i && values[k] == minimum(values) for k in eachindex(values)),
            1 in values,
            -2 <= i <= 0 && values[i+3] != 1,
        )
        @test Tuple(satisfies_connection(constraint, assignment) for constraint in constraints[1:7]) == expected
    end
    @test satisfies_connection(constraints[8], Dict("j"=>1,"v"=>limit))
    @test !satisfies_connection(constraints[8], Dict("j"=>2,"v"=>limit))
    @test satisfies_connection(constraints[9], Dict("i"=>-1,"j"=>5,"v"=>limit))
    @test !satisfies_connection(constraints[9], Dict("i"=>-1,"j"=>6,"v"=>limit))
    @test !satisfies_connection(constraints[9], Dict("i"=>-3,"j"=>5,"v"=>limit))
    @test_throws DimensionMismatch decode(
        "<element><matrix>(1,2)(3,4,5)</matrix><index>i j</index><condition>(eq,t)</condition></element>")
    @test_throws ArgumentError decode(
        "<maximumArg rank=\"second\"><list>x y</list><condition>(eq,i)</condition></maximumArg>")

    instance = parse_instance("""
    <instance format="XCSP3" type="COP">
      <variables>
        <array id="x" size="[2][3]">0..2</array><var id="i">0..1</var><var id="j">0..1</var>
      </variables>
      <constraints>
        <element><matrix>x[][1..2]</matrix><index>i j</index><condition>(eq,2)</condition></element>
        <maximum><list>x[0][1..2]</list><condition>(eq,2)</condition></maximum>
      </constraints>
      <objectives><minimize>add(i,j)</minimize></objectives>
    </instance>
    """)
    scope = ["x[0][1]","x[0][2]","x[1][1]","x[1][2]","i","j"]
    result = IntegerSolution(:optimum, scope, [2,1,0,0,0,0]; cost=0)
    @test instance.constraints[1].arguments.entries == [("x[0][1]","x[0][2]"),("x[1][1]","x[1][2]")]
    @test verify_solution(instance, result; optimality_budget=324, time_limit_sec=60).optimality === :proven
    @test !verify_solution(instance, IntegerSolution(:solution, scope, [2,1,0,0,0,1]; cost=1)).feasible
end

@testitem "Element validates unselected cells and widens indices" tags=[:element, :core] begin
    huge = big(1) << 100
    entries = [("a", 0), (1, "b")]
    function element(starts)
        CoreConstraint(nothing, :element, (; entries, starts, indices = ["i", "j"],
            condition = (operator = :eq, target = huge), matrix = true, value_form = true))
    end
    for start in (typemin(Int), huge)
        c = element((start, start))
        x = Dict{String,Any}("a"=>huge, "b"=>0, "i"=>start, "j"=>start)
        @test satisfies_connection(c, x)
        x["b"] = 0.5
        @test_throws ArgumentError satisfies_connection(c, x)
        x["i"] = typemax(Int)
        delete!(x, "b")
        @test_throws KeyError satisfies_connection(c, x)
        x["b"] = -huge
        @test !satisfies_connection(c, x)
    end
end
