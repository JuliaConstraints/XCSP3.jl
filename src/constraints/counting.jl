const _DISPERSION_CONSTRAINTS = (:balance, :spread, :deviation)
const _COUNTING_CONSTRAINTS = (:count, :nvalues, :cardinality, _DISPERSION_CONSTRAINTS...)
const _RELATIONAL_OPERATORS = (:eq, :ne, :lt, :le, :gt, :ge)

_counting_tokens(text, arrays) =
    String[reference for token in _top_level_tokens(text)
           for reference in _expand_compact_reference(token, arrays)]

function _counting_atom(text)
    _is_scalar_reference(text) && return String(text)
    return _parse_integer_literal(text)
end

function _counting_interval(text)
    bounds = match(r"\A([+-]?[0-9]+)\.\.([+-]?[0-9]+)\z", text)
    isnothing(bounds) && return nothing
    return (_parse_integer_literal(bounds.captures[1]::AbstractString),
            _parse_integer_literal(bounds.captures[2]::AbstractString))
end

function _cardinality_occurrence(text)
    interval = _counting_interval(text)
    return isnothing(interval) ? _counting_atom(text) : interval
end

function _counting_condition(text)
    parts = match(r"\A\(\s*(eq|ne|lt|le|gt|ge|in|notin)\s*,\s*(.*)\)\z"s, strip(text))
    isnothing(parts) && throw(ArgumentError("invalid XCSP3 counting condition"))
    operator = Symbol(parts.captures[1]::AbstractString)
    operand = strip(parts.captures[2]::AbstractString)
    target = if operator in _RELATIONAL_OPERATORS
        _counting_atom(operand)
    else
        interval = _counting_interval(operand)
        if isnothing(interval)
            expression = parse_expression(operand)
            expression isa ExpressionCall && expression.operator === :set ||
                throw(ArgumentError("counting membership requires an integer interval or set"))
            expression
        else
            interval
        end
    end
    return (; operator, target)
end

function _open_integer_interval(text)
    bounds = match(r"\A(-infinity|[+-]?[0-9]+)\.\.(\+infinity|[+-]?[0-9]+)\z", text)
    isnothing(bounds) && return nothing
    lower, upper = bounds.captures
    return (lower == "-infinity" ? nothing : something(_tryparse_exact_integer(something(lower))),
        upper == "+infinity" ? nothing : something(_tryparse_exact_integer(something(upper))))
end

function _parse_open_integer_condition(text)
    membership = match(r"\A\(\s*(in|notin)\s*,\s*(.*?)\s*\)\z", text)
    if !isnothing(membership)
        interval = _open_integer_interval(something(membership.captures[2]))
        isnothing(interval) || return (operator = Symbol(something(membership.captures[1])), target = interval)
    end
    return _counting_condition(text)
end

function _valid_open_integer_interval(bounds)
    bounds isa Tuple && length(bounds) == 2 || return false
    lower, upper = bounds
    return (isnothing(lower) || _is_xcsp_integer(lower)) &&
        (isnothing(upper) || _is_xcsp_integer(upper)) &&
        (isnothing(lower) || isnothing(upper) || lower <= upper)
end

_in_open_integer_interval(value, (lower, upper)) =
    (isnothing(lower) || lower <= value) && (isnothing(upper) || value <= upper)

_open_integer_interval_text((lower, upper)) = "$(something(lower, "-infinity"))..$(something(upper, "+infinity"))"

const _LIFTED_COLLECTION_DELIMITERS = (
    list = ("(", ")", r"\([^()]+\)"),
    set = ("{", "}", r"\{[^{}]+\}"),
    mset = ("{{", "}}", r"\{\{[^{}]+\}\}"),
)

function _parse_collection_exceptions(text, kind, parse_value = _parse_integer_literal)
    opening, closing, pattern = getproperty(_LIFTED_COLLECTION_DELIMITERS, kind)
    groups = collect(eachmatch(pattern, text))
    !isempty(groups) && isempty(strip(replace(text, pattern => ""))) ||
        throw(ArgumentError("invalid XCSP3 collection exception syntax"))
    return [parse_value.(strip.(split(chop(group.match;
        head = length(opening), tail = length(closing)), ','))) for group in groups]
end

function _validate_integer_collections(kind, collections, except)
    kind in keys(_LIFTED_COLLECTION_DELIMITERS) || throw(ArgumentError("invalid XCSP3 collection kind"))
    if kind === :set
        length(collections) >= 2 && all(row -> !isempty(row) && all(_is_scalar_reference, row), collections) ||
            throw(ArgumentError("expected two or more nonempty XCSP3 integer sets"))
    else
        _validate_comparison_rows(collections, _is_scalar_reference)
    end
    if !isnothing(except)
        !isempty(except) && all(row -> !isempty(row) && all(_is_xcsp_integer, row), except) ||
            throw(ArgumentError("XCSP3 collection exceptions must contain integers"))
        kind === :set || all(row -> length(row) == length(first(collections)), except) ||
            throw(DimensionMismatch("XCSP3 exception width differs from the input collections"))
    end
    return nothing
end

function _write_integer_collections!(io, kind, collections, except)
    for row in collections
        _write_child!(io, string(kind), _token_list(row))
    end
    if !isnothing(except)
        opening, closing = getproperty(_LIFTED_COLLECTION_DELIMITERS, kind)
        _write_child!(io, "except", join((opening * join(row, ',') * closing for row in except), ' '))
    end
    return nothing
end

function _parse_counting_arguments(node, semantic, arrays, attributes)
    untyped() = (element = _core_element(node),)
    all(name -> name in ("id", "class"), keys(attributes)) || return untyped()
    children = EzXML.elements(node)
    tags = EzXML.nodename.(children)
    if semantic === :nvalues && length(tags) >= 3 && last(tags) == "condition"
        has_exceptions = tags[end - 1] == "except"
        count = length(tags) - 1 - has_exceptions
        group_tag = first(tags)
        if count >= 2 && group_tag in ("list", "set", "mset") && all(==(group_tag), @view tags[1:count])
            isempty(_direct_text(node)) &&
                all(child -> !EzXML.haselement(child) && iszero(EzXML.countattributes(child)), children) ||
                return untyped()
            collections = [_parsed_scalar_list(EzXML.nodecontent(child), arrays) for child in @view children[1:count]]
            any(isnothing, collections) && return untyped()
            kind = Symbol(group_tag)
            excluded = has_exceptions ? EzXML.nodecontent(children[end - 1]) : nothing
            !isnothing(excluded) && occursin(r"[A-Za-z]", excluded) && return untyped()
            except = isnothing(excluded) ? nothing : _parse_collection_exceptions(excluded, kind)
            return (; collections, kind, except, condition = _counting_condition(EzXML.nodecontent(last(children))))
        end
    end
    if semantic === :cardinality && tags == ["matrix", "values", "rowOccurs", "colOccurs"]
        _is_core_argument_shape(node, tags) || return untyped()
        tokens = _tokens(EzXML.nodecontent(children[2]))
        any(_is_language_state, tokens) && return untyped()
        any(token -> occursin(r"[0-9][./][0-9]", token), tokens) && return untyped()
        matrix = _connection_matrix(EzXML.nodecontent(children[1]), arrays)
        values = _parse_integer_literal.(tokens)
        rows = _connection_matrix(EzXML.nodecontent(children[3]), arrays, _cardinality_occurrence)
        columns = _connection_matrix(EzXML.nodecontent(children[4]), arrays, _cardinality_occurrence)
        return (; matrix, values, rows, columns)
    end
    if semantic in _DISPERSION_CONSTRAINTS
        optional = semantic === :balance ? "values" : "total"
        tags in (["list", "condition"], ["list", optional, "condition"]) &&
            _is_core_argument_shape(node, tags) || return untyped()
        list = _parsed_scalar_list(EzXML.nodecontent(first(children)), arrays)
        isnothing(list) && return untyped()
        condition = _counting_condition(EzXML.nodecontent(last(children)))
        supplied = length(children) == 3 ? strip(EzXML.nodecontent(children[2])) : nothing
        if semantic === :balance
            return (; list, condition, values = isnothing(supplied) ? nothing :
                _parse_integer_literal.(_tokens(supplied)))
        end
        return (; list, condition, total = supplied)
    end
    valid_shape = if semantic === :count
        tags == ["list", "values", "condition"]
    elseif semantic === :nvalues
        tags == ["list", "condition"] || tags == ["list", "except", "condition"]
    else
        tags == ["list", "values", "occurs"]
    end
    valid_shape && isempty(_direct_text(node)) || return untyped()
    increasing = false
    for (tag, child) in zip(tags, children)
        EzXML.haselement(child) && return untyped()
        if tag == "list" && semantic in (:nvalues, :cardinality) && haskey(child, "restriction")
            all(in(("id", "restriction")), keys(_attributes(child))) && strip(child["restriction"]) == "increasing" ||
                return untyped()
            increasing = true
        elseif semantic === :cardinality && tag == "values"
            all(==("closed"), keys(_attributes(child))) || return untyped()
        elseif tag == "list"
            all(==("id"), keys(_attributes(child))) || return untyped()
        else
            iszero(EzXML.countattributes(child)) || return untyped()
        end
    end

    text = EzXML.nodecontent(children[1])
    all(call -> haskey(_EXPRESSION_ARITY, Symbol(call.captures[1]::AbstractString)),
        eachmatch(r"([A-Za-z][A-Za-z_0-9]*)\s*\(", text)) || return untyped()
    list = parse_expression.(_counting_tokens(text, arrays))
    if semantic === :count
        source = _counting_tokens(EzXML.nodecontent(children[2]), arrays)
        any(token -> startswith(token, "{") || startswith(token, "set("), source) && return untyped()
        values = _counting_atom.(source)
        return (; list, values, condition = _counting_condition(EzXML.nodecontent(children[3])))
    elseif semantic === :nvalues
        tokens = length(children) == 2 ? nothing : _tokens(EzXML.nodecontent(children[2]))
        !isnothing(tokens) && any(token -> _is_language_state(token) || occursin(r"[0-9][./][0-9]", token), tokens) &&
            return untyped()
        except = isnothing(tokens) ? nothing : _parse_integer_literal.(tokens)
        arguments = (; list, except, condition = _counting_condition(EzXML.nodecontent(last(children))))
        return increasing ? merge(arguments, (; increasing)) : arguments
    end
    values_node = children[2]
    values = _counting_atom.(_counting_tokens(EzXML.nodecontent(values_node), arrays))
    closed = haskey(values_node, "closed") ? parse(Bool, values_node["closed"]) : false
    occurs = map(_cardinality_occurrence,
        _expanded_tokens(EzXML.nodecontent(children[3]), arrays; limit=length(values)))
    arguments = (; list, values, occurs, closed)
    return increasing ? merge(arguments, (; increasing)) : arguments
end

_is_counting_atom(value) = _is_xcsp_integer(value) || _is_scalar_reference(value)
_is_counting_interval(value) = value isa Tuple{Integer,Integer} &&
    all(_is_xcsp_integer, value) && first(value) <= last(value)

function _validate_counting_condition(condition; allow_unbounded = false)
    target = condition.target
    if condition.operator in _RELATIONAL_OPERATORS
        _is_counting_atom(target) || throw(ArgumentError("invalid relational counting operand"))
    elseif condition.operator in (:in, :notin)
        if target isa ExpressionCall && target.operator === :set
            _validate_expression(target)
        elseif !(allow_unbounded ? _valid_open_integer_interval(target) : _is_counting_interval(target))
            throw(ArgumentError("invalid membership counting operand"))
        end
    else
        throw(ArgumentError("unsupported counting operator $(condition.operator)"))
    end
    return nothing
end

function _validate_counting_arguments(semantic, arguments)
    if hasproperty(arguments, :collections)
        semantic === :nvalues && !hasproperty(arguments, :increasing) ||
            throw(ArgumentError("invalid XCSP3 lifted nValues form"))
        _validate_integer_collections(arguments.kind, arguments.collections, arguments.except)
        _validate_counting_condition(arguments.condition)
        return nothing
    end
    if hasproperty(arguments, :increasing)
        semantic in (:nvalues, :cardinality) && arguments.increasing === true &&
            hasproperty(arguments, :list) && all(expression -> expression isa ExpressionReference, arguments.list) ||
            throw(ArgumentError("XCSP3 increasing counting requires a list of scalar variables"))
    end
    semantic === :cardinality && hasproperty(arguments, :matrix) &&
        return _validate_cardinality_matrix(arguments)
    length(arguments.list) >= 2 || throw(ArgumentError("counting scope requires at least two entries"))
    if semantic in _DISPERSION_CONSTRAINTS
        all(_is_scalar_reference, arguments.list) ||
            throw(ArgumentError("dispersion constraints require scalar variable references"))
        if semantic === :balance
            values = arguments.values
            isnothing(values) || (!isempty(values) && all(_is_xcsp_integer, values)) ||
                throw(ArgumentError("balance values must be a nonempty integer list"))
        else
            isnothing(arguments.total) || _is_scalar_reference(arguments.total) ||
                throw(ArgumentError("dispersion total must be a scalar variable reference"))
        end
        _validate_counting_condition(arguments.condition)
        return nothing
    end
    all(expression -> expression isa IntegerExpression, arguments.list) ||
        throw(ArgumentError("counting scope entries must be integer expressions"))
    foreach(_validate_expression, arguments.list)
    if semantic === :nvalues
        isnothing(arguments.except) ||
            (!isempty(arguments.except) && all(_is_xcsp_integer, arguments.except)) ||
            throw(ArgumentError("nValues exceptions must be a nonempty integer list"))
    else
        !isempty(arguments.values) && all(_is_counting_atom, arguments.values) ||
            throw(ArgumentError("counting values must be integers or variable references"))
    end
    if semantic === :cardinality
        all(expression -> expression isa ExpressionReference, arguments.list) ||
            throw(ArgumentError("cardinality requires scalar variable references"))
        arguments.closed isa Bool || throw(ArgumentError("cardinality closed must be Boolean"))
        length(arguments.occurs) == length(arguments.values) ||
            throw(DimensionMismatch("cardinality requires one occurrence for each tracked value"))
        all(value -> _is_counting_atom(value) || _is_counting_interval(value), arguments.occurs) ||
            throw(ArgumentError("invalid cardinality occurrence"))
    else
        _validate_counting_condition(arguments.condition)
    end
    return nothing
end

function _validate_cardinality_matrix(arguments; valid_value = _is_xcsp_integer)
    (; matrix, values, rows, columns) = arguments
    length(matrix) >= 2 && length(first(matrix)) >= 2 ||
        throw(DimensionMismatch("cardinality-matrix requires at least two rows and two columns"))
    width = length(first(matrix))
    all(row -> length(row) == width, matrix) ||
        throw(DimensionMismatch("cardinality-matrix must be rectangular"))
    all(row -> all(_is_scalar_reference, row), matrix) ||
        throw(ArgumentError("cardinality-matrix cells must be scalar variable references"))
    !isempty(values) && all(valid_value, values) ||
        throw(ArgumentError("invalid cardinality-matrix values"))
    length(rows) == length(matrix) && length(columns) == width ||
        throw(DimensionMismatch("cardinality-matrix requires one occurrence vector per row and column"))
    for line in Iterators.flatten((rows, columns))
        length(line) == length(values) ||
            throw(DimensionMismatch("cardinality-matrix requires one occurrence per tracked value"))
        all(value -> _is_counting_atom(value) || _is_counting_interval(value), line) ||
            throw(ArgumentError("invalid cardinality-matrix occurrence"))
    end
    return nothing
end

function _cardinality_matrix_lines(arguments)
    (; matrix, rows, columns) = arguments
    column_scopes = ((row[index] for row in matrix) for index in eachindex(first(matrix)))
    return Iterators.flatten((zip(matrix, rows), zip(column_scopes, columns)))
end

_counting_operand_text(value) = string(value)
_counting_operand_text(interval::Tuple) = _open_integer_interval_text(interval)
_counting_operand_text(expression::ExpressionCall) = _expression_text(expression)

function _write_counting!(io, semantic, arguments)
    if hasproperty(arguments, :collections)
        (; kind, collections, except, condition) = arguments
        _write_integer_collections!(io, kind, collections, except)
        _write_child!(io, "condition", _xml_escape("($(condition.operator),$(_counting_operand_text(condition.target)))"))
        return nothing
    end
    if semantic === :cardinality && hasproperty(arguments, :matrix)
        _write_child!(io, "matrix", _token_list(_schedule_value_text.(arguments.matrix)))
        _write_child!(io, "values", _token_list(arguments.values))
        occurrence_row(row) = "(" * join(_counting_operand_text.(row), ",") * ")"
        _write_child!(io, "rowOccurs", _token_list(occurrence_row.(arguments.rows)))
        _write_child!(io, "colOccurs", _token_list(occurrence_row.(arguments.columns)))
        return nothing
    end
    if semantic in _DISPERSION_CONSTRAINTS
        _write_child!(io, "list", _token_list(arguments.list))
        if semantic === :balance
            isnothing(arguments.values) || _write_child!(io, "values", _token_list(arguments.values))
        else
            isnothing(arguments.total) || _write_child!(io, "total", _xml_escape(arguments.total))
        end
        condition = arguments.condition
        _write_child!(io, "condition", _xml_escape("($(condition.operator),$(_counting_operand_text(condition.target)))"))
        return nothing
    end
    list = _token_list(_expression_text.(arguments.list))
    if get(arguments, :increasing, false)
        println(io, "    <list restriction=\"increasing\">$list</list>")
    else
        _write_child!(io, "list", list)
    end
    if semantic === :cardinality
        closed = arguments.closed ? " closed=\"true\"" : ""
        println(io, "    <values$closed>$(_token_list(arguments.values))</values>")
        _write_child!(io, "occurs", _token_list(_counting_operand_text.(arguments.occurs)))
        return nothing
    end
    if semantic === :count
        _write_child!(io, "values", _token_list(arguments.values))
    elseif !isnothing(arguments.except)
        _write_child!(io, "except", _token_list(arguments.except))
    end
    condition = arguments.condition
    _write_child!(io, "condition", _xml_escape("($(condition.operator),$(_counting_operand_text(condition.target)))"))
    return nothing
end

function _satisfies_dispersion(semantic, arguments, assignment)
    assigned = [big(_assigned_integer(assignment, name)) for name in arguments.list]
    if semantic === :balance
        allowed = arguments.values
        isnothing(allowed) || all(in(allowed), assigned) || return false
        histogram = Dict{BigInt,Int}()
        for value in assigned
            histogram[value] = get(histogram, value, 0) + 1
        end
        lower, upper = extrema(values(histogram))
        return _satisfies_counting_condition(arguments.condition, upper - lower, assignment)
    end
    total = sum(assigned)
    isnothing(arguments.total) || total == _assigned_integer(assignment, arguments.total) || return false
    width = length(assigned)
    statistic = semantic === :spread ?
        width * sum(abs2, assigned) - abs2(total) :
        sum(value -> abs(width * value - total), assigned)
    return _satisfies_counting_condition(arguments.condition, statistic, assignment)
end

function _satisfies_counting_condition(condition, value, assignment)
    operator = condition.operator
    target = condition.target
    if operator in (:in, :notin)
        contains = target isa Tuple ? _in_open_integer_interval(value, target) :
                   value in _eval_expression(target, assignment)
        return operator === :in ? contains : !contains
    end
    if _is_xcsp_integer(target) || _is_scalar_reference(target)
        return _compare_integer_condition(operator, value, _count_atom_value(target, assignment))
    end
    throw(ArgumentError("expected an integer or scalar variable reference"))
end

# Counts never exceed the number of variables. Keep compact integer keys in
# reusable task-local storage, falling back to exact evaluation for wider keys,
# expressions, or re-entry through a custom assignment.
mutable struct _CountingScratch
    counts::Dict{Int,Int}
    tracked::Set{Int}
    busy::Bool
end
const _counting_scratch = Base.OncePerTask{_CountingScratch}() do
    _CountingScratch(Dict{Int,Int}(), Set{Int}(), false)
end

_as_machine_integer(x::Int) = x
_as_machine_integer(x::Integer) = typemin(Int) <= x <= typemax(Int) ? Int(x) : nothing
_count_atom_value(x::Integer, assignment) = x
_count_atom_value(x, assignment) = _assigned_integer(assignment, x)

function _reference_count!(scratch, semantic, args, assignment)
    counts = empty!(scratch.counts)
    previous = typemin(Int)
    ordered = true
    for expression in args.list
        key = _as_machine_integer(_assigned_integer(assignment, expression.name))
        isnothing(key) && return nothing
        if get(args, :increasing, false)
            ordered &= previous <= key
            previous = key
        end
        counts[key] = get(counts, key, 0) + 1
    end
    ordered || return false
    if semantic === :nvalues
        if !isnothing(args.except)
            for value in args.except
                # A wider key cannot appear in the native histogram.
                key = _as_machine_integer(value)
                isnothing(key) || delete!(counts, key)
            end
        end
        return _satisfies_counting_condition(args.condition, length(counts), assignment)
    end
    if semantic === :count
        total = 0
        for atom in args.values
            key = _as_machine_integer(_count_atom_value(atom, assignment))
            # Removing the entry counts a repeated tracked value only once.
            isnothing(key) || (total += pop!(counts, key, 0))
        end
        return _satisfies_counting_condition(args.condition, total, assignment)
    end

    distinct = all(_is_scalar_reference, args.values) && all(_is_scalar_reference, args.occurs)
    tracked = empty!(scratch.tracked)
    valid = true
    for (atom, bound) in zip(args.values, args.occurs)
        key = _as_machine_integer(_count_atom_value(atom, assignment))
        isnothing(key) && return nothing
        if distinct || args.closed
            distinct && key in tracked && (valid = false)
            push!(tracked, key)
        end
        observed = get(counts, key, 0)
        # Resolve all variable bounds even after an earlier mismatch.
        valid &= bound isa Tuple ? first(bound) <= observed <= last(bound) :
                 observed == _count_atom_value(bound, assignment)
    end
    return valid && (!args.closed || all(in(tracked), keys(counts)))
end

function _try_reference_count(semantic, args, assignment)
    scratch = _counting_scratch()
    scratch.busy && return nothing
    scratch.busy = true
    try
        return _reference_count!(scratch, semantic, args, assignment)
    finally
        scratch.busy = false
    end
end

function _satisfies_cardinality(arguments, assigned, assignment)
    tracked = [_integer_operand(value, assignment) for value in arguments.values]
    occurrences = [
        occurrence isa Tuple ? occurrence : _integer_operand(occurrence, assignment)
        for occurrence in arguments.occurs
    ]
    if all(_is_scalar_reference, arguments.values) && all(_is_scalar_reference, arguments.occurs)
        allunique(tracked) || return false
    end
    return _matches_cardinality(assigned, tracked, occurrences, arguments.closed)
end

function _matches_cardinality(assigned, tracked, occurrences, closed)
    histogram = Dict{eltype(tracked),Int}()
    for value in assigned
        histogram[value] = get(histogram, value, 0) + 1
    end
    for (value, occurrence) in zip(tracked, occurrences)
        count = get(histogram, value, 0)
        matches = occurrence isa Tuple ? first(occurrence) <= count <= last(occurrence) :
                  count == occurrence
        matches || return false
    end
    return !closed || all(in(Set(tracked)), keys(histogram))
end

function _cardinality_violation(arguments, assignment, by_value)
    histogram = Dict{DomainInteger,Int}()
    for expression in arguments.list
        value = _assigned_integer(assignment, expression.name)
        histogram[value] = get(histogram, value, 0) + 1
    end
    tracked = [_integer_operand(value, assignment) for value in arguments.values]
    if all(_is_scalar_reference, arguments.values) && all(_is_scalar_reference, arguments.occurs)
        allunique(tracked) || return nothing
    end

    # For var, every bound on a repeated value must hold after the same changes.
    limits = Dict{DomainInteger,Tuple{DomainInteger,DomainInteger}}()
    overflow = big(0)
    underflow = big(0)
    width = length(arguments.list)
    for (value, occurrence) in zip(tracked, arguments.occurs)
        lower, upper = if occurrence isa Tuple
            occurrence
        else
            count = _integer_operand(occurrence, assignment)
            (count, count)
        end
        if by_value
            observed = get(histogram, value, 0)
            overflow += max(big(observed) - upper, 0)
            underflow += max(big(lower) - observed, 0)
        else
            previous_lower, previous_upper = get(limits, value, (0, width))
            limits[value] = (max(lower, previous_lower), min(upper, previous_upper))
        end
    end
    allowed = Set(tracked)
    outside = arguments.closed ? sum(count for (value, count) in histogram if value ∉ allowed; init = 0) : 0
    by_value && return overflow + underflow + outside

    lower_total = big(0)
    upper_total = big(0)
    for (value, (lower, upper)) in limits
        lower <= upper || return nothing
        lower_total += lower
        upper_total += upper
        observed = get(histogram, value, 0)
        overflow += max(big(observed) - upper, 0)
        underflow += max(big(lower) - observed, 0)
    end
    lower_total <= width && (!arguments.closed || width <= upper_total) || return nothing
    # A replacement can remove one excess entry and fill one deficit at once.
    return max(overflow + outside, underflow)
end

function _integer_collection_key(kind, values)
    kind === :set && return Tuple(sort!(unique(values)))
    kind === :mset && return Tuple(sort!(values))
    return Tuple(values)
end

function _observed_integer_collections(kind, collections, except, assignment)
    excluded = isnothing(except) ? () : Set(_integer_collection_key(kind, collect(row)) for row in except)
    observed = Tuple[]
    for row in collections
        key = _integer_collection_key(kind, [_assigned_integer(assignment, name) for name in row])
        key in excluded || push!(observed, key)
    end
    return observed
end

"""
    satisfies_counting(constraint, assignment)

Check an integer `count`, `nValues` or `cardinality` constraint. Count and
nValues accept integer expressions as views over the counted variables.
Lifted nValues counts distinct tuples, sets, or multisets of integer values.
"""
function satisfies_counting(constraint::CoreConstraint, assignment)
    semantic = constraint.semantic
    arguments = constraint.arguments
    semantic in _COUNTING_CONSTRAINTS && !hasproperty(arguments, :element) &&
        all(name -> name in ("id", "class"), keys(constraint.attributes)) ||
        throw(ArgumentError("expected a typed integer counting constraint"))
    _validate_counting_arguments(semantic, arguments)
    semantic in _DISPERSION_CONSTRAINTS && return _satisfies_dispersion(semantic, arguments, assignment)
    if hasproperty(arguments, :collections)
        (; kind, collections, except, condition) = arguments
        observed = _observed_integer_collections(kind, collections, except, assignment)
        return _satisfies_counting_condition(condition, length(Set(observed)), assignment)
    end
    if semantic === :cardinality && hasproperty(arguments, :matrix)
        valid = true
        for (scope, occurs) in _cardinality_matrix_lines(arguments)
            assigned = [_assigned_integer(assignment, name) for name in scope]
            valid &= _satisfies_cardinality((; arguments.values, occurs, closed=false), assigned, assignment)
        end
        return valid
    end
    if arguments.list isa AbstractVector{<:ExpressionReference}
        result = _try_reference_count(semantic, arguments, assignment)
        isnothing(result) || return result
    end
    assigned = [_expression_integer(evaluate_expression(expression, assignment))
                for expression in arguments.list]
    get(arguments, :increasing, false) && !issorted(assigned) && return false
    semantic === :cardinality && return _satisfies_cardinality(arguments, assigned, assignment)
    total = if semantic === :count
        tracked = Set(_integer_operand(value, assignment) for value in arguments.values)
        count(in(tracked), assigned)
    else
        excluded = isnothing(arguments.except) ? () : arguments.except
        length(Set(value for value in assigned if !(value in excluded)))
    end
    return _satisfies_counting_condition(arguments.condition, total, assignment)
end

@testitem "XCSP3 lifted nValues preserves collection identities and exceptions" tags=[:full, :counting, :lifted_nvalues] begin
    fixture(body) = only(parse_core_constraints("<constraints><nValues>$body</nValues></constraints>"))
    data = Dict("a" => 0, "b" => 1, "c" => 1, "d" => 0, "e" => 0, "z" => 2)
    tuple_xml = "<list>a b</list><list>c d</list>"
    set_xml = "<set>a b</set><set>c d e</set>"
    mset_xml = "<mset>a b b</mset><mset>c d d</mset>"
    for (body, excluded, count) in ((tuple_xml, "(1,0)", 2), (set_xml, "{1,0,0}", 1), (mset_xml, "{{0,0,1}}", 2))
        plain = fixture(body * "<condition>(eq,$count)</condition>")
        @test validate_core_constraint(plain)
        @test only(parse_core_constraints(write_core_constraints([plain]))) == plain
        @test satisfies_counting(plain, data)
        restricted = fixture(body * "<except>$excluded</except><condition>(eq,$(count-1))</condition>")
        generated = CoreConstraint("generated", :nvalues, restricted.arguments)
        @test validate_core_constraint(generated)
        @test only(parse_core_constraints(write_core_constraints([generated]))) == generated
        @test satisfies_counting(generated, data)
        @test !satisfies_counting(fixture(body * "<except>$excluded</except><condition>(eq,$count)</condition>"), data)
    end
    @test satisfies_counting(fixture(tuple_xml * "<condition>(eq,z)</condition>"), data)
    @test_throws ArgumentError fixture(tuple_xml * "<except>{0,1}</except><condition>(eq,1)</condition>")
    @test_throws DimensionMismatch fixture(mset_xml * "<except>{{0,1}}</except><condition>(eq,1)</condition>")
    @test_throws DimensionMismatch fixture("<list>a b</list><list>c d e</list><condition>(eq,1)</condition>")
end

@testitem "XCSP3 cardinality-matrix counts rows and columns" tags=[:full, :counting] begin
    using XCSP3

    xml = """
    <constraints><cardinality id="totals">
      <matrix>(a,b,c)(d,e,f)</matrix><values>0 1</values>
      <rowOccurs>(1..2,r)(1,1..2)</rowOccurs>
      <colOccurs>(1,1)(1,1)(1,1)</colOccurs>
    </cardinality></constraints>
    """
    constraint = only(parse_core_constraints(xml))
    @test validate_core_constraint(constraint)
    @test only(parse_core_constraints(write_core_constraints([constraint]))) == constraint
    for (a,b,c,d,e,f,r) in Iterators.product(0:1,0:1,0:1,0:1,0:1,0:1,0:3)
        assignment = Dict(zip(("a","b","c","d","e","f","r"), (a,b,c,d,e,f,r)))
        rows_match = 1 <= 3-a-b-c <= 2 && a+b+c == r && d+e+f == 2
        cols_match = a+d == b+e == c+f == 1
        @test satisfies_counting(constraint, assignment) == (rows_match && cols_match)
    end
    @test_throws DimensionMismatch parse_core_constraints(
        replace(xml, "(1,1)(1,1)(1,1)" => "(1,1)(1,1)"))
end

@testitem "XCSP3 exact dispersion and observed frequencies" tags=[:full, :counting] begin
    using XCSP3
    decode(tag, operand, condition) = only(parse_core_constraints(
        "<constraints><$tag><list>a b c</list>$operand<condition>$condition</condition></$tag></constraints>"))
    origin = big(typemax(Int)) + 1
    assignment = Dict("a" => origin, "b" => origin, "c" => origin + 1, "s" => 3origin+1)
    for (tag, operand, condition) in (("balance", "", "(eq,1)"),
            ("balance", "<values>$origin $(origin+1) $(origin+2)</values>", "(eq,1)"),
            ("spread", "", "(eq,2)"), ("spread", "<total>s</total>", "(in,2..2)"),
            ("deviation", "", "(eq,4)"), ("deviation", "<total>s</total>", "(in,set(4))"))
        constraint = decode(tag, operand, condition)
        @test validate_core_constraint(constraint)
        @test only(parse_core_constraints(write_core_constraints([constraint]))) == constraint
        @test satisfies_counting(constraint, assignment)
    end
    @test !satisfies_counting(decode("balance", "<values>$origin</values>", "(eq,1)"), assignment)
    @test !satisfies_counting(decode("spread", "<total>s</total>", "(eq,2)"),
        merge(assignment, Dict("s" => 3origin)))
    @test !satisfies_counting(decode("deviation", "", "(eq,3)"), assignment)
    @test_throws ArgumentError decode("spread", "<total>1</total>", "(eq,0)")
end

@testitem "XCSP3-core constructs integer counting declarations" tags=[:constraints, :counting, :core] begin
    using XCSP3: IntegerVariable

    names = ["x", "y", "z"]
    scope = parse_expression.(names)
    condition(target) = (; operator=:eq, target)
    count_rule(id, list, values, target) =
        CoreConstraint(id, :count, (; list, values, condition=condition(target)))
    nvalues(id, list, except, target) =
        CoreConstraint(id, :nvalues, (; list, except, condition=condition(target)))
    cardinality(id, values, occurs; closed=false) =
        CoreConstraint(id, :cardinality, (; list=scope, values, occurs, closed))
    data(values; v=1, w=2, k=1, j=1) =
        merge(Dict(zip(names, values)), Dict("v" => v, "w" => w, "k" => k, "j" => j))
    cases = (
        (count_rule("count_values", scope, ["v", "w"], 2), "<values>v w</values>",
            data((1, 2, 3)), data((1, 2, 3); w=0)),
        (count_rule("count_views", parse_expression.(["add(x,1)", "y", "z"]), [1], 2),
            "<list>add(x,1) y z</list>", data((0, 1, 2)), data((1, 1, 2))),
        (nvalues("distinct", scope, nothing, 2), "<condition>(eq,2)</condition>",
            data((1, 1, 2)), data((1, 2, 3))),
        (nvalues("except", scope, [0], 1), "<except>0</except>",
            data((0, 1, 1)), data((0, 1, 2))),
        (nvalues("distinct_views", parse_expression.(["abs(x)", "y", "z"]), nothing, 1),
            "<list>abs(x) y z</list>", data((-1, 1, 1)), data((-2, 1, 1))),
        (cardinality("open", [1, 2], [1, 1]), "<values>1 2</values>",
            data((1, 2, 3)), data((1, 1, 3))),
        (cardinality("closed", [1, 2], [1, 2]; closed=true), "<values closed=\"true\">1 2</values>",
            data((1, 2, 2)), data((1, 2, 3))),
        (cardinality("interval", [1, 2], [(1, 2), (0, 1)]), "<occurs>1..2 0..1</occurs>",
            data((1, 1, 3)), data((1, 1, 1))),
        (cardinality("variable_occurrences", [1, 2], ["k", "j"]), "<occurs>k j</occurs>",
            data((1, 2, 3)), data((1, 2, 3); k=2)),
        (cardinality("distribute", ["v", "w"], ["k", "j"]), "<values>v w</values>",
            data((1, 2, 3)), data((1, 2, 3); w=1)),
    )
    variables = [IntegerVariable(name, [-2, -1, 0, 1, 2, 3]) for name in (names..., "v", "w", "k", "j")]
    for (constraint, fragment, feasible, infeasible) in cases
        @test validate_core_constraint(constraint)
        source = Instance(; type="CSP", variables, constraints=[constraint])
        xml = write_instance(source)
        @test occursin(fragment, xml)
        for replay in (parse_instance(xml), parse_instance_json(write_instance_json(source)))
            rule = only(replay.constraints)
            @test rule == constraint
            @test satisfies_counting(rule, feasible)
            @test !satisfies_counting(rule, infeasible)
        end
    end
end

@testitem "XCSP3 integer counting families" tags=[:constraints, :counting, :core] begin
    using XCSP3

    decode(body) = only(parse_core_constraints("<constraints>$body</constraints>"))
    limit = big(typemax(Int)) + 2
    forms = (
        ("""<count><list>x y z</list><values>1 $limit</values><condition>(eq,k)</condition></count>""", :count),
        ("""<count><list>add(x,1) y z</list><values>v w</values><condition>(in,2..3)</condition></count>""", :count),
        ("""<nValues><list>x y z</list><condition>(le,k)</condition></nValues>""", :nvalues),
        ("""<nValues><list>abs(x) y z</list><except>0</except><condition>(notin,set(0,2))</condition></nValues>""", :nvalues),
        ("""<cardinality><list>x y z</list><values>1 2</values><occurs>1 1</occurs></cardinality>""", :cardinality),
        ("""<cardinality><list>x y z</list><values closed="true">1 2</values><occurs>1..2 1..2</occurs></cardinality>""", :cardinality),
        ("""<cardinality><list>x y z</list><values>v w</values><occurs>k j</occurs></cardinality>""", :cardinality),
    )
    constraints = [decode(body) for (body, _) in forms]
    for (constraint, (_, semantic)) in zip(constraints, forms)
        @test semantic_id(constraint) === semantic
        @test validate_core_constraint(constraint)
        @test only(parse_core_constraints(write_core_constraints([constraint]))) == constraint
    end
    authored = CoreConstraint(nothing, :count, (list = parse_expression.(["x","y","z"]),
        values = [1,limit], condition = (operator = :eq, target = "k")))
    @test authored == first(constraints)

    for (x,y,z) in Iterators.product((-1,0,1,2), 0:2, (0,1,2,limit))
        assignment = Dict("x"=>x, "y"=>y, "z"=>z, "v"=>1, "w"=>2, "k"=>2, "j"=>1)
        observed = (x,y,z)
        ones = sum(value == 1 for value in observed)
        twos = sum(value == 2 for value in observed)
        expected = (
            count(value -> value == 1 || value == limit, observed) == 2,
            count(value -> value in (1,2), (x+1,y,z)) in 2:3,
            length(Set(observed)) <= 2,
            !(length(Set(value for value in (abs(x),y,z) if value != 0)) in (0,2)),
            ones == twos == 1,
            1 <= ones <= 2 && 1 <= twos <= 2 && ones + twos == 3,
            ones == 2 && twos == 1,
        )
        @test Tuple(satisfies_counting(constraint, assignment) for constraint in constraints) == expected
    end

    equal_tracked = Dict("x"=>1,"y"=>1,"z"=>2,"v"=>1,"w"=>1,"k"=>2,"j"=>2)
    @test !satisfies_counting(last(constraints), equal_tracked)
    @test_throws DimensionMismatch decode("<cardinality><list>x y</list><values>1 2</values><occurs>1</occurs></cardinality>")
    @test_throws ArgumentError decode("<cardinality><list>x y</list><values>1</values><occurs>2..0</occurs></cardinality>")
    @test_throws ArgumentError decode("<count><list>x y</list><values>1</values><condition>(in,1)</condition></count>")
    @test_throws ArgumentError decode("<nValues><list>x</list><condition>(eq,0)</condition></nValues>")
    reified = decode(replace(first(forms)[1], "<count>" => "<count reifiedBy=\"b\">"))
    @test reified.attributes["reifiedBy"] == "b"
    @test hasproperty(reified.arguments, :list)
    @test_throws ArgumentError satisfies_counting(reified, equal_tracked)

    instance = parse_instance("""
    <instance format="XCSP3" type="COP">
      <variables><array id="x" size="[3]">0..2</array><var id="k">1..2</var></variables>
      <constraints>
        <count><list>x[]</list><values>1</values><condition>(eq,k)</condition></count>
        <nValues><list>x[]</list><except>0</except><condition>(eq,1)</condition></nValues>
        <cardinality><list>x[]</list><values closed="true">0 1</values><occurs>1..2 k</occurs></cardinality>
      </constraints>
      <objectives><minimize>k</minimize></objectives>
    </instance>
    """)
    optimal = IntegerSolution(:optimum, ["x[0]","x[1]","x[2]","k"], [1,0,0,1]; cost = 1)
    # Keep the exact assignment budget independent of cold compilation time.
    report = verify_solution(instance, optimal; optimality_budget = 54, time_limit_sec = 60.0)
    @test report.feasible
    @test report.cost_matches
    @test report.optimality === :proven
    wrong = IntegerSolution(:solution, ["x[0]","x[1]","x[2]","k"], [1,0,2,1]; cost = 1)
    @test !verify_solution(instance, wrong).feasible
end

@testitem "Counting resets task-local histograms and handles wide keys" tags=[:constraints, :counting, :core] begin
    list = XCSP3.ExpressionReference.(["x", "y", "z"])
    rule(semantic, args) = CoreConstraint(nothing, semantic, merge((; list), args))
    condition = (operator=:eq, target=2)
    repeated = rule(:count, (; values=[1, 1, 3], condition))
    excluded = rule(:nvalues, (; except=[0, 0], condition))
    closed = rule(:cardinality, (; values=[1, 1, 2], occurs=[(1, 2), (2, 2), (1, 1)], closed=true))
    increasing = rule(:nvalues, (; except=nothing, condition, increasing=true))
    first = Dict("x"=>1, "y"=>1, "z"=>2)
    second = Dict("x"=>3, "y"=>0, "z"=>1)
    for (constraint, expected) in ((repeated, (true, true)), (excluded, (true, true)),
            (closed, (true, false)), (increasing, (true, false)))
        @test_throws KeyError satisfies_counting(constraint, Dict("x"=>1))
        @test satisfies_counting(constraint, first) == expected[1]
        @test satisfies_counting(constraint, second) == expected[2]
        @test satisfies_counting(constraint, first) == expected[1]
    end
    wide = big(2)^145
    wide_rule = rule(:count, (; values=[wide, wide], condition))
    @test satisfies_counting(wide_rule, Dict("x"=>wide, "y"=>wide, "z"=>1))
    @test !satisfies_counting(wide_rule, first)
    missing = rule(:cardinality, (; values=[1, 2], occurs=["x", "absent"], closed=false))
    @test_throws KeyError satisfies_counting(missing, first)
    tasks = map(1:10) do i
        Threads.@spawn all(_ -> satisfies_counting(closed, isodd(i) ? first : second) == isodd(i), 1:32)
    end
    @test all(fetch, tasks)
end
