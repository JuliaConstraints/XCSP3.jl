const _COMPARISON_CONSTRAINTS = (:all_different, :all_equal, :all_distant, :all_incomparable, :ordered, :lex)
const _ORDER_OPERATORS = (:lt, :le, :gt, :ge)
const _ORDER_CASES = (increasing = :le, strictlyIncreasing = :lt,
    decreasing = :ge, strictlyDecreasing = :gt)
const _INCLUSION_OPERATORS = (:subset, :subseq, :supseq, :supset)
const _DISTINCT_RESTRICTIONS = (:symmetric, :symmetric_irreflexive, :convex)

function _comparison_scalar_list(text, arrays)
    references = split(text)
    all(_is_scalar_reference, references) && return (; list = String.(references))

    tokens = _counting_tokens(replace(text, r"([A-Za-z][A-Za-z_0-9]*)\s+\(" => s"\1("), arrays)
    all(_is_scalar_reference, tokens) && return (; list = tokens)
    for token in tokens
        _is_scalar_reference(token) && continue
        calls = eachmatch(r"([A-Za-z][A-Za-z_0-9]*)\s*\(", token)
        isempty(calls) && return nothing
        all(call -> haskey(_EXPRESSION_ARITY, Symbol(call.captures[1]::AbstractString)), calls) ||
            return nothing
    end
    expressions = parse_expression.(tokens)
    return (; list = _expression_text.(expressions), expressions)
end

function _parse_comparison_arguments(node, semantic, arrays)
    untyped() = (element = _core_element(node),)
    children = EzXML.elements(node)
    tags = EzXML.nodename.(children)
    if semantic === :all_different && tags == ["list"] && haskey(only(children), "restriction")
        child = only(children)
        attributes = _attributes(child)
        all(name -> name in ("restriction", "startIndex"), keys(attributes)) &&
            !EzXML.haselement(child) && isempty(_direct_text(node)) || return untyped()
        words = sort!(split(attributes["restriction"]))
        restriction = if words == ["symmetric"]
            :symmetric
        elseif words == ["irreflexive", "symmetric"]
            :symmetric_irreflexive
        elseif words == ["convex"]
            :convex
        else
            return untyped()
        end
        list = _parsed_scalar_list(EzXML.nodecontent(child), arrays)
        isnothing(list) && return untyped()
        return (; list, restriction, start_index = _node_exact_index(child, "startIndex"))
    end
    all(child -> !EzXML.haselement(child) && iszero(EzXML.countattributes(child)), children) ||
        return untyped()
    isempty(children) || isempty(_direct_text(node)) || return untyped()
    if semantic === :ordered && haskey(node, "order") && node["order"] == "ind" &&
            length(tags) >= 3 && last(tags) == "operator" && all(==("list"), @view tags[1:end-1])
        return untyped()
    end

    if semantic === :ordered && haskey(node, "case")
        isempty(tags) || tags == ["list"] || return untyped()
        operator = get(_ORDER_CASES, Symbol(strip(node["case"])), nothing)
        isnothing(operator) && return untyped()
        text = isempty(tags) ? _direct_text(node) : EzXML.nodecontent(only(children))
        list = _parsed_scalar_list(text, arrays)
        isnothing(list) && return untyped()
        return (; list, lengths = nothing, operator)
    end

    if semantic === :all_incomparable
        length(tags) >= 2 && allequal(tags) && first(tags) in ("list", "set", "mset") ||
            return untyped()
        lists = [_parsed_scalar_list(EzXML.nodecontent(child), arrays) for child in children]
        any(isnothing, lists) && return untyped()
        return (; lists, kind=Symbol(first(tags)))
    end

    if semantic === :all_distant
        if !haskey(node, "case") && tags == ["list", "condition"]
            list = _parsed_scalar_list(EzXML.nodecontent(first(children)), arrays)
            isnothing(list) && return untyped()
            return (; list, condition = _counting_condition(EzXML.nodecontent(last(children))))
        end
        isempty(tags) && return untyped()
        group_tag = first(tags)
        group_tag in ("list", "set", "mset") || return untyped()
        if haskey(node, "case")
            group_tag == "set" || return untyped()
            case = strip(node["case"])
            case in ("disjoint", "overlapping") || return untyped()
            condition = (operator = case == "disjoint" ? :gt : :eq, target = 0)
            count = length(tags)
        else
            last(tags) == "condition" || return untyped()
            condition = _counting_condition(EzXML.nodecontent(last(children)))
            count = length(tags) - 1
        end
        count >= 2 && all(==(group_tag), @view tags[1:count]) || return untyped()
        collections = [_parsed_scalar_list(EzXML.nodecontent(child), arrays) for child in @view children[1:count]]
        any(isnothing, collections) && return untyped()
        return (; collections, kind = Symbol(group_tag), condition)
    end

    if semantic in (:all_different, :all_equal)
        if length(tags) >= 2
            has_exceptions = last(tags) == "except"
            count = length(tags) - has_exceptions
            group_tag = first(tags)
            lifted_tag = group_tag in ("set", "mset") || (semantic === :all_equal && group_tag == "list")
            if count >= 2 && lifted_tag && all(==(group_tag), @view tags[1:count])
                collections = [_parsed_scalar_list(EzXML.nodecontent(child), arrays) for child in @view children[1:count]]
                any(isnothing, collections) && return untyped()
                kind = Symbol(group_tag)
                excluded = has_exceptions ? EzXML.nodecontent(last(children)) : nothing
                !isnothing(excluded) && occursin(r"[A-Za-z]|[0-9][./][0-9]", excluded) && return untyped()
                except = isnothing(excluded) ? nothing : _parse_collection_exceptions(excluded, kind)
                return (; collections, kind, except)
            end
        end
        excluded = nothing
        if !isempty(tags) && last(tags) == "except"
            excluded = EzXML.nodecontent(last(children))
            (occursin('{', excluded) || occursin(r"(?:^|[\s(,])[A-Za-z]", excluded)) && return untyped()
            pop!(tags)
            pop!(children)
        end
        if semantic === :all_different && tags == ["matrix"]
            isempty(arrays) && !startswith(strip(EzXML.nodecontent(only(children))), '(') && return untyped()
            matrix = _connection_matrix(EzXML.nodecontent(only(children)), arrays)
            except = isnothing(excluded) ? nothing : _parse_integer_literal.(_tokens(excluded))
            return (; list = String[], matrix, except)
        elseif semantic === :all_different && length(tags) >= 2 && all(==("list"), tags)
            lists = [_parsed_scalar_list(EzXML.nodecontent(child), arrays) for child in children]
            any(isnothing, lists) && return untyped()
            except = isnothing(excluded) ? nothing : _scheduling_list(excluded, arrays, _parse_integer_literal)
            return (; list = String[], matrix = nothing, lists, except)
        elseif tags == ["list"] || (isempty(tags) && isnothing(excluded))
            text = isempty(tags) ? _direct_text(node) : EzXML.nodecontent(only(children))
            scalar = _comparison_scalar_list(text, arrays)
            isnothing(scalar) && return untyped()
            except = isnothing(excluded) ? nothing : _parse_integer_literal.(_tokens(excluded))
            return merge(scalar, (matrix = nothing, except = except))
        end
        return untyped()
    end

    length(tags) >= 2 && last(tags) == "operator" || return untyped()
    operator = Symbol(strip(EzXML.nodecontent(last(children))))
    if operator in _INCLUSION_OPERATORS
        group_tag = first(tags)
        semantic === :ordered && length(tags) >= 3 && group_tag in ("set", "mset") &&
            all(==(group_tag), @view tags[1:end-1]) || return untyped()
        collections = [_parsed_scalar_list(EzXML.nodecontent(child), arrays) for child in @view children[1:end-1]]
        any(isnothing, collections) && return untyped()
        return (; collections, kind = Symbol(group_tag), operator)
    end
    if tags == ["matrix", "operator"]
        isempty(arrays) && !startswith(strip(EzXML.nodecontent(first(children))), '(') && return untyped()
        matrix = _connection_matrix(EzXML.nodecontent(first(children)), arrays)
        return (; matrix, operator)
    elseif length(tags) >= 3 && all(==("list"), view(tags, 1:length(tags)-1))
        lists = [_counting_atom.(_counting_tokens(EzXML.nodecontent(child), arrays))
                 for child in children[1:end-1]]
        return (; lists, operator)
    elseif semantic === :ordered && tags in (["list", "operator"], ["list", "lengths", "operator"])
        list = _parsed_scalar_list(EzXML.nodecontent(first(children)), arrays)
        isnothing(list) && return untyped()
        lengths = if length(tags) == 2
            nothing
        else
            tokens = _expanded_tokens(EzXML.nodecontent(children[2]), arrays; limit=length(list)-1)
            any(token -> occursin(r"[0-9][./][0-9]", token), tokens) && return untyped()
            _counting_atom.(tokens)
        end
        return (; list, lengths, operator)
    end
    return untyped()
end

function _validate_comparison_rows(rows, predicate::F) where {F}
    length(rows) >= 2 || throw(ArgumentError("comparison requires two or more rows"))
    width = length(first(rows))
    width >= 2 && all(row -> length(row) == width, rows) ||
        throw(DimensionMismatch("comparison rows must have equal widths of at least two"))
    for row in rows, entry in row
        predicate(entry) || throw(ArgumentError("invalid comparison row entries"))
    end
    return width
end

function _validate_comparison_arguments(semantic, arguments)
    if hasproperty(arguments, :collections)
        semantic in (:all_different, :all_equal, :all_distant, :ordered) ||
            throw(ArgumentError("invalid XCSP3 comparison on collections"))
        if semantic === :all_distant
            _validate_integer_collections(arguments.kind, arguments.collections, nothing)
            return _validate_counting_condition(arguments.condition)
        elseif semantic === :ordered
            arguments.kind in (:set, :mset) && arguments.operator in _INCLUSION_OPERATORS ||
                throw(ArgumentError("expected an XCSP3 set or multiset inclusion operator"))
            return _validate_integer_collections(arguments.kind, arguments.collections, nothing)
        end
        return _validate_integer_collections(arguments.kind, arguments.collections, arguments.except)
    elseif hasproperty(arguments, :restriction)
        semantic === :all_different && arguments.restriction in _DISTINCT_RESTRICTIONS &&
            _is_xcsp_integer(arguments.start_index) && length(arguments.list) >= 2 &&
            all(_is_scalar_reference, arguments.list) ||
            throw(ArgumentError("invalid restricted XCSP3 allDifferent"))
        return nothing
    elseif semantic === :all_incomparable
        arguments.kind in (:list, :set, :mset) || throw(ArgumentError("invalid allIncomparable collection type"))
        if arguments.kind === :set
            length(arguments.lists) >= 2 && all(row -> !isempty(row) && all(_is_scalar_reference, row),
                arguments.lists) || throw(ArgumentError("allIncomparable requires at least two nonempty sets"))
        else
            _validate_comparison_rows(arguments.lists, _is_scalar_reference)
        end
        return nothing
    elseif semantic === :all_distant
        length(arguments.list) >= 2 && all(_is_scalar_reference, arguments.list) ||
            throw(ArgumentError("allDistant requires at least two scalar variables"))
        _validate_counting_condition(arguments.condition)
        return nothing
    end
    distinct_or_equal = semantic in (:all_different, :all_equal)
    matrix = hasproperty(arguments, :matrix) && !isnothing(arguments.matrix)
    listed = hasproperty(arguments, :lists)
    if !distinct_or_equal
        arguments.operator in _ORDER_OPERATORS || throw(ArgumentError("invalid ordering operator"))
    end
    if matrix || listed
        matrix && listed && throw(ArgumentError("comparison cannot use both a matrix and separate lists"))
        semantic === :all_equal && throw(ArgumentError("allEqual requires a scalar list"))
        rows = matrix ? arguments.matrix : arguments.lists
        width = _validate_comparison_rows(rows, distinct_or_equal ? _is_scalar_reference : _is_counting_atom)
        if distinct_or_equal && !isnothing(arguments.except)
            if listed
                all(tuple -> tuple isa Tuple && length(tuple) == width && all(_is_xcsp_integer, tuple),
                    arguments.except) || throw(ArgumentError("invalid lifted allDifferent exception"))
            else
                all(_is_xcsp_integer, arguments.except) ||
                    throw(ArgumentError("matrix exceptions must be integers"))
            end
        end
        return nothing
    end

    semantic === :lex && throw(ArgumentError("lex requires separate lists or a matrix"))
    length(arguments.list) >= 2 || throw(ArgumentError("comparison requires at least two entries"))
    if distinct_or_equal
        if hasproperty(arguments, :expressions)
            length(arguments.expressions) == length(arguments.list) ||
                throw(DimensionMismatch("comparison expressions differ from scope"))
            foreach(_validate_expression, arguments.expressions)
        else
            all(_is_scalar_reference, arguments.list) ||
                throw(ArgumentError("comparison requires scalar references"))
        end
        isnothing(arguments.except) || all(_is_xcsp_integer, arguments.except) ||
            throw(ArgumentError("comparison exceptions must be integers"))
    else
        all(_is_scalar_reference, arguments.list) || throw(ArgumentError("ordered requires scalar references"))
        lengths = arguments.lengths
        isnothing(lengths) ||
            (length(lengths) == length(arguments.list) - 1 && all(_is_counting_atom, lengths)) ||
            throw(DimensionMismatch("ordered requires one length per adjacent pair"))
    end
    return nothing
end

function _write_comparison!(io, semantic, arguments)
    if hasproperty(arguments, :collections)
        _write_integer_collections!(io, arguments.kind, arguments.collections, get(arguments, :except, nothing))
        if semantic === :all_distant
            (; operator, target) = arguments.condition
            _write_child!(io, "condition", _xml_escape("($operator,$(_counting_operand_text(target)))"))
        elseif semantic === :ordered
            _write_child!(io, "operator", string(arguments.operator))
        end
        return nothing
    elseif hasproperty(arguments, :restriction)
        restriction = replace(string(arguments.restriction), '_' => ' ')
        offset = iszero(arguments.start_index) ? "" : " startIndex=\"$(arguments.start_index)\""
        println(io, "    <list restriction=\"$restriction\"$offset>$(_token_list(arguments.list))</list>")
        return nothing
    elseif semantic === :all_incomparable
        for list in arguments.lists
            _write_child!(io, string(arguments.kind), _token_list(list))
        end
        return nothing
    end
    if hasproperty(arguments, :matrix) && !isnothing(arguments.matrix)
        _write_child!(io, "matrix", _token_list(_schedule_value_text.(arguments.matrix)))
    elseif hasproperty(arguments, :lists)
        for list in arguments.lists
            _write_child!(io, "list", _token_list(list))
        end
    else
        list = hasproperty(arguments, :expressions) ? _expression_text.(arguments.expressions) : arguments.list
        _write_child!(io, "list", _token_list(list))
    end
    if semantic === :all_distant
        (; operator, target) = arguments.condition
        _write_child!(io, "condition", _xml_escape("($operator,$(_counting_operand_text(target)))"))
    elseif semantic in (:all_different, :all_equal)
        isnothing(arguments.except) ||
            _write_child!(io, "except", _token_list(_schedule_value_text.(arguments.except)))
    else
        if hasproperty(arguments, :lengths) && !isnothing(arguments.lengths)
            _write_child!(io, "lengths", _token_list(arguments.lengths))
        end
        _write_child!(io, "operator", string(arguments.operator))
    end
    return nothing
end

_comparison_columns(rows) = (Tuple(row[column] for row in rows) for column in eachindex(first(rows)))

function _compare_lex(operator, left, right)
    for (a,b) in zip(left, right)
        a == b || return _compare_integer_condition(operator, a, b)
    end
    return operator in (:le, :ge)
end

_comparison_distinct(values, excluded) = allunique(value for value in values if !(value in excluded))
_comparison_equal(values, excluded) = allequal(value for value in values if !(value in excluded))

function _distant_pair(condition, left, right, assignment)
    distance = abs(big(_assigned_integer(assignment, left)) - _assigned_integer(assignment, right))
    return _satisfies_counting_condition(condition, distance, assignment)
end

function _integer_collection_distance(kind, left, right)
    kind === :list && return count(pair -> first(pair) != last(pair), zip(left, right))
    kind === :set && return minimum(abs(big(a) - b) for a in left for b in right)
    counts = Dict{DomainInteger,Int}()
    for value in left
        counts[value] = get(counts, value, 0) + 1
    end
    for value in right
        counts[value] = get(counts, value, 0) - 1
    end
    return sum(abs, values(counts))
end

function _lifted_distant_pair(kind, condition, left, right, assignment)
    distance = _integer_collection_distance(kind,
        [_assigned_integer(assignment, name) for name in left],
        [_assigned_integer(assignment, name) for name in right])
    return _satisfies_counting_condition(condition, distance, assignment)
end

function _ordered_collection_pair(kind, operator, left, right, assignment)
    former = _integer_collection_key(kind, [_assigned_integer(assignment, name) for name in left])
    latter = _integer_collection_key(kind, [_assigned_integer(assignment, name) for name in right])
    # The specification requires multiset rows of equal width. Weak inclusion
    # at equal total multiplicity is equality, and strict inclusion is impossible.
    strict = operator in (:subset, :supset)
    kind === :mset && return !strict && former == latter
    operator in (:supseq, :supset) && ((former, latter) = (latter, former))
    return issubset(former, latter) && (!strict || length(former) < length(latter))
end

# Track small nonnegative values in one word. Unbounded and negative values
# use an exact per-call set only when needed. Never skip later references.
function _distinct_integers(values, except)
    mask = zero(UInt64)
    others = nothing
    valid = true
    for value in values
        value in except && continue
        if 0 <= value < 64
            bit = one(UInt64) << Int(value)
            valid &= iszero(mask & bit)
            mask |= bit
        else
            others === nothing && (others = Set{Integer}())
            valid &= !(value in others)
            push!(others, value)
        end
    end
    return valid
end

function _equal_integers(values, except)
    initial = nothing
    valid = true
    for value in values
        value in except && continue
        initial === nothing && (initial = value)
        valid &= value == initial
    end
    return valid
end

function _distinct_lists(lists, assignment, except)
    # For a few rows, compare in place. Keep the hash-based path for larger
    # collections and for tuple exceptions.
    if isempty(except) && length(lists) <= 8
        for row in lists, name in row
            _assigned_integer(assignment, name)
        end
        for i in 2:length(lists), j in 1:(i-1)
            same = true
            for (a, b) in zip(lists[i], lists[j])
                if _assigned_integer(assignment, a) != _assigned_integer(assignment, b)
                    same = false
                    break
                end
            end
            same && return false
        end
        return true
    end
    rows = [Tuple(map(name -> _assigned_integer(assignment, name), row)) for row in lists]
    return isempty(except) ? allunique(rows) : _comparison_distinct(rows, except)
end

function _scalar_comparison(semantic, arguments, assignment, except)
    entries = hasproperty(arguments, :expressions) ?
        (_expression_integer(evaluate_expression(expr, assignment)) for expr in arguments.expressions) :
        (_assigned_integer(assignment, name) for name in arguments.list)
    return semantic === :all_equal ? _equal_integers(entries, except) :
           _distinct_integers(entries, except)
end

function _distinct_matrix(matrix, assignment, except)
    valid = true
    for row in matrix
        valid &= _distinct_integers((_assigned_integer(assignment, name) for name in row), except)
    end
    valid || return false
    for j in eachindex(first(matrix))
        _distinct_integers((_assigned_integer(assignment, row[j]) for row in matrix), except) ||
            return false
    end
    return true
end

function _lex_order(rows, assignment, operator, matrix)
    # Check all operands before lexicographic short-circuiting.
    for row in rows, entry in row
        _checked_integer_entry(entry, assignment)
    end
    values(row) = (_checked_integer_entry(entry, assignment) for entry in row)
    for i in 2:length(rows)
        _compare_lex(operator, values(rows[i-1]), values(rows[i])) || return false
    end
    if matrix
        column(j) = (_checked_integer_entry(row[j], assignment) for row in rows)
        for j in 2:length(first(rows))
            _compare_lex(operator, column(j-1), column(j)) || return false
        end
    end
    return true
end

function _incomparable_value(kind, list, assignment)
    values = [_assigned_integer(assignment, name) for name in list]
    kind === :set && return Set(values)
    kind === :mset && return sort!(values)
    return values
end

function _incomparable_pair(kind, left, right)
    if kind === :set
        return !issubset(left, right) && !issubset(right, left)
    elseif kind === :mset
        # Equal cardinalities make multiplicity inclusion equivalent to equality.
        return left != right
    end
    # Product order is symmetric under exchange of the two rows.
    return any(a > b for (a,b) in zip(left,right)) && any(a < b for (a,b) in zip(left,right))
end

function _satisfies_comparison(semantic, arguments, assignment)
    if hasproperty(arguments, :collections)
        if semantic === :all_distant
            (; kind, collections, condition) = arguments
            return all(_lifted_distant_pair(kind, condition, collections[i], collections[j], assignment)
                for i in eachindex(collections) for j in i+1:length(collections))
        elseif semantic === :ordered
            (; kind, collections, operator) = arguments
            return all(_ordered_collection_pair(kind, operator, collections[i], collections[i+1], assignment)
                for i in 1:length(collections)-1)
        end
        observed = _observed_integer_collections(arguments.kind, arguments.collections, arguments.except, assignment)
        return semantic === :all_equal ? allequal(observed) : allunique(observed)
    elseif hasproperty(arguments, :restriction)
        values = [_assigned_integer(assignment, name) for name in arguments.list]
        allunique(values) || return false
        if arguments.restriction === :convex
            lower, upper = extrema(values)
            return big(upper) - lower == length(values) - 1
        end
        start = big(arguments.start_index)
        for (position, value) in enumerate(values)
            offset = value - start
            0 <= offset < length(values) || return false
            partner = Int(offset) + 1
            arguments.restriction === :symmetric_irreflexive && position == partner && return false
            values[partner] == start + position - 1 || return false
        end
        return true
    elseif semantic === :all_incomparable
        kind = arguments.kind
        rows = [_incomparable_value(kind, list, assignment) for list in arguments.lists]
        return all(_incomparable_pair(kind, rows[i], rows[j]) for i in eachindex(rows) for j in i+1:length(rows))
    end
    if semantic === :all_distant
        (; list, condition) = arguments
        return all(_distant_pair(condition, list[i], list[j], assignment)
            for i in 1:length(list)-1 for j in i+1:length(list))
    end
    if semantic in (:all_different, :all_equal)
        except = isnothing(arguments.except) ? () : arguments.except
        if hasproperty(arguments, :matrix) && !isnothing(arguments.matrix)
            return _distinct_matrix(arguments.matrix, assignment, except)
        elseif hasproperty(arguments, :lists)
            return _distinct_lists(arguments.lists, assignment, except)
        end
        return _scalar_comparison(semantic, arguments, assignment, except)
    end

    operator = arguments.operator
    if hasproperty(arguments, :matrix)
        return _lex_order(arguments.matrix, assignment, operator, true)
    elseif hasproperty(arguments, :lists)
        return _lex_order(arguments.lists, assignment, operator, false)
    elseif isnothing(arguments.lengths)
        previous = _assigned_integer(assignment, first(arguments.list))
        valid = true
        for i in 2:length(arguments.list)
            current = _assigned_integer(assignment, arguments.list[i])
            valid &= _compare_integer_condition(operator, previous, current)
            previous = current
        end
        return valid
    end
    values = [big(_assigned_integer(assignment, name)) for name in arguments.list]
    ends = [_integer_operand(length, assignment) + values[i] for (i, length) in enumerate(arguments.lengths)]
    return all(_compare_integer_condition(operator, ends[i], values[i+1]) for i in 1:length(values)-1)
end

"""Check an integer comparison on scalar lists, tuples or matrices."""
function satisfies_comparison(constraint::CoreConstraint, assignment)
    semantic = constraint.semantic
    arguments = constraint.arguments
    semantic in _COMPARISON_CONSTRAINTS && !hasproperty(arguments, :element) &&
        all(name -> name in ("id", "class"), keys(constraint.attributes)) ||
        throw(ArgumentError("expected a typed XCSP3 comparison constraint"))
    _validate_comparison_arguments(semantic, arguments)
    return _satisfies_comparison(semantic, arguments, assignment)
end

@testitem "XCSP3 compact ordered cases normalize to scalar operators" tags=[:full, :comparison] begin
    using XCSP3
    read_rule(body) = only(parse_core_constraints("<constraints>$body</constraints>"))
    function authored(case, scope; wrapped=false)
        attributes = Dict("case" => case)
        children = wrapped ? [CoreElement("list", Dict{String,String}(), scope, CoreElement[])] : CoreElement[]
        element = CoreElement("ordered", attributes, wrapped ? "" : scope, children)
        return CoreConstraint(nothing, :ordered, (; element), attributes)
    end
    for (case, operator, first_value, last_value) in (("increasing", :le, 0, 0),
        ("strictlyIncreasing", :lt, 0, 1), ("decreasing", :ge, 1, 1), ("strictlyDecreasing", :gt, 1, 0))
        for wrapped in (false, true)
            compact_xml = write_core_constraints([authored(case, "x y"; wrapped)])
            scope = wrapped ? "<list>x y</list>" : "x y"
            @test occursin("<ordered case=\"$case\">$scope</ordered>", compact_xml)
            canonical = read_rule("<ordered><list>x y</list><operator>$operator</operator></ordered>")
            generated = only(parse_core_constraints(compact_xml))
            @test generated == canonical && validate_core_constraint(generated)
            invalid = write_core_constraints([authored(case, "x"; wrapped)])
            @test_throws ArgumentError parse_core_constraints(invalid)
        end
        for body in ("x y", "<list>x y</list>")
            rule = read_rule("<ordered case=\"$case\" id=\"r\" class=\"comparison\">$body</ordered>")
            @test rule.arguments == (; list = ["x", "y"], lengths = nothing, operator)
            @test rule.id == "r" && rule.attributes["class"] == "comparison" && !haskey(rule.attributes, "case")
            @test satisfies_comparison(rule, Dict("x" => first_value, "y" => last_value))
            @test !satisfies_comparison(rule, Dict("x" => (operator in (:lt, :le) ? 1 : 0),
                "y" => (operator in (:lt, :le) ? 0 : 1)))
            @test only(parse_core_constraints(write_core_constraints([rule]))) == rule
        end
    end
    @test hasproperty(read_rule("<ordered case=\"unknown\">x y</ordered>").arguments, :element)
    @test hasproperty(read_rule("<ordered case=\"increasing\"><list>x y</list><operator>gt</operator></ordered>").arguments, :element)
    @test hasproperty(read_rule("<ordered case=\"increasing\"><list>x y</list><lengths>1</lengths></ordered>").arguments, :element)
end

@testitem "XCSP3 lifted ordering distinguishes strict inclusion and multiplicities" tags=[:full, :comparison, :lifted_comparison] begin
    fixture(body, operator) = only(parse_core_constraints(
        "<constraints><ordered>$body<operator>$operator</operator></ordered></constraints>"))
    rows = "<set>x y</set><set>u v v</set>"
    multisets = "<mset>x y y</mset><mset>u u v</mset>"
    data(raw) = Dict(zip(("x","y","u","v"), raw))
    increasing, equivalent, decreasing = data((0,0,0,1)), data((0,1,1,0)), data((0,1,0,0))
    for (operator, strict, forward) in (("subset",true,true),("subseq",false,true),
        ("supset",true,false),("supseq",false,false))
        rule = fixture(rows, operator)
        generated = CoreConstraint("order", :ordered, rule.arguments)
        @test only(parse_core_constraints(write_core_constraints([generated]))) == generated
        @test satisfies_comparison(generated, forward ? increasing : decreasing)
        @test !satisfies_comparison(generated, forward ? decreasing : increasing)
        @test satisfies_comparison(generated, equivalent) == !strict
        mset = fixture(multisets, operator)
        @test satisfies_comparison(mset, equivalent) == !strict
        @test !satisfies_comparison(mset, data((0,1,0,1)))
    end
    @test_throws DimensionMismatch fixture("<mset>x y</mset><mset>u v x</mset>", "subseq")
    lex = only(parse_core_constraints("<constraints><lex><list>x y</list><list>1 0</list><operator>le</operator></lex></constraints>"))
    @test satisfies_comparison(lex, equivalent)
    @test !satisfies_comparison(lex, data((2,0,0,0)))
    @test only(parse_core_constraints(write_core_constraints([lex]))) == lex
end

@testitem "XCSP3 lifted allDistant uses the normative distance for each collection" tags=[:full, :comparison, :lifted_comparison] begin
    fixture(body; attributes = "") =
        only(parse_core_constraints("<constraints><allDistant $attributes>$body</allDistant></constraints>"))
    values = Dict("x" => 0, "y" => 1, "u" => 1, "v" => 0, "goal" => 2)
    lists = "<list>x y</list><list>u v</list>"
    sets = "<set>x</set><set>u v</set>"
    multisets = "<mset>x y y</mset><mset>u v v</mset>"
    for (body, target) in ((lists, "goal"), (sets, "0"), (multisets, "2"))
        rule = fixture(body * "<condition>(eq,$target)</condition>")
        generated = CoreConstraint("distance", :all_distant, rule.arguments)
        @test validate_core_constraint(generated)
        @test only(parse_core_constraints(write_core_constraints([generated]))) == generated
        @test satisfies_comparison(generated, values)
        @test !satisfies_comparison(fixture(body * "<condition>(eq,1)</condition>"), values)
    end
    @test fixture(sets; attributes = "case=\"overlapping\"") == fixture(sets * "<condition>(eq,0)</condition>")
    @test fixture(sets; attributes = "case=\"disjoint\"") == fixture(sets * "<condition>(gt,0)</condition>")
    extreme = big(typemax(Int)) - typemin(Int)
    wide = fixture("<set>x</set><set>u</set><condition>(eq,$extreme)</condition>")
    @test satisfies_comparison(wide, Dict("x" => typemin(Int), "u" => typemax(Int)))
    @test_throws DimensionMismatch fixture("<list>x y</list><list>u v x</list><condition>(eq,2)</condition>")
end

@testitem "XCSP3 lifted equality and distinctness use collection identity" tags=[:full, :comparison, :lifted_comparison] begin
    fixture(tag, body) = only(parse_core_constraints("<constraints><$tag>$body</$tag></constraints>"))
    assignment(values) = Dict(zip(("x", "y", "u", "v"), values))
    for (body, exception, equal, different) in (
        ("<list>x y</list><list>u v</list>", "(0,1)", (0,1,0,1), (0,1,1,0)),
        ("<set>x y</set><set>u v v</set>", "{1,0,0}", (0,1,1,0), (0,1,1,1)),
        ("<mset>x y y</mset><mset>u u v</mset>", "{{1,0,1}}", (0,1,1,0), (0,1,0,1)),
    ), (tag, good, bad) in (("allEqual", equal, different), ("allDifferent", different, equal))
        plain = fixture(tag, body)
        @test validate_core_constraint(plain)
        @test only(parse_core_constraints(write_core_constraints([plain]))) == plain
        @test satisfies_comparison(plain, assignment(good))
        @test !satisfies_comparison(plain, assignment(bad))
        ignored = fixture(tag, body * "<except>$exception</except>")
        generated = CoreConstraint("generated", ignored.semantic, ignored.arguments)
        @test validate_core_constraint(generated)
        @test only(parse_core_constraints(write_core_constraints([generated]))) == generated
        @test satisfies_comparison(generated, assignment(bad))
        wrong = tag == "allEqual" ? (2,2,3,3) : (2,2,2,2)
        @test !satisfies_comparison(generated, assignment(wrong))
    end
    @test_throws DimensionMismatch fixture("allEqual", "<list>x y</list><list>u v x</list>")
    @test_throws ArgumentError fixture("allDifferent", "<set>x y</set><set>u v</set><except>(0,1)</except>")
end

@testitem "XCSP3 restricted allDifferent respects indices and consecutive values" tags=[:full, :comparison, :restricted] begin
    start = big(typemax(Int)) + 3
    names = ["x", "y", "z"]
    function fixture(restriction, offset)
        xml = "<constraints><allDifferent><list restriction=\"$restriction\" startIndex=\"$offset\">x y z</list></allDifferent></constraints>"
        return only(parse_core_constraints(xml))
    end
    symmetric = fixture("symmetric", start)
    matching = fixture("irreflexive symmetric", start)
    convex = fixture("convex", 0)
    for constraint in (symmetric, matching, convex)
        @test validate_core_constraint(constraint)
        @test only(parse_core_constraints(write_core_constraints([constraint]))) == constraint
    end
    @test satisfies_comparison(symmetric, Dict(zip(names, start .+ (1, 0, 2))))
    @test !satisfies_comparison(symmetric, Dict(zip(names, start .+ (1, 2, 0))))
    @test !satisfies_comparison(symmetric, Dict(zip(names, start .+ (0, 1, 3))))
    @test !satisfies_comparison(matching, Dict(zip(names, start .+ (1, 0, 2))))
    @test satisfies_comparison(convex, Dict(zip(names, start .+ (1, 2, 0))))
    @test !satisfies_comparison(convex, Dict(zip(names, start .+ (1, 3, 0))))
    @test !satisfies_comparison(convex, Dict(zip(names, start .+ (1, 1, 0))))
    untyped = fixture("symmetric unknown", start)
    @test_throws ArgumentError satisfies_comparison(untyped, Dict(zip(names, start .+ (1, 0, 2))))

    for (restriction, scope, offset, good, bad) in (
            (:symmetric, names, start, (1, 0, 2), (1, 2, 0)),
            (:symmetric_irreflexive, [names; "t"], start, (1, 0, 3, 2), (1, 0, 2, 3)),
            (:convex, names, 0, (1, 2, 0), (1, 3, 0)))
        authored = CoreConstraint(nothing, :all_different, (; list=scope, restriction, start_index=offset))
        @test validate_core_constraint(authored)
        xml = write_core_constraints([authored])
        token = replace(string(restriction), '_' => ' ')
        index_attr = iszero(offset) ? "" : " startIndex=\"$offset\""
        @test occursin("<list restriction=\"$token\"$index_attr>$(join(scope, ' '))</list>", xml)
        recovered = only(parse_core_constraints(xml))
        @test recovered == authored
        @test satisfies_comparison(recovered, Dict(zip(scope, offset .+ good)))
        @test !satisfies_comparison(recovered, Dict(zip(scope, offset .+ bad)))
    end
end

@testitem "XCSP3 lifted allIncomparable uses the declared collection order" tags=[:full, :comparison] begin
    using XCSP3
    names = ("a", "b", "c", "d")
    for tag in ("list", "set", "mset")
        xml = "<constraints><allIncomparable><$tag>a b</$tag><$tag>c d</$tag></allIncomparable></constraints>"
        constraint = only(parse_core_constraints(xml))
        @test validate_core_constraint(constraint)
        @test only(parse_core_constraints(write_core_constraints([constraint]))) == constraint
        for (a,b,c,d) in Iterators.product(0:2,0:2,0:2,0:2)
            left, right = (a,b), (c,d)
            expected = if tag == "list"
                !all(left .<= right) && !all(right .<= left)
            elseif tag == "set"
                any(!in(right), left) && any(!in(left), right)
            else
                any(value -> count(==(value), left) > count(==(value), right), 0:2) &&
                    any(value -> count(==(value), right) > count(==(value), left), 0:2)
            end
            @test satisfies_comparison(constraint, Dict(zip(names, (a,b,c,d)))) == expected
        end
    end
    @test_throws DimensionMismatch parse_core_constraints(
        "<constraints><allIncomparable><list>a b</list><list>c d e</list></allIncomparable></constraints>")
end

@testitem "XCSP3 allDistant compares every pair with exact distances" tags=[:full, :comparison] begin
    using XCSP3
    decode(condition) = only(parse_core_constraints(
        "<constraints><allDistant><list>a b c</list><condition>$condition</condition></allDistant></constraints>"))
    for (condition, oracle) in (("(ge,k)", d -> d >= 2), ("(in,2..4)", d -> 2 <= d <= 4),
        ("(notin,set(0,1,3))", d -> d ∉ (0, 1, 3)))
        source = decode(condition)
        @test validate_core_constraint(source)
        @test only(parse_core_constraints(write_core_constraints([source]))) == source
        for (a, b, c) in Iterators.product(0:3, 0:3, 0:3)
            assignment = Dict("a" => a, "b" => b, "c" => c, "k" => 2)
            @test satisfies_comparison(source, assignment) == all(oracle, abs.((a-b, a-c, b-c)))
        end
    end
    boundary = big(typemax(Int)) - typemin(Int)
    @test satisfies_comparison(decode("(in,1..$boundary)"),
        Dict("a" => typemin(Int), "b" => 0, "c" => typemax(Int)))
    @test_throws ArgumentError decode("(in,4..1)")
end

@testitem "XCSP3-core constructs integer comparison declarations" tags=[:constraints, :comparison, :core] begin
    using XCSP3: IntegerVariable

    names = ["x", "y", "z"]
    function comparison(id, semantic; list=names, except=nothing)
        return CoreConstraint(id, semantic, (; list, matrix=nothing, except))
    end
    function view_rule(id, semantic)
        list = ["add(x,1)", "y", "z"]
        return CoreConstraint(id, semantic,
            (; list, expressions=parse_expression.(list), matrix=nothing, except=nothing))
    end
    ordered(id, lengths; operator=:le) = CoreConstraint(id, :ordered, (; list=names, lengths, operator))
    data(values; w=0, d=1, e=1) =
        merge(Dict(zip(names, values)), Dict("w" => w, "d" => d, "e" => e))
    tuples = CoreConstraint("tuples", :all_different,
        (; list=String[], matrix=nothing, lists=[["x", "y"], ["z", "w"]], except=nothing))
    matrix = CoreConstraint("matrix", :all_different,
        (; list=String[], matrix=[("x", "y"), ("z", "w")], except=nothing))
    cases = (
        (comparison("equal", :all_equal), "<list>x y z</list>", data((1, 1, 1)), data((1, 1, 2))),
        (comparison("equal_except", :all_equal; except=[0]), "<except>0</except>",
            data((0, 1, 1)), data((0, 1, 2))),
        (comparison("different_except", :all_different; except=[0]), "<except>0</except>",
            data((0, 0, 1)), data((0, 1, 1))),
        (view_rule("equal_view", :all_equal), "<list>add(x,1) y z</list>",
            data((0, 1, 1)), data((1, 1, 1))),
        (view_rule("different_view", :all_different), "<list>add(x,1) y z</list>",
            data((0, 2, 3)), data((1, 2, 3))),
        (tuples, "<list>z w</list>", data((0, 1, 0); w=2), data((0, 1, 0); w=1)),
        (matrix, "<matrix>(x,y) (z,w)</matrix>", data((0, 1, 1)), data((0, 1, 0); w=2)),
        (ordered("order", nothing; operator=:lt), "<operator>lt</operator>",
            data((0, 1, 2)), data((0, 2, 2))),
        (ordered("lengths", [1, 1]), "<lengths>1 1</lengths>",
            data((0, 1, 2)), data((0, 0, 1))),
        (ordered("variable_lengths", ["d", "e"]), "<lengths>d e</lengths>",
            data((0, 1, 2)), data((0, 1, 2); d=2)),
    )
    variables = [IntegerVariable(name, [0, 1, 2, 3]) for name in (names..., "w", "d", "e")]
    for (constraint, fragment, feasible, infeasible) in cases
        @test validate_core_constraint(constraint)
        source = Instance(; type="CSP", variables, constraints=[constraint])
        xml = write_instance(source)
        @test occursin(fragment, xml)
        for replay in (parse_instance(xml), parse_instance_json(write_instance_json(source)))
            rule = only(replay.constraints)
            @test rule == constraint
            @test satisfies_comparison(rule, feasible)
            @test !satisfies_comparison(rule, infeasible)
        end
    end
end

@testitem "XCSP3 integer comparisons on lists, tuples and matrices" tags=[:constraints, :comparison, :core] begin
    using XCSP3

    decode(body) = only(parse_core_constraints("<constraints>$body</constraints>"))
    plain_distinct = CoreConstraint("different", :all_different,
        (list = ["x", "y"], matrix = nothing, except = nothing))
    plain_equal = decode("<allEqual>x y</allEqual>")
    distinct = decode("<allDifferent><list>x y z</list><except>0</except></allDifferent>")
    equal = decode("<allEqual><list>x y z</list><except>0</except></allEqual>")
    distinct_view = decode("<allDifferent>add(x, 1) y z</allDifferent>")
    equal_view = decode("<allEqual>add (x, 1) y z</allEqual>")
    tuples = decode("<allDifferent><list>x y</list><list>z t</list><except>(0,0)</except></allDifferent>")
    matrix = decode("<allDifferent><matrix>(x,y)(z,t)</matrix><except>0</except></allDifferent>")
    ordered = decode("<ordered><list>x y z</list><operator>lt</operator></ordered>")
    lengths = decode("<ordered><list>x y z</list><lengths>1 t</lengths><operator>le</operator></ordered>")
    @test decode("<ordered><list>x y z</list><lengths>1x2</lengths><operator>le</operator></ordered>") ==
        decode("<ordered><list>x y z</list><lengths>1 1</lengths><operator>le</operator></ordered>")
    @test_throws DimensionMismatch decode(
        "<ordered><list>x y z</list><lengths>1x999999999</lengths><operator>le</operator></ordered>")
    fixed = decode("<ordered><list>x y</list><lengths>-1</lengths><operator>gt</operator></ordered>")
    lex = decode("<lex><list>x y</list><list>z t</list><list>1 0</list><operator>le</operator></lex>")
    lex_matrix = decode("<ordered><matrix>(x,y)(z,t)</matrix><operator>lt</operator></ordered>")
    comparisons = (plain_distinct, plain_equal, distinct, equal, distinct_view, equal_view,
                   tuples, matrix, ordered, lengths, fixed, lex, lex_matrix)
    for constraint in comparisons
        @test validate_core_constraint(constraint)
        @test only(parse_core_constraints(write_core_constraints([constraint]))) == constraint
    end

    pairwise(test, values) = all(test(values[i], values[j])
        for i in eachindex(values) for j in i+1:length(values))
    different_or_zero(a,b) = a != b || iszero(a) || iszero(b)
    equal_or_zero(a,b) = a == b || iszero(a) || iszero(b)
    for (x,y,z,t) in Iterators.product(-1:1, -1:1, -1:1, -1:1)
        assignment = Dict("x" => x, "y" => y, "z" => z, "t" => t)
        expected = (x != y, x == y,
            pairwise(different_or_zero, (x,y,z)), pairwise(equal_or_zero, (x,y,z)),
            x + 1 != y && x + 1 != z && y != z, x + 1 == y == z,
            (x,y) != (z,t) || (x,y) == (0,0),
            different_or_zero(x,y) && different_or_zero(z,t) &&
                different_or_zero(x,z) && different_or_zero(y,t),
            x < y < z, x + 1 <= y && y + t <= z, x - 1 > y,
            (x,y) <= (z,t) <= (1,0), (x,y) < (z,t) && (x,z) < (y,t))
        @test map(c -> satisfies_comparison(c, assignment), comparisons) == expected
    end
    limit = big(typemax(Int))
    overflow = decode("<ordered><list>x y</list><lengths>1</lengths><operator>ge</operator></ordered>")
    @test satisfies_comparison(overflow, Dict("x" => typemax(Int), "y" => limit + 1))
    @test !satisfies_comparison(overflow, Dict("x" => limit, "y" => limit + 2))

    instance = parse_instance("""
        <instance format="XCSP3" type="CSP">
          <variables><array id="a" size="[2][2]">0..3</array></variables>
          <constraints>
            <allDifferent id="distinct"><matrix>a[][]</matrix></allDifferent>
            <lex id="order"><matrix>a[][]</matrix><operator>le</operator></lex>
          </constraints>
        </instance>
        """)
    solution(xs) = IntegerSolution(:solution, ["a[0][0]", "a[0][1]", "a[1][0]", "a[1][1]"], xs)
    @test verify_solution(instance, solution([0,1,2,3])).feasible
    @test !verify_solution(instance, solution([0,1,0,2])).feasible
    @test !verify_solution(instance, solution([1,0,2,3])).feasible
    @test parse_core_constraints(write_core_constraints(instance.constraints)) == instance.constraints
    @test_throws DimensionMismatch decode("<lex><list>x y</list><list>z t x</list><operator>le</operator></lex>")
    @test_throws DimensionMismatch decode("<ordered><list>x y z</list><lengths>1</lengths><operator>le</operator></ordered>")
    @test_throws ArgumentError decode("<allDifferent><list>x y</list><list>z t</list><except>(0,0,0)</except></allDifferent>")
end

@testitem "XCSP3 constructs tuple and matrix distinctness exceptions" tags=[:constraints, :comparison, :generation] begin
    using XCSP3: IntegerVariable

    names = ["x", "y", "u", "v"]
    lists = CoreConstraint(nothing, :all_different,
        (; list=String[], matrix=nothing, lists=[names[1:2], names[3:4]], except=[(0, 0)]))
    matrix = CoreConstraint(nothing, :all_different,
        (; list=String[], matrix=[("x", "y"), ("u", "v")], except=[0]))
    for (constraint, scope_fragment, exception_fragment) in
            ((lists, "<list>u v</list>", "<except>(0,0)</except>"),
             (matrix, "<matrix>(x,y) (u,v)</matrix>", "<except>0</except>"))
        @test validate_core_constraint(constraint)
        for (value, feasible) in ((0, true), (1, false))
            vars = [IntegerVariable(name, [value]) for name in names]
            model = Instance(; type="CSP", variables=vars, constraints=[constraint])
            xml = write_instance(model; preserve_structure=false)
            @test occursin(scope_fragment, xml) && occursin(exception_fragment, xml)
            expected = Dict(name => value for name in names)
            for replay in (model, parse_instance(xml), parse_instance_json(write_instance_json(model)))
                @test only(replay.constraints) == constraint
                @test verify_integer_assignment(replay, expected) == feasible
                result = solve_integer(replay; time_limit_sec=60)
                @test feasible ? result.assignment == expected : result.infeasibility_proven
            end
        end
    end
end

@testitem "Integer comparison scans preserve exact values and scope validation" tags=[:comparison, :core] begin
    matrix = [("a", "b"), ("c", "d")]
    distinct = CoreConstraint(nothing, :all_different, (; matrix, except = nothing))
    lex = CoreConstraint(nothing, :lex, (; matrix, operator = :lt))
    huge = big(1) << 100
    for base in (-huge, -1, 0, 62, 63, 64, huge)
        x = Dict("a" => base, "b" => base + 1, "c" => base + 1, "d" => base)
        @test satisfies_comparison(distinct, x)
        @test satisfies_comparison(lex, x)
        x["d"] = base + 1
        @test !satisfies_comparison(distinct, x)
        exempt = CoreConstraint(nothing, :all_different, (; matrix, except = [base + 1]))
        @test satisfies_comparison(exempt, x)
    end
    for c in (distinct, lex)
        @test_throws KeyError satisfies_comparison(c, Dict("a"=>1, "b"=>1, "c"=>0))
        @test_throws ArgumentError satisfies_comparison(c, Dict("a"=>1, "b"=>1, "c"=>0, "d"=>1.5))
    end

    rows = [["a$i", "b$i"] for i in 1:9]
    lists = CoreConstraint(nothing, :all_different, (; lists = rows, except = nothing))
    values = Dict(name => huge + i for (i, row) in enumerate(rows) for name in row)
    @test satisfies_comparison(lists, values)
    values["a9"] = values["b9"] = huge + 1
    @test !satisfies_comparison(lists, values)
    for semantic in (:all_equal, :all_different)
        c = CoreConstraint(nothing, semantic, (; list = ["a","b","c"], except = nothing))
        @test_throws KeyError satisfies_comparison(c, Dict("a" => 1, "b" => Int(semantic === :all_different)))
    end

    # Concurrent checks share a predicate, never a set of previously seen values.
    instance = parse_instance("""
        <instance format="XCSP3" type="CSP">
          <variables><array id="x" size="[4]">63..64</array></variables>
          <constraints><allDifferent><matrix>(x[0],x[1])(x[2],x[3])</matrix></allDifferent></constraints>
        </instance>
        """)
    verifier = prepare_finite_integer_verifier(instance; max_assignments=16)
    tasks = map(1:16) do i
        Threads.@spawn begin
            assignment = Dict(zip(verifier.variables, (63, 64, 64, isodd(i) ? 63 : 64)))
            all(_ -> verifier.feasible(assignment) == isodd(i), 1:32)
        end
    end
    @test all(fetch.(tasks))
end
