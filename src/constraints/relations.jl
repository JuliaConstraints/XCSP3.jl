function _parse_relation_arguments(node, semantic, arrays, attributes)
    untyped() = (element = _core_element(node),)
    all(name -> name in ("id", "class"), keys(attributes)) || return untyped()
    children = EzXML.elements(node)
    tags = EzXML.nodename.(children)
    inline = isempty(children)
    if inline
        list = _parsed_scalar_list(_direct_text(node), arrays)
        isnothing(list) && return untyped()
    else
        isempty(_direct_text(node)) && first(tags) == "list" &&
            all(child -> !EzXML.haselement(child), children) || return untyped()
        list = _parsed_scalar_list(EzXML.nodecontent(first(children)), arrays)
        isnothing(list) && return untyped()
    end

    if semantic === :channel
        (inline || tags in (["list"], ["list", "list"], ["list", "value"])) || return untyped()
        first_index = inline ? 0 : _node_exact_index(first(children), "startIndex")
        other = nothing
        other_index = 0
        value = nothing
        for (tag, child) in zip(tags, children)
            allowed = tag == "list" ? ("startIndex",) : ()
            all(name -> name in allowed, keys(_attributes(child))) || return untyped()
        end
        if length(tags) == 2
            if tags[2] == "list"
                other = _parsed_scalar_list(EzXML.nodecontent(children[2]), arrays)
                isnothing(other) && return untyped()
                other_index = _node_exact_index(children[2], "startIndex")
            else
                value = String(strip(EzXML.nodecontent(children[2])))
            end
        end
        return (; list, other, value, first_index, other_index, inline)
    end

    (inline || tags in (["list"], ["list", "values"])) || return untyped()
    inline || iszero(EzXML.countattributes(first(children))) || return untyped()
    values = nothing
    covered = false
    if length(tags) == 2
        value_node = children[2]
        all(==("covered"), keys(_attributes(value_node))) || return untyped()
        tokens = _tokens(EzXML.nodecontent(value_node))
        any(token -> _is_language_state(token) || occursin(r"[0-9][./][0-9]", token), tokens) && return untyped()
        values = _parse_integer_literal.(tokens)
        covered = haskey(value_node, "covered") ? parse(Bool, value_node["covered"]) : false
    end
    return (; list, values, covered, inline)
end

# Narrow only after exact bounds checks, including at the machine limits.
function _relation_position(value, start, n)
    offset = _element_position(value, start)
    return 0 <= offset < n ? Int(offset) + 1 : 0
end

_increasing_precedence(values) = values isa Vector &&
    all(i -> values[i - 1] < values[i], 2:length(values))

function _validate_relation_arguments(semantic, arguments)
    length(arguments.list) >= 2 && all(_is_scalar_reference, arguments.list) ||
        throw(ArgumentError("relation scope requires two or more scalar variables"))
    if semantic === :channel
        _is_xcsp_integer(arguments.first_index) && _is_xcsp_integer(arguments.other_index) ||
            throw(ArgumentError("channel offsets must be integers"))
        other, value = arguments.other, arguments.value
        (isnothing(other) || isnothing(value)) ||
            throw(ArgumentError("channel accepts a second list or a value"))
        isnothing(other) || (length(other) >= length(arguments.list) && all(_is_scalar_reference, other)) ||
            throw(ArgumentError("channel second list must have at least the length of the first"))
        isnothing(value) || _is_scalar_reference(value) ||
            throw(ArgumentError("Boolean channel value must be a scalar variable"))
        if arguments.inline && (!isnothing(other) || !isnothing(value) || !iszero(arguments.first_index))
            throw(ArgumentError("inline channel requires a single list with default indexing"))
        end
    else
        values = arguments.values
        arguments.covered isa Bool || throw(ArgumentError("precedence covered must be Boolean"))
        if isnothing(values)
            arguments.covered && throw(ArgumentError("covered precedence requires explicit values"))
        else
            length(values) >= 2 && all(_is_xcsp_integer, values) &&
                (_increasing_precedence(values) || allunique(values)) ||
                throw(ArgumentError("precedence requires two or more distinct integer values"))
            arguments.inline && throw(ArgumentError("inline precedence requires implicit values"))
        end
    end
    return nothing
end

function _write_relation!(io, semantic, arguments)
    if arguments.inline
        println(io, "    ", _token_list(arguments.list))
    elseif semantic === :channel
        _write_indexed_list!(io, "list", arguments.list, (("startIndex", arguments.first_index),))
        if !isnothing(arguments.other)
            _write_indexed_list!(io, "list", arguments.other, (("startIndex", arguments.other_index),))
        elseif !isnothing(arguments.value)
            _write_child!(io, "value", _xml_escape(arguments.value))
        end
    else
        _write_child!(io, "list", _token_list(arguments.list))
        if !isnothing(arguments.values)
            covered = arguments.covered ? " covered=\"true\"" : ""
            println(io, "    <values$covered>$(_token_list(arguments.values))</values>")
        end
    end
    return nothing
end

function _typed_relation_arguments(constraint, semantic)
    arguments = constraint.arguments
    constraint.semantic === semantic && !hasproperty(arguments, :element) &&
        all(name -> name in ("id", "class"), keys(constraint.attributes)) ||
        throw(ArgumentError("expected a typed integer $semantic constraint"))
    _validate_relation_arguments(semantic, arguments)
    return arguments
end

"""Check an involution, inverse lists, or Boolean selection with exact index offsets."""
function satisfies_channel(constraint::CoreConstraint, assignment)
    arguments = _typed_relation_arguments(constraint, :channel)
    list = arguments.list
    if !isnothing(arguments.value)
        chosen = 0
        valid = true
        for (i, name) in enumerate(list)
            value = _assigned_integer(assignment, name)
            if isone(value)
                valid &= iszero(chosen)
                chosen = i
            else
                valid &= iszero(value)
            end
        end
        selected = _assigned_integer(assignment, arguments.value)
        return valid && !iszero(chosen) &&
               _relation_position(selected, arguments.first_index, length(list)) == chosen
    end

    # Check the full scope in declaration order before following any inverse link.
    for name in list
        _assigned_integer(assignment, name)
    end
    other = arguments.other
    if isnothing(other)
        other = list
        second_index = arguments.first_index
    else
        for name in other
            _assigned_integer(assignment, name)
        end
        second_index = arguments.other_index
    end
    for (i, name) in enumerate(list)
        j = _relation_position(_assigned_integer(assignment, name), second_index, length(other))
        iszero(j) && return false
        inverse = _assigned_integer(assignment, other[j])
        _relation_position(inverse, arguments.first_index, length(list)) == i || return false
    end
    return true
end

function _satisfies_explicit_precedence(observed, values, covered)
    key_type = eltype(values) <: Integer ? Integer : eltype(values)
    first_seen = Dict{key_type,Int}()
    for (position, value) in enumerate(observed)
        get!(first_seen, value, position)
    end
    previous = 0
    missing = false
    for value in values
        position = get(first_seen, value, 0)
        if iszero(position)
            missing = true
        else
            !missing && previous < position || return false
            previous = position
        end
    end
    return !covered || !missing
end

function _precedence_domain_union(list, domains)
    endpoint = Union{Nothing,BigInt}
    intervals = Tuple{endpoint,endpoint}[]
    for name in list
        domain = domains[name]
        if domain isa _UnboundedSolutionDomain
            for (lo, hi) in domain.intervals
                push!(intervals, (isnothing(lo) ? nothing : big(lo), isnothing(hi) ? nothing : big(hi)))
            end
            continue
        end
        for entry in domain
            if entry isa Tuple{Integer,Integer}
                lo, hi = entry
            elseif _is_xcsp_integer(entry)
                lo = hi = entry
            else
                throw(ArgumentError("precedence requires integer domains"))
            end
            lo <= hi || throw(ArgumentError("precedence domain interval is decreasing"))
            push!(intervals, (big(lo), big(hi)))
        end
    end
    sort!(intervals; by = interval -> (!isnothing(first(interval)), something(first(interval), 0)))
    merged = empty(intervals)
    for (lo, hi) in intervals
        if isempty(merged)
            push!(merged, (lo, hi))
            continue
        end
        previous_lo, previous_hi = last(merged)
        isnothing(previous_hi) && break
        if !isnothing(lo) && previous_hi + 1 < lo
            push!(merged, (lo, hi))
        else
            merged[end] = (previous_lo, isnothing(hi) ? nothing : max(previous_hi, hi))
        end
    end
    return merged
end

function _satisfies_implicit_precedence(observed, list, domains)
    prefix = unique(observed)
    cursor = 1
    for (lo, hi) in _precedence_domain_union(list, domains)
        # An ordered union with no least element has no nonempty finite prefix.
        isnothing(lo) && return isempty(prefix)
        next = lo
        while cursor <= length(prefix) && (isnothing(hi) || next <= hi)
            prefix[cursor] == next || return false
            cursor += 1
            next += 1
        end
        cursor > length(prefix) && return true
    end
    return false
end

"""
Check first-occurrence order. If the XML omits values, pass the declared integer
domains keyed by variable name. The ordered domain union is traversed by intervals.
"""
function satisfies_precedence(constraint::CoreConstraint, assignment; domains = nothing)
    arguments = _typed_relation_arguments(constraint, :precedence)
    values = arguments.values
    if isnothing(values)
        observed = [_assigned_integer(assignment, name) for name in arguments.list]
        isnothing(domains) && throw(ArgumentError("implicit precedence requires variable domains"))
        return _satisfies_implicit_precedence(observed, arguments.list, domains)
    end
    observed = (_assigned_integer(assignment, name) for name in arguments.list)
    ordered = _increasing_precedence(values)
    if !(values isa Vector) || (!ordered && length(values) > 16)
        return _satisfies_explicit_precedence(observed, values, arguments.covered)
    end

    # A first occurrence may only extend the already seen prefix by one.
    expected = 1
    valid = true
    for value in observed
        valid && expected <= length(values) || continue
        if value == values[expected]
            expected += 1
        elseif ordered
            valid = value < values[expected] || !insorted(value, values)
        else
            for i in (expected + 1):length(values)
                valid &= value != values[i]
            end
        end
    end
    return valid && (!arguments.covered || expected > length(values))
end

@testitem "XCSP3 integer channel and precedence" tags=[:constraints, :channel, :precedence, :core] begin
    using XCSP3

    decode(body) = only(parse_core_constraints("<constraints>$body</constraints>"))
    limit = big(typemax(Int)) + 2
    single = decode("<channel><list>a b c</list></channel>")
    inline = decode("<channel>a b c</channel>")
    shifted = decode("<channel><list startIndex=\"$limit\">a b</list></channel>")
    inverse = decode("<channel><list>a b</list><list>x y</list></channel>")
    partial = decode("<channel><list>a b</list><list>x y z</list></channel>")
    offset = decode("<channel><list startIndex=\"-3\">a b</list><list startIndex=\"$limit\">x y z</list></channel>")
    selection = decode("<channel><list>a b</list><value>v</value></channel>")
    shifted_selection = decode("<channel><list startIndex=\"-2\">a b</list><value>v</value></channel>")
    for relation in (single, inline, shifted, inverse, partial, offset, selection, shifted_selection)
        @test validate_core_constraint(relation)
        @test parse_core_constraints(write_core_constraints([relation])) == [relation]
    end
    for values in Iterators.product(ntuple(_ -> -1:3, 3)...)
        assignment = Dict(zip(["a","b","c"], values))
        expected = all(0 <= index <= 2 && values[index + 1] == pos - 1
                       for (pos, index) in enumerate(values))
        @test satisfies_channel(single, assignment) == expected
        @test satisfies_channel(inline, assignment) == expected
    end
    for (a,b,x,y) in Iterators.product(ntuple(_ -> 0:1, 4)...)
        expected = all(((a,b)[i+1] == j) == ((x,y)[j+1] == i) for i in 0:1, j in 0:1)
        @test satisfies_channel(inverse, Dict("a"=>a,"b"=>b,"x"=>x,"y"=>y)) == expected
    end
    @test satisfies_channel(shifted, Dict("a"=>limit+1,"b"=>limit))
    @test satisfies_channel(partial, Dict("a"=>2,"b"=>1,"x"=>99,"y"=>1,"z"=>0))
    @test !satisfies_channel(partial, Dict("a"=>2,"b"=>1,"x"=>99,"y"=>1,"z"=>1))
    @test satisfies_channel(offset, Dict("a"=>limit+2,"b"=>limit+1,"x"=>99,"y"=>-2,"z"=>-3))
    @test satisfies_channel(selection, Dict("a"=>0,"b"=>1,"v"=>1))
    @test satisfies_channel(shifted_selection, Dict("a"=>1,"b"=>0,"v"=>-2))
    @test !satisfies_channel(shifted_selection, Dict("a"=>1,"b"=>2,"v"=>-2))
    @test !satisfies_channel(selection, Dict("a"=>0,"b"=>0,"v"=>2))
    @test_throws ArgumentError decode("<channel><list>a b c</list><list>x y</list></channel>")

    explicit = decode("<precedence><list>a b c</list><values>2 0 1</values></precedence>")
    covered = decode("<precedence><list>a b c</list><values covered=\"true\">2 0 1</values></precedence>")
    implicit = decode("<precedence><list>a b c</list></precedence>")
    inline_precedence = decode("<precedence>a b c</precedence>")
    for relation in (explicit, covered, implicit, inline_precedence)
        @test validate_core_constraint(relation)
        @test parse_core_constraints(write_core_constraints([relation])) == [relation]
    end
    domains = Dict("a"=>[(0, limit)], "b"=>[(0, 3)], "c"=>[(1, 4)])
    for values in Iterators.product(ntuple(_ -> 0:3, 3)...)
        assignment = Dict(zip(["a","b","c"], values))
        prefix = unique(filter(in((2,0,1)), collect(values)))
        @test satisfies_precedence(explicit, assignment) == (prefix == [2,0,1][1:length(prefix)])
        @test satisfies_precedence(covered, assignment) == (prefix == [2,0,1])
        @test satisfies_precedence(implicit, assignment; domains) ==
            (unique(collect(values)) == collect(0:length(unique(values))-1))
    end
    disjoint = Dict("a"=>[0], "b"=>[(limit,limit+20)], "c"=>[(limit+1,limit+30)])
    @test satisfies_precedence(inline_precedence, Dict("a"=>0,"b"=>limit,"c"=>limit+1); domains=disjoint)
    @test !satisfies_precedence(inline_precedence, Dict("a"=>0,"b"=>limit,"c"=>limit+2); domains=disjoint)
    @test_throws ArgumentError satisfies_precedence(implicit, Dict("a"=>0,"b"=>0,"c"=>0))
    @test_throws ArgumentError decode("<precedence><list>a b</list><values>1 1</values></precedence>")

    model = parse_instance("""
    <instance format="XCSP3" type="COP">
      <variables><array id="x" size="[2]">0..1</array><var id="k">0..1</var></variables>
      <constraints><precedence>x[]</precedence><channel><list>x[]</list><value>k</value></channel></constraints>
      <objectives><minimize>k</minimize></objectives>
    </instance>
    """)
    names = ["x[0]","x[1]","k"]
    solution = IntegerSolution(:optimum, names, [0,1,1]; cost=1)
    @test verify_solution(model, solution).optimality === :unverified
    @test verify_solution(model, solution; optimality_budget=8, time_limit_sec=60).optimality === :proven
    @test !verify_solution(model, IntegerSolution(:solution, names, [1,0,0]; cost=0)).feasible
end

@testitem "XCSP3 implicit precedence with unbounded integer domains" tags=[:precedence, :solution] begin
    using XCSP3
    start = big(typemax(Int)) + 10
    xml = """
        <instance format="XCSP3" type="CSP">
          <variables><var id="a">2</var><var id="b">$start..+infinity</var>
            <var id="c">$start..$(start+2)</var></variables>
          <constraints><precedence>a b c</precedence></constraints>
        </instance>
        """
    source = parse_instance(xml)
    names = ["a", "b", "c"]
    for model in (source, parse_instance(write_instance(source; preserve_structure = false)),
            parse_instance_json(write_instance_json(source)))
        for (values, valid) in (([2, start, start+1], true), ([2, start, start], true),
            ([2, start, start+2], false), ([2, start+1, start], false))
            solution = IntegerSolution(:solution, names, values)
            @test verify_solution(model, solution).feasible == valid
            @test verify_integer_assignment(model, Dict(zip(names, values))) == valid
        end
    end
    no_first = parse_instance(replace(xml, ">2</var>" => ">-infinity..2</var>"))
    assignment = Dict(zip(names, [2, start, start+1]))
    @test !verify_integer_assignment(no_first, assignment)
    @test !verify_solution(no_first, IntegerSolution(:solution, names, [2, start, start+1])).feasible
end

@testitem "Integer relations preserve scope errors and exact prefix checks" tags=[:constraints, :core] begin
    using XCSP3

    decode(body) = only(parse_core_constraints("<constraints>$body</constraints>"))
    inverse = decode("<channel><list>a b</list><list>x y z</list></channel>")
    invalid = Dict("a" => typemax(Int), "b" => 0, "x" => 0, "y" => 1)
    @test_throws KeyError satisfies_channel(inverse, invalid)
    invalid["z"] = 0
    @test !satisfies_channel(inverse, invalid)
    ordered = decode("<precedence><list>a b c</list><values>0 3 6</values></precedence>")
    @test_throws KeyError satisfies_precedence(ordered, Dict("a" => 6, "b" => 3))
    @test satisfies_precedence(ordered, Dict("a" => 0, "b" => big(1) << 100, "c" => 3))
    @test !satisfies_precedence(ordered, Dict("a" => 0, "b" => 6, "c" => 3))
end
