const _ROOTED_SUCCESSOR_CONSTRAINTS = (:path, :tree)
const _COUNTED_SUCCESSOR_CONSTRAINTS = (:n_paths, :n_trees, :n_circuits)

function _parse_counted_successors(node, arrays, attributes)
    untyped() = (element = _core_element(node),)
    all(name -> name in ("id", "class", "countLoops"), keys(attributes)) || return untyped()
    children = EzXML.elements(node)
    EzXML.nodename.(children) == ["list", "condition"] && isempty(_direct_text(node)) || return untyped()
    list_node, condition_node = children
    any(EzXML.haselement, children) && return untyped()
    all(==("startIndex"), keys(_attributes(list_node))) && iszero(EzXML.countattributes(condition_node)) ||
        return untyped()
    list = _parsed_scalar_list(EzXML.nodecontent(list_node), arrays)
    isnothing(list) && return untyped()
    start_index = _parse_integer_literal(get(_attributes(list_node), "startIndex", "0"))
    count_loops = parse(Bool, get(attributes, "countLoops", "true"))
    condition = _parse_open_integer_condition(EzXML.nodecontent(condition_node))
    return (; list, start_index, count_loops, condition)
end

function _validate_successor_scope(list, start_index)
    length(list) >= 2 && all(_is_scalar_reference, list) ||
        throw(ArgumentError("a successor graph requires at least two scalar references"))
    _is_xcsp_integer(start_index) || throw(ArgumentError("successor graph startIndex must be an integer"))
    return nothing
end

function _validate_counted_successors(arguments)
    _validate_successor_scope(arguments.list, arguments.start_index)
    arguments.count_loops isa Bool || throw(ArgumentError("countLoops must be Boolean"))
    _validate_counting_condition(arguments.condition; allow_unbounded = true)
    return nothing
end

function _write_successor_list!(io, list, start_index)
    attribute = iszero(start_index) ? "" : " startIndex=\"$start_index\""
    println(io, "    <list$attribute>$(_token_list(list))</list>")
    return nothing
end

function _write_counted_successors!(io, arguments)
    _write_successor_list!(io, arguments.list, arguments.start_index)
    _write_child!(io, "condition", _xml_escape(_schedule_condition_text(arguments.condition)))
    return nothing
end

function _parse_rooted_successors(node, semantic, arrays)
    untyped() = (element = _core_element(node),)
    children = EzXML.elements(node)
    tags = EzXML.nodename.(children)
    required = semantic === :path ? ["list", "start", "final"] : ["list", "root"]
    (tags == required || tags == [required; "size"]) && isempty(_direct_text(node)) || return untyped()
    for (tag, child) in zip(tags, children)
        EzXML.haselement(child) && return untyped()
        all(name -> tag == "list" && name == "startIndex", keys(_attributes(child))) || return untyped()
    end
    list_node = first(children)
    list = _parsed_scalar_list(EzXML.nodecontent(list_node), arrays)
    isnothing(list) && return untyped()
    start_index = _parse_integer_literal(get(_attributes(list_node), "startIndex", "0"))
    start = semantic === :path ? _counting_atom(_child_text(node, "start")) : nothing
    terminal = _counting_atom(_child_text(node, semantic === :path ? "final" : "root"))
    size_text = _child_text(node, "size"; required = false)
    size = isnothing(size_text) ? nothing : _counting_atom(size_text)
    return (; list, start_index, start, terminal, size)
end

function _validate_rooted_successors(semantic, arguments)
    (; list, start_index, start, terminal, size) = arguments
    _validate_successor_scope(list, start_index)
    operand(value) = _is_xcsp_integer(value) || _is_scalar_reference(value)
    (semantic === :path ? operand(start) : isnothing(start)) ||
        throw(ArgumentError("invalid successor graph start node"))
    operand(terminal) || throw(ArgumentError("invalid successor graph terminal node"))
    (isnothing(size) || operand(size)) || throw(ArgumentError("invalid successor graph size"))
    return nothing
end

function _write_rooted_successors!(io, semantic, arguments)
    (; list, start_index, start, terminal, size) = arguments
    _write_successor_list!(io, list, start_index)
    semantic === :path && _write_child!(io, "start", _xml_escape(string(start)))
    _write_child!(io, semantic === :path ? "final" : "root", _xml_escape(string(terminal)))
    isnothing(size) || _write_child!(io, "size", _xml_escape(string(size)))
    return nothing
end

function _successor_forest_count(successors, indegrees, count_loops)
    state = zeros(UInt8, length(successors))
    components = 0
    for start in eachindex(successors)
        if successors[start] == start
            state[start] = 2
            components += count_loops || indegrees[start] > 0
        else
            node = start
            while state[node] == 0 && successors[node] != node
                state[node] = 1
                node = successors[node]
            end
            state[node] == 1 && return nothing
            node = start
            while state[node] == 1
                state[node] = 2
                node = successors[node]
            end
        end
    end
    return components
end

function _successor_circuit_count(successors, count_loops)
    seen = falses(length(successors))
    components = 0
    for start in eachindex(successors)
        seen[start] && continue
        components += count_loops || successors[start] != start
        node = start
        while !seen[node]
            seen[node] = true
            node = successors[node]
        end
    end
    return components
end

function _satisfies_counted_successors(semantic, arguments, assignment)
    (; list, start_index, count_loops, condition) = arguments
    n = length(list)
    successors = Int[_successor_position(_assigned_integer(assignment, name), start_index, n) for name in list]
    any(iszero, successors) && return false
    indegrees = zeros(Int, n)
    for (i, j) in enumerate(successors)
        i == j || (indegrees[j] += 1)
    end
    components = if semantic === :n_circuits
        all(i -> indegrees[i] == (i != successors[i]), eachindex(successors)) || return false
        _successor_circuit_count(successors, count_loops)
    else
        semantic === :n_paths && any(>(1), indegrees) && return false
        _successor_forest_count(successors, indegrees, count_loops)
    end
    isnothing(components) && return false
    return _satisfies_counting_condition(condition, components, assignment)
end

function _successor_position(value, origin, n)
    position = big(value) - origin + 1
    return 1 <= position <= n ? Int(position) : 0
end

function _path_covers_successors(successors, start, terminal, edges)
    node = start
    for _ in 1:edges
        next = successors[node]
        next == node && return false
        node = next
    end
    return node == terminal
end

function _tree_covers_successors(successors, root)
    # A resolved chain reaches the root. A pending chain must not revisit itself.
    state = zeros(UInt8, length(successors))
    state[root] = 2
    for start in eachindex(successors)
        successors[start] == start && continue
        node = start
        while state[node] == 0 && successors[node] != node
            state[node] = 1
            node = successors[node]
        end
        state[node] == 2 || return false
        node = start
        while state[node] == 1
            state[node] = 2
            node = successors[node]
        end
    end
    return true
end

function _satisfies_rooted_successors(semantic, arguments, assignment)
    (; list, start_index, start, terminal, size) = arguments
    n = length(list)
    endpoint = _successor_position(_integer_operand(terminal, assignment), start_index, n)
    iszero(endpoint) && return false
    successors = Int[_successor_position(_assigned_integer(assignment, name), start_index, n) for name in list]
    any(iszero, successors) && return false
    successors[endpoint] == endpoint || return false
    edges = count(i -> successors[i] != i, eachindex(successors))
    isnothing(size) || _integer_operand(size, assignment) == edges + 1 || return false
    if semantic === :path
        first_node = _successor_position(_integer_operand(start, assignment), start_index, n)
        return !iszero(first_node) && _path_covers_successors(successors, first_node, endpoint, edges)
    end
    return _tree_covers_successors(successors, endpoint)
end

@testitem "XCSP3 paths and rooted trees on shifted successor lists" tags=[:full, :graph] begin
    using XCSP3: AbstractVariable, IntegerVariable, VariableArray
    offset = -big(typemax(Int)) - 42
    names = ["x[0]", "x[1]", "x[2]", "x[3]", "s", "t", "z"]
    function fixture(tag, endpoints; size = "", origin = offset)
        return parse_instance("""
            <instance format="XCSP3" type="CSP">
              <variables><array id="x" size="[4]">$(origin-1)..$(origin+4)</array>
                <var id="s">$(origin-1)..$(origin+4)</var><var id="t">$(origin-1)..$(origin+4)</var>
                <var id="z">0..5</var></variables>
              <constraints><$tag><list startIndex="$origin">x[]</list>$endpoints$size</$tag></constraints>
            </instance>
            """)
    end
    path = fixture("path", "<start>s</start><final>t</final>"; size = "<size>z</size>")
    tree = fixture("tree", "<root>t</root>"; size = "<size>z</size>")
    list = names[1:4]
    for semantic in (:path, :tree), (origin, variable_endpoints, size) in
            ((0, false, nothing), (0, true, nothing), (0, false, 4), (0, false, "z"), (offset, false, nothing))
        domain = [(origin, origin + 3)]
        variables = AbstractVariable[VariableArray("x", [4], Dict{String,Vector{Int}}(), domain),
            IntegerVariable("s", domain), IntegerVariable("t", domain), IntegerVariable("z", [(1, 4)])]
        start = semantic === :tree ? nothing : variable_endpoints ? "s" : origin
        terminal = variable_endpoints ? "t" : origin + 3
        arguments = (; list, start_index=origin, start, terminal, size)
        generated = CoreConstraint(nothing, semantic, arguments)
        @test validate_core_constraint(generated)
        @test_throws ArgumentError validate_core_constraint(CoreConstraint(nothing, semantic,
            merge(arguments, (; size="add(z,1)"))))
        model = Instance(; type="CSP", variables, constraints=[generated])
        xml = write_instance(model; preserve_structure=false)
        list_attrs = iszero(origin) ? "" : " startIndex=\"$origin\""
        @test occursin("<list$list_attrs>$(join(list, ' '))</list>", xml)
        tag = semantic === :path ? "final" : "root"
        @test occursin("<$tag>$terminal</$tag>", xml)
        semantic === :path && @test occursin("<start>$start</start>", xml)
        @test isnothing(size) ? !occursin("<size>", xml) : occursin("<size>$size</size>", xml)
        witness = Dict(zip(names, [origin+1, origin+2, origin+3, origin+3, origin, origin+3, 4]))
        for replay in (model, parse_instance(xml), parse_instance_json(write_instance_json(model)))
            @test only(replay.constraints) == generated
            @test verify_integer_assignment(replay, witness)
            @test !verify_integer_assignment(replay, merge(witness, Dict("x[1]" => origin)))
            variable_endpoints && @test !verify_integer_assignment(replay, merge(witness, Dict("t" => origin+2)))
            size == "z" && @test !verify_integer_assignment(replay, merge(witness, Dict("z" => 3)))
        end
    end
    solution(values; start = 0, terminal = 3, size = 4) =
        IntegerSolution(:solution, names, vcat(offset .+ values, offset + start, offset + terminal, size))
    @test verify_solution(path, solution([1,2,3,3])).feasible
    @test verify_solution(tree, solution([1,2,3,3])).feasible
    @test verify_solution(tree, solution([2,2,3,3])).feasible
    @test !verify_solution(path, solution([2,2,3,3])).feasible
    @test !verify_solution(tree, solution([1,0,3,3])).feasible
    @test !verify_solution(path, solution([3,2,1,3])).feasible
    @test !verify_solution(tree, solution([1,1,3,3]; size = 3)).feasible
    @test !verify_solution(path, solution([2,1,3,3]; size = 2)).feasible
    @test !verify_solution(path, solution([1,2,3,3]; terminal = 4)).feasible
    @test !verify_solution(path, solution([-1,2,3,3])).feasible
    @test verify_solution(path, solution([0,1,2,3]; start = 3, size = 1)).feasible
    @test verify_solution(tree, solution([0,1,2,3]; size = 1)).feasible

    # Generate every path from 0 to 3 independently, then check all successor maps.
    valid_paths = Set([(3,1,2,3), (1,3,2,3), (2,1,3,3), (1,2,3,3), (2,3,1,3)])
    for arcs in Iterators.product(ntuple(_ -> 0:3, 4)...)
        size = 1 + count(i -> arcs[i] != i - 1, 1:4)
        assignment = Dict(zip(names, vcat(collect(offset .+ arcs), offset, offset + 3, size)))
        @test XCSP3._satisfies_rooted_successors(:path, only(path.constraints).arguments, assignment) ==
            (arcs in valid_paths)
        function reaches_root(i)
            for _ in 1:3
                i = arcs[i+1]
            end
            return i == 3
        end
        valid_tree = arcs[4] == 3 && all(i -> arcs[i+1] == i || reaches_root(i), 0:3)
        @test XCSP3._satisfies_rooted_successors(:tree, only(tree.constraints).arguments, assignment) == valid_tree
    end
end

@testitem "XCSP3 counts disjoint successor components and optional isolated loops" tags=[:full, :graph] begin
    using XCSP3
    offset = big(typemax(Int)) + 31
    function fixture(tag, count_loops, condition)
        attributes = count_loops ? "" : " countLoops=\"false\""
        return parse_instance("""
            <instance format="XCSP3" type="CSP">
              <variables><array id="x" size="[4]">$(offset-1)..$(offset+4)</array>
                <var id="k">0..5</var></variables>
              <constraints><$tag$attributes><list startIndex="$offset">x[]</list>
                <condition>$condition</condition></$tag></constraints>
            </instance>
            """)
    end

    function weak_components(arcs, count_loops)
        seen = Set{Int}()
        count = 0
        for root in 1:4
            root in seen && continue
            component = Set([root])
            for _ in 1:4, i in 1:4
                if i in component || arcs[i] in component
                    push!(component, i, arcs[i])
                end
            end
            union!(seen, component)
            count += count_loops || length(component) > 1
        end
        return count
    end

    names = ["x[0]", "x[1]", "x[2]", "x[3]", "k"]
    for tag in ("nCircuits", "nPaths", "nTrees"), count_loops in (true, false)
        source = fixture(tag, count_loops, "(eq,k)")
        constraint = only(source.constraints)
        @test CoreConstraint(nothing, constraint.semantic, constraint.arguments) == constraint
        @test parse_instance(write_instance(source; preserve_structure = false)).constraints == source.constraints
        for arcs in Iterators.product(ntuple(_ -> 1:4, 4)...)
            indegree(i) = count(j -> j != i && arcs[j] == i, 1:4)
            stays_at_root(i) = foldl((node, _) -> arcs[node], 1:4; init = i) ==
                foldl((node, _) -> arcs[node], 1:5; init = i)
            valid = if tag == "nCircuits"
                allunique(arcs)
            else
                all(stays_at_root, 1:4) && (tag == "nTrees" || maximum(indegree, 1:4) <= 1)
            end
            components = weak_components(arcs, count_loops)
            values = [offset + i - 1 for i in arcs]
            assignment = Dict(zip(names, vcat(values, components)))
            @test XCSP3._satisfies_counted_successors(constraint.semantic, constraint.arguments, assignment) == valid
            assignment["k"] = components + 1
            @test !XCSP3._satisfies_counted_successors(constraint.semantic, constraint.arguments, assignment)
        end
    end
    source = fixture("nTrees", false, "(in,1..+infinity)")
    @test parse_instance(write_instance(source; preserve_structure = false)).constraints == source.constraints
    solution = IntegerSolution(:solution, names, [offset+2, offset+2, offset+2, offset+3, 0])
    @test verify_solution(source, solution).feasible
    @test !verify_solution(fixture("nPaths", false, "(in,1..+infinity)"), solution).feasible
    @test !verify_solution(fixture("nTrees", false, "(notin,-infinity..+infinity)"), solution).feasible
end
