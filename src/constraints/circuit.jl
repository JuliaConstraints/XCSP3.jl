function _parse_circuit_arguments(node, arrays, attributes)
    untyped() = (element = _core_element(node),)
    all(name -> name in ("id", "class"), keys(attributes)) || return untyped()

    start_index = 0
    size = nothing
    inline = !EzXML.haselement(node)
    if inline
        list_text = _direct_text(node)
    else
        list = EzXML.firstelement(node)
        indexed = haskey(list, "startIndex")
        if EzXML.nodename(list) != "list" || EzXML.haselement(list) ||
                EzXML.countattributes(list) != Int(indexed) || !isempty(_direct_text(node))
            return untyped()
        end
        list_text = EzXML.nodecontent(list)
        if indexed
            start_index = _tryparse_exact_integer(list["startIndex"])
            isnothing(start_index) && throw(ArgumentError("invalid circuit start index"))
        end
        if EzXML.hasnextelement(list)
            child = EzXML.nextelement(list)
            if EzXML.nodename(child) != "size" || !iszero(EzXML.countattributes(child)) ||
                    EzXML.haselement(child) || EzXML.hasnextelement(child)
                return untyped()
            end
            size_text = strip(EzXML.nodecontent(child))
            size = _is_scalar_reference(size_text) ? String(size_text) :
                   _tryparse_exact_integer(size_text)
            isnothing(size) && return untyped()
        end
    end
    list = _parsed_scalar_list(list_text, arrays)
    isnothing(list) && return untyped()
    return (; list, start_index, size, inline)
end

function _validate_circuit_arguments(arguments)
    length(arguments.list) >= 2 || throw(ArgumentError("circuit requires at least two variables"))
    all(_is_scalar_reference, arguments.list) ||
        throw(ArgumentError("circuit requires a list of scalar variable references"))
    arguments.start_index isa Integer && !(arguments.start_index isa Bool) ||
        throw(ArgumentError("circuit start index must be an integer"))
    size = arguments.size
    (isnothing(size) || (size isa Integer && !(size isa Bool)) ||
     (size isa AbstractString && _is_scalar_reference(size))) ||
        throw(ArgumentError("circuit size must be an integer or a scalar variable reference"))
    if arguments.inline && (!iszero(arguments.start_index) || !isnothing(size))
        throw(ArgumentError("inline circuit cannot carry a start index or size"))
    end
    return nothing
end

"""
    satisfies_circuit(constraint::CoreConstraint, assignment)

Evaluate a typed XCSP3-core circuit using a complete assignment indexed by variable
name. Nodes outside the single directed cycle must point to themselves. The cycle
must have at least two nodes, and its length must match the size argument if present.
"""
function satisfies_circuit(constraint::CoreConstraint, assignment)
    arguments = constraint.arguments
    if constraint.semantic !== :circuit || hasproperty(arguments, :element) ||
            any(name -> !(name in ("id", "class")), keys(constraint.attributes))
        throw(ArgumentError("expected a typed XCSP3-core circuit constraint"))
    end
    _validate_circuit_arguments(arguments)
    list = arguments.list
    first_active = 0
    active_count = 0
    valid = true
    for (index, variable) in enumerate(list)
        value = _assigned_integer(assignment, variable)
        successor = _relation_position(value, arguments.start_index, length(list))
        valid &= !iszero(successor)
        if index != successor
            iszero(first_active) && (first_active = index)
            active_count += 1
        end
    end
    # Resolve size even for invalid links to preserve assignment errors.
    size = arguments.size
    target_size = size isa AbstractString ? _assigned_integer(assignment, size) : size
    valid && active_count >= 2 || return false
    isnothing(target_size) || target_size == active_count || return false

    node = first_active
    for step in 1:active_count
        value = _assigned_integer(assignment, list[node])
        node = _relation_position(value, arguments.start_index, length(list))
        iszero(node) && return false
        node == first_active && return step == active_count
    end
    return false
end

@testitem "XCSP3 circuit variants and exact semantics" tags=[:constraints, :core] begin
    using XCSP3

    variants = [
        (:inline_list, "x y z w", 0, ""),
        (:list, "<list>x y z w</list>", 0, ""),
        (:constant_size, "<list>x y z w</list><size>3</size>", 0, "3"),
        (:variable_size, "<list>x y z w</list><size>n</size>", 0, "n"),
        (:shifted_list, "<list startIndex=\"-2\">x y z w</list>", -2, ""),
        (:shifted_constant_size, "<list startIndex=\"-2\">x y z w</list><size>3</size>", -2, "3"),
        (:shifted_variable_size, "<list startIndex=\"-2\">x y z w</list><size>n</size>", -2, "n"),
    ]
    circuit(body) = only(parse_core_constraints("<constraints><circuit>$body</circuit></constraints>"))
    for (variant, body, offset, size) in variants
        parsed = circuit(body)
        arguments = (list = ["x", "y", "z", "w"], start_index = offset,
                     size = isempty(size) ? nothing : size == "n" ? size : parse(Int, size),
                     inline = variant === :inline_list)
        generated = CoreConstraint(nothing, :circuit, arguments)
        @test parsed == generated
        @test validate_core_constraint(generated)
        @test only(parse_core_constraints(write_core_constraints([generated]))) == generated

        assignment = Dict(zip(["x", "y", "z", "w"], [1, 2, 0, 3] .+ offset))
        assignment["n"] = 3
        @test satisfies_circuit(parsed, assignment)
        assignment["n"] = 2
        @test satisfies_circuit(parsed, assignment) == (size != "n")
        entry = coverage_entry(:circuit, variant)
        @test entry.read_xml && entry.generate && entry.validate && entry.write_xml &&
              entry.verify_assignment
        @test issubset((:finite_integer_reference, :moi_affine, :jump_affine),
            entry.execution_profiles)
    end

    # All 256 successor maps on four nodes, including tails, loops and disjoint cycles.
    parsed = circuit("x y z w")
    for successors in Iterators.product(ntuple(_ -> 0:3, 4)...)
        active = filter(i -> successors[i + 1] != i, 0:3)
        permutation = sort!(collect(successors)) == collect(0:3)
        orbit = Set{Int}()
        if !isempty(active)
            node = first(active)
            while !(node in orbit)
                push!(orbit, node)
                node = successors[node + 1]
            end
        end
        @test satisfies_circuit(parsed, Dict(zip(parsed.arguments.list, successors))) ==
            (permutation && length(active) >= 2 && orbit == Set(active))
    end
    @test !satisfies_circuit(parsed, Dict("x" => 1, "y" => 0, "z" => 2, "w" => 4))
    @test_throws ArgumentError satisfies_circuit(parsed, Dict("x" => 1.0, "y" => 0, "z" => 2, "w" => 3))

    huge_index = big(typemax(Int)) + 42
    shifted = circuit("<list startIndex=\"$huge_index\">x y</list>")
    @test satisfies_circuit(shifted, Dict("x" => huge_index + 1, "y" => huge_index))
    @test only(parse_core_constraints(write_core_constraints([shifted]))) == shifted
    @test_throws ArgumentError circuit("x")

    compact = """
    <instance format="XCSP3" type="CSP">
      <variables><array id="x" size="[2]">0..1</array></variables>
      <constraints><circuit>x[]</circuit></constraints>
    </instance>
    """
    parsed_compact = only(parse_instance(compact).constraints)
    @test parsed_compact.arguments.list == ["x[0]", "x[1]"]
    @test satisfies_circuit(parsed_compact, Dict("x[0]" => 1, "x[1]" => 0))

    reified = only(parse_core_constraints(
        "<constraints><circuit reifiedBy=\"b\">x y</circuit></constraints>"))
    @test occursin("reifiedBy=\"b\"", write_core_constraints([reified]))
    @test_throws ArgumentError satisfies_circuit(reified, Dict("x" => 1, "y" => 0))

    graph = circuit("<graph>g</graph><size>n</size>")
    graph_xml = write_core_constraints([graph])
    @test graph.arguments.element.children[1].tag == "graph"
    @test write_core_constraints(parse_core_constraints(graph_xml)) == graph_xml
    @test_throws ArgumentError satisfies_circuit(graph, Dict("g" => [(0, 1), (1, 0)], "n" => 2))
end

@testitem "Circuit checks the entire assignment before tracing links" tags=[:constraints, :core] begin
    using XCSP3

    xml = "<circuit><list startIndex=\"$(typemin(Int))\">a b</list><size>n</size></circuit>"
    c = only(parse_core_constraints("<constraints>$xml</constraints>"))
    invalid = Dict("a" => typemax(Int), "b" => typemin(Int))
    @test_throws KeyError satisfies_circuit(c, invalid)
    @test_throws ArgumentError satisfies_circuit(c, Dict("a" => typemax(Int), "b" => "bad"))
    invalid["n"] = 2
    valid = merge(invalid, Dict("a" => typemin(Int) + 1))
    jobs = [Threads.@spawn satisfies_circuit(c, isodd(i) ? valid : invalid) for i in 1:8]
    @test fetch.(jobs) == isodd.(1:8)
end
