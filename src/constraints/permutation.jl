function _parse_permutation(node, arrays)
    children = EzXML.elements(node)
    tags = EzXML.nodename.(children)
    tags in (["list", "list"], ["list", "list", "mapping"]) &&
        isempty(_direct_text(node)) && all(child -> !EzXML.haselement(child), children) ||
        return (element = _core_element(node),)
    left, right = children[1:2]
    iszero(EzXML.countattributes(left)) &&
        all(name -> name in ("startIndex", "restriction"), keys(_attributes(right))) ||
        return (element = _core_element(node),)
    restricted = get(_attributes(right), "restriction", "")
    restricted in ("", "increasing") || return (element = _core_element(node),)
    first_list = _parsed_scalar_list(EzXML.nodecontent(left), arrays)
    second_list = _parsed_scalar_list(EzXML.nodecontent(right), arrays)
    (isnothing(first_list) || isnothing(second_list)) && return (element = _core_element(node),)
    if length(children) == 3
        iszero(EzXML.countattributes(last(children))) || return (element = _core_element(node),)
        mapping = _parsed_scalar_list(EzXML.nodecontent(last(children)), arrays)
        isnothing(mapping) && return (element = _core_element(node),)
    else
        haskey(right, "startIndex") && throw(ArgumentError("permutation startIndex requires a mapping"))
        mapping = nothing
    end
    return (; first_list, second_list, mapping, start_index = _node_exact_index(right, "startIndex"),
        increasing = restricted == "increasing")
end

function _validate_permutation(arguments)
    (; first_list, second_list, mapping, start_index, increasing) = arguments
    length(first_list) == length(second_list) >= 2 ||
        throw(DimensionMismatch("permutation requires two equally sized lists"))
    all(_is_scalar_reference, first_list) && all(_is_scalar_reference, second_list) ||
        throw(ArgumentError("permutation requires scalar variable references"))
    _is_xcsp_integer(start_index) && increasing isa Bool ||
        throw(ArgumentError("invalid permutation offset or ordering"))
    if isnothing(mapping)
        iszero(start_index) || throw(ArgumentError("permutation startIndex requires a mapping"))
    else
        length(mapping) == length(first_list) || throw(DimensionMismatch("permutation mapping has a different size"))
        all(_is_scalar_reference, mapping) || throw(ArgumentError("permutation mapping requires scalar references"))
    end
    return nothing
end

function _write_permutation!(io, arguments)
    _write_child!(io, "list", _token_list(arguments.first_list))
    offset = iszero(arguments.start_index) ? "" : " startIndex=\"$(arguments.start_index)\""
    order = arguments.increasing ? " restriction=\"increasing\"" : ""
    println(io, "    <list$offset$order>$(_token_list(arguments.second_list))</list>")
    isnothing(arguments.mapping) || _write_child!(io, "mapping", _token_list(arguments.mapping))
    return nothing
end

function _satisfies_permutation(arguments, assignment)
    first = [_assigned_integer(assignment, name) for name in arguments.first_list]
    second = [_assigned_integer(assignment, name) for name in arguments.second_list]
    arguments.increasing && !issorted(second) && return false
    mapping = arguments.mapping
    isnothing(mapping) && return sort!(first) == sort!(second)
    positions = Set{Int}()
    for (value, name) in zip(first, mapping)
        offset = big(_assigned_integer(assignment, name)) - arguments.start_index
        0 <= offset < length(second) || return false
        position = Int(offset) + 1
        position in positions && return false
        value == second[position] || return false
        push!(positions, position)
    end
    return true
end

function _permutation_violation(first_list, second_list, assignment)
    balance = Dict{DomainInteger,Int}()
    for (left, right) in zip(first_list, second_list)
        a, b = _assigned_integer(assignment, left), _assigned_integer(assignment, right)
        balance[a] = get(balance, a, 0) + 1
        balance[b] = get(balance, b, 0) - 1
    end
    return sum(value -> max(0, value), values(balance); init = 0)
end

@testitem "XCSP3 permutation preserves multiplicities and shifted positions" tags=[:full, :comparison] begin
    using XCSP3
    offset = -big(typemax(Int)) - 5
    function fixture(attributes, mapping)
        return parse_instance("""
            <instance format="XCSP3" type="CSP">
              <variables><array id="x" size="[3]">-2 4</array><array id="y" size="[3]">-2 4</array>
                <array id="m" size="[3]">$(offset-1)..$(offset+3)</array></variables>
              <constraints><permutation><list>x[]</list><list $attributes>y[]</list>$mapping</permutation></constraints>
            </instance>
            """)
    end
    indexed = "<mapping>m[]</mapping>"
    names = [ "x[0]", "x[1]", "x[2]", "y[0]", "y[1]", "y[2]", "m[0]", "m[1]", "m[2]" ]
    plain = fixture("", "")
    mapped = fixture("startIndex=\"$offset\"", indexed)
    sorted = fixture("startIndex=\"$offset\" restriction=\"increasing\"", indexed)
    for source in (plain, mapped, sorted)
        constraint = only(source.constraints)
        @test validate_core_constraint(constraint)
        @test parse_instance(write_instance(source; preserve_structure = false)).constraints == source.constraints
    end
    result(values) = IntegerSolution(:solution, names, values)
    @test verify_solution(mapped, result([4,-2,4,4,4,-2,offset,offset+2,offset+1])).feasible
    @test !verify_solution(mapped, result([4,-2,4,4,4,-2,offset,offset+2,offset])).feasible
    @test !verify_solution(mapped, result([4,-2,4,4,4,-2,offset-1,offset+2,offset+1])).feasible
    @test !verify_solution(plain, result([4,-2,4,-2,-2,4,offset,offset+2,offset+1])).feasible
    @test !verify_solution(sorted, result([4,-2,4,4,4,-2,offset,offset+2,offset+1])).feasible
    @test verify_solution(sorted, result([4,-2,4,-2,4,4,offset+1,offset,offset+2])).feasible
    @test_throws ArgumentError fixture("startIndex=\"0\"", "")
    @test_throws DimensionMismatch fixture("", "<mapping>m[0] m[1]</mapping>")
end
