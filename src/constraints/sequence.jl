function _parse_sequence(node, arrays)
    children = EzXML.elements(node)
    EzXML.nodename.(children) == ["list", "values", "condition"] &&
        isempty(_direct_text(node)) && all(child -> !EzXML.haselement(child), children) ||
        throw(ArgumentError("sequence requires a list, values and a condition"))
    list_node, values_node, condition_node = children
    if any(child -> !iszero(EzXML.countattributes(child)), (values_node, condition_node)) ||
            !all(in(("id", "window")), keys(_attributes(list_node)))
        return (element = _core_element(node),)
    end
    haskey(list_node, "window") || throw(ArgumentError("sequence list requires a window size"))
    list = _parsed_scalar_list(EzXML.nodecontent(list_node), arrays)
    isnothing(list) && return (element = _core_element(node),)
    window = _parse_integer_literal(list_node["window"])
    values = _parse_integer_literal.(_tokens(EzXML.nodecontent(values_node)))
    condition = _counting_condition(EzXML.nodecontent(condition_node))
    return (; list, window, values, condition)
end

function _validate_sequence(arguments)
    length(arguments.list) >= 2 && all(_is_scalar_reference, arguments.list) ||
        throw(ArgumentError("sequence requires at least two scalar variables"))
    _is_xcsp_integer(arguments.window) && arguments.window > 0 ||
        throw(ArgumentError("sequence window size must be positive"))
    !isempty(arguments.values) && all(_is_xcsp_integer, arguments.values) ||
        throw(ArgumentError("sequence requires a nonempty list of tracked integers"))
    _validate_counting_condition(arguments.condition)
    return nothing
end

function _write_sequence!(io, arguments)
    println(io, "    <list window=\"$(arguments.window)\">$(_token_list(arguments.list))</list>")
    _write_child!(io, "values", _token_list(arguments.values))
    (; operator, target) = arguments.condition
    _write_child!(io, "condition", _xml_escape("($operator,$(_counting_operand_text(target)))"))
    return nothing
end

function _sequence_windows(visit, arguments)
    list = arguments.list
    arguments.window > length(list) && return nothing
    width = Int(arguments.window)
    for first in 1:length(list)-width+1
        visit(@view list[first:first+width-1])
    end
    return nothing
end

function _satisfies_sequence(arguments, assignment)
    (; list, values, condition) = arguments
    arguments.window > length(list) && return true
    width = Int(arguments.window)
    member(name) = _assigned_integer(assignment, name) in values
    occurrences = count(member, @view list[1:width])
    valid = _satisfies_counting_condition(condition, occurrences, assignment)
    for right in width+1:length(list)
        occurrences += Int(member(list[right])) - Int(member(list[right-width]))
        valid &= _satisfies_counting_condition(condition, occurrences, assignment)
    end
    return valid
end

@testitem "XCSP3 sequence counts tracked values in overlapping windows" tags=[:full, :logic] begin
    using XCSP3
    instance(width, condition) = parse_instance("""
        <instance format="XCSP3" type="CSP">
          <variables><array id="x" size="[4]">0..1</array><var id="k">1</var></variables>
          <constraints><sequence id="coverage"><list window="$width">x[]</list>
            <values>1</values><condition>$condition</condition></sequence></constraints>
        </instance>
        """)
    names = ["x[0]", "x[1]", "x[2]", "x[3]", "k"]
    for (condition, oracle) in (("(in,1..2)", count -> count >= 1),
            ("(eq,k)", count -> count == 1), ("(notin,set(0,2))", count -> count == 1))
        source = instance(2, condition)
        constraint = only(source.constraints)
        @test semantic_id(constraint) === :sequence
        @test validate_core_constraint(constraint)
        @test parse_instance(write_instance(source; preserve_structure = false)).constraints == source.constraints
        generated = CoreConstraint("authored", :sequence, constraint.arguments)
        @test only(parse_core_constraints(write_core_constraints([generated]))) == generated
        for x in Iterators.product(0:1, 0:1, 0:1, 0:1)
            result = IntegerSolution(:solution, names, [x..., 1])
            @test verify_solution(source, result).feasible == all(i -> oracle(x[i] + x[i+1]), 1:3)
        end
        @test solve_integer(source; time_limit_sec = 30).status === :feasible
    end
    @test_throws ArgumentError instance(0, "(eq,1)")
    @test_throws ArgumentError instance(2, "(in,2..1)")
    @test verify_solution(instance(big(typemax(Int)) + 1, "(eq,1)"),
        IntegerSolution(:solution, names, [0, 0, 0, 0, 1])).feasible
    @test !verify_solution(instance(1, "(eq,1)"), IntegerSolution(:solution, names, [0, 0, 0, 0, 1])).feasible
end
