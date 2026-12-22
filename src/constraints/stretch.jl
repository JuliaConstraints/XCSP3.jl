function _parse_stretch(node, arrays)
    children = EzXML.elements(node)
    tags = EzXML.nodename.(children)
    tags in (["list", "values", "widths"], ["list", "values", "widths", "patterns"]) &&
        _is_core_argument_shape(node, tags) || return (element = _core_element(node),)
    list = _parsed_scalar_list(EzXML.nodecontent(children[1]), arrays)
    isnothing(list) && return (element = _core_element(node),)
    value_tokens = _tokens(EzXML.nodecontent(children[2]))
    any(_is_scalar_reference, value_tokens) && return (element = _core_element(node),)
    rational = r"[0-9][./][0-9]"
    if any(token -> occursin(rational, token), value_tokens) ||
        (length(children) == 4 && occursin(rational, EzXML.nodecontent(last(children))))
        return (element = _core_element(node),)
    end
    values = _parse_integer_literal.(value_tokens)
    widths = map(_tokens(EzXML.nodecontent(children[3]))) do token
        interval = _counting_interval(token)
        isnothing(interval) && throw(ArgumentError("stretch widths must be bounded integer intervals"))
        return interval
    end
    patterns = if length(children) == 4
        rows = _table_rows(EzXML.nodecontent(children[4]))
        all(row -> length(row) == 2 && all(_is_xcsp_integer, row), rows) ||
            throw(ArgumentError("stretch patterns must be pairs of integer values"))
        Tuple{DomainInteger,DomainInteger}[(first(row), last(row)) for row in rows]
    else
        nothing
    end
    return (; list, values, widths, patterns)
end

function _validate_stretch(arguments)
    length(arguments.list) >= 2 && all(_is_scalar_reference, arguments.list) ||
        throw(ArgumentError("stretch requires at least two scalar variables"))
    !isempty(arguments.values) && all(_is_xcsp_integer, arguments.values) && allunique(arguments.values) ||
        throw(ArgumentError("stretch requires distinct integer values"))
    length(arguments.values) == length(arguments.widths) || throw(DimensionMismatch("stretch values and widths differ"))
    all(_is_counting_interval, arguments.widths) ||
        throw(ArgumentError("stretch width intervals must have ordered integer endpoints"))
    patterns = arguments.patterns
    isnothing(patterns) || (!isempty(patterns) && all(pair -> pair isa Tuple{Integer,Integer} &&
        all(_is_xcsp_integer, pair), patterns)) ||
        throw(ArgumentError("stretch patterns require a nonempty list of integer pairs"))
    return nothing
end

function _write_stretch!(io, arguments)
    _write_child!(io, "list", _token_list(arguments.list))
    _write_child!(io, "values", _token_list(arguments.values))
    _write_child!(io, "widths", _token_list(_counting_operand_text.(arguments.widths)))
    if !isnothing(arguments.patterns)
        _write_child!(io, "patterns", join("($source,$target)" for (source, target) in arguments.patterns))
    end
    return nothing
end

function _satisfies_stretch(arguments, assignment)
    (; list, bounds, allowed) = arguments
    previous = _assigned_integer(assignment, first(list))
    width = 1
    for name in @view list[2:end]
        following = _assigned_integer(assignment, name)
        if following == previous
            width += 1
            continue
        end
        _stretch_length_valid(bounds, previous, width) || return false
        isnothing(allowed) || (previous, following) in allowed || return false
        previous, width = following, 1
    end
    return _stretch_length_valid(bounds, previous, width)
end

function _stretch_length_valid(bounds, value, width)
    interval = get(bounds, value, nothing)
    return !isnothing(interval) && first(interval) <= width <= last(interval)
end

# A run can forget its exact length once it reaches its minimum and the
# declared maximum cannot be reached within this sequence.
function _stretch_successor(arguments, state, value)
    interval = get(arguments.bounds, value, nothing)
    isnothing(interval) && return nothing
    lower, upper = interval
    width = 1
    if !isnothing(state)
        previous, old_width = state
        if value == previous
            width = old_width + 1
        else
            _stretch_length_valid(arguments.bounds, previous, old_width) || return nothing
            isnothing(arguments.allowed) || (previous, value) in arguments.allowed || return nothing
        end
    end
    width <= upper || return nothing
    if upper >= length(arguments.list) && width > lower
        width = Int(max(1, lower))
    end
    return (value, width)
end

@testitem "XCSP3 stretch validates maximal runs and directed transitions" tags=[:full, :stretch] begin
    using XCSP3
    instance(body) = parse_instance("""
      <instance format="XCSP3" type="CSP">
        <variables><array id="x" size="[5]">0..2</array></variables>
        <constraints>$body</constraints>
      </instance>
      """)
    stretch = """
       <stretch id="blocks"><list>x[]</list><values>0 1</values>
         <widths>1..2 2..3</widths><patterns>(0,1)</patterns></stretch>
       """
    names = ["x[$i]" for i in 0:4]
    for directed in (true, false)
        xml = directed ? stretch : replace(stretch, "<patterns>(0,1)</patterns>" => "")
        source = instance(xml)
        constraint = only(source.constraints)
        @test semantic_id(constraint) === :stretch
        @test validate_core_constraint(constraint)
        @test parse_instance(write_instance(source; preserve_structure = false)).constraints == source.constraints
        generated = CoreConstraint("authored", :stretch, constraint.arguments)
        @test only(parse_core_constraints(write_core_constraints([generated]))) == generated
        for word in Iterators.product(fill(0:1, 5)...)
            cuts = findall(!iszero, diff(collect(word)))
            boundaries = [0; cuts; length(word)]
            oracle = all(1:length(boundaries)-1) do i
                width = boundaries[i+1] - boundaries[i]
                word[boundaries[i]+1] == 0 ? width <= 2 : 2 <= width <= 3
            end
            oracle &= !directed || all(i -> word[i] < word[i+1], cuts)
            @test verify_solution(source, IntegerSolution(:solution, names, word)).feasible == oracle
        end
        @test !verify_solution(source, IntegerSolution(:solution, names, [0,0,1,1,2])).feasible
        @test solve_integer(source; time_limit_sec = 30).status === :feasible
    end
    @test_throws DimensionMismatch instance(replace(stretch, "1..2 2..3" => "1..2"))
    @test_throws ArgumentError instance(replace(stretch, "2..3" => "3..2"))
    @test_throws ArgumentError instance(replace(stretch, "(0,1)" => "(0,1,2)"))
    @test_throws ArgumentError instance(replace(stretch, ">0 1</values>" => ">0 0</values>"))
    symbolic = instance(replace(stretch, ">0 1</values>" => ">day night</values>"))
    @test hasproperty(only(symbolic.constraints).arguments, :element)
    @test_throws ArgumentError solve_integer(symbolic; max_assignments = 0)
end
