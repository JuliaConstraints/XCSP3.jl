function _scheduling_list(text, arrays, transform; limit=typemax(Int))
    text = replace(text, r"\)\s*\(" => ") (")
    tokens = _expanded_tokens(text, arrays; limit)
    return map(tokens) do token
        tuple = match(r"\A\(([^()]*)\)\z", token)
        isnothing(tuple) && return transform(token)
        return Tuple(transform(strip(item)) for item in split(tuple.captures[1]::AbstractString, ','))
    end
end

function _no_overlap_rows(text, arrays, transform; limit=typemax(Int))
    rows = Union{String,Real,Tuple}[]
    for token in _top_level_tokens(replace(text, r"\)\s*\(" => ") ("))
        compact = match(r"\A[A-Za-z_][A-Za-z0-9_.-]*\[([^\]]*)\]\[([^\]]*)\]\z", token)
        if compact !== nothing && any(selector -> isempty(selector) || occursin("..", selector), compact.captures)
            matrix = _connection_matrix(token, arrays, transform)
            length(matrix) <= limit - length(rows) || throw(DimensionMismatch("too many noOverlap rows"))
            append!(rows, matrix)
        else
            append!(rows, _scheduling_list(token, arrays, transform; limit=limit-length(rows)))
        end
    end
    return rows
end

function _parse_scheduling_arguments(node, semantic, arrays, attributes)
    untyped() = (element = _core_element(node),)
    if semantic === :no_overlap
        _is_core_argument_shape(node, ("origins", "lengths", "zeroIgnored")) || return untyped()
        legacy = _child_text(node, "zeroIgnored"; required = false)
        haskey(attributes, "zeroIgnored") && !isnothing(legacy) &&
            throw(ArgumentError("noOverlap specifies zeroIgnored twice"))
        length_text = _child_text(node, "lengths")
        # Preserve the source spelling of exact rational dimensions.
        occursin(r"[0-9][./][0-9]", length_text) && return untyped()
        zero = pop!(attributes, "zeroIgnored", something(legacy, "true"))
        origin_text = _child_text(node, "origins")
        origins = _no_overlap_rows(origin_text, arrays, String)
        # A compact matrix selector can name either box rows or scalar tasks.
        # Only scalar lengths can select the flattened interpretation.
        compact_rows = !occursin('(', origin_text) && any(value -> value isa Tuple, origins)
        limit = compact_rows ? sum(value -> value isa Tuple ? length(value) : 1, origins) : length(origins)
        lengths = if all(value -> !(value isa Tuple), origins)
            _scheduling_list(length_text, arrays, _token; limit)
        else
            _no_overlap_rows(length_text, arrays, _token; limit)
        end
        if compact_rows && all(value -> !(value isa Tuple), lengths)
            origins = String[origin for row in origins for origin in (row isa Tuple ? row : (row,))]
        end
        return (; origins, lengths, zero_ignored = parse(Bool, lowercase(zero)))
    end

    children = EzXML.elements(node)
    tags = EzXML.nodename.(children)
    single = "condition" in tags
    ends_present = "ends" in tags
    expected = ["origins", "lengths"]
    ends_present && push!(expected, "ends")
    append!(expected, single ? ["heights", "condition"] : ["heights", "machines", "conditions"])
    tags == expected && isempty(_direct_text(node)) || return untyped()
    for (tag, child) in zip(tags, children)
        EzXML.haselement(child) && return untyped()
        if tag == "conditions"
            all(==("startIndex"), keys(_attributes(child))) || return untyped()
        else
            iszero(EzXML.countattributes(child)) || return untyped()
        end
    end
    origins = _expanded_tokens(_child_text(node, "origins"), arrays)
    lengths = _token.(_expanded_tokens(_child_text(node, "lengths"), arrays; limit=length(origins)))
    heights = _token.(_expanded_tokens(_child_text(node, "heights"), arrays; limit=length(origins)))
    common = (; origins, lengths, heights)
    if ends_present
        common = merge(common, (ends = _expanded_tokens(_child_text(node, "ends"), arrays),))
    end
    if single
        return merge(common, (condition = _counting_condition(_child_text(node, "condition")),))
    end
    machines = _expanded_tokens(_child_text(node, "machines"), arrays)
    condition_node = last(children)
    index = haskey(condition_node, "startIndex") ? _parse_integer_literal(condition_node["startIndex"]) : 0
    conditions = _counting_condition.(_top_level_tokens(
        replace(EzXML.nodecontent(condition_node), r"\)\s*\(" => ") (")))
    return merge(common, (; machines, conditions, start_index = index))
end

function _validate_scheduling_arguments(semantic, arguments)
    origins, lengths = arguments.origins, arguments.lengths
    if semantic === :no_overlap
        arguments.zero_ignored isa Bool || throw(ArgumentError("noOverlap zeroIgnored must be Boolean"))
        boxed = any(value -> value isa Tuple, origins) || any(value -> value isa Tuple, lengths)
        if boxed
            rank = isempty(origins) || !(first(origins) isa Tuple) ? 0 : length(first(origins))
            rank >= 2 && all(value -> value isa Tuple && length(value) == rank, origins) &&
                all(value -> value isa Tuple && length(value) == rank, lengths) ||
                throw(DimensionMismatch("noOverlap box dimensions differ"))
        end
        return _validate_scheduling_axes((origins, lengths))
    else
        axes = (origins, lengths, arguments.heights)
        hasproperty(arguments, :ends) && (axes = (axes..., arguments.ends))
        if hasproperty(arguments, :machines)
            axes = (axes..., arguments.machines)
            length(arguments.conditions) >= 2 && _is_xcsp_integer(arguments.start_index) ||
                throw(ArgumentError("cumulative requires at least two indexed machine conditions"))
            foreach(_validate_counting_condition, arguments.conditions)
        else
            _validate_counting_condition(arguments.condition)
        end
    end
    return _validate_scheduling_axes(axes)
end

function _validate_scheduling_axes(axes)
    count = length(first(axes))
    matching = true
    for axis in axes
        _has_compact_reference(axis) && return nothing
        matching &= length(axis) == count
    end
    count >= 2 || throw(ArgumentError("scheduling requires at least two tasks"))
    matching || throw(DimensionMismatch("scheduling task arrays differ"))
    return nothing
end

_schedule_value_text(value) = string(value)
_schedule_value_text(value::Tuple) = string('(', join(value, ','), ')')
_schedule_condition_text(condition) = "($(condition.operator),$(_counting_operand_text(condition.target)))"

function _write_scheduling!(io, semantic, arguments)
    _write_child!(io, "origins", _token_list(_schedule_value_text.(arguments.origins)))
    _write_child!(io, "lengths", _token_list(_schedule_value_text.(arguments.lengths)))
    semantic === :no_overlap && return nothing
    hasproperty(arguments, :ends) && _write_child!(io, "ends", _token_list(arguments.ends))
    _write_child!(io, "heights", _token_list(arguments.heights))
    if hasproperty(arguments, :machines)
        _write_child!(io, "machines", _token_list(arguments.machines))
        index = iszero(arguments.start_index) ? "" : " startIndex=\"$(arguments.start_index)\""
        conditions = _xml_escape(join(_schedule_condition_text.(arguments.conditions), ' '))
        println(io, "    <conditions$index>$conditions</conditions>")
    else
        _write_child!(io, "condition", _xml_escape(_schedule_condition_text(arguments.condition)))
    end
    return nothing
end

# One buffer per task, shared by the two scalar sweeps. Re-entering through
# a user-defined assignment must never overwrite an in-progress sweep.
mutable struct _ScheduleScratch
    events::Vector{Tuple{Int128,Int128}}
    busy::Bool
end
const _schedule_scratch = Base.OncePerTask{_ScheduleScratch}() do
    _ScheduleScratch(Tuple{Int128,Int128}[], false)
end

# Signed 64-bit inputs leave room for every endpoint, negated height and
# sum of up to typemax(Int) active heights. Wider inputs use the BigInt path.
function _schedule_int(value)
    typemin(Int64) <= value <= typemax(Int64) || return nothing
    return Int128(value)
end

function _schedule_operand(value, assignment)
    _is_xcsp_integer(value) && return _schedule_int(value)
    _is_scalar_reference(value) || return nothing
    return _schedule_int(_assigned_integer(assignment, value))
end

function _scalar_schedule!(events, args, assignment, ::Val{:no_overlap})
    valid = true
    for (name, length) in zip(args.origins, args.lengths)
        start = _schedule_int(_assigned_integer(assignment, name))
        width = _schedule_operand(length, assignment)
        (isnothing(start) || isnothing(width)) && return nothing
        valid &= width >= 0
        args.zero_ignored && iszero(width) && continue
        push!(events, (start, start + width))
    end
    valid || return false
    # Sorting by end as well puts strict zero-width tasks before tasks
    # starting at the same instant, but rejects them inside an active task.
    issorted(events) || sort!(events; alg=QuickSort)
    for i in 2:length(events)
        events[i-1][2] <= events[i][1] || return false
    end
    return true
end

function _scalar_schedule!(events, args, assignment, ::Val{:cumulative})
    valid = true
    for (i, (name, length, height)) in enumerate(zip(args.origins, args.lengths, args.heights))
        start = _schedule_int(_assigned_integer(assignment, name))
        width = _schedule_operand(length, assignment)
        load = _schedule_operand(height, assignment)
        (isnothing(start) || isnothing(width) || isnothing(load)) && return nothing
        stop = start + width
        valid &= width >= 0
        if hasproperty(args, :ends)
            valid &= stop == _assigned_integer(assignment, args.ends[i])
        end
        lower = max(Int128(0), start)
        lower < stop || continue
        push!(events, (lower, load), (stop, -load))
    end
    operator = args.condition.operator
    target = _schedule_operand(args.condition.target, assignment)
    isnothing(target) && return nothing
    # A single resource also applies its condition to the empty tail.
    valid && _compare_integer_condition(operator, 0, target) || return false
    sort!(events; alg=QuickSort)
    load = Int128(0)
    i = 1
    while i <= length(events)
        time = events[i][1]
        # All starts and ends at the same time form one change of load.
        while i <= length(events) && events[i][1] == time
            load += events[i][2]
            i += 1
        end
        _compare_integer_condition(operator, load, target) || return false
    end
    return true
end

function _try_scalar_schedule(args, assignment, mode)
    scratch = _schedule_scratch()
    scratch.busy && return nothing
    scratch.busy = true
    try
        return _scalar_schedule!(empty!(scratch.events), args, assignment, mode)
    finally
        scratch.busy = false
    end
end

function _no_overlap(arguments, assignment)
    if first(arguments.origins) isa Tuple
        starts = [Tuple(big(_assigned_integer(assignment, ref)) for ref in origin)
                  for origin in arguments.origins]
        box_widths = [Tuple(_integer_operand(value, assignment) for value in length)
                  for length in arguments.lengths]
        all(width -> all(>=(0), width), box_widths) || return false
        active = [i for i in eachindex(starts) if !arguments.zero_ignored || !any(iszero, box_widths[i])]
        for (position, i) in enumerate(active), j in view(active, 1:position-1)
            any(a + wa <= b || b + wb <= a
                for (a, wa, b, wb) in zip(starts[i], box_widths[i], starts[j], box_widths[j])) || return false
        end
        return true
    end
    result = _try_scalar_schedule(arguments, assignment, Val(:no_overlap))
    isnothing(result) || return result
    starts = [big(_assigned_integer(assignment, ref)) for ref in arguments.origins]
    widths = [_integer_operand(value, assignment) for value in arguments.lengths]
    all(>=(0), widths) || return false
    tasks = sort!([(start, start + width) for (start, width) in zip(starts, widths)
                   if !arguments.zero_ignored || !iszero(width)])
    return all(tasks[i-1][2] <= tasks[i][1] for i in 2:length(tasks))
end

function _check_cumulative_profile(jobs, condition, assignment; active_only)
    # Coalesce simultaneous ends and starts under the half-open interval rule.
    events = Dict{BigInt,Tuple{BigInt,Int}}()
    for (origin, length, height) in jobs
        lower, upper = max(big(0), origin), origin + length
        lower < upper || continue
        for (time, delta, active_delta) in ((lower, height, 1), (upper, -height, -1))
            previous, active = get(events, time, (big(0), 0))
            events[time] = (previous + delta, active + active_delta)
        end
    end
    load, active = big(0), 0
    # The single-resource condition also applies to the empty tail.
    valid = active_only || _satisfies_counting_condition(condition, load, assignment)
    for time in sort!(collect(keys(events)))
        delta, active_delta = events[time]
        load += delta
        active += active_delta
        if !active_only || active > 0
            valid &= _satisfies_counting_condition(condition, load, assignment)
        end
    end
    return valid
end

function _cumulative(arguments, assignment)
    if !hasproperty(arguments, :machines) && arguments.condition.operator in _RELATIONAL_OPERATORS
        result = _try_scalar_schedule(arguments, assignment, Val(:cumulative))
        isnothing(result) || return result
    end
    origins = [big(_assigned_integer(assignment, ref)) for ref in arguments.origins]
    lengths = [_integer_operand(value, assignment) for value in arguments.lengths]
    heights = [_integer_operand(value, assignment) for value in arguments.heights]
    ends_match = if hasproperty(arguments, :ends)
        ends = [_assigned_integer(assignment, ref) for ref in arguments.ends]
        all(origin + length == stop for (origin, length, stop) in zip(origins, lengths, ends))
    else
        true
    end
    jobs = zip(origins, lengths, heights)
    if hasproperty(arguments, :machines)
        indices = [big(_assigned_integer(assignment, ref)) - arguments.start_index + 1
                   for ref in arguments.machines]
        all(index -> 1 <= index <= length(arguments.conditions), indices) || return false
        groups = [Tuple{BigInt,BigInt,BigInt}[] for _ in arguments.conditions]
        for (index, job) in zip(indices, jobs)
            push!(groups[Int(index)], job)
        end
        # Resolve every variable operand before checking any resource.
        for condition in arguments.conditions
            _is_scalar_reference(condition.target) && _assigned_integer(assignment, condition.target)
        end
        valid = all(_check_cumulative_profile(group, condition, assignment; active_only = true)
                    for (group, condition) in zip(groups, arguments.conditions))
    else
        valid = _check_cumulative_profile(jobs, arguments.condition, assignment; active_only = false)
    end
    return ends_match && all(>=(0), lengths) && valid
end

"""
Check exact integer `noOverlap` or `cumulative` scheduling semantics for a named
assignment. Durations must be nonnegative. Cumulative conditions use integer
time from zero and the half-open intervals defined by the specification.
"""
function satisfies_scheduling(constraint::CoreConstraint, assignment)
    semantic = constraint.semantic
    arguments = constraint.arguments
    semantic in (:no_overlap, :cumulative) && !hasproperty(arguments, :element) &&
        all(name -> name in ("id", "class"), keys(constraint.attributes)) ||
        throw(ArgumentError("expected a typed integer scheduling constraint"))
    _validate_scheduling_arguments(semantic, arguments)
    return semantic === :no_overlap ? _no_overlap(arguments, assignment) :
           _cumulative(arguments, assignment)
end

@testitem "XCSP3-core constructs integer scheduling constraints from Julia declarations" tags=[:constraints, :scheduling, :core] begin
    using XCSP3: IntegerVariable, VariableArray

    wide = big(typemax(Int)) + 7
    origins = ["a", "b"]
    function no_overlap(id, origins, lengths; zero_ignored=true)
        return CoreConstraint(id, :no_overlap, (; origins, lengths, zero_ignored))
    end
    variables = [IntegerVariable(name, [0, 1, 2, wide, wide+1, wide+2])
        for name in ("a", "b", "d", "x", "y", "u", "v")]
    points = VariableArray("p", [2, 2], Dict{String,XCSP3.Domain}(), [0, 1, 2])
    declarations = XCSP3.AbstractVariable[variables..., points]

    tasks = Dict("a" => wide, "b" => wide+2, "d" => 2)
    mixed = Dict("x" => 0, "y" => 0, "u" => 1, "v" => 2, "d" => 2)
    boxes = Dict("p[0][0]" => 0, "p[0][1]" => 0, "p[1][0]" => 1, "p[1][1]" => 2)
    zero = Dict("a" => wide, "b" => wide+1)
    capacity = wide + 1
    cumulative = CoreConstraint("cumulative", :cumulative,
        (; origins, lengths=[2, 2], heights=[wide, 1],
            condition=(operator=:le, target=capacity)))
    cases = (
        (no_overlap("tasks", origins, [2, 2]), "<lengths>2 2</lengths>",
            tasks, true, merge(tasks, Dict("b" => wide+1)), false),
        (no_overlap("boxes", [("p[0][0]", "p[0][1]"), ("p[1][0]", "p[1][1]")], [(2, 2), (2, 2)]),
            "<origins>(p[0][0],p[0][1]) (p[1][0],p[1][1])</origins>",
            boxes, true, merge(boxes, Dict("p[1][1]" => 1)), false),
        (no_overlap("mixed_tasks", origins, [2, "d"]), "<lengths>2 d</lengths>",
            tasks, true, merge(tasks, Dict("b" => wide+1)), false),
        (no_overlap("mixed_boxes", [("x", "y"), ("u", "v")], [(2, 2), ("d", 2)]),
            "<lengths>(2,2) (d,2)</lengths>", mixed, true, merge(mixed, Dict("v" => 1)), false),
        (no_overlap("ignore_zero", origins, [2, 0]), "<lengths>2 0</lengths>",
            zero, true, merge(zero, Dict("b" => wide+2)), true),
        (no_overlap("strict_zero", origins, [2, 0]; zero_ignored=false), "zeroIgnored=\"false\"",
            zero, false, merge(zero, Dict("b" => wide+2)), true),
        (cumulative, "<condition>(le,$capacity)</condition>",
            zero, true, merge(zero, Dict("b" => wide)), true),
    )
    for (constraint, fragment, first, feasible_first, second, feasible_second) in cases
        @test validate_core_constraint(constraint)
        source = Instance(; type="CSP", variables=declarations, constraints=[constraint])
        xml = write_instance(source)
        @test occursin(fragment, xml)
        for replay in (parse_instance(xml), parse_instance_json(write_instance_json(source)))
            rule = only(replay.constraints)
            @test rule == constraint
            @test satisfies_scheduling(rule, first) == feasible_first
            @test satisfies_scheduling(rule, second) == feasible_second
        end
    end
    limited = CoreConstraint("limited", :cumulative,
        merge(cumulative.arguments, (condition=(operator=:le, target=wide),)))
    reduced = Instance(; type="CSP", variables=declarations, constraints=[limited])
    @test !satisfies_scheduling(only(parse_instance(write_instance(reduced)).constraints), zero)
end

@testitem "XCSP3 integer packing and scheduling" tags=[:constraints, :scheduling, :core] begin
    using XCSP3

    decode(body) = only(parse_core_constraints("<constraints>$body</constraints>"))
    @test decode("<noOverlap><origins>a b</origins><lengths>2x2</lengths></noOverlap>") ==
        decode("<noOverlap><origins>a b</origins><lengths>2 2</lengths></noOverlap>")
    cumulative_lengths(lengths, heights) = decode("""
        <cumulative><origins>a b</origins><lengths>$lengths</lengths>
          <heights>$heights</heights><condition>(le,4)</condition></cumulative>
        """)
    @test cumulative_lengths("2x2", "3x2") == cumulative_lengths("2 2", "3 3")
    @test_throws DimensionMismatch decode(
        "<noOverlap><origins>a b</origins><lengths>2x999999999</lengths></noOverlap>")
    @test_throws DimensionMismatch cumulative_lengths("2x999999999", "3x2")
    @test_throws DimensionMismatch cumulative_lengths("2x2", "3x999999999")
    disjunctive = decode("<noOverlap><origins>a b</origins><lengths>4 d</lengths></noOverlap>")
    strict = decode("""
    <noOverlap zeroIgnored="false"><origins>a b</origins><lengths>4 d</lengths></noOverlap>
    """)
    legacy = decode("""
    <noOverlap><origins>a b</origins><lengths>4 d</lengths><zeroIgnored>false</zeroIgnored></noOverlap>
    """)
    @test strict == legacy
    @test occursin("zeroIgnored=\"false\"", write_core_constraints([strict]))
    for (a,b,d) in Iterators.product(-1:3,-1:3,0:2)
        assignment = Dict("a"=>a, "b"=>b, "d"=>d)
        expected = a + 4 <= b || b + d <= a
        @test satisfies_scheduling(disjunctive, assignment) == (d == 0 || expected)
        @test satisfies_scheduling(strict, assignment) == expected
    end
    @test !satisfies_scheduling(disjunctive, Dict("a"=>0,"b"=>4,"d"=>-1))
    limit = big(typemax(Int)) + 2
    @test satisfies_scheduling(strict, Dict("a"=>limit,"b"=>limit+4,"d"=>2))

    boxes = decode("""
    <noOverlap zeroIgnored="false">
      <origins>(x1,y1)(x2,y2)</origins><lengths>(2,2)(w,2)</lengths>
    </noOverlap>
    """)
    @test satisfies_scheduling(boxes, Dict("x1"=>0,"y1"=>0,"x2"=>1,"y2"=>2,"w"=>2))
    @test !satisfies_scheduling(boxes, Dict("x1"=>0,"y1"=>0,"x2"=>1,"y2"=>1,"w"=>0))
    @test_throws DimensionMismatch decode(
        "<noOverlap><origins>(a,b)(c,d,e)</origins><lengths>(1,1)(2,2)</lengths></noOverlap>")

    cumulative = decode("""
    <cumulative><origins>a b</origins><lengths>d e</lengths>
      <heights>3 h</heights><condition>(le,k)</condition></cumulative>
    """)
    for (a,b,d,e,h) in Iterators.product(-2:2,-2:2,0:2,0:2,(-1,2))
        assignment = Dict("a"=>a,"b"=>b,"d"=>d,"e"=>e,"h"=>h,"k"=>3)
        expected = all((a <= t < a+d ? 3 : 0) + (b <= t < b+e ? h : 0) <= 3 for t in 0:5)
        @test satisfies_scheduling(cumulative, assignment) == expected
    end
    terminal = decode("""
    <cumulative><origins>a b</origins><lengths>1 1</lengths><heights>2 2</heights>
      <condition>(eq,2)</condition></cumulative>
    """)
    @test !satisfies_scheduling(terminal, Dict("a"=>0,"b"=>1))

    machines = decode("""
    <cumulative><origins>a b</origins><lengths>1 2</lengths><ends>ea eb</ends><heights>2 3</heights>
      <machines>ma mb</machines><conditions startIndex="8">(eq,2)(in,2..3)</conditions></cumulative>
    """)
    assignment = Dict("a"=>limit,"b"=>limit,"ea"=>limit+1,"eb"=>limit+2,"ma"=>8,"mb"=>9)
    @test satisfies_scheduling(machines, assignment)
    @test !satisfies_scheduling(machines, merge(assignment, Dict("mb"=>8)))
    @test !satisfies_scheduling(machines, merge(assignment, Dict("mb"=>7)))
    @test !satisfies_scheduling(machines, merge(assignment, Dict("eb"=>limit+1)))
    @test satisfies_scheduling(machines, merge(assignment, Dict("ma"=>9,"b"=>limit+1,"eb"=>limit+3)))

    for constraint in (disjunctive, strict, boxes, cumulative, machines)
        @test validate_core_constraint(constraint)
        @test only(parse_core_constraints(write_core_constraints([constraint]))) == constraint
    end

    instance = parse_instance("""
    <instance format="XCSP3" type="COP">
      <variables><array id="s" size="[2]">0..2</array></variables>
      <constraints>
        <noOverlap><origins>s[]</origins><lengths>1x2</lengths></noOverlap>
        <cumulative><origins>s[]</origins><lengths>1x2</lengths><heights>1x2</heights>
           <condition>(in,set(0,1))</condition></cumulative>
      </constraints><objectives><minimize type="sum">s[]</minimize></objectives>
    </instance>
    """)
    result = IntegerSolution(:optimum, ["s[0]","s[1]"], [0,1]; cost=1)
    @test verify_solution(instance, result; optimality_budget=9, time_limit_sec = 60.0).optimality === :proven
    @test !verify_solution(instance, IntegerSolution(:solution, ["s[0]","s[1]"], [0,0]; cost=0)).feasible
end

@testitem "Scheduling sweeps preserve exact arithmetic and isolate tasks" tags=[:constraints, :scheduling, :core] begin
    origins = ["a", "b", "c"]
    unary = CoreConstraint(nothing, :no_overlap, (; origins, lengths=[2, 0, 3], zero_ignored=false))
    resource = CoreConstraint(nothing, :cumulative, (; origins, lengths=[2, 0, 3],
        heights=[3, 10, 3], condition=(operator=:le, target=3)))
    separated = Dict("a"=>0, "b"=>2, "c"=>2)
    overlap = Dict("a"=>0, "b"=>1, "c"=>1)
    for rule in (unary, resource)
        @test satisfies_scheduling(rule, separated)
        @test !satisfies_scheduling(rule, overlap)
        @test_throws KeyError satisfies_scheduling(rule, Dict("a"=>0, "b"=>2))
        @test satisfies_scheduling(rule, separated)
        for start in (typemax(Int)-2, big(2)^150)
            @test satisfies_scheduling(rule, Dict("a"=>start, "b"=>start+2, "c"=>start+2))
            @test !satisfies_scheduling(rule, Dict("a"=>start, "b"=>start+1, "c"=>start+1))
        end
    end
    # More than one machine word of concurrent load, including the negation
    # of typemin(Int) when a negative-height job finishes.
    extreme = CoreConstraint(nothing, :cumulative, (; origins, lengths=[2, 2, 1],
        heights=[typemax(Int), typemax(Int), typemin(Int)],
        condition=(operator=:le, target=typemax(Int))))
    @test !satisfies_scheduling(extreme, Dict("a"=>0, "b"=>0, "c"=>0))
    @test satisfies_scheduling(extreme, Dict("a"=>0, "b"=>1, "c"=>1))
    # Simultaneous events must be checked together even for a nonmonotone
    # condition. Zero is also checked after the last task.
    forbidden = CoreConstraint(nothing, :cumulative, (; origins, lengths=[1, 1, 1],
        heights=[3, -2, 1], condition=(operator=:ne, target=-2)))
    @test satisfies_scheduling(forbidden, Dict("a"=>0, "b"=>0, "c"=>1))
    @test !satisfies_scheduling(forbidden, Dict("a"=>-1, "b"=>0, "c"=>1))

    tasks = map(1:12) do i
        Threads.@spawn begin
            rule = isodd(i) ? unary : resource
            assignment = i % 3 == 0 ? overlap : separated
            all(_ -> satisfies_scheduling(rule, assignment) == (i % 3 != 0), 1:64)
        end
    end
    @test all(fetch, tasks)
end
