_packing_coefficients(node, count) = _read_instantiation_values(EzXML.nodecontent(node), count)

function _packing_has_real_coefficients(node)
    # Preserve exact real literals and references for the real compiler.
    real_coefficient = r"\A(?:[+-]?[0-9]+[./][0-9]+(?:x[0-9]+)?|[A-Za-z][A-Za-z_0-9]*(?:\[[^\]]*\])*)\z"
    return any(token -> occursin(real_coefficient, token), split(EzXML.nodecontent(node)))
end

function _parse_packing_arguments(node, semantic, arrays, attributes)
    untyped() = (element = _core_element(node),)
    all(name -> name in ("id", "class"), keys(attributes)) || return untyped()
    children = EzXML.elements(node)
    tags = EzXML.nodename.(children)
    shape = if semantic === :knapsack
        tags == ["list", "weights", "condition", "profits", "condition"]
    else
        length(tags) == 3 && tags[1:2] == ["list", "sizes"] &&
            last(tags) in ("condition", "limits", "loads", "conditions")
    end
    shape && isempty(_direct_text(node)) || return untyped()
    for (tag, child) in zip(tags, children)
        EzXML.haselement(child) && return untyped()
        allowed = tag == "conditions" ? ("startIndex",) : ()
        all(name -> name in allowed, keys(_attributes(child))) || return untyped()
    end
    list = _parsed_scalar_list(EzXML.nodecontent(first(children)), arrays)
    isnothing(list) && return untyped()
    if semantic === :knapsack
        (_packing_has_real_coefficients(children[2]) || _packing_has_real_coefficients(children[4])) && return untyped()
        weights = _packing_coefficients(children[2], length(list))
        profits = _packing_coefficients(children[4], length(list))
        return (; list, weights, profits,
            weight_condition = _counting_condition(EzXML.nodecontent(children[3])),
            profit_condition = _counting_condition(EzXML.nodecontent(children[5])))
    end
    _packing_has_real_coefficients(children[2]) && return untyped()
    sizes = _packing_coefficients(children[2], length(list))
    mode = Symbol(last(tags))
    condition_node = last(children)
    text = EzXML.nodecontent(condition_node)
    if mode === :conditions
        starts = _node_exact_index(condition_node, "startIndex")
        conditions = _counting_condition.(_top_level_tokens(replace(text, r"\)\s*\(" => ") (")))
        return (; list, sizes, mode, conditions, start_index = starts)
    elseif mode === :condition
        conditions = [_counting_condition(text)]
    else
        operator = mode === :limits ? :le : :eq
        conditions = [(; operator, target = _counting_atom(token)) for token in _counting_tokens(text, arrays)]
    end
    return (; list, sizes, mode, conditions, start_index = 0)
end

function _validate_packing_arguments(semantic, arguments)
    n = length(arguments.list)
    n >= 2 && all(_is_scalar_reference, arguments.list) ||
        throw(ArgumentError("packing requires at least two scalar variables"))
    if semantic === :knapsack
        length(arguments.weights) == length(arguments.profits) == n ||
            throw(DimensionMismatch("knapsack requires one weight and profit per variable"))
        all(_is_xcsp_integer, arguments.weights) && all(_is_xcsp_integer, arguments.profits) ||
            throw(ArgumentError("knapsack weights and profits must be integers"))
        _validate_counting_condition(arguments.weight_condition)
        _validate_counting_condition(arguments.profit_condition)
        return nothing
    end
    length(arguments.sizes) == n || throw(DimensionMismatch("binPacking requires one size per item"))
    all(_is_xcsp_integer, arguments.sizes) || throw(ArgumentError("binPacking sizes must be integers"))
    mode, conditions = arguments.mode, arguments.conditions
    mode in (:condition, :conditions, :limits, :loads) && _is_xcsp_integer(arguments.start_index) ||
        throw(ArgumentError("invalid binPacking condition mode or offset"))
    (mode === :condition ? length(conditions) == 1 : length(conditions) >= 2) ||
        throw(DimensionMismatch("invalid number of binPacking conditions"))
    mode === :conditions || iszero(arguments.start_index) ||
        throw(ArgumentError("only indexed binPacking conditions carry an offset"))
    foreach(_validate_counting_condition, conditions)
    if mode in (:limits, :loads)
        comparison = mode === :limits ? :le : :eq
        all(condition -> condition.operator === comparison, conditions) ||
            throw(ArgumentError("binPacking limits or loads have an inconsistent comparison"))
    end
    return nothing
end

function _write_packing!(io, semantic, arguments)
    _write_child!(io, "list", _token_list(arguments.list))
    if semantic === :knapsack
        _write_child!(io, "weights", _token_list(arguments.weights))
        _write_child!(io, "condition", _xml_escape(_schedule_condition_text(arguments.weight_condition)))
        _write_child!(io, "profits", _token_list(arguments.profits))
        _write_child!(io, "condition", _xml_escape(_schedule_condition_text(arguments.profit_condition)))
        return nothing
    end
    _write_child!(io, "sizes", _token_list(arguments.sizes))
    mode, conditions = arguments.mode, arguments.conditions
    if mode === :conditions
        start = iszero(arguments.start_index) ? "" : " startIndex=\"$(arguments.start_index)\""
        text = _xml_escape(join(_schedule_condition_text.(conditions), ' '))
        println(io, "    <conditions$start>$text</conditions>")
    elseif mode === :condition
        _write_child!(io, "condition", _xml_escape(_schedule_condition_text(only(conditions))))
    else
        _write_child!(io, String(mode), _token_list([condition.target for condition in conditions]))
    end
    return nothing
end

# Each product of two machine integers fits in Int128. The sum need not,
# so restart with the exact implementation if either accumulation overflows.
function _native_knapsack(args, assignment)
    weight = profit = Int128(0)
    for (name, w, p) in zip(args.list, args.weights, args.profits)
        x = _as_machine_integer(_assigned_integer(assignment, name))
        wi, pi = _as_machine_integer(w), _as_machine_integer(p)
        (isnothing(x) || isnothing(wi) || isnothing(pi)) && return nothing
        weight, overflow_w = Base.add_with_overflow(weight, Int128(x) * wi)
        profit, overflow_p = Base.add_with_overflow(profit, Int128(x) * pi)
        (overflow_w || overflow_p) && return nothing
    end
    return _satisfies_counting_condition(args.weight_condition, weight, assignment) &
           _satisfies_counting_condition(args.profit_condition, profit, assignment)
end

mutable struct _BinScratch
    loads::Dict{Int,Int128}
    busy::Bool
end
const _bin_scratch = Base.OncePerTask{_BinScratch}() do
    _BinScratch(Dict{Int,Int128}(), false)
end

function _native_bin_packing(args, assignment)
    scratch = _bin_scratch()
    scratch.busy && return nothing
    scratch.busy = true
    try
        loads = empty!(scratch.loads)
        for (name, size) in zip(args.list, args.sizes)
            key = _as_machine_integer(_assigned_integer(assignment, name))
            amount = _as_machine_integer(size)
            (isnothing(key) || isnothing(amount)) && return nothing
            # At most typemax(Int) terms of machine width contribute to a bin.
            loads[key] = get(loads, key, Int128(0)) + amount
        end
        return _check_bin_loads(args, loads, assignment)
    finally
        scratch.busy = false
    end
end

function _satisfies_bin_packing(arguments, bins, assignment)
    loads = Dict{BigInt,BigInt}()
    for (bin, size) in zip(bins, arguments.sizes)
        loads[bin] = get(loads, bin, big(0)) + size
    end
    return _check_bin_loads(arguments, loads, assignment)
end

function _check_bin_loads(arguments, loads, assignment)
    conditions = arguments.conditions
    if arguments.mode === :condition
        condition = only(conditions)
        return all(_satisfies_counting_condition(condition, load, assignment) for load in values(loads))
    end

    return _check_indexed_bins(arguments, loads, assignment, _first_bin(arguments.start_index))
end

# Widen the index before adding the number of bins, including near typemax(Int).
_first_bin(index::Int) = Int128(index)
_first_bin(index::Integer) = big(index)

function _check_indexed_bins(arguments, loads, assignment, first_bin)
    conditions = arguments.conditions
    end_bin = first_bin + length(conditions)
    all(bin -> first_bin <= bin < end_bin, keys(loads)) || return false
    for condition in conditions
        _is_scalar_reference(condition.target) && _assigned_integer(assignment, condition.target)
    end
    if arguments.mode === :conditions
        return all(_satisfies_counting_condition(condition, get(loads, first_bin + index - 1, 0), assignment)
                   for (index, condition) in enumerate(conditions))
    end
    # The specification quantifies over occupied bins for limits and loads.
    return all(_satisfies_counting_condition(conditions[Int(bin - first_bin + 1)], load, assignment)
               for (bin, load) in loads)
end

"""Check an integer binPacking or knapsack constraint against a named assignment."""
function satisfies_packing(constraint::CoreConstraint, assignment)
    semantic = constraint.semantic
    arguments = constraint.arguments
    semantic in (:bin_packing, :knapsack) && !hasproperty(arguments, :element) &&
        all(name -> name in ("id", "class"), keys(constraint.attributes)) ||
        throw(ArgumentError("expected a typed integer binPacking or knapsack"))
    _validate_packing_arguments(semantic, arguments)
    result = semantic === :bin_packing ? _native_bin_packing(arguments, assignment) :
             _native_knapsack(arguments, assignment)
    isnothing(result) || return result
    assigned = [big(_assigned_integer(assignment, name)) for name in arguments.list]
    semantic === :bin_packing && return _satisfies_bin_packing(arguments, assigned, assignment)
    weight = sum(value * coefficient for (value, coefficient) in zip(assigned, arguments.weights))
    profit = sum(value * coefficient for (value, coefficient) in zip(assigned, arguments.profits))
    return _satisfies_counting_condition(arguments.weight_condition, weight, assignment) &
           _satisfies_counting_condition(arguments.profit_condition, profit, assignment)
end

@testitem "XCSP3-core constructs integer packing constraints from Julia declarations" tags=[:constraints, :packing, :core] begin
    using XCSP3: IntegerVariable

    wide = big(typemax(Int)) + 7
    list = ["a", "b"]
    sizes = [wide, 1]
    bound(operator, target) = (; operator, target)
    function packing(id, mode, conditions)
        return CoreConstraint(id, :bin_packing, (; list, sizes, mode, conditions, start_index=0))
    end
    uniform = packing("uniform", :condition, [bound(:le, wide)])
    limits = packing("limits", :limits, [bound(:le, wide), bound(:le, "k")])
    loads = packing("loads", :loads, [bound(:eq, wide), bound(:eq, "k")])
    knapsack = CoreConstraint("bag", :knapsack,
        (; list, weights=sizes, profits=[wide, -1],
            weight_condition=bound(:le, wide+1), profit_condition=bound(:ge, wide-1)))
    variables = [IntegerVariable(name, [0, 1]) for name in ("a", "b", "k")]
    split = Dict("a" => 0, "b" => 1, "k" => 1)
    together = merge(split, Dict("b" => 0))
    cases = (
        (uniform, "<condition>(le,$wide)</condition>", split, together),
        (limits, "<limits>$wide k</limits>", split, together),
        (loads, "<loads>$wide k</loads>", split, together),
        (knapsack, "<profits>$wide -1</profits>",
            Dict("a" => 1, "b" => 1), Dict("a" => 0, "b" => 1)),
    )
    for (constraint, fragment, feasible, infeasible) in cases
        @test validate_core_constraint(constraint)
        source = Instance(; type="CSP", variables, constraints=[constraint])
        xml = write_instance(source)
        @test occursin(fragment, xml)
        for replay in (parse_instance(xml), parse_instance_json(write_instance_json(source)))
            rule = only(replay.constraints)
            @test rule == constraint
            @test satisfies_packing(rule, feasible)
            @test !satisfies_packing(rule, infeasible)
        end
    end
end

@testitem "XCSP3 integer binPacking and knapsack" tags=[:constraints, :packing, :core] begin
    using XCSP3

    decode(body) = only(parse_core_constraints("<constraints>$body</constraints>"))
    huge = big(typemax(Int)) + 3
    uniform = decode("<binPacking><list>a b c</list><sizes>2 1 3</sizes><condition>(le,k)</condition></binPacking>")
    capacities = decode("<binPacking><list>a b c</list><sizes>2 1 3</sizes><limits>4 k</limits></binPacking>")
    loads = decode("<binPacking><list>a b c</list><sizes>2 1 3</sizes><loads>p q</loads></binPacking>")
    indexed = decode("""
    <binPacking><list>a b c</list><sizes>2 1 3</sizes>
      <conditions startIndex="-1">(in,2..2) (le,k)</conditions>
    </binPacking>
    """)
    knapsack = decode("""
    <knapsack><list>a b c</list><weights>2 3 4</weights><condition>(le,k)</condition>
      <profits>4 -2 1</profits><condition>(ge,p)</condition></knapsack>
    """)
    for constraint in (uniform, capacities, loads, indexed, knapsack)
        @test validate_core_constraint(constraint)
        @test parse_core_constraints(write_core_constraints([constraint])) == [constraint]
    end
    for values in Iterators.product(ntuple(_ -> 0:2, 3)...)
        assignment = Dict("a"=>values[1],"b"=>values[2],"c"=>values[3],"k"=>3,"p"=>3,"q"=>3)
        load(bin) = sum(size for (value,size) in zip(values,(2,1,3)) if bin == value; init=0)
        @test satisfies_packing(uniform, assignment) == all(load(bin) <= 3 for bin in Set(values))
        @test satisfies_packing(capacities, assignment) ==
            (all(value <= 1 for value in values) && load(0) <= 4 && load(1) <= 3)
        @test satisfies_packing(loads, assignment) ==
            (all(value <= 1 for value in values) && all(load(bin)==3 for bin in Set(values)))
        @test satisfies_packing(knapsack, assignment) ==
            (2 * values[1] + 3 * values[2] + 4 * values[3] <= 3 &&
             4 * values[1] - 2 * values[2] + values[3] >= 3)
    end

    @test satisfies_packing(indexed, Dict("a"=>-1,"b"=>0,"c"=>0,"k"=>4))
    @test !satisfies_packing(indexed, Dict("a"=>0,"b"=>0,"c"=>0,"k"=>6))
    @test !satisfies_packing(indexed, Dict("a"=>-1,"b"=>0,"c"=>1,"k"=>4))
    # The two list forms apply the paper's occupied-bin quantifier.
    @test satisfies_packing(loads, Dict("a"=>0,"b"=>0,"c"=>0,"p"=>6,"q"=>7))
    unused_limit = decode("<binPacking><list>a b c</list><sizes>2 1 3</sizes><limits>6 k</limits></binPacking>")
    @test satisfies_packing(unused_limit, Dict("a"=>0,"b"=>0,"c"=>0,"k"=>-1))
    same = decode("<binPacking><list>a b</list><sizes>$huge $huge</sizes><condition>(le,k)</condition></binPacking>")
    @test satisfies_packing(same, Dict("a"=>huge,"b"=>huge,"k"=>2huge))
    @test !satisfies_packing(same, Dict("a"=>huge,"b"=>huge,"k"=>2huge-1))
    weighted = decode("""
    <knapsack><list>a b</list><weights>$huge 1</weights><condition>(eq,k)</condition>
      <profits>2 3</profits><condition>(in,set(7,8))</condition></knapsack>
    """)
    @test satisfies_packing(weighted, Dict("a"=>2,"b"=>1,"k"=>2huge+1))
    @test_throws DimensionMismatch decode("<binPacking><list>a b</list><sizes>2x99999999999</sizes><condition>(eq,1)</condition></binPacking>")
    @test_throws DimensionMismatch decode("<knapsack><list>a b</list><weights>1</weights><condition>(ge,1)</condition><profits>2 3</profits><condition>(eq,1)</condition></knapsack>")

    model = parse_instance("""
    <instance format="XCSP3" type="COP">
      <variables><array id="x" size="[2]">0..1</array></variables>
      <constraints>
        <binPacking><list>x[]</list><sizes>1x2</sizes><condition>(le,1)</condition></binPacking>
        <knapsack><list>x[]</list><weights>2 1</weights><condition>(le,2)</condition>
          <profits>2 1</profits><condition>(ge,1)</condition></knapsack>
      </constraints>
      <objectives><minimize type="sum"><list>x[]</list><coeffs>2 1</coeffs></minimize></objectives>
    </instance>
    """)
    names = ["x[0]","x[1]"]
    @test verify_solution(model, IntegerSolution(:optimum,names,[0,1];cost=1);optimality_budget=4, time_limit_sec = 60.0).optimality === :proven
    @test verify_solution(model, IntegerSolution(:optimum,names,[1,0];cost=2);optimality_budget=4, time_limit_sec = 60.0).optimality === :refuted
end

@testitem "Packing widens bin indices and falls back on exact dot product overflow" tags=[:constraints, :packing, :core] begin
    list = ["x", "y", "z"]
    maximum_int = typemax(Int)
    bound(operator, target) = (; operator, target)
    amounts = fill(maximum_int, 3)
    large = Dict(name=>maximum_int for name in list)
    expected = 3 * big(maximum_int)^2
    for (weights, profits, total_weight, total_profit) in (
            (amounts, ones(Int, 3), expected, 3big(maximum_int)),
            (ones(Int, 3), -amounts, 3big(maximum_int), -expected))
        bag = CoreConstraint(nothing, :knapsack, (; list, weights, profits,
            weight_condition=bound(:eq, total_weight), profit_condition=bound(:eq, total_profit)))
        @test satisfies_packing(bag, large)
        @test !satisfies_packing(bag, merge(large, Dict("z"=>maximum_int-1)))
    end
    bins = CoreConstraint(nothing, :bin_packing, (; list, sizes=amounts, mode=:conditions,
        conditions=[bound(:eq, 3big(maximum_int)), bound(:eq, big(0))], start_index=maximum_int))
    @test satisfies_packing(bins, large)
    @test !satisfies_packing(bins, merge(large, Dict("x"=>0)))
    @test_throws KeyError satisfies_packing(bins, Dict("x"=>0))
    @test satisfies_packing(bins, large)
    compact = CoreConstraint(nothing, :bin_packing, (; list, sizes=[1, 2, 3], mode=:condition,
        conditions=[bound(:le, 3)], start_index=0))
    tasks = map(1:10) do i
        Threads.@spawn begin
            assignment = Dict("x"=>0, "y"=>0, "z"=>i % 2)
            all(_ -> satisfies_packing(compact, assignment) == isodd(i), 1:32)
        end
    end
    @test all(fetch, tasks)
end
