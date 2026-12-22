const _POINT_RELATIONS = (:b, :eq, :a)
const _ALLEN_CONVERSE = (eq = :eq, p = :pi, pi = :p, m = :mi, mi = :m, o = :oi, oi = :o,
    s = :si, si = :s, d = :di, di = :d, f = :fi, fi = :f)

struct _QualitativeSlot
    name::String
    kind::Symbol
    first::Int
    last::Int
end

abstract type _TemporalConstraint end

struct _TemporalComparison <: _TemporalConstraint
    kind::Symbol
    left::_QualitativeSlot
    right::_QualitativeSlot
    relations::Vector{Symbol}
end

struct _TemporalDifference <: _TemporalConstraint
    from::Int
    to::Int
    intervals::Vector{_RealInterval}
end

struct _TemporalEdge
    from::Int
    to::Int
    bound::_RealNumber
    strict::Bool
end

"""A contradictory cycle in the fixed and selected edges of a branch prefix."""
struct TemporalConflict
    prefix::Vector{Int}
    cycle::Vector{Int}
end

"""An ordered cover of the temporal disjunctions by contradictory prefixes."""
struct TemporalInfeasibilityProof
    conflicts::Vector{TemporalConflict}
end

_temporal_before(left, right) = _TemporalEdge(right, left, 0, true)
_temporal_equal(left, right) = [_TemporalEdge(left, right, 0, false), _TemporalEdge(right, left, 0, false)]

function _qualitative_variables(instance, layouts, max_variables, kinds)
    names = Set{String}()
    declarations = Dict{String,GenericVariable}()
    slots = _QualitativeSlot[]
    coordinates = 1 # The distinguished origin, shared by all unary differences.
    function add(name, kind)
        _is_scalar_reference(name) || throw(ArgumentError("invalid XCSP3 qualitative variable name $name"))
        left = Base.Checked.checked_add(coordinates, 1)
        right = Base.Checked.checked_add(left, Int(kind === :interval))
        push!(slots, _QualitativeSlot(name, kind, left, right))
        coordinates = right
    end
    for variable in instance.variables
        variable isa GenericVariable && variable.kind in kinds ||
            throw(ArgumentError("expected XCSP3 qualitative variable kinds $kinds"))
        id, element, kind = variable.id, variable.element, variable.kind
        _symbolic_atom(id)
        id in names && throw(ArgumentError("duplicate XCSP3 qualitative declaration $id"))
        push!(names, id)
        array = element.tag == "array"
        attributes = array ? ("id", "type", "size", "startIndex", "as") : ("id", "type", "as")
        (array || element.tag == "var") && isempty(element.children) && isempty(element.text) &&
            get(element.attributes, "id", nothing) == id && get(element.attributes, "type", nothing) == String(kind) &&
            all(name -> name in attributes, keys(element.attributes)) ||
            throw(ArgumentError("qualitative variables require an implicit domain"))
        alias = get(element.attributes, "as", nothing)
        source = variable
        if !isnothing(alias)
            source = get(declarations, alias, nothing)
            !isnothing(source) && source.kind === kind && source.element.tag == element.tag &&
                !haskey(source.element.attributes, "as") ||
                throw(ArgumentError("qualitative alias $id requires an earlier matching concrete declaration"))
        end
        declarations[id] = variable
        if !array
            max_variables > 0 || throw(ArgumentError("XCSP3 qualitative variable budget exceeded"))
            max_variables -= 1
            add(id, kind)
            continue
        end
        layout = get(layouts, id, nothing)
        original = get(layouts, source.id, nothing)
        !isnothing(layout) && !isnothing(original) && layout.dimensions == original.dimensions ||
            throw(ArgumentError("qualitative array $id requires a matching shape"))
        count = prod(big, layout.dimensions)
        count <= max_variables || throw(ArgumentError("XCSP3 qualitative variable budget exceeded"))
        max_variables -= Int(count)
        for indices in CartesianIndices(Tuple(layout.dimensions))
            actual = Base.Checked.checked_add.(Tuple(layout.starts), Tuple(indices) .- 1)
            add(id * join("[$i]" for i in actual), kind)
        end
    end
    isempty(slots) && throw(ArgumentError("an XCSP3 qualitative instance needs at least one variable"))
    return (; slots, coordinates)
end

function _temporal_constraint(source, framework, slots, layouts)
    allowed = framework == "TCSP" ? (:dbd,) : (:point, :interval)
    source isa GenericConstraint && source.semantic in allowed ||
        throw(ArgumentError("unsupported XCSP3 constraint in the temporal profile"))
    element = source.element
    kind = source.semantic
    children = element.children
    [child.tag for child in children] == ["scope", kind === :dbd ? "intervals" : "relation"] &&
        isempty(element.text) && all(name -> name in ("id", "class"), keys(element.attributes)) &&
        all(child -> isempty(child.attributes) && isempty(child.children), children) ||
        throw(ArgumentError("invalid XCSP3 temporal constraint structure"))
    scope = _parsed_scalar_list(first(children).text, layouts)
    scope === nothing && throw(ArgumentError("invalid XCSP3 variable scope"))
    length(scope) in (kind === :dbd ? (1, 2) : (2,)) &&
        all(name -> haskey(slots, name), scope) || throw(ArgumentError("invalid XCSP3 temporal scope"))
    variables = [slots[name] for name in scope]
    expected = kind === :interval ? :interval : :point
    all(slot -> slot.kind === expected, variables) || throw(ArgumentError("temporal scope has incompatible variable kinds"))
    if kind === :dbd
        intervals = _real_intervals(last(children).text; ordered = false)
        isempty(intervals) && throw(ArgumentError("a difference constraint needs at least one interval"))
        from = length(scope) == 1 ? 1 : first(variables).first
        return _TemporalDifference(from, last(variables).first, intervals)
    end
    relations = unique(Symbol.(split(last(children).text)))
    vocabulary = kind === :point ? _POINT_RELATIONS : keys(_ALLEN_CONVERSE)
    all(relation -> relation in vocabulary, relations) || throw(ArgumentError("unknown temporal base relation"))
    return _TemporalComparison(kind, variables..., relations)
end

function _allen_edges(relation, left, right)
    if relation in (:pi, :mi, :oi, :si, :di, :fi)
        return _allen_edges(getproperty(_ALLEN_CONVERSE, relation), right, left)
    end
    a, b = left.first, left.last
    c, d = right.first, right.last
    relation === :p && return [_temporal_before(b, c)]
    relation === :m && return _temporal_equal(b, c)
    relation === :o && return [_temporal_before(a, c), _temporal_before(c, b), _temporal_before(b, d)]
    relation === :s && return [_temporal_equal(a, c); _temporal_before(b, d)]
    relation === :d && return [_temporal_before(c, a), _temporal_before(b, d)]
    relation === :f && return [_temporal_before(c, a); _temporal_equal(b, d)]
    return [_temporal_equal(a, c); _temporal_equal(b, d)] # eq
end

function _temporal_choices(constraint::_TemporalComparison)
    (; kind, left, right, relations) = constraint
    length(relations) == (kind === :point ? length(_POINT_RELATIONS) : length(_ALLEN_CONVERSE)) && return [_TemporalEdge[]]
    if kind === :point
        a, b = left.first, right.first
        return [r === :eq ? _temporal_equal(a, b) :
            [_temporal_before((r === :b ? (a, b) : (b, a))...)] for r in relations]
    end
    return [_allen_edges(relation, left, right) for relation in relations]
end

struct _TemporalSearchLimit <: Exception
    status::Symbol
end

function _temporal_potentials(edges, coordinates, check_time!, step!)
    distances = fill(zero(_RealNumber), coordinates)
    strict_steps = zeros(Int, coordinates)
    predecessors = zeros(Int, coordinates)
    changed = 0
    for _ in 1:coordinates
        check_time!()
        changed = 0
        for (index, edge) in pairs(edges)
            step!()
            candidate = distances[edge.from] + edge.bound
            strict_count = strict_steps[edge.from] + Int(edge.strict)
            if candidate < distances[edge.to] || (candidate == distances[edge.to] && strict_count > strict_steps[edge.to])
                distances[edge.to] = candidate
                strict_steps[edge.to] = strict_count
                predecessors[edge.to] = index
                changed = edge.to
            end
        end
        iszero(changed) && return (; distances, strict_steps)
    end
    # A relaxation on the final pass certifies a negative cycle in the
    # lexicographic weights, including a zero-weight cycle with a strict edge.
    vertex = changed
    for _ in 1:coordinates
        check_time!()
        vertex = edges[predecessors[vertex]].from
    end
    cycle = Int[]
    current = vertex
    while true
        check_time!()
        index = predecessors[current]
        push!(cycle, index)
        current = edges[index].from
        current == vertex && break
    end
    return (; cycle = reverse!(cycle))
end

function _temporal_witness(plan, edges, potentials, step!)
    (; distances, strict_steps) = potentials
    epsilon = one(_RealNumber)
    for edge in edges
        step!()
        slack = edge.bound + distances[edge.from] - distances[edge.to]
        displacement = strict_steps[edge.from] - strict_steps[edge.to]
        if slack > 0 && displacement > 0
            epsilon = min(epsilon, slack / (big(displacement) + 1))
        end
    end
    origin = first(distances) - epsilon * first(strict_steps)
    point = [value - epsilon * strict - origin for (value, strict) in zip(distances, strict_steps)]
    all(slot -> slot.kind === :point || point[slot.first] < point[slot.last], plan.slots) &&
        all(constraint -> _temporal_holds(constraint, point), plan.constraints) ||
        error("the difference graph returned an invalid XCSP3 temporal witness")
    return Dict(slot.name => (slot.kind === :point ? point[slot.first] :
        (point[slot.first], point[slot.last])) for slot in plan.slots)
end

"""
    solve_temporal(instance; max_variables=10000, max_edges=100000,
        max_branches=10000, max_steps=100000, time_limit_sec=1.0)

Solve point and Allen-interval `QSTR`, and unary or binary `TCSP` differences.
Search disjunctions with exact rational difference constraints, pruning any
prefix with a negative cycle. The output preserves source names. Strict
inequalities are represented symbolically during search. A finite rational
perturbation of the final potentials yields the verified witness. The branch
budget includes the mandatory root and each explored prefix. Step limits
bound edge scans and yield no infeasibility proof. An infeasible result
includes a certificate of contradictory prefixes covering all alternatives.
"""
function solve_temporal(instance::Instance; max_variables::Integer = 10000, max_edges::Integer = 100000,
    max_branches::Integer = 10000, max_steps::Integer = 100000, time_limit_sec::Real = 1.0)
    started = time_ns()
    for bound in (max_branches, max_steps)
        _is_xcsp_integer(bound) && 0 <= bound <= typemax(Int) || throw(ArgumentError("invalid XCSP3 temporal search budget"))
    end
    !(time_limit_sec isa Bool) && isfinite(time_limit_sec) && time_limit_sec >= 0 ||
        throw(ArgumentError("invalid time budget"))
    plan = _prepare_temporal(instance, max_variables, max_edges)
    space = prod(group -> big(length(group)), plan.choices; init = big(1))
    visited = 0
    steps = 0
    pruned = 0
    status = :infeasible
    assignment = nothing
    conflicts = TemporalConflict[]
    check_time!() = (time_ns() - started) / 1e9 < time_limit_sec || throw(_TemporalSearchLimit(:time_limit))
    function step!()
        steps < max_steps || throw(_TemporalSearchLimit(:step_limit))
        steps += 1
        steps % 128 == 0 && check_time!()
        return nothing
    end
    function check_branch!(edges)
        visited < max_branches || throw(_TemporalSearchLimit(:branch_limit))
        visited += 1
        return _temporal_potentials(edges, plan.coordinates, check_time!, step!)
    end
    if !iszero(space)
        try
            edges = copy(plan.fixed)
            root = check_branch!(edges)
            if hasproperty(root, :cycle)
                pruned = 1
                push!(conflicts, TemporalConflict(Int[], root.cycle))
            elseif isempty(plan.choices)
                assignment = _temporal_witness(plan, edges, root, step!)
                status = :feasible
            else
                depth = 1
                count = length(plan.choices)
                positions = ones(Int, count)
                before = fill(length(edges), count)
                while depth > 0
                    group = plan.choices[depth]
                    if positions[depth] > length(group)
                        depth -= 1
                        iszero(depth) && break
                        resize!(edges, before[depth])
                        positions[depth] += 1
                        continue
                    end
                    append!(edges, group[positions[depth]])
                    potentials = check_branch!(edges)
                    if hasproperty(potentials, :cycle)
                        pruned += 1
                        push!(conflicts, TemporalConflict(positions[1:depth], potentials.cycle))
                        resize!(edges, before[depth])
                        positions[depth] += 1
                    elseif depth == count
                        assignment = _temporal_witness(plan, edges, potentials, step!)
                        status = :feasible
                        break
                    else
                        depth += 1
                        positions[depth] = 1
                        before[depth] = length(edges)
                    end
                end
            end
        catch error
            error isa _TemporalSearchLimit || rethrow()
            status = error.status
        end
    end
    proof = status === :infeasible ? TemporalInfeasibilityProof(conflicts) : nothing
    return (; status, assignment, proof, infeasibility_proven = status === :infeasible, visited,
        search_space = space, pruned, edge_scans = steps)
end

function _temporal_choices(constraint::_TemporalDifference)
    return map(constraint.intervals) do interval
        edges = _TemporalEdge[]
        isnothing(interval.lower) || push!(edges, _TemporalEdge(constraint.to, constraint.from, -interval.lower, interval.open_lower))
        isnothing(interval.upper) || push!(edges, _TemporalEdge(constraint.from, constraint.to, interval.upper, interval.open_upper))
        edges
    end
end

function _prepare_temporal(instance, max_variables, max_edges)
    instance.type in ("QSTR", "TCSP") && (isnothing(instance.objectives) || isempty(instance.objectives)) ||
        throw(ArgumentError("expected an XCSP3 temporal satisfaction instance"))
    for limit in (max_variables, max_edges)
        _is_xcsp_integer(limit) && 0 <= limit <= typemax(Int) || throw(ArgumentError("invalid XCSP3 temporal budget"))
    end
    layouts = _solution_array_layouts(instance)
    kinds = instance.type == "TCSP" ? (:point,) : (:point, :interval)
    (; slots, coordinates) = _qualitative_variables(instance, layouts, max_variables, kinds)
    index = Dict(slot.name => slot for slot in slots)
    constraints = _TemporalConstraint[_temporal_constraint(source, instance.type, index, layouts) for source in instance.constraints]
    fixed = [_temporal_before(slot.first, slot.last) for slot in slots if slot.kind === :interval]
    remaining = max_edges - length(fixed)
    choices = Vector{Vector{_TemporalEdge}}[]
    for constraint in constraints
        options = _temporal_choices(constraint)
        any(isempty, options) && continue # A completely unbounded interval satisfies the union.
        if length(options) == 1
            append!(fixed, only(options))
        else
            push!(choices, options)
        end
        remaining -= sum(length, options; init = 0)
        remaining >= 0 || throw(ArgumentError("XCSP3 temporal input edge budget exceeded"))
    end
    remaining >= 0 || throw(ArgumentError("XCSP3 temporal input edge budget exceeded"))
    sort!(choices; by = length)
    return (; slots, coordinates, constraints, fixed, choices)
end

function _verify_temporal_cycle(edges, cycle, step!)
    isempty(cycle) && return false
    first_vertex = 0
    current = 0
    bound = zero(_RealNumber)
    strict = false
    for (position, index) in pairs(cycle)
        step!()
        1 <= index <= length(edges) || return false
        edge = edges[index]
        if position == 1
            first_vertex = edge.from
        elseif current != edge.from
            return false
        end
        current = edge.to
        bound += edge.bound
        strict |= edge.strict
    end
    return current == first_vertex && (bound < 0 || (iszero(bound) && strict))
end

"""
    verify_temporal_infeasibility(instance, proof; max_variables=10000, max_edges=100000,
        max_branches=10000, max_steps=100000, time_limit_sec=1.0)

Check that contradictory prefixes cover every combination of temporal
alternatives and that each selected source cycle has negative weight or zero
weight with a strict edge. The branch budget counts certified prefixes, and
the step budget counts prefix choices and cycle edges.
"""
function verify_temporal_infeasibility(instance::Instance, proof::TemporalInfeasibilityProof;
    max_variables::Integer = 10000, max_edges::Integer = 100000, max_branches::Integer = 10000,
    max_steps::Integer = 100000, time_limit_sec::Real = 1.0)
    started = time_ns()
    _validate_valued_search_limits(max_steps, time_limit_sec)
    _is_xcsp_integer(max_branches) && 0 <= max_branches <= typemax(Int) ||
        throw(ArgumentError("invalid XCSP3 temporal proof branch budget"))
    length(proof.conflicts) <= max_branches || return false
    plan = _prepare_temporal(instance, max_variables, max_edges)
    steps = 0
    check_time!() = (time_ns() - started) / 1e9 < time_limit_sec || throw(_TemporalSearchLimit(:time_limit))
    function step!()
        steps < max_steps || throw(_TemporalSearchLimit(:step_limit))
        steps += 1
        steps % 128 == 0 && check_time!()
        return nothing
    end
    try
        check_time!()
        space = big(1)
        for group in plan.choices
            check_time!()
            space *= length(group)
        end
        iszero(space) && return isempty(proof.conflicts)
        covered = big(0)
        edges = copy(plan.fixed)
        for conflict in proof.conflicts
            check_time!()
            length(conflict.prefix) <= length(plan.choices) || return false
            resize!(edges, length(plan.fixed))
            rank = big(0)
            width = space
            for (depth, position) in pairs(conflict.prefix)
                step!()
                group = plan.choices[depth]
                1 <= position <= length(group) || return false
                width = div(width, length(group))
                rank += (position - 1) * width
                append!(edges, group[position])
            end
            rank == covered && _verify_temporal_cycle(edges, conflict.cycle, step!) || return false
            covered += width
        end
        check_time!()
        return covered == space
    catch failure
        failure isa _TemporalSearchLimit || rethrow()
        return false
    end
end

function _allen_relation(a, b, c, d)
    if a > c
        return getproperty(_ALLEN_CONVERSE, _allen_relation(c, d, a, b))
    elseif a == c
        return b == d ? :eq : b < d ? :s : :si
    end
    b < c && return :p
    b == c && return :m
    b < d && return :o
    return b == d ? :fi : :di
end

function _temporal_holds(constraint::_TemporalComparison, coordinates)
    (; left, right) = constraint
    a, b = coordinates[left.first], coordinates[right.first]
    relation = if constraint.kind === :point
        a == b ? :eq : a < b ? :b : :a
    else
        _allen_relation(a, coordinates[left.last], b, coordinates[right.last])
    end
    return relation in constraint.relations
end

function _temporal_holds(constraint::_TemporalDifference, coordinates)
    difference = coordinates[constraint.to] - coordinates[constraint.from]
    return any(constraint.intervals) do interval
        (isnothing(interval.lower) || (interval.open_lower ? difference > interval.lower : difference >= interval.lower)) &&
            (isnothing(interval.upper) || (interval.open_upper ? difference < interval.upper : difference <= interval.upper))
    end
end

_temporal_number(value) = value isa Union{Integer,Rational,AbstractFloat} && !(value isa Bool) && isfinite(value)

"""Verify a temporal witness of rational points and ordered pairs of interval endpoints."""
function verify_temporal_solution(instance::Instance, assignment::AbstractDict;
    max_variables::Integer = 10000, max_edges::Integer = 100000)
    plan = _prepare_temporal(instance, max_variables, max_edges)
    length(assignment) == length(plan.slots) || return false
    coordinates = fill(zero(_RealNumber), plan.coordinates)
    for slot in plan.slots
        value = get(assignment, slot.name, nothing)
        if slot.kind === :point
            _temporal_number(value) || return false
            coordinates[slot.first] = _RealNumber(value)
        else
            value isa Tuple && length(value) == 2 && all(_temporal_number, value) && first(value) < last(value) || return false
            coordinates[slot.first], coordinates[slot.last] = _RealNumber.(value)
        end
    end
    return all(constraint -> _temporal_holds(constraint, coordinates), plan.constraints)
end

@testitem "XCSP3 point, Allen and temporal difference networks" tags=[:temporal, :solver] begin
    using XCSP3

    function fixture(variables, constraints; framework = "QSTR")
        parse_instance("""
            <instance format="XCSP3" type="$framework"><variables>$variables</variables>
              <constraints>$constraints</constraints></instance>
            """)
    end
    function relation(tag, lhs, rhs, labels)
        "<$tag><scope>$lhs $rhs</scope><relation>$labels</relation></$tag>"
    end
    function authored(tag, labels)
        name = String(tag)
        element(name, value) = CoreElement(name, Dict{String,String}(), value, CoreElement[])
        variables = [GenericVariable(id, tag,
            CoreElement("var", Dict("id"=>id, "type"=>name), "", CoreElement[])) for id in ("x", "y")]
        node = CoreElement(name, Dict{String,String}(), "", [element("scope", "x y"), element("relation", labels)])
        source = Instance(; type="QSTR", variables, constraints=[GenericConstraint(nothing, name, tag, node)])
        return source, parse_instance(write_instance(source; preserve_structure=false))
    end
    dbd(scope, ranges) = "<dbd><scope>$scope</scope><intervals>$ranges</intervals></dbd>"
    allen = (
        ("eq", (0,2), (0,2)), ("p", (0,1), (2,3)), ("pi", (2,3), (0,1)),
        ("m", (0,1), (1,2)), ("mi", (1,2), (0,1)), ("o", (0,2), (1,3)),
        ("oi", (1,3), (0,2)), ("s", (0,1), (0,2)), ("si", (0,2), (0,1)),
        ("d", (1,2), (0,3)), ("di", (0,3), (1,2)), ("f", (1,3), (0,3)), ("fi", (0,3), (1,3)),
    )
    intervals = "<var id=\"x\" type=\"interval\"/><var id=\"y\" type=\"interval\"/>"
    for (family, variant) in ((:interval, :implicit_domain), (:interval, :allen_relation_union),
            (:qualitative_reasoning, :allen_intervals))
        @test :exact_temporal_difference_graph in coverage_entry(family, variant).execution_profiles
    end
    for (labels, _, _) in allen
        source, model = authored(:interval, labels)
        witness = solve_temporal(model; time_limit_sec = 60)
        @test witness.status === :feasible && verify_temporal_solution(model, witness.assignment)
        @test verify_temporal_solution(source, witness.assignment)
        for (reference, a, b) in allen
            @test verify_temporal_solution(model, Dict("x" => a, "y" => b)) == (labels == reference)
        end
        @test !verify_temporal_solution(model, Dict("x" => (0,0), "y" => (0,2)))
    end
    duplicate = fixture(intervals, relation("interval", "x", "y", "o oi") * relation("interval", "x", "y", "m eq"))
    result = solve_temporal(duplicate; time_limit_sec = 60)
    @test result.infeasibility_proven && result.pruned > 0
    reflexive = fixture(intervals, relation("interval", "x", "x", "m"))
    @test solve_temporal(reflexive; time_limit_sec = 60).infeasibility_proven
    empty_relation = fixture(intervals, relation("interval", "x", "y", ""))
    @test solve_temporal(empty_relation; time_limit_sec = 60).infeasibility_proven

    points = "<var id=\"x\" type=\"point\"/><var id=\"y\" type=\"point\"/>"
    for (family, variant) in ((:point, :implicit_domain), (:point, :base_relation_union),
            (:qualitative_reasoning, :points))
        @test :exact_temporal_difference_graph in coverage_entry(family, variant).execution_profiles
    end
    union_source, union_model = authored(:point, "b eq")
    union_replay = parse_instance_json(write_instance_json(union_model; preserve_structure=false))
    for model in (union_source, union_model, union_replay)
        @test verify_temporal_solution(model, Dict("x" => 1//3, "y" => 1//3))
        @test verify_temporal_solution(model, Dict("x" => 1//3, "y" => 2//3))
        @test !verify_temporal_solution(model, Dict("x" => 2//3, "y" => 1//3))
        @test verify_temporal_solution(model, solve_temporal(model; time_limit_sec=60).assignment)
    end
    strict = fixture(points, relation("point", "x", "y", "b") * relation("point", "y", "x", "b"))
    @test solve_temporal(strict; time_limit_sec = 60).infeasibility_proven
    @test solve_temporal(strict; max_steps = 0, time_limit_sec = 60).status === :step_limit
    @test solve_temporal(strict; time_limit_sec = 0).status === :time_limit
    arrays = "<array id=\"a\" type=\"point\" size=\"[2]\" startIndex=\"2\"/>" *
        "<array id=\"b\" type=\"point\" size=\"[2]\" startIndex=\"5\" as=\"a\"/>"
    group = """<block><group><point><scope>%0 %1</scope><relation>b</relation></point>
        <args>a[2] b[5]</args><args>a[3] b[6]</args></group></block>"""
    model = fixture(arrays, group)
    roundtrip = parse_instance_json(write_instance_json(model))
    result = solve_temporal(roundtrip; time_limit_sec = 60)
    @test verify_temporal_solution(model, result.assignment)
    @test result.assignment["a[2]"] < result.assignment["b[5]"]
    @test result.assignment["a[3]"] < result.assignment["b[6]"]
    @test_throws ArgumentError solve_temporal(model; max_variables = 3)

    constraints = dbd("x", "[1/3,1/3]") * dbd("y", "[2/3,2/3]") * dbd("x y", "[2,3] ]0,1/3[ [1/3,1/3]")
    for (family, variant) in ((:dbd, :unary_interval_union), (:dbd, :binary_interval_union),
            (:tcsp, :rational_difference_network))
        @test :exact_temporal_difference_graph in coverage_entry(family, variant).execution_profiles
    end
    parsed = fixture(points, constraints; framework = "TCSP")
    declared = Instance(; type="TCSP", variables=parsed.variables, constraints=parsed.constraints)
    bounded = parse_instance(write_instance(declared; preserve_structure=false))
    exact = solve_temporal(bounded; time_limit_sec = 60)
    @test exact.assignment == Dict("x" => 1//3, "y" => 2//3) && exact.pruned == 2
    @test exact.search_space == 3 && exact.visited == 4
    @test verify_temporal_solution(bounded, exact.assignment)
    @test verify_temporal_solution(declared, exact.assignment)
    @test !verify_temporal_solution(bounded, Dict("x"=>1//3, "y"=>1//3))
    limited = solve_temporal(bounded; max_branches = 3, time_limit_sec = 60)
    @test limited.status === :branch_limit && !limited.infeasibility_proven
    @test_throws ArgumentError solve_temporal(bounded; max_edges = 4)

    tiny = "1/$(big(10)^45)"
    narrow = fixture(points, dbd("x", "[0,0]") * dbd("x y", "]0,$tiny["); framework = "TCSP")
    exact = solve_temporal(narrow; time_limit_sec = 60)
    @test exact.assignment["x"] == 0 && 0 < exact.assignment["y"] < 1//big(10)^45
    @test verify_temporal_solution(narrow, exact.assignment)
    overlap = fixture(points, dbd("y", "[1,1]") * dbd("y", "[2,4] [0,3]"); framework = "TCSP")
    typed_overlap = Instance(; type="TCSP", variables=overlap.variables, constraints=overlap.constraints)
    replay_overlap = parse_instance(write_instance(typed_overlap; preserve_structure=false))
    overlap_witness = solve_temporal(replay_overlap; time_limit_sec = 60)
    @test overlap_witness.assignment["y"] == 1
    @test verify_temporal_solution(typed_overlap, overlap_witness.assignment)
    @test !verify_temporal_solution(typed_overlap, Dict("x"=>0, "y"=>5))
    @test_throws ArgumentError solve_temporal(fixture(points, dbd("x y x", "[0,1]"); framework = "TCSP"))
    @test_throws ArgumentError solve_temporal(fixture(intervals, relation("point", "x", "y", "a")))
end

@testitem "XCSP3 temporal search agrees with finite enumeration on closed difference networks" tags=[:temporal, :solver] begin
    using XCSP3

    difference(from, to, ranges) = "<dbd><scope>$from $to</scope><intervals>" *
        join(("[$(first(range)),$(last(range))]" for range in ranges), ' ') * "</intervals></dbd>"
    allowed = ((-2:-1, 2:3), (0:0,), (1:2,))
    triples = Iterators.product(0:3, 0:3, 0:3)
    for (between_xy, between_yz, between_zx) in Iterators.product(allowed, allowed, allowed)
        expected = any(triples) do (x,y,z)
            any(interval -> y-x in interval, between_xy) && any(interval -> z-y in interval, between_yz) &&
                any(interval -> x-z in interval, between_zx)
        end
        model = parse_instance("""
            <instance type="TCSP"><variables><var id="x" type="point"/><var id="y" type="point"/>
            <var id="z" type="point"/></variables><constraints>
            $(join("<dbd><scope>$name</scope><intervals>[0,3]</intervals></dbd>" for name in ("x","y","z")))
            $(difference("x","y",between_xy))$(difference("y","z",between_yz))$(difference("z","x",between_zx))
            </constraints></instance>
            """)
        result = solve_temporal(model; time_limit_sec = 60)
        @test result.status === (expected ? :feasible : :infeasible)
        @test !expected || verify_temporal_solution(model, result.assignment)
        @test expected ? isnothing(result.proof) :
            verify_temporal_infeasibility(model, result.proof; time_limit_sec = 60)
    end
end

@testitem "XCSP3 temporal infeasibility certificates check cycles and complete prefix coverage" tags=[:temporal] begin
    points = """<var id="x" type="point"/><var id="y" type="point"/>"""
    variables = [GenericVariable(id, :point,
        CoreElement("var", Dict("id"=>id, "type"=>"point"), "", CoreElement[])) for id in ("x", "y")]
    constraints = [GenericConstraint(nothing, "point", :point,
        CoreElement("point", Dict{String,String}(), "",
            [CoreElement("scope", Dict{String,String}(), scope, CoreElement[]),
                CoreElement("relation", Dict{String,String}(), "b", CoreElement[])])) for scope in ("x y", "y x")]
    authored = Instance(; type="QSTR", variables, constraints)
    strict = parse_instance(write_instance(authored; preserve_structure=false))
    @test !verify_temporal_solution(strict, Dict("x"=>0, "y"=>1))
    root = solve_temporal(strict; time_limit_sec = 60)
    conflict = only(root.proof.conflicts)
    @test root.infeasibility_proven && isempty(conflict.prefix) && length(conflict.cycle) == 2
    @test verify_temporal_infeasibility(strict, root.proof; max_steps = 2, time_limit_sec = 60)
    @test !verify_temporal_infeasibility(strict, root.proof; max_steps = 1, time_limit_sec = 60)
    @test !verify_temporal_infeasibility(strict, root.proof; time_limit_sec = 0)
    @test isnothing(solve_temporal(strict; max_steps = 0, time_limit_sec = 60).proof)
    forged = TemporalInfeasibilityProof([TemporalConflict(Int[], [0, last(conflict.cycle)])])
    @test !verify_temporal_infeasibility(strict, forged; time_limit_sec = 60)

    xml = """
        <instance type="TCSP"><variables>$points</variables><constraints>
          <dbd><scope>x</scope><intervals>[0,0]</intervals></dbd>
          <dbd><scope>y</scope><intervals>[1,1]</intervals></dbd>
          <dbd><scope>x y</scope><intervals>[0,0] [2,2]</intervals></dbd>
          <dbd><scope>x y</scope><intervals>[0,0] [1,1]</intervals></dbd>
        </constraints></instance>
        """
    source = parse_instance(xml)
    declared = Instance(; type="TCSP", variables=source.variables, constraints=source.constraints)
    for model in (source, declared, parse_instance_json(write_instance_json(declared)),
            parse_instance(write_instance(declared; preserve_structure=false)))
        result = solve_temporal(model; time_limit_sec = 60)
        @test !verify_temporal_solution(model, Dict("x"=>0, "y"=>1))
        @test result.infeasibility_proven && result.search_space == 4 && result.visited == 3
        @test [item.prefix for item in result.proof.conflicts] == [[1], [2]]
        @test verify_temporal_infeasibility(model, result.proof; max_branches = 2, time_limit_sec = 60)
        @test !verify_temporal_infeasibility(model, result.proof; max_branches = 1, time_limit_sec = 60)
        @test !verify_temporal_infeasibility(model, TemporalInfeasibilityProof(result.proof.conflicts[1:1]); time_limit_sec = 60)
        @test !verify_temporal_infeasibility(model, TemporalInfeasibilityProof(reverse(result.proof.conflicts)); time_limit_sec = 60)
        satisfied = parse_instance(replace(xml, "<scope>y</scope><intervals>[1,1]" =>
            "<scope>y</scope><intervals>[0,0]"))
        @test !verify_temporal_infeasibility(satisfied, result.proof; time_limit_sec = 60)
    end
    empty = parse_instance("""
        <instance type="QSTR"><variables>$points</variables><constraints>
          <point><scope>x y</scope><relation/></point>
        </constraints></instance>
        """)
    vacuous = solve_temporal(empty; max_branches = 0, max_steps = 0, time_limit_sec = 60)
    @test vacuous.infeasibility_proven && isempty(vacuous.proof.conflicts)
    @test verify_temporal_infeasibility(empty, vacuous.proof; max_branches = 0, max_steps = 0, time_limit_sec = 60)
end
