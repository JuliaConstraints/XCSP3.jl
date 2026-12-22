const _RCC8_LABELS = ("dc", "ec", "po", "tpp", "nttp", "tppi", "ntppi", "eq")
const _RCC8_DC = 0x01
const _RCC8_EQ = 0x80
const _RCC8_ANY = 0xff
# Bodirsky and Wölfl, IJCAI 2011, Table 1. The NTPP label is nttp in XCSP3.
const _RCC8_COMPOSITION = UInt8[
    255 31 31 31 31 1 1 1
    103 175 31 30 28 3 1 2
    103 103 255 28 28 103 103 4
    1 3 31 24 16 175 103 8
    1 1 31 16 16 31 255 16
    103 102 100 172 28 96 64 32
    103 100 100 100 252 64 64 64
    1 2 4 8 16 32 64 128
]

_rcc8_converse(mask) = (mask & 0x87) | ((mask & 0x18) << 2) | ((mask & 0x60) >> 2)
_rcc8_atom_index(mask) = trailing_zeros(mask) + 1
_rcc8_lowest_atom(mask) = mask & -mask

"""RCC8 composition revisions ending in a contradiction or a complete atomic split."""
struct RCC8Refutation
    revisions::Vector{NTuple{3,Int}}
    split::Union{Nothing,Tuple{Int,Int}}
    children::Vector{RCC8Refutation}
end

RCC8Refutation(revisions = NTuple{3,Int}[]) = RCC8Refutation(revisions, nothing, RCC8Refutation[])

function _rcc8_mask(label)
    index = findfirst(==(label), _RCC8_LABELS)
    return isnothing(index) ? 0x00 : 0x01 << (index - 1)
end

function _rcc8_compose(left, right)
    result = 0x00
    while !iszero(left)
        i = _rcc8_atom_index(left)
        left &= left - 0x01
        remaining = right
        while !iszero(remaining)
            j = _rcc8_atom_index(remaining)
            remaining &= remaining - 0x01
            result |= _RCC8_COMPOSITION[i, j]
            result == _RCC8_ANY && return result
        end
    end
    return result
end

_has_region_variables(instance) = any(variable -> variable isa GenericVariable && variable.kind === :region, instance.variables)

function _prepare_rcc8(instance, max_variables, max_pairs)
    instance.type == "QSTR" && (isnothing(instance.objectives) || isempty(instance.objectives)) ||
        throw(ArgumentError("expected an XCSP3 RCC8 satisfaction instance"))
    for limit in (max_variables, max_pairs)
        _is_xcsp_integer(limit) && 0 <= limit <= typemax(Int) || throw(ArgumentError("invalid XCSP3 RCC8 input budget"))
    end
    layouts = _solution_array_layouts(instance)
    slots = _qualitative_variables(instance, layouts, max_variables, (:region,)).slots
    names = [slot.name for slot in slots]
    length(names) * big(length(names) - 1) ÷ 2 <= max_pairs ||
        throw(ArgumentError("XCSP3 RCC8 pair budget exceeded"))
    index = Dict(name => i for (i, name) in enumerate(names))
    restrictions = Tuple{Int,Int,UInt8}[]
    for source in instance.constraints
        source isa GenericConstraint && source.semantic === :region ||
            throw(ArgumentError("unsupported XCSP3 constraint in the RCC8 profile"))
        element = source.element
        children = element.children
        [child.tag for child in children] == ["scope", "relation"] && isempty(element.text) &&
            get(element.attributes, "type", nothing) == "rcc8" &&
            all(name -> name in ("id", "class", "type"), keys(element.attributes)) &&
            all(child -> isempty(child.attributes) && isempty(child.children), children) ||
            throw(ArgumentError("invalid XCSP3 RCC8 constraint structure"))
        scope = _parsed_scalar_list(first(children).text, layouts)
        !isnothing(scope) && length(scope) == 2 && all(name -> haskey(index, name), scope) ||
            throw(ArgumentError("invalid XCSP3 RCC8 scope"))
        allowed = 0x00
        for label in split(last(children).text)
            atom = _rcc8_mask(label)
            iszero(atom) && throw(ArgumentError("unknown XCSP3 RCC8 base relation $label"))
            allowed |= atom
        end
        push!(restrictions, (index[first(scope)], index[last(scope)], allowed))
    end
    return (; names, restrictions)
end

function _rcc8_components(domains)
    n = size(domains, 1)
    component = zeros(Int, n)
    members = Vector{Int}[]
    for i in 1:n
        iszero(component[i]) || continue
        group = [i]
        push!(members, group)
        component[i] = length(members)
        for j in group
            for k in 1:n
                if iszero(component[k]) && domains[j, k] != _RCC8_ANY
                    component[k] = component[i]
                    push!(group, k)
                end
            end
        end
        sort!(group)
    end
    return component, members
end

function _rcc8_set!(domains, i, j, mask)
    domains[i, j] = mask
    domains[j, i] = _rcc8_converse(mask)
    return nothing
end

function _rcc8_source_domains(plan)
    n = length(plan.names)
    domains = fill(_RCC8_ANY, n, n)
    for i in axes(domains, 1)
        domains[i, i] = _RCC8_EQ
    end
    for (i, j, allowed) in plan.restrictions
        _rcc8_set!(domains, i, j, domains[i, j] & allowed)
    end
    return domains
end

function _rcc8_restore!(domains, trail, mark)
    while length(trail) > mark
        i, j, previous = pop!(trail)
        _rcc8_set!(domains, i, j, previous)
    end
    return nothing
end

function _rcc8_closure!(domains, trail, queue, component, members, revisions, check!)
    pending = Set(queue)
    function revise!(i, j, k)
        check!()
        old = domains[i, k]
        mask = old & _rcc8_compose(domains[i, j], domains[j, k])
        if mask != old
            push!(revisions, (i, j, k))
            iszero(mask) && return false
            push!(trail, (i, k, old))
            _rcc8_set!(domains, i, k, mask)
            pair = minmax(i, k)
            if !(pair in pending)
                push!(pending, pair)
                push!(queue, pair)
            end
        end
        return true
    end
    for pair in queue
        delete!(pending, pair)
        i, j = pair
        for k in members[component[i]]
            (k == i || k == j) && continue
            revise!(i, j, k) && revise!(j, i, k) || return false
        end
    end
    return true
end

function _rcc8_next_pair(domains, group)
    width = 9
    pair = nothing
    for q in 2:length(group), p in 1:(q-1)
        i, j = group[p], group[q]
        mask = domains[i, j]
        count = count_ones(mask)
        if 1 < count < width
            width = count
            pair = (i, j, mask)
            width == 2 && return pair
        end
    end
    return pair
end

function _rcc8_verify(plan, witness, check!, check_time!)
    (; names, restrictions) = plan
    length(witness) == length(names) || return false
    n = length(names)
    atoms = Matrix{UInt8}(undef, n, n)
    for (i, name) in enumerate(names)
        check_time!()
        row = get(witness, name, nothing)
        row isa AbstractDict || return false
        length(row) == n || return false
        for (j, other) in enumerate(names)
            label = get(row, other, nothing)
            label isa AbstractString || return false
            atom = _rcc8_mask(label)
            iszero(atom) && return false
            atoms[i, j] = atom
        end
    end
    for i in 1:n
        atoms[i, i] == _RCC8_EQ || return false
        for j in (i+1):n
            atoms[j, i] == _rcc8_converse(atoms[i, j]) || return false
        end
    end
    for (i, j, allowed) in restrictions
        iszero(atoms[i, j] & allowed) && return false
    end
    # The RCC8 cycle and converse laws give all six orientations from one check.
    for k in 3:n
        check_time!()
        for j in 2:(k-1), i in 1:(j-1)
            a, b, c = atoms[i, j], atoms[j, k], atoms[i, k]
            # Any triad containing two DC pairs is allowed.
            ((a == _RCC8_DC && b == _RCC8_DC) ||
                (c == _RCC8_DC && (a == _RCC8_DC || b == _RCC8_DC))) && continue
            check!()
            iszero(_RCC8_COMPOSITION[_rcc8_atom_index(a), _rcc8_atom_index(b)] & c) && return false
        end
    end
    return true
end

"""
    verify_rcc8_solution(instance, assignment; max_variables=10000, max_pairs=100000)

Check that the assignment gives one RCC8 base relation for every ordered pair
of source variables and forms a consistent atomic scenario satisfying the
original XCSP3 constraints. Each row is keyed by the second variable's name.
"""
function verify_rcc8_solution(instance::Instance, assignment::AbstractDict;
    max_variables::Integer = 10000, max_pairs::Integer = 100000)
    plan = _prepare_rcc8(instance, max_variables, max_pairs)
    return _rcc8_verify(plan, assignment, Returns(nothing), Returns(nothing))
end

struct _RCC8SearchLimit <: Exception
    status::Symbol
end

"""
    verify_rcc8_infeasibility(instance, proof; max_variables=10000, max_pairs=100000,
        max_branches=10000, max_checks=100000, time_limit_sec=1.0)

Replay the RCC8 composition revisions against the source relations and check
that every split covers all remaining base relations. Each leaf must derive
an empty relation. Return false for a malformed proof or an exhausted budget.
"""
function verify_rcc8_infeasibility(instance::Instance, proof::RCC8Refutation;
    max_variables::Integer = 10000, max_pairs::Integer = 100000,
    max_branches::Integer = 10000, max_checks::Integer = 100000, time_limit_sec::Real = 1.0)
    started = time_ns()
    _validate_valued_search_limits(max_checks, time_limit_sec)
    _is_xcsp_integer(max_branches) && 0 <= max_branches <= typemax(Int) ||
        throw(ArgumentError("invalid XCSP3 RCC8 proof branch budget"))
    plan = _prepare_rcc8(instance, max_variables, max_pairs)
    domains = _rcc8_source_domains(plan)
    n = length(plan.names)
    trail = Tuple{Int,Int,UInt8}[]
    visited = 0
    checks = 0
    expired() = (time_ns() - started) / 1e9 >= time_limit_sec
    leaf(node) = isnothing(node.split) && isempty(node.children)
    function enter!(node)
        !expired() && visited < max_branches || return nothing
        visited += 1
        for (index, (i, j, k)) in pairs(node.revisions)
            checks < max_checks || return nothing
            checks += 1
            checks % 128 == 0 && expired() && return nothing
            1 <= i <= n && 1 <= j <= n && 1 <= k <= n && i != j && j != k && i != k || return nothing
            old = domains[i, k]
            mask = old & _rcc8_compose(domains[i, j], domains[j, k])
            mask != old || return nothing
            if iszero(mask)
                return index == length(node.revisions) && leaf(node) ? mask : nothing
            end
            push!(trail, (i, k, old))
            _rcc8_set!(domains, i, k, mask)
        end
        isnothing(node.split) && return nothing
        i, j = node.split
        1 <= i < j <= n || return nothing
        mask = domains[i, j]
        count_ones(mask) == length(node.children) > 1 || return nothing
        return mask
    end
    !expired() && max_branches > 0 || return false
    if any(iszero, domains)
        return isempty(proof.revisions) && leaf(proof)
    end
    first_mask = enter!(proof)
    isnothing(first_mask) && return false
    frames = [(proof, first_mask, 1, length(trail))]
    while !isempty(frames)
        node, remaining, index, mark = pop!(frames)
        _rcc8_restore!(domains, trail, mark)
        iszero(remaining) && continue
        i, j = node.split
        chosen = _rcc8_lowest_atom(remaining)
        push!(frames, (node, remaining ⊻ chosen, index + 1, mark))
        push!(trail, (i, j, domains[i, j]))
        _rcc8_set!(domains, i, j, chosen)
        child = node.children[index]
        mask = enter!(child)
        isnothing(mask) && return false
        iszero(mask) || push!(frames, (child, mask, 1, length(trail)))
    end
    return !expired()
end

"""
    solve_rcc8(instance; max_variables=10000, max_pairs=100000,
        max_branches=10000, max_checks=100000, time_limit_sec=1.0)

Solve an XCSP3 QSTR network of RCC8 constraints. The assignment is a verified
atomic scenario over the source variable names. Propagation rejects empty
relations, and exhaustive refinement to base relations decides consistency.
Infeasible results include a composition and split certificate. A branch,
composition, or time limit yields no infeasibility proof.
"""
function solve_rcc8(instance::Instance; max_variables::Integer = 10000, max_pairs::Integer = 100000,
    max_branches::Integer = 10000, max_checks::Integer = 100000, time_limit_sec::Real = 1.0)
    started = time_ns()
    for limit in (max_branches, max_checks)
        _is_xcsp_integer(limit) && 0 <= limit <= typemax(Int) || throw(ArgumentError("invalid XCSP3 RCC8 search budget"))
    end
    !(time_limit_sec isa Bool) && isfinite(time_limit_sec) && time_limit_sec >= 0 ||
        throw(ArgumentError("invalid time budget"))
    plan = _prepare_rcc8(instance, max_variables, max_pairs)
    (; names) = plan
    n = length(names)
    domains = _rcc8_source_domains(plan)
    visited = 0
    checks = 0
    pruned = 0
    check_time!() = (time_ns() - started) / 1e9 < time_limit_sec || throw(_RCC8SearchLimit(:time_limit))
    function check!()
        checks < max_checks || throw(_RCC8SearchLimit(:composition_limit))
        checks += 1
        checks % 128 == 0 && check_time!()
        return nothing
    end
    function visit!()
        check_time!()
        visited < max_branches || throw(_RCC8SearchLimit(:branch_limit))
        visited += 1
        return nothing
    end
    state(status, assignment = nothing; proof = nothing) =
        (; status, assignment, proof, infeasibility_proven = status === :infeasible, visited, checks, pruned)
    function witness()
        result = Dict(name => Dict(other => _RCC8_LABELS[_rcc8_atom_index(domains[i, j])]
            for (j, other) in enumerate(names)) for (i, name) in enumerate(names))
        _rcc8_verify(plan, result, check!, check_time!) || error("invalid internal RCC8 scenario")
        check_time!()
        return state(:feasible, result)
    end
    function refine!(group, trail, component, members)
        next = _rcc8_next_pair(domains, group)
        isnothing(next) && return nothing
        root = RCC8Refutation(NTuple{3,Int}[], next[1:2], RCC8Refutation[])
        frames = [(root, next[3], 0)]
        while !isempty(frames)
            node, remaining, mark = pop!(frames)
            _rcc8_restore!(domains, trail, mark)
            iszero(remaining) && continue
            i, j = node.split
            chosen = _rcc8_lowest_atom(remaining)
            push!(frames, (node, remaining ⊻ chosen, mark))
            visit!()
            push!(trail, (i, j, domains[i, j]))
            _rcc8_set!(domains, i, j, chosen)
            revisions = NTuple{3,Int}[]
            if !_rcc8_closure!(domains, trail, [(i, j)], component, members, revisions, check!)
                pruned += 1
                push!(node.children, RCC8Refutation(revisions))
                continue
            end
            next = _rcc8_next_pair(domains, group)
            isnothing(next) && return nothing
            child = RCC8Refutation(revisions, next[1:2], RCC8Refutation[])
            push!(node.children, child)
            push!(frames, (child, next[3], length(trail)))
        end
        return root
    end
    try
        visit!()
        if any(iszero, domains)
            pruned += 1
            return state(:infeasible; proof=RCC8Refutation())
        end
        component, members = _rcc8_components(domains)
        seeds = Tuple{Int,Int}[]
        for j in 2:n, i in 1:(j-1)
            if component[i] != component[j]
                # Components combine with DC on every cross-component pair.
                _rcc8_set!(domains, i, j, _RCC8_DC)
            elseif domains[i, j] != _RCC8_ANY
                push!(seeds, (i, j))
            end
        end
        trail = Tuple{Int,Int,UInt8}[]
        root_revisions = NTuple{3,Int}[]
        if !_rcc8_closure!(domains, trail, seeds, component, members, root_revisions, check!)
            pruned += 1
            return state(:infeasible; proof=RCC8Refutation(root_revisions))
        end
        for group in members
            empty!(trail)
            subtree = refine!(group, trail, component, members)
            if !isnothing(subtree)
                check_time!()
                return state(:infeasible; proof=RCC8Refutation(root_revisions, subtree.split, subtree.children))
            end
        end
        return witness()
    catch failure
        failure isa _RCC8SearchLimit || rethrow()
        return state(failure.status)
    end
end

@testitem "RCC8 exact atomic scenarios" tags = [:rcc8] begin
    function fixture(relations; variables = join("<var id=\"$name\" type=\"region\"/>" for name in ("a", "b", "c", "d", "e")))
        return parse_instance("""
            <instance format="XCSP3" type="QSTR"><variables>$variables</variables>
              <constraints>$relations</constraints></instance>
            """)
    end
    relation(lhs, rhs, allowed) =
        "<region type=\"rcc8\"><scope>$lhs $rhs</scope><relation>$allowed</relation></region>"
    labels = ("dc", "ec", "po", "tpp", "nttp", "tppi", "ntppi", "eq")
    converse = (1, 2, 3, 6, 7, 4, 5, 8)
    variables = [GenericVariable(id, :region,
        CoreElement("var", Dict("id"=>id, "type"=>"region"), "", CoreElement[]))
        for id in ("a", "b", "c", "d", "e")]
    function authored_relation(lhs, rhs, label)
        scope = CoreElement("scope", Dict{String,String}(), "$lhs $rhs", CoreElement[])
        allowed = CoreElement("relation", Dict{String,String}(), label, CoreElement[])
        region = CoreElement("region", Dict("type"=>"rcc8"), "", [scope, allowed])
        return GenericConstraint(nothing, "region", :region, region)
    end
    for (i, label) in enumerate(labels)
        source = Instance(; type="QSTR", variables,
            constraints=[authored_relation("a", "b", label)])
        model = parse_instance(write_instance(source; preserve_structure=false))
        result = solve_rcc8(model; time_limit_sec = 60)
        @test result.status === :feasible && result.visited == 1
        @test result.assignment["a"]["a"] == "eq" && result.assignment["a"]["c"] == "dc"
        @test result.assignment["a"]["b"] == label && result.assignment["b"]["a"] == labels[converse[i]]
        @test verify_rcc8_solution(model, result.assignment)
        @test verify_rcc8_solution(source, result.assignment)
        altered = deepcopy(result.assignment)
        replacement = mod1(i + 1, 8)
        altered["a"]["b"] = labels[replacement]
        altered["b"]["a"] = labels[converse[replacement]]
        @test !verify_rcc8_solution(model, altered)
        delete!(altered, "c")
        @test !verify_rcc8_solution(model, altered)
    end

    nested = relation("a", "b", "nttp") * relation("b", "c", "nttp")
    consistent = fixture(nested * relation("a", "c", "ec nttp") * relation("c", "a", "ntppi po"))
    result = solve_rcc8(parse_instance_json(write_instance_json(consistent)); time_limit_sec = 60)
    @test result.visited == 1 && result.assignment["a"]["c"] == "nttp"
    @test verify_rcc8_solution(consistent, result.assignment)
    authored_union = Instance(; type="QSTR", variables,
        constraints=[authored_relation("a", "b", "nttp"), authored_relation("b", "c", "nttp"),
            authored_relation("a", "c", "ec nttp"), authored_relation("c", "a", "ntppi po")])
    generated = parse_instance(write_instance(authored_union; preserve_structure=false))
    @test verify_rcc8_solution(generated, result.assignment)
    @test verify_rcc8_solution(authored_union, solve_rcc8(generated; time_limit_sec=60).assignment)
    for (family, variant) in ((:region, :implicit_domain), (:rcc8, :base_relation_union),
            (:qualitative_reasoning, :rcc8_atomic_scenario))
        @test coverage_entry(family, variant).execution_profiles == (:exact_rcc8_atomic,)
    end
    inconsistent = fixture(nested * relation("a", "c", "ec"))
    authored_conflict = Instance(; type="QSTR", variables,
        constraints=[authored_relation("a", "b", "nttp"), authored_relation("b", "c", "nttp"),
            authored_relation("a", "c", "ec")])
    replay_conflict = parse_instance(write_instance(authored_conflict; preserve_structure=false))
    @test !verify_rcc8_solution(replay_conflict, result.assignment)
    result = solve_rcc8(replay_conflict; time_limit_sec = 60)
    @test result.infeasibility_proven && result.visited == 1 && isnothing(result.assignment)
    @test verify_rcc8_infeasibility(inconsistent, result.proof; max_branches = 1, time_limit_sec = 60)
    @test !verify_rcc8_infeasibility(inconsistent, result.proof; max_checks = 0, time_limit_sec = 60)
    @test !verify_rcc8_infeasibility(inconsistent, result.proof; time_limit_sec = 0)
    @test !verify_rcc8_infeasibility(consistent, result.proof; time_limit_sec = 60)
    forged = RCC8Refutation([(1, 2, 1)])
    @test !verify_rcc8_infeasibility(inconsistent, forged; time_limit_sec = 60)
    limited = solve_rcc8(inconsistent; max_checks = 0, time_limit_sec = 60)
    @test limited.status === :composition_limit && !limited.infeasibility_proven && isnothing(limited.proof)
    @test solve_rcc8(inconsistent; time_limit_sec = 0).status === :time_limit
    impossible_identity = fixture(relation("a", "a", "dc"))
    identity_proof = solve_rcc8(impossible_identity; time_limit_sec = 60)
    @test identity_proof.infeasibility_proven
    @test verify_rcc8_infeasibility(impossible_identity, identity_proof.proof; max_checks = 0, time_limit_sec = 60)
    @test solve_rcc8(fixture(relation("a", "b", "")); time_limit_sec = 60).infeasibility_proven
    @test_throws ArgumentError solve_rcc8(fixture(relation("a", "b", "vicinity")))
    @test_throws ArgumentError solve_rcc8(consistent; max_pairs = 9)

    # Disjunctive path consistency survives at the root, but every atomic branch fails.
    hard_relations = join(relation(string(a), string(b), rs) for (a, b, rs) in (
        ('a', 'b', "ec tppi ntppi"), ('a', 'c', "dc ec tppi"), ('a', 'd', "tpp ntppi"), ('a', 'e', "ec po tpp"),
        ('b', 'c', "po tppi ntppi"), ('b', 'd', "ec ntppi eq"), ('b', 'e', "dc po ntppi"),
        ('c', 'd', "tpp tppi eq"), ('c', 'e', "dc tpp tppi"), ('d', 'e', "po ntppi eq")))
    hard = fixture(hard_relations)
    result = solve_rcc8(hard; time_limit_sec = 60)
    @test result.infeasibility_proven && result.visited > 1 && result.pruned > 1
    @test verify_rcc8_infeasibility(hard, result.proof; time_limit_sec = 60)
    @test verify_rcc8_infeasibility(parse_instance_json(write_instance_json(hard)), result.proof; time_limit_sec = 60)
    @test verify_rcc8_infeasibility(parse_instance(write_instance(hard; preserve_structure = false)),
        result.proof; time_limit_sec = 60)
    @test !verify_rcc8_infeasibility(hard, result.proof; max_branches = 1, time_limit_sec = 60)
    forged = deepcopy(result.proof)
    pop!(forged.children)
    @test !verify_rcc8_infeasibility(hard, forged; time_limit_sec = 60)
    disconnected = fixture(relation("x", "y", "ec po") * hard_relations;
        variables=join("<var id=\"$name\" type=\"region\"/>" for name in ("x", "y", "a", "b", "c", "d", "e")))
    split = solve_rcc8(disconnected; time_limit_sec = 60)
    @test split.infeasibility_proven && verify_rcc8_infeasibility(disconnected, split.proof; time_limit_sec = 60)
    limited = solve_rcc8(hard; max_branches = 1, time_limit_sec = 60)
    @test limited.status === :branch_limit && !limited.infeasibility_proven

    open_network = fixture("")
    assignment = solve_rcc8(open_network; time_limit_sec = 60).assignment
    assignment["a"]["b"] = assignment["b"]["a"] = "eq"
    assignment["a"]["c"], assignment["c"]["a"] = "tpp", "tppi"
    @test !verify_rcc8_solution(open_network, assignment)
    regions = """<array id="r" type="region" size="[3]" startIndex="1"/>
        <array id="s" type="region" size="[3]" startIndex="1" as="r"/>"""
    group = """<group>$(relation("%0", "%1", "tpp"))<args>r[1] r[2]</args><args>s[1] s[2]</args></group>"""
    arrays = fixture(group * relation("r[2]", "r[3]", "nttp"); variables = regions)
    result = solve_rcc8(arrays; time_limit_sec = 60)
    @test result.assignment["r[1]"]["r[3]"] == "nttp" && result.assignment["s[1]"]["s[2]"] == "tpp"
    @test result.assignment["r[1]"]["s[1]"] == "dc" && verify_rcc8_solution(arrays, result.assignment)
end

@testitem "RCC8 composition table laws" tags = [:rcc8] begin
    composition = XCSP3._RCC8_COMPOSITION
    converse = (1, 2, 3, 6, 7, 4, 5, 8)
    for i in 1:8, j in 1:8
        @test XCSP3._rcc8_converse(composition[i, j]) == composition[converse[j], converse[i]]
        @test !iszero(composition[i, j] & 0x80) == (i == converse[j])
        for k in 1:8
            @test !iszero(composition[i, j] & (0x01 << (k-1))) ==
                !iszero(composition[k, converse[j]] & (0x01 << (i-1)))
        end
    end
end
