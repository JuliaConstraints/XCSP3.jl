const _QuantifiedConstraint = Union{CoreConstraint,_ReifiedConstraint,_RelaxedIntegerConstraint}

struct _QuantifiedBlock
    universal::Bool
    names::Vector{String}
    restrictions::Vector{_QuantifiedConstraint}
end

"""
One node of a quantified certificate. The parallel arrays contain the block
tuples in domain order and their child certificates.
"""
struct QuantifiedNode
    choices::Vector{Vector{DomainInteger}}
    children::Vector{QuantifiedNode}
end

QuantifiedNode() = QuantifiedNode(Vector{DomainInteger}[], QuantifiedNode[])

"""A certificate of truth or falsity for a closed finite quantified problem."""
struct QuantifiedProof
    truth::Bool
    root::QuantifiedNode
    project_unused::Bool
end

QuantifiedProof(truth, root) = QuantifiedProof(truth, root, false)

_quantified_scope!(found, item, domains, rename) = nothing

function _quantified_scope!(found, item::AbstractString, domains, rename)
    _is_scalar_reference(item) || return nothing
    name = rename(item)
    !isnothing(domains) && haskey(domains, name) || throw(ArgumentError("unknown XCSP3 variable $name"))
    isnothing(found) || push!(found, name)
    return nothing
end

function _quantified_scope!(found, items::Union{AbstractVector,Tuple,NamedTuple}, domains, rename)
    for item in items
        _quantified_scope!(found, item, domains, rename)
    end
    return nothing
end

_quantified_scope!(found, expression::ExpressionReference, domains, rename) =
    _quantified_scope!(found, expression.name, domains, rename)

_quantified_scope!(found, expression::ExpressionCall, domains, rename) =
    _quantified_scope!(found, expression.operands, domains, rename)

function _quantified_scope!(found, constraint::_ReifiedConstraint, domains, rename)
    _quantified_scope!(found, constraint.variable, domains, rename)
    return _quantified_scope!(found, constraint.body, domains, rename)
end

_quantified_scope!(found, constraint::_RelaxedIntegerConstraint, domains, rename) =
    _quantified_scope!(found, constraint.scope, domains, rename)

function _quantified_scope!(found, constraint::CoreConstraint, domains, rename)
    (; semantic, arguments) = constraint
    if semantic in (:grammar, :regular, :mdd)
        _quantified_scope!(found, arguments.list, domains, rename)
    elseif semantic === :slide
        _quantified_scope!(found, arguments.lists, domains, rename)
        _compiled_slide_windows(arguments) do mapping, template
            _quantified_scope!(found, template, domains, name -> rename(get(mapping, name, name)))
        end
    elseif semantic === :seqbin
        _quantified_scope!(found, arguments.list, domains, rename)
        _quantified_scope!(found, arguments.number, domains, rename)
        _compiled_seqbin_windows(arguments) do mapping, hard, soft
            local_name(name) = rename(get(mapping, name, name))
            _quantified_scope!(found, hard, domains, local_name)
            _quantified_scope!(found, soft, domains, local_name)
        end
    else
        _quantified_scope!(found, arguments, domains, rename)
    end
    return nothing
end

function _quantified_block_text(block, restricted)
    block.tag in ("forall", "exists") && isempty(block.attributes) ||
        throw(ArgumentError("invalid XCSP3 quantifier"))
    isempty(block.children) && return block.text, String[]
    restricted && isempty(block.text) && length(block.children) in (1, 2) &&
        first(block.children).tag == "vars" && all(_weighted_scalar, block.children) ||
        throw(ArgumentError("invalid XCSP3 restricted quantifier"))
    length(block.children) == 1 && return first(block.children).text, String[]
    restrictions = last(block.children)
    ids = String.(split(restrictions.text))
    restrictions.tag == "ctrs" && !isempty(ids) ||
        throw(ArgumentError("invalid XCSP3 quantifier restriction list"))
    return first(block.children).text, unique(ids)
end

function _quantified_variables(text, layouts, domains)
    variables = String[]
    for token in split(text)
        if _is_scalar_reference(token)
            push!(variables, token)
        else
            expanded = _parsed_scalar_list(token, layouts)
            isnothing(expanded) && throw(ArgumentError("invalid XCSP3 quantifier selector $token"))
            # Compact array selectors omit cells without a domain declaration.
            append!(variables, (name for name in expanded if haskey(domains, name)))
        end
    end
    isempty(variables) && throw(ArgumentError("an XCSP3 quantifier requires a nonempty list of variables"))
    return variables
end

function _quantified_search_domains(domains, blocks, goal)
    all(domain -> domain isa Domain, values(domains)) && return domains
    terminal = last(blocks)
    finite = Dict{String,Domain}()
    for (name, declared) in domains
        if declared isa Domain
            finite[name] = declared
            continue
        end
        !terminal.universal && name in terminal.names ||
            throw(ArgumentError("XCSP3 infinite QCOP domains require a terminal existential variable"))
        # A mandatory element equality can only return one of its listed constants.
        # At the terminal existential block there is no later universal vacuity.
        for constraint in goal
            constraint isa CoreConstraint && constraint.semantic === :element || continue
            args = constraint.arguments
            args.condition.operator === :eq && args.condition.target == name || continue
            entries = args.matrix ? Iterators.flatten(args.entries) : args.entries
            all(_is_xcsp_integer, entries) || continue
            supported = [value for value in entries if _solution_domain_contains(declared, value)]
            finite[name] = _domain(sort!(unique(supported)))
            break
        end
        haskey(finite, name) ||
            throw(ArgumentError("XCSP3 infinite QCOP domain $name has no mandatory constant element bound"))
    end
    return finite
end

function _project_quantified_domains(domains, names, references)
    projected = copy(domains)
    for name in names
        domain = domains[name]
        name in references && continue
        if domain isa _UnboundedSolutionDomain
            # An unbounded domain with intervals is never empty: project it to
            # one of its own values, keeping interval-free domains vacuous.
            isempty(domain.intervals) && continue
            lower, upper = first(domain.intervals)
            projected[name] = DomainValue[isnothing(lower) ? (isnothing(upper) ? 0 : upper) : lower]
            continue
        end
        isempty(domain) && continue
        projected[name] = DomainValue[_search_first(domain, false)]
    end
    return projected
end

function _prepare_quantified(instance, max_variables; optimization = false, project_unused = false)
    frameworks = optimization ? ("QCOP", "QCOP+") : ("QCSP", "QCSP+")
    instance.type in frameworks && (isnothing(instance.objectives) || isempty(instance.objectives)) ||
        throw(ArgumentError("expected an XCSP3 quantified problem of type $(join(frameworks, " or "))"))
    _is_xcsp_integer(max_variables) && 0 <= max_variables <= typemax(Int) ||
        throw(ArgumentError("invalid XCSP3 quantified variable budget"))
    source = _instance_metadata(instance, "source")
    prefix = _instance_section(source, "quantification")
    isnothing(prefix) && throw(ArgumentError("missing XCSP3 quantification prefix"))
    isempty(prefix.attributes) && isempty(prefix.text) && !isempty(prefix.children) &&
        count(child -> child.tag == "quantification", source.children) == 1 ||
        throw(ArgumentError("XCSP3 requires one nonempty quantification prefix"))
    layouts = _solution_array_layouts(instance)
    domain_type = optimization ? _integer_witness_domain_type(instance) : Domain
    names, domains = _integer_model_domains(domain_type, instance, layouts, max_variables; allow_empty = true)
    rows_left = Ref(_DEFAULT_RELAXED_ENTRIES)
    constraints = _QuantifiedConstraint[_weighted_source_hard(raw, layouts, domains, rows_left)
        for raw in instance.constraints]
    scopes = Set{String}[]
    by_id = Dict{String,Vector{Int}}()
    for (i, (raw, constraint)) in enumerate(zip(instance.constraints, constraints))
        scope = Set{String}()
        _quantified_scope!(scope, constraint, domains, identity)
        push!(scopes, scope)
        id = getproperty(raw, :id)
        (isnothing(id) || isempty(id)) || push!(get!(Vector{Int}, by_id, id), i)
    end
    blocks = _QuantifiedBlock[]
    covered = Set{String}()
    used = falses(length(constraints))
    for block in prefix.children
        restricted = endswith(instance.type, "+")
        text, ids = optimization ? _qcop_block_fields(block, restricted) : _quantified_block_text(block, restricted)
        variables = _quantified_variables(text, layouts, domains)
        for name in variables
            haskey(domains, name) && !(name in covered) ||
                throw(ArgumentError("unknown or repeated XCSP3 quantified variable $name"))
            push!(covered, name)
        end
        restrictions = _QuantifiedConstraint[]
        for id in ids
            positions = get(by_id, id, nothing)
            !isnothing(positions) ||
                throw(ArgumentError("unknown or ambiguous XCSP3 quantifier restriction $id"))
            length(positions) == 1 ||
                throw(ArgumentError("unknown or ambiguous XCSP3 quantifier restriction $id"))
            index = only(positions)
            issubset(scopes[index], covered) ||
                throw(ArgumentError("XCSP3 quantifier restriction $id references a later block"))
            push!(restrictions, constraints[index])
            used[index] = true
        end
        push!(blocks, _QuantifiedBlock(block.tag == "forall", variables, restrictions))
    end
    length(covered) == length(names) || throw(ArgumentError("XCSP3 quantification prefix leaves free variables"))
    goal = constraints[.!used]
    search_domains = _quantified_search_domains(domains, blocks, goal)
    references = Set{String}()
    foreach(scope -> union!(references, scope), scopes)
    if project_unused
        # A nonempty domain unused by every restriction and goal has the
        # same truth for each value. Keep empty domains for quantifier vacuity.
        search_domains = _project_quantified_domains(search_domains, names, references)
    end
    return (; blocks, domains, search_domains, goal, prefix = prefix.children, project_unused, references)
end

mutable struct _QuantifiedCursor
    positions::Vector{Int}
    fresh::Bool
end

_QuantifiedCursor(block) = _QuantifiedCursor(ones(Int, length(block.names)), true)

function _reset_quantified!(cursor)
    fill!(cursor.positions, 1)
    cursor.fresh = true
    return nothing
end

function _advance_quantified!(cursor, block, domains, assignment)
    if cursor.fresh
        cursor.fresh = false
        any(name -> isempty(domains[name]), block.names) && return false
        for name in block.names
            assignment[name] = first(_domain_bounds(first(domains[name])))
        end
        return true
    end
    return _advance_search!(assignment, block.names, domains, cursor.positions)
end

function _clear_quantified!(assignment, block)
    foreach(name -> delete!(assignment, name), block.names)
    return nothing
end

function _quantified_holds(constraints, assignment, domains)
    try
        return all(constraint -> _verify_core_constraint(constraint, assignment, domains), constraints)
    catch failure
        failure isa KeyError || rethrow()
        throw(ArgumentError("XCSP3 quantified constraint references an unavailable variable $(failure.key)"))
    end
end

function _search_quantified(plan, visit!)
    (; blocks, domains, search_domains, goal) = plan
    cursors = _QuantifiedCursor.(blocks)
    nodes = [QuantifiedNode() for _ in blocks]
    assignment = Dict{String,DomainInteger}()
    level = 1
    truth = nothing
    certificate = QuantifiedNode()
    while level > 0
        block = blocks[level]
        if isnothing(truth)
            if !_advance_quantified!(cursors[level], block, search_domains, assignment)
                truth = block.universal
                certificate = nodes[level]
                _clear_quantified!(assignment, block)
                level -= 1
                continue
            end
            visit!()
            _quantified_holds(block.restrictions, assignment, domains) || continue
            if level < length(blocks)
                level += 1
                _reset_quantified!(cursors[level])
                nodes[level] = QuantifiedNode()
                continue
            end
            truth = _quantified_holds(goal, assignment, domains)
            certificate = QuantifiedNode()
        end
        decision = DomainInteger[assignment[name] for name in block.names]
        if truth != block.universal
            certificate = QuantifiedNode([decision], [certificate])
            _clear_quantified!(assignment, block)
            level -= 1
        else
            push!(nodes[level].choices, decision)
            push!(nodes[level].children, certificate)
            truth = nothing
        end
    end
    return QuantifiedProof(truth::Bool, certificate, plan.project_unused)
end

function _quantified_leaf_matches(node, assignment, plan, truth)
    return isempty(node.choices) && isempty(node.children) &&
        _quantified_holds(plan.goal, assignment, plan.domains) == truth
end

function _verify_quantified(plan, proof, visit!)
    (; truth, root) = proof
    (; blocks, domains, search_domains) = plan
    assignment = Dict{String,DomainInteger}()
    cursors = _QuantifiedCursor.(blocks)
    nodes = QuantifiedNode[root]
    consumed = zeros(Int, length(blocks))
    while !isempty(nodes)
        level = length(nodes)
        node, block = nodes[level], blocks[level]
        index = consumed[level] + 1
        length(node.choices) == length(node.children) || return false
        if truth == block.universal
            eligible = false
            while _advance_quantified!(cursors[level], block, search_domains, assignment)
                visit!()
                if _quantified_holds(block.restrictions, assignment, domains)
                    eligible = true
                    break
                end
            end
            if !eligible
                index == length(node.choices) + 1 || return false
                _clear_quantified!(assignment, block)
                pop!(nodes)
                continue
            end
            index <= length(node.choices) || return false
            decision = node.choices[index]
            length(decision) == length(block.names) &&
                all(value == assignment[name] for (value, name) in zip(decision, block.names)) || return false
        else
            length(node.choices) == 1 || return false
            if index == 2
                _clear_quantified!(assignment, block)
                pop!(nodes)
                continue
            end
            visit!()
            decision = only(node.choices)
            length(decision) == length(block.names) || return false
            for (value, name) in zip(decision, block.names)
                _solution_domain_contains(domains[name], value) || return false
                assignment[name] = value
            end
            _quantified_holds(block.restrictions, assignment, domains) || return false
        end
        consumed[level] = index
        child = node.children[index]
        if level == length(blocks)
            _quantified_leaf_matches(child, assignment, plan, truth) || return false
        else
            push!(nodes, child)
            consumed[level+1] = 0
            _reset_quantified!(cursors[level+1])
        end
    end
    return true
end

struct _QuantifiedSearchLimit <: Exception
    status::Symbol
end

function _quantified_visit_counter(started, max_nodes, seconds)
    _validate_valued_search_limits(max_nodes, seconds)
    visited = Ref(0)
    function visit!()
        (time_ns() - started) / 1e9 < seconds || throw(_QuantifiedSearchLimit(:time_limit))
        visited[] < max_nodes || throw(_QuantifiedSearchLimit(:node_limit))
        visited[] += 1
        return nothing
    end
    return visited, visit!
end

"""
    verify_quantified_proof(instance, proof; max_variables=10000, max_nodes=100000, time_limit_sec=1.0)

Check a QCSP/QCSP+ certificate against the original restrictions and goal.
For exhaustive nodes, verify every admissible tuple in source domain order.
A projected QCSP proof uses one representative per nonempty unused domain,
whose independence is checked against every source restriction and goal.
On a QCOP/QCOP+ instance this checks satisfaction of the quantified game.
Projection there applies to existential domains unused by the constraints
and preferences, preserving the number of copies in universal aggregates.
For a supported infinite terminal existential domain, recompute its finite
cover from the source constraints before checking an exhaustive counterstrategy.
Return false if the certificate is invalid or the verification budget runs out.
"""
function verify_quantified_proof(instance::Instance, proof::QuantifiedProof;
    max_variables::Integer = 10000, max_nodes::Integer = 100000, time_limit_sec::Real = 1.0)
    started = time_ns()
    _, visit! = _quantified_visit_counter(started, max_nodes, time_limit_sec)
    optimization = instance.type in ("QCOP", "QCOP+")
    plan = if optimization && proof.project_unused
        _prepare_qcop(instance, max_variables; project_unused=true).quantified
    else
        _prepare_quantified(instance, max_variables; optimization, project_unused=proof.project_unused)
    end
    try
        return _verify_quantified(plan, proof, visit!) && (time_ns() - started) / 1e9 < time_limit_sec
    catch failure
        failure isa _QuantifiedSearchLimit || rethrow()
        return false
    end
end

"""
    solve_quantified(instance; max_variables=10000, max_nodes=100000, time_limit_sec=1.0, project_unused=true)

Decide a closed finite integer QCSP or QCSP+ and return a verified quantified
strategy or counterstrategy. Tuple choices are aligned to the returned prefix
of named blocks. At each nondecisive node the certificate covers exactly the
admissible tuples in domain order. Nonempty domains unused by the restrictions
and goal contribute one representative unless `project_unused=false`.
A budget stop returns no truth value or
certificate. Each budget counter bounds attempted tuples, including exclusions.
"""
function solve_quantified(instance::Instance; max_variables::Integer = 10000,
    max_nodes::Integer = 100000, time_limit_sec::Real = 1.0, project_unused::Bool = true)
    started = time_ns()
    visited, visit! = _quantified_visit_counter(started, max_nodes, time_limit_sec)
    plan = _prepare_quantified(instance, max_variables; project_unused)
    prefix = [(quantifier = block.universal ? :forall : :exists, variables = copy(block.names)) for block in plan.blocks]
    checked, check! = _quantified_visit_counter(started, max_nodes, time_limit_sec)
    result(status, proof = nothing) = (; status, proof, prefix, truth = isnothing(proof) ? nothing : proof.truth,
        visited = visited[], proof_nodes_checked = checked[])
    try
        proof = _search_quantified(plan, visit!)
        _verify_quantified(plan, proof, check!) || error("invalid internal XCSP3 quantified certificate")
        (time_ns() - started) / 1e9 < time_limit_sec || throw(_QuantifiedSearchLimit(:time_limit))
        return result(proof.truth ? :feasible : :infeasible, proof)
    catch failure
        failure isa _QuantifiedSearchLimit || rethrow()
        return result(failure.status)
    end
end

@testitem "XCSP3 quantified strategies and counterstrategies" tags=[:quantified] begin
    fixture(prefix, constraints; framework = "QCSP", variables = """<var id="x">0..1</var><var id="y">0..1</var>""") =
        parse_instance("""
            <instance format="XCSP3" type="$framework"><variables>$variables</variables>
            <constraints>$constraints</constraints><quantification>$prefix</quantification></instance>
            """)
    goal = "<intension>eq(x,y)</intension>"
    model = fixture("<forall>x</forall><exists>y</exists>", goal)
    for source in (model, parse_instance(write_instance(model; preserve_structure = false)),
            parse_instance_json(write_instance_json(model; preserve_structure = false)))
        result = solve_quantified(source; time_limit_sec = 60)
        @test result.status === :feasible && result.truth === true
        @test result.visited == 5 && result.proof_nodes_checked == 4
        @test result.prefix == [(quantifier = :forall, variables = ["x"]), (quantifier = :exists, variables = ["y"])]
        @test result.proof.root.choices == [[0], [1]]
        @test [only(child.choices) for child in result.proof.root.children] == [[0], [1]]
        @test verify_quantified_proof(source, result.proof; time_limit_sec = 60)
        @test !verify_quantified_proof(source, result.proof; max_nodes = 3, time_limit_sec = 60)
        forged = deepcopy(result.proof)
        pop!(forged.root.children)
        pop!(forged.root.choices)
        @test !verify_quantified_proof(source, forged; time_limit_sec = 60)
        forged = deepcopy(result.proof)
        forged.root.children[1].choices[1][1] = 1
        @test !verify_quantified_proof(source, forged; time_limit_sec = 60)
        forged.root.children[1].choices[1][1] = 2
        @test !verify_quantified_proof(source, forged; time_limit_sec = 60)
    end
    reverse = fixture("<exists>y</exists><forall>x</forall>", goal)
    result = solve_quantified(reverse; time_limit_sec = 60)
    @test result.truth === false && result.status === :infeasible && verify_quantified_proof(reverse, result.proof; time_limit_sec = 60)
    @test result.proof.root.choices == [[0], [1]]
    @test [only(child.choices) for child in result.proof.root.children] == [[1], [0]]
    limited = solve_quantified(model; max_nodes = 4, time_limit_sec = 60)
    @test limited.status === :node_limit && isnothing(limited.truth) && isnothing(limited.proof)
    @test solve_quantified(model; time_limit_sec = 0).status === :time_limit
    @test_throws ArgumentError solve_quantified(fixture("<exists>x</exists>", goal))
    @test_throws ArgumentError solve_quantified(fixture("<forall>x y</forall><exists>y</exists>", goal))
    @test_throws ArgumentError solve_quantified(fixture("<forall>x</forall><exists>y</exists>", "<intension>eq(z,y)</intension>"))

    block = fixture("<forall>x[]</forall><exists>y</exists>", "<intension>eq(y,add(x[1],x[2]))</intension>";
        variables = """<array id="x" size="[2]" startIndex="1">0..1</array><var id="y">0..2</var>""")
    result = solve_quantified(block; time_limit_sec = 60)
    @test result.proof.root.choices == [[0,0], [1,0], [0,1], [1,1]]
    @test [only(only(child.choices)) for child in result.proof.root.children] == [0,1,1,2]
    @test verify_quantified_proof(block, result.proof; time_limit_sec = 60)

    partial_array = fixture("<forall>x[]</forall><exists>y</exists>", "<intension>eq(x[0],y)</intension>";
        variables = """<array id="x" size="[2]"><domain for="x[0]">0..1</domain></array><var id="y">0..1</var>""")
    partial_result = solve_quantified(partial_array; time_limit_sec = 60)
    @test partial_result.prefix[1].variables == ["x[0]"] && partial_result.truth === true
    @test verify_quantified_proof(partial_array, partial_result.proof; time_limit_sec = 60)

    for (quantifier, truth) in (("forall", true), ("exists", false))
        empty_domain = fixture("<$quantifier>x</$quantifier><exists>y</exists>", goal;
            variables = """<var id="x"/><var id="y">0..1</var>""")
        empty_result = solve_quantified(empty_domain; max_nodes = 0, time_limit_sec = 60)
        @test empty_result.truth == truth && isempty(empty_result.proof.root.choices)
        replayed = parse_instance(write_instance(empty_domain; preserve_structure = false))
        @test verify_quantified_proof(replayed, empty_result.proof; max_nodes = 0, time_limit_sec = 60)
    end
    empty_array = fixture("<forall>x[]</forall><exists>y</exists>", "<intension>eq(x[0],y)</intension>";
        variables = """<array id="x" size="[2]"/><var id="y">0..1</var>""")
    empty_result = solve_quantified(empty_array; max_nodes = 0, time_limit_sec = 60)
    @test empty_result.truth === true && isempty(empty_result.proof.root.choices)
    @test verify_quantified_proof(parse_instance_json(write_instance_json(empty_array; preserve_structure = false)),
        empty_result.proof; max_nodes = 0, time_limit_sec = 60)
end

@testitem "XCSP3 quantified certificates project unused domains" tags=[:quantified, :quantified_projection] begin
    wide = big(typemax(Int)) + 1
    xml = """
        <instance format="XCSP3" type="QCSP">
          <variables>
            <var id="x">0..1</var><var id="y">0..1</var><var id="padding">0..$wide</var>
          </variables>
          <constraints><intension>eq(x,y)</intension></constraints>
          <quantification><forall>x padding</forall><exists>y</exists></quantification>
        </instance>
        """
    source = parse_instance(xml)
    for model in (source, parse_instance_json(write_instance_json(source)))
        result = solve_quantified(model; max_nodes = 5, time_limit_sec = 60)
        @test result.truth === true && result.proof.project_unused
        @test result.visited == 5 && result.proof_nodes_checked == 4
        @test result.proof.root.choices == [[0, 0], [1, 0]]
        @test verify_quantified_proof(model, result.proof; max_nodes = 4, time_limit_sec = 60)
        @test !verify_quantified_proof(model, result.proof; max_nodes = 3, time_limit_sec = 60)
        @test solve_quantified(model; project_unused = false, max_nodes = 5, time_limit_sec = 60).status === :node_limit
        @test !verify_quantified_proof(model, QuantifiedProof(true, result.proof.root);
            max_nodes = 5, time_limit_sec = 60)
    end
    reverse = parse_instance(replace(xml, "<forall>x padding</forall><exists>y</exists>" =>
        "<exists>y padding</exists><forall>x</forall>"))
    false_result = solve_quantified(reverse; max_nodes = 5, time_limit_sec = 60)
    @test false_result.truth === false && false_result.proof.root.choices == [[0, 0], [1, 0]]
    @test verify_quantified_proof(reverse, false_result.proof; max_nodes = 4, time_limit_sec = 60)
    empty = parse_instance(replace(xml, "<var id=\"padding\">0..$wide</var>" => "<var id=\"padding\"/>"))
    vacuous = solve_quantified(empty; max_nodes = 0, time_limit_sec = 60)
    @test vacuous.truth === true && isempty(vacuous.proof.root.choices)
    @test verify_quantified_proof(empty, vacuous.proof; max_nodes = 0, time_limit_sec = 60)

    guarded = parse_instance(replace(xml, "QCSP" => "QCSP+", "0..$wide" => "0..1",
        "</constraints>" => "<intension id=\"guard\">eq(padding,1)</intension></constraints>",
        "<forall>x padding</forall>" => "<forall><vars>x padding</vars><ctrs>guard</ctrs></forall>"))
    guarded_result = solve_quantified(guarded; time_limit_sec = 60)
    @test guarded_result.truth === true && guarded_result.proof.root.choices == [[0, 1], [1, 1]]
    @test verify_quantified_proof(guarded, guarded_result.proof; time_limit_sec = 60)
    @test !verify_quantified_proof(guarded, solve_quantified(source; time_limit_sec = 60).proof; time_limit_sec = 60)
    legacy = solve_quantified(guarded; project_unused = false, time_limit_sec = 60)
    @test !legacy.proof.project_unused && verify_quantified_proof(guarded, legacy.proof; time_limit_sec = 60)
end

@testitem "XCSP3 restricted quantifier legality" tags=[:quantified] begin
    fixture(prefix, constraints) = parse_instance("""
        <instance type="QCSP+" format="XCSP3"><variables>
            <var id="x">0..1</var><var id="y">0..1</var><var id="z">0..1</var>
        </variables><constraints>$constraints</constraints><quantification>$prefix</quantification></instance>
        """)
    prefix = """
        <exists><vars>x</vars></exists>
        <forall><vars>y</vars><ctrs>guard</ctrs></forall>
        <exists><vars>z</vars><ctrs>reply</ctrs></exists>
        """
    constraints = """
        <intension id="guard">eq(x,y)</intension>
        <allDifferent id="reply">y z</allDifferent>
        <intension>ne(z,x)</intension>
        """
    model = fixture(prefix, constraints)
    result = solve_quantified(model; time_limit_sec = 60)
    @test result.truth === true && verify_quantified_proof(model, result.proof; time_limit_sec = 60)
    @test result.proof.root.choices == [[0]]
    universal = only(result.proof.root.children)
    @test universal.choices == [[0]] && only(universal.children).choices == [[1]]
    forged = deepcopy(result.proof)
    only(forged.root.children).choices[1][1] = 1
    @test !verify_quantified_proof(model, forged; time_limit_sec = 60)

    vacuous = fixture(prefix, replace(constraints, "eq(x,y)" => "lt(y,0)", "ne(z,x)" => "lt(z,0)"))
    result = solve_quantified(vacuous; time_limit_sec = 60)
    @test result.truth === true && isempty(only(result.proof.root.children).choices)
    @test verify_quantified_proof(vacuous, result.proof; time_limit_sec = 60)
    impossible_reply = fixture(prefix, replace(constraints, "<intension>ne(z,x)" => "<intension>eq(z,x)"))
    result = solve_quantified(impossible_reply; time_limit_sec = 60)
    @test result.truth === false && verify_quantified_proof(impossible_reply, result.proof; time_limit_sec = 60)
    @test_throws ArgumentError solve_quantified(fixture(prefix, replace(constraints, "eq(x,y)" => "eq(x,z)")))
    @test_throws ArgumentError solve_quantified(fixture(replace(prefix, "guard" => "unknown"), constraints))
    @test_throws ArgumentError solve_quantified(fixture(prefix, replace(constraints, "id=\"reply\"" => "id=\"guard\"")))
    @test coverage_entry(:qcsp, :strategy_and_counterstrategy).execution_profiles == (:exact_finite_quantified,)
end

@testitem "XCSP3 constructs and verifies finite quantified satisfaction models" tags=[:quantified, :generation] begin
    using XCSP3: IntegerVariable, VariableArray

    leaf(tag, text) = CoreElement(tag, Dict{String,String}(), text, CoreElement[])
    branch(tag, children...) = CoreElement(tag, Dict{String,String}(), "", collect(children))
    prefix(blocks...) = branch("quantification", blocks...)
    variable(name) = IntegerVariable(name, [0, 1])
    guard = IntensionConstraint("guard", "eq(x,y)")
    equality = IntensionConstraint("goal", "eq(x,y)")
    universal, existential = leaf("forall", "x"), leaf("exists", "y")
    restricted = prefix(branch("exists", leaf("vars", "x")),
        branch("forall", leaf("vars", "y"), leaf("ctrs", "guard")),
        branch("exists", leaf("vars", "z")))
    cost_attrs = Dict("type" => "soft")
    cost_predicate = CoreConstraint(nothing, :intension,
        (; element=CoreElement("intension", cost_attrs, "",
            [leaf("function", "dist(x,y)"), leaf("cost", "(eq,0)")])), cost_attrs)
    padding = IntegerVariable("padding", [(0, big(typemax(Int)) + 1)])
    cases = (
        ("QCSP", prefix(universal, existential), [variable("x"), variable("y")], [equality],
            "<forall>x</forall><exists>y</exists>", true, [[0], [1]], [[0], [1]]),
        ("QCSP", prefix(existential, universal), [variable("x"), variable("y")], [equality],
            "<exists>y</exists><forall>x</forall>", false, [[0], [1]], [[1], [0]]),
        ("QCSP", prefix(leaf("forall", "x[]"), existential),
            [VariableArray("x", [2], Dict{String,Vector{Int}}(), [0, 1]), IntegerVariable("y", [0, 1, 2])],
            [IntensionConstraint("sum", "eq(y,add(x[0],x[1]))")],
            "<forall>x[]</forall><exists>y</exists>", true, [[0,0], [1,0], [0,1], [1,1]],
            [[0], [1], [1], [2]]),
        ("QCSP+", restricted, variable.(["x", "y", "z"]),
            [guard, IntensionConstraint("goal", "ne(y,z)")],
            "<forall><vars>y</vars><ctrs>guard</ctrs></forall>", true, [[0]], [[0]]),
        ("QCSP", prefix(leaf("forall", "x padding"), existential),
            [variable("x"), padding, variable("y")], [equality],
            "<forall>x padding</forall><exists>y</exists>", true, [[0,0], [1,0]], [[0], [1]]),
        ("QCSP", prefix(universal, existential), [variable("x"), variable("y")], [cost_predicate],
            "<function>dist(x,y)</function><cost>(eq,0)</cost>", true, [[0], [1]], [[0], [1]]),
    )
    for (framework, quantification, variables, constraints, fragment, truth, choices, replies) in cases
        authored = generate_framework_instance(framework, quantification; variables, constraints)
        xml = write_instance(authored; preserve_structure=false)
        @test occursin(fragment, xml)
        for model in (authored, parse_instance(xml), parse_instance_json(write_instance_json(authored)))
            result = solve_quantified(model; max_nodes=25, time_limit_sec=60)
            @test result.truth === truth && result.status === (truth ? :feasible : :infeasible)
            @test result.proof.root.choices == choices
            @test [only(child.choices) for child in result.proof.root.children] == replies
            @test verify_quantified_proof(model, result.proof; max_nodes=25, time_limit_sec=60)
            forged = deepcopy(result.proof)
            empty!(forged.root.children)
            @test !verify_quantified_proof(model, forged; time_limit_sec=60)
        end
    end
    @test_throws ArgumentError generate_framework_instance("QCSP", prefix(universal, universal);
        variables=[variable("x"), variable("y")], constraints=[equality])
    bad_guard = prefix(branch("forall", leaf("vars", "x"), leaf("ctrs", "guard")),
        branch("exists", leaf("vars", "y")))
    @test_throws ArgumentError generate_framework_instance("QCSP+", bad_guard;
        variables=[variable("x"), variable("y")], constraints=[guard])
    missing_cost = CoreConstraint(nothing, :intension,
        (; element=CoreElement("intension", cost_attrs, "",
            [leaf("function", "dist(x,y)"), leaf("cost", "missing")])), cost_attrs)
    @test_throws ArgumentError generate_framework_instance("QCSP", prefix(universal, existential);
        variables=[variable("x"), variable("y")], constraints=[missing_cost])
end

@testitem "XCSP3 quantified projection respects vacuity and unbounded witnesses" tags=[:quantified, :quantified_projection] begin
    using XCSP3

    finite = Dict{String,XCSP3.Domain}("used" => XCSP3.DomainValue[0, 1],
        "free" => XCSP3.DomainValue[3, 4], "empty" => XCSP3.DomainValue[])
    projected = XCSP3._project_quantified_domains(finite, ["used", "free", "empty"], Set(["used"]))
    @test projected["used"] == XCSP3.DomainValue[0, 1]
    @test projected["free"] == XCSP3.DomainValue[3]
    @test isempty(projected["empty"])

    interval(lo, hi) = Tuple{XCSP3._IntegerEndpoint,XCSP3._IntegerEndpoint}[(lo, hi)]
    witness = Dict{String,Union{XCSP3.Domain,XCSP3._UnboundedSolutionDomain}}(
        "open" => XCSP3._UnboundedSolutionDomain(interval(nothing, big(5))),
        "lower" => XCSP3._UnboundedSolutionDomain(interval(big(2), nothing)),
        "full" => XCSP3._UnboundedSolutionDomain(interval(nothing, nothing)),
        "vacuous" => XCSP3._UnboundedSolutionDomain(Tuple{XCSP3._IntegerEndpoint,XCSP3._IntegerEndpoint}[]))
    projected = XCSP3._project_quantified_domains(witness, ["open", "lower", "full", "vacuous"], Set{String}())
    @test projected["open"] == XCSP3.DomainValue[big(5)]
    @test projected["lower"] == XCSP3.DomainValue[big(2)]
    @test projected["full"] == XCSP3.DomainValue[0]
    @test projected["vacuous"] isa XCSP3._UnboundedSolutionDomain &&
        isempty(projected["vacuous"].intervals)
    for name in ("open", "lower", "full")
        @test XCSP3._solution_domain_contains(witness[name], only(projected[name]))
    end
    kept = XCSP3._project_quantified_domains(witness, ["open"], Set(["open"]))
    @test kept["open"] === witness["open"]

    fixture(prefix, constraints) = parse_instance("""
        <instance type="QCSP+" format="XCSP3"><variables>
            <var id="x">0..1</var><var id="y">0..1</var>
        </variables><constraints>$constraints</constraints><quantification>$prefix</quantification></instance>
        """)
    prefix = "<exists><vars>x</vars></exists><forall><vars>y</vars><ctrs>guard</ctrs></forall>"
    guard = "<intension id=\"guard\">eq(x,y)</intension>"
    model = fixture(prefix, guard)
    result = solve_quantified(model; time_limit_sec = 60)
    @test result.truth === true
    @test verify_quantified_proof(model, result.proof; time_limit_sec = 60)
    @test_throws ArgumentError solve_quantified(fixture(replace(prefix, "guard" => "absent"), guard);
        time_limit_sec = 60)
    @test_throws ArgumentError solve_quantified(fixture(prefix,
        guard * "<intension id=\"guard\">ne(x,y)</intension>"); time_limit_sec = 60)
end
