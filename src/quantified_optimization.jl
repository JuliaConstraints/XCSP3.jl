const _QCOP_FUNCTIONS = (:sum, :product, :average, :deviation, :median, :count)

struct _QCOPAggregate
    name::String
    operator::Symbol
    source::String
end

struct _QCOPBlock
    target::Union{Nothing,String}
    minimize::Bool
    aggregates::Vector{_QCOPAggregate}
end

"""A winning quantified strategy and its exact values visible at the root."""
struct QuantifiedOptimum
    strategy::QuantifiedProof
    values::Dict{String,_RealNumber}
    objective_value::Union{Nothing,_RealNumber}
end

function _qcop_block_fields(block, restricted)
    common = CoreElement[]
    extras = CoreElement[]
    for child in block.children
        if child.tag in ("vars", "ctrs") && isempty(extras)
            push!(common, child)
        else
            push!(extras, child)
        end
    end
    isempty(block.children) || !isempty(common) ||
        throw(ArgumentError("an XCSP3 optimization block requires a variable list"))
    plain = CoreElement(block.tag, block.attributes, block.text, common)
    text, ids = _quantified_block_text(plain, true)
    restricted || isempty(ids) || throw(ArgumentError("QCOP restrictions require QCOP+"))
    return text, ids, extras
end

function _qcop_read_block(block, restricted)
    _, _, extras = _qcop_block_fields(block, restricted)
    aggregates = _QCOPAggregate[]
    if block.tag == "exists"
        isempty(extras) && return _QCOPBlock(nothing, true, aggregates)
        length(extras) == 1 || throw(ArgumentError("an XCSP3 existential block allows one objective"))
        objective = only(extras)
        objective.tag in ("minimize", "maximize") && _weighted_scalar(objective) &&
            _is_scalar_reference(objective.text) || throw(ArgumentError("invalid XCSP3 quantified objective"))
        return _QCOPBlock(objective.text, objective.tag == "minimize", aggregates)
    end
    isempty(extras) && throw(ArgumentError("an XCSP3 universal optimization block requires aggregates"))
    for element in extras
        name = get(element.attributes, "id", nothing)
        element.tag == "aggregate" && isempty(element.children) && length(element.attributes) == 1 &&
            name isa String && occursin(r"\A[A-Za-z][A-Za-z_0-9]*\z", name) ||
            throw(ArgumentError("invalid XCSP3 aggregate declaration"))
        call = match(r"\A([a-z]+)\s*\(\s*([^()]+?)\s*\)\z", element.text)
        isnothing(call) && throw(ArgumentError("expected an XCSP3 aggregate function and operand"))
        operator = Symbol(call.captures[1]::AbstractString)
        source = String(call.captures[2]::AbstractString)
        operator in _QCOP_FUNCTIONS && _is_scalar_reference(source) ||
            throw(ArgumentError("unsupported XCSP3 aggregate expression"))
        push!(aggregates, _QCOPAggregate(name::String, operator, source))
    end
    return _QCOPBlock(nothing, true, aggregates)
end

function _prepare_qcop(instance, max_variables; project_unused = true)
    quantified = _prepare_quantified(instance, max_variables; optimization = true)
    preferences = [_qcop_read_block(block, endswith(instance.type, "+")) for block in quantified.prefix]
    variable_level = Dict(name => level for (level, block) in enumerate(quantified.blocks) for name in block.names)
    aggregate_level = Dict{String,Int}()
    for (level, block) in enumerate(preferences), aggregate in block.aggregates
        name = aggregate.name
        (haskey(variable_level, name) || haskey(aggregate_level, name)) &&
            throw(ArgumentError("duplicate XCSP3 aggregate or variable $name"))
        aggregate_level[name] = level
    end
    next_universal = length(preferences) + 1
    for level in reverse(eachindex(preferences))
        block = preferences[level]
        function check_visible(name)
            (get(variable_level, name, typemax(Int)) < next_universal ||
                get(aggregate_level, name, 0) == next_universal) ||
                throw(ArgumentError("XCSP3 quantified value $name is unavailable across this universal boundary"))
        end
        isnothing(block.target) || check_visible(block.target)
        for aggregate in block.aggregates
            check_visible(aggregate.source)
        end
        quantified.blocks[level].universal && (next_universal = level)
    end
    if project_unused
        references = copy(quantified.references)
        for preference in preferences
            isnothing(preference.target) || push!(references, preference.target)
            union!(references, (aggregate.source for aggregate in preference.aggregates))
        end
        # Equivalent existential alternatives are interchangeable. A
        # universal tuple still contributes one copy to every aggregate.
        names = (name for block in quantified.blocks if !block.universal for name in block.names)
        search_domains = _project_quantified_domains(quantified.search_domains, names, references)
        quantified = merge(quantified, (; search_domains, project_unused))
    end
    return (; quantified, preferences)
end

function _qcop_aggregate(operator, values)
    operator === :count && return _RealNumber(length(values))
    operator === :sum && return sum(values; init = zero(_RealNumber))
    operator === :product && return prod(values; init = one(_RealNumber))
    # The remaining functions use zero as their empty-multiset value.
    isempty(values) && return zero(_RealNumber)
    if operator === :median
        ordered = sort(values)
        middle = (length(values) + 1) ÷ 2
        return isodd(length(values)) ? ordered[middle] : (ordered[middle] + ordered[middle+1]) / 2
    end
    average = sum(values) / length(values)
    operator === :average && return average
    variance = sum(value -> (value - average)^2, values) / length(values)
    numerator_root = isqrt(numerator(variance))
    denominator_root = isqrt(denominator(variance))
    numerator_root^2 == numerator(variance) && denominator_root^2 == denominator(variance) ||
        throw(ArgumentError("XCSP3 deviation is irrational in this rational QCOP profile"))
    return numerator_root // denominator_root
end

struct _QCOPCandidate
    node::QuantifiedNode
    values::Dict{String,_RealNumber}
end

struct _QCOPFrame
    cursor::_QuantifiedCursor
    choices::Vector{Vector{DomainInteger}}
    groups::Vector{Vector{_QCOPCandidate}}
    candidates::Vector{_QCOPCandidate}
    best::Base.RefValue{Union{Nothing,_RealNumber}}
end

_QCOPFrame(block) = _QCOPFrame(_QuantifiedCursor(block), Vector{DomainInteger}[],
    Vector{_QCOPCandidate}[], _QCOPCandidate[], Ref{Union{Nothing,_RealNumber}}(nothing))

function _qcop_lookup(candidate, name, assignment)
    haskey(candidate.values, name) && return candidate.values[name]
    return _RealNumber(assignment[name])
end

function _qcop_visible_values(aggregates, children, choices, block, assignment)
    result = Dict{String,_RealNumber}()
    for aggregate in aggregates
        position = findfirst(==(aggregate.source), block.names)
        values = if isnothing(position)
            _RealNumber[_qcop_lookup(child, aggregate.source, assignment) for child in children]
        else
            _RealNumber[choice[position] for choice in choices]
        end
        result[aggregate.name] = _qcop_aggregate(aggregate.operator, values)
    end
    return result
end

function _qcop_store_existential!(frame, preference, children, choice, block, assignment, visit!)
    for child in children
        visit!()
        score = isnothing(preference.target) ? nothing : _qcop_lookup(child, preference.target, assignment)
        best = frame.best[]
        if !isnothing(score) && !isnothing(best) && score != best
            better = preference.minimize ? score < best : score > best
            better || continue
            empty!(frame.candidates)
        end
        frame.best[] = score
        values = copy(child.values)
        for (name, value) in zip(block.names, choice)
            values[name] = _RealNumber(value)
        end
        push!(frame.candidates, _QCOPCandidate(QuantifiedNode([choice], [child.node]), values))
    end
    return nothing
end

function _qcop_finish_universal!(frame, preference, block, assignment, visit!)
    indices = ones(Int, length(frame.groups))
    while true
        visit!()
        children = _QCOPCandidate[group[indices[i]] for (i, group) in enumerate(frame.groups)]
        values = _qcop_visible_values(preference.aggregates, children, frame.choices, block, assignment)
        push!(frame.candidates, _QCOPCandidate(QuantifiedNode(frame.choices, [child.node for child in children]), values))
        i = findfirst(j -> indices[j] < length(frame.groups[j]), eachindex(indices))
        isnothing(i) && break
        indices[i] += 1
        fill!(view(indices, 1:(i-1)), 1)
    end
    return frame.candidates
end

function _search_qcop(plan, visit!)
    (; quantified, preferences) = plan
    (; blocks, domains, search_domains, goal) = quantified
    frames = Vector{_QCOPFrame}(undef, length(blocks))
    frames[1] = _QCOPFrame(first(blocks))
    assignment = Dict{String,DomainInteger}()
    leaf = _QCOPCandidate(QuantifiedNode(), Dict{String,_RealNumber}())
    level = 1
    children = nothing
    while level > 0
        frame, block, preference = frames[level], blocks[level], preferences[level]
        if isnothing(children)
            if !_advance_quantified!(frame.cursor, block, search_domains, assignment)
                children = block.universal ? _qcop_finish_universal!(frame, preference, block, assignment, visit!) :
                    frame.candidates
                _clear_quantified!(assignment, block)
                level -= 1
                continue
            end
            visit!()
            _quantified_holds(block.restrictions, assignment, domains) || continue
            if level < length(blocks)
                level += 1
                frames[level] = _QCOPFrame(blocks[level])
                continue
            end
            children = _quantified_holds(goal, assignment, domains) ? [leaf] : _QCOPCandidate[]
        end
        if block.universal && isempty(children)
            _clear_quantified!(assignment, block)
            level -= 1
            continue
        end
        choice = DomainInteger[assignment[name] for name in block.names]
        if block.universal
            push!(frame.choices, choice)
            push!(frame.groups, children)
        else
            _qcop_store_existential!(frame, preference, children, choice, block, assignment, visit!)
        end
        children = nothing
    end
    return children::Vector{_QCOPCandidate}
end

function _qcop_same_tree(left, right)
    pending = [(left, right)]
    while !isempty(pending)
        a, b = pop!(pending)
        a.choices == b.choices && length(a.children) == length(b.children) || return false
        append!(pending, zip(a.children, b.children))
    end
    return true
end

"""
    verify_quantified_optimum(instance, optimum; max_variables=10000, max_nodes=100000, time_limit_sec=1.0)

Check the source winning strategy, then replay the finite search to confirm its
nested preferences, visible aggregate values and optional root objective.
Return false on verification budget exhaustion.
"""
function verify_quantified_optimum(instance::Instance, optimum::QuantifiedOptimum;
    max_variables::Integer = 10000, max_nodes::Integer = 100000, time_limit_sec::Real = 1.0)
    started = time_ns()
    _, visit! = _quantified_visit_counter(started, max_nodes, time_limit_sec)
    _, check! = _quantified_visit_counter(started, max_nodes, time_limit_sec)
    plan = _prepare_qcop(instance, max_variables; project_unused=optimum.strategy.project_unused)
    target = first(plan.preferences).target
    optimum.strategy.truth || return false
    try
        _verify_quantified(plan.quantified, optimum.strategy, check!) || return false
        for candidate in _search_qcop(plan, visit!)
            claimed = isnothing(target) ? nothing : candidate.values[target]
            if optimum.objective_value == claimed && candidate.values == optimum.values &&
                _qcop_same_tree(candidate.node, optimum.strategy.root)
                return (time_ns() - started) / 1e9 < time_limit_sec
            end
        end
        return false
    catch failure
        failure isa _QuantifiedSearchLimit || rethrow()
        return false
    end
end

"""
    solve_quantified_optimization(instance; max_variables=10000, max_nodes=100000,
        time_limit_sec=1.0, project_unused=true)

Solve a finite integer QCOP or QCOP+. Preserve ties and unconstrained choices
until ancestor preferences have been resolved. Universal aggregates consume one
value per admissible tuple. A terminal existential variable may have an
infinite declared domain if a mandatory `element` with a constant list or matrix bounds its
value. Unused finite existential variables contribute one representative
unless `project_unused=false`. Exact rational summaries include population
deviation when its square root is rational. Empty sum, count, average, median
and deviation yield zero, and empty product yields one. The node budget counts
attempted tuples and candidate combinations, separately from certificate checks.
"""
function solve_quantified_optimization(instance::Instance;
    max_variables::Integer = 10000, max_nodes::Integer = 100000, time_limit_sec::Real = 1.0,
    project_unused::Bool = true)
    started = time_ns()
    visited, visit! = _quantified_visit_counter(started, max_nodes, time_limit_sec)
    checked, check! = _quantified_visit_counter(started, max_nodes, time_limit_sec)
    plan = _prepare_qcop(instance, max_variables; project_unused)
    prefix = [(quantifier = block.universal ? :forall : :exists, variables = copy(block.names))
        for block in plan.quantified.blocks]
    result(status; proof = nothing, optimum = nothing) =
        (; status, proof, optimum, prefix, truth = isnothing(proof) ? nothing : proof.truth,
           objective_value = isnothing(optimum) ? nothing : optimum.objective_value,
           visited = visited[], proof_nodes_checked = checked[], optimality_proven = status === :optimal)
    try
        candidates = _search_qcop(plan, visit!)
        if isempty(candidates)
            proof = _search_quantified(plan.quantified, visit!)
            !proof.truth && _verify_quantified(plan.quantified, proof, check!) ||
                error("invalid internal XCSP3 quantified optimization counterstrategy")
            (time_ns() - started) / 1e9 < time_limit_sec || throw(_QuantifiedSearchLimit(:time_limit))
            return result(:infeasible; proof)
        end
        candidate = first(candidates)
        proof = QuantifiedProof(true, candidate.node, project_unused)
        _verify_quantified(plan.quantified, proof, check!) ||
            error("invalid internal XCSP3 quantified optimum strategy")
        target = first(plan.preferences).target
        value = isnothing(target) ? nothing : candidate.values[target]
        (time_ns() - started) / 1e9 < time_limit_sec || throw(_QuantifiedSearchLimit(:time_limit))
        return result(:optimal; proof, optimum = QuantifiedOptimum(proof, candidate.values, value))
    catch failure
        failure isa _QuantifiedSearchLimit || rethrow()
        return result(failure.status)
    end
end

@testitem "XCSP3 quantified optimization and rational aggregate summaries" tags=[:qcop] begin
    for variant in (:quantifier_prefix, :rational_aggregates, :optimal_strategy)
        entry = coverage_entry(:qcop, variant)
        @test entry.verify_assignment && :exact_finite_quantified_optimization in entry.execution_profiles
    end
    xml = """
        <instance format="XCSP3" type="QCOP+">
          <variables><var id="x">0..1</var><var id="i">0..3</var><var id="z">1..7</var></variables>
          <constraints>
            <intension id="allowed">eq(mod(i,2),x)</intension>
            <element><list>4 1 7 2</list><index>i</index><value>z</value></element>
          </constraints>
          <quantification>
            <exists><vars>x</vars><minimize>s</minimize></exists>
            <forall><vars>i</vars><ctrs>allowed</ctrs>
              <aggregate id="s">sum(z)</aggregate><aggregate id="p">product(z)</aggregate>
              <aggregate id="a">average(z)</aggregate><aggregate id="d">deviation(z)</aggregate>
              <aggregate id="m">median(z)</aggregate><aggregate id="c">count(i)</aggregate>
            </forall>
            <exists><vars>z</vars></exists>
          </quantification>
        </instance>
        """
    source = parse_instance(xml)
    metadata = XCSP3._instance_metadata(source, "source")
    prefix = XCSP3._instance_section(metadata, "quantification")
    authored = generate_framework_instance("QCOP+", prefix;
        variables=source.variables, constraints=source.constraints)
    generated_xml = write_instance(authored; preserve_structure=false)
    @test occursin("<aggregate id=\"a\">average(z)</aggregate>", generated_xml)
    for model in (source, authored, parse_instance(generated_xml),
            parse_instance_json(write_instance_json(source; preserve_structure=false)))
        solved = solve_quantified_optimization(model; time_limit_sec=60)
        @test solved.status === :optimal && solved.truth === true && solved.optimality_proven
        @test solved.objective_value == 3
        @test solved.proof.root.choices == [[1]]
        @test only(solved.proof.root.children).choices == [[1], [3]]
        @test solved.optimum.values == Dict("x"=>1, "s"=>3, "p"=>2, "a"=>3//2, "d"=>1//2, "m"=>3//2, "c"=>2)
        @test verify_quantified_proof(model, solved.proof; time_limit_sec=60)
        @test verify_quantified_optimum(model, solved.optimum; time_limit_sec=60)
        tampered = deepcopy(solved.optimum)
        tampered.values["d"] = 0
        @test !verify_quantified_optimum(model, tampered; time_limit_sec=60)
    end
    maximum_model = parse_instance(replace(xml, "minimize" => "maximize"))
    solved = solve_quantified_optimization(maximum_model; time_limit_sec=60)
    @test solved.objective_value == 11 && solved.proof.root.choices == [[0]]
    @test !verify_quantified_optimum(source,solved.optimum; time_limit_sec=60)
    limited = solve_quantified_optimization(source; max_nodes=1, time_limit_sec=60)
    @test limited.status === :node_limit && isnothing(limited.truth) && isnothing(limited.optimum)
    @test solve_quantified_optimization(source; time_limit_sec=0).status === :time_limit
    @test_throws ArgumentError solve_quantified_optimization(parse_instance(replace(xml, "<minimize>s" => "<minimize>z")))
    @test_throws ArgumentError solve_quantified_optimization(parse_instance(replace(xml, "id=\"p\"" => "id=\"s\"")))
    @test_throws ArgumentError solve_quantified_optimization(parse_instance(replace(xml, "QCOP+" => "QCOP")))
    vacuous = parse_instance(replace(xml, "eq(mod(i,2),x)" => "lt(i,0)"))
    solved = solve_quantified_optimization(vacuous; time_limit_sec=60)
    @test solved.optimum.values == Dict("x"=>0, "s"=>0, "p"=>1, "a"=>0, "d"=>0, "m"=>0, "c"=>0)
    @test isempty(only(solved.proof.root.children).choices)
    impossible = parse_instance(replace(xml, "</constraints>" => "<intension>lt(z,0)</intension></constraints>"))
    solved = solve_quantified_optimization(impossible; time_limit_sec=60)
    @test solved.truth === false && solved.status === :infeasible && isnothing(solved.optimum)
    @test verify_quantified_proof(impossible, solved.proof; time_limit_sec=60)
end

@testitem "XCSP3 quantified optimization projects only unused existential domains" tags=[:qcop, :qcop_projection] begin
    wide = big(typemax(Int)) + 1
    xml = """
        <instance format="XCSP3" type="QCOP">
          <variables>
            <var id="padding">0..$wide</var><var id="u">0..1</var><var id="spare">0..1</var>
            <var id="y">1..2</var><var id="tail">0..$wide</var>
          </variables>
          <constraints><intension>eq(y,add(u,1))</intension></constraints>
          <quantification>
            <exists><vars>padding</vars><minimize>s</minimize></exists>
            <forall><vars>u spare</vars><aggregate id="s">sum(y)</aggregate><aggregate id="n">count(y)</aggregate></forall>
            <exists><vars>y tail</vars><minimize>y</minimize></exists>
          </quantification>
        </instance>
        """
    source = parse_instance(xml)
    prefix = XCSP3._instance_section(XCSP3._instance_metadata(source, "source"), "quantification")
    authored = generate_framework_instance("QCOP", prefix;
        variables=source.variables, constraints=source.constraints)
    for model in (source, authored, parse_instance(write_instance(authored; preserve_structure=false)),
            parse_instance_json(write_instance_json(source)))
        result = solve_quantified_optimization(model; max_nodes = 64, time_limit_sec = 60)
        @test result.optimality_proven && result.proof.project_unused
        @test result.objective_value == 6 && result.optimum.values["n"] == 4
        @test result.proof.root.choices == [[0]]
        branches = only(result.proof.root.children)
        @test branches.choices == [[0, 0], [1, 0], [0, 1], [1, 1]]
        @test [only(child.choices) for child in branches.children] == [[1, 0], [2, 0], [1, 0], [2, 0]]
        @test verify_quantified_proof(model, result.proof; max_nodes = 9, time_limit_sec = 60)
        @test verify_quantified_optimum(model, result.optimum; max_nodes = 64, time_limit_sec = 60)
        @test !verify_quantified_optimum(model, QuantifiedOptimum(result.proof,
            merge(result.optimum.values, Dict("n" => big(2)//1)), result.objective_value); time_limit_sec = 60)
        @test solve_quantified_optimization(model; project_unused = false, max_nodes = 64,
            time_limit_sec = 60).status === :node_limit
    end
    preference_source = parse_instance(replace(xml, """id="tail">0..$wide""" => """id="tail">0..2""",
        "<minimize>y</minimize>" => "<maximize>tail</maximize>"))
    preferred = solve_quantified_optimization(preference_source; max_nodes = 100, time_limit_sec = 60)
    @test preferred.optimality_proven
    @test all(child -> only(child.choices)[2] == 2, only(preferred.proof.root.children).children)
    @test verify_quantified_optimum(preference_source, preferred.optimum; max_nodes = 100, time_limit_sec = 60)
    infeasible = parse_instance(replace(xml, "add(u,1)" => "add(u,2)"))
    counterstrategy = solve_quantified_optimization(infeasible; max_nodes = 64, time_limit_sec = 60)
    @test counterstrategy.truth === false && counterstrategy.proof.project_unused
    @test verify_quantified_proof(infeasible, counterstrategy.proof; max_nodes = 16, time_limit_sec = 60)
end

@testitem "XCSP3 quantified optimization retains ties and respects scope" tags=[:qcop] begin
    entry = coverage_entry(:qcop, :finite_nested_preferences)
    @test entry.verify_assignment && :exact_finite_quantified_optimization in entry.execution_profiles
    xml = """
        <instance type="QCOP" format="XCSP3">
          <variables><var id="x">0</var><var id="u">0..1</var><var id="z">0..1</var><var id="w">0..1</var></variables>
          <constraints><intension>eq(w,0)</intension></constraints>
          <quantification>
            <exists><vars>x</vars><maximize>s</maximize></exists>
            <forall><vars>u</vars><aggregate id="s">sum(z)</aggregate></forall>
            <exists><vars>z w</vars><minimize>w</minimize></exists>
          </quantification>
        </instance>
        """
    ties = parse_instance(xml)
    solved = solve_quantified_optimization(ties; time_limit_sec=60)
    @test solved.objective_value == 2 && verify_quantified_optimum(ties,solved.optimum;time_limit_sec=60)
    @test [only(child.choices) for child in only(solved.proof.root.children).children] == [[1,0],[1,0]]
    nested_preference = parse_instance(replace(xml, "<minimize>w" => "<minimize>z"))
    metadata = XCSP3._instance_metadata(nested_preference, "source")
    prefix = XCSP3._instance_section(metadata, "quantification")
    authored = generate_framework_instance("QCOP", prefix;
        variables=nested_preference.variables, constraints=nested_preference.constraints)
    for model in (nested_preference, authored, parse_instance(write_instance(authored; preserve_structure=false)))
        preferred = solve_quantified_optimization(model; time_limit_sec=60)
        @test preferred.optimality_proven && preferred.objective_value == 0
        @test verify_quantified_optimum(nested_preference, preferred.optimum; time_limit_sec=60)
        @test !verify_quantified_optimum(ties, preferred.optimum; time_limit_sec=60)
    end

    nested_aggregation = parse_instance("""
        <instance type="QCOP" format="XCSP3">
          <variables><var id="x">0..1</var><var id="a">0..1</var><var id="b">0..1</var><var id="z">1..4</var></variables>
          <constraints><intension>eq(z,add(x,a,b,1))</intension></constraints>
          <quantification>
            <exists><vars>x</vars><minimize>top</minimize></exists>
            <forall><vars>a</vars><aggregate id="top">sum(mid)</aggregate></forall>
            <forall><vars>b</vars><aggregate id="mid">product(z)</aggregate></forall>
            <exists><vars>z</vars></exists>
          </quantification>
        </instance>
        """)
    solved = solve_quantified_optimization(nested_aggregation; time_limit_sec=60)
    @test solved.objective_value == 8 && solved.proof.root.choices == [[0]]
    @test verify_quantified_optimum(nested_aggregation,solved.optimum;time_limit_sec=60)
    irrational = parse_instance(replace(xml, "0..1</var><var id=\"z\"" => "0..2</var><var id=\"z\"",
        "eq(w,0)" => "and(eq(w,0),eq(z,if(eq(u,2),1,0)))", "sum(z)" => "deviation(z)"))
    @test_throws ArgumentError solve_quantified_optimization(irrational; time_limit_sec=60)
end

@testitem "XCSP3 QCOP certifies an explicit cost predicate" tags=[:qcop] begin
    source = parse_instance("""
        <instance format="XCSP3" type="QCOP">
          <variables><var id="x">0..1</var><var id="y">0..1</var><var id="z">0..2</var></variables>
          <constraints><intension type="soft"><function>add(x,y)</function><cost>z</cost></intension></constraints>
          <quantification>
            <exists><vars>x</vars><maximize>score</maximize></exists>
            <forall><vars>y</vars><aggregate id="score">average(z)</aggregate></forall>
            <exists><vars>z</vars></exists>
          </quantification>
        </instance>
        """)
    prefix = XCSP3._instance_section(XCSP3._instance_metadata(source, "source"), "quantification")
    authored = generate_framework_instance("QCOP", prefix;
        variables=source.variables, constraints=source.constraints)
    xml = write_instance(authored; preserve_structure=false)
    @test occursin("<cost>z</cost>", xml)
    for model in (authored, parse_instance(xml), parse_instance_json(write_instance_json(authored)))
        result = solve_quantified_optimization(model; time_limit_sec=60)
        @test result.optimality_proven && result.objective_value == 3//2
        @test result.proof.root.choices == [[1]]
        @test [only(child.choices) for child in only(result.proof.root.children).children] == [[1], [2]]
        @test verify_quantified_optimum(source, result.optimum; time_limit_sec=60)
        forged = deepcopy(result.proof)
        only(forged.root.children).children[1].choices[1][1] = 0
        @test !verify_quantified_proof(source, forged; time_limit_sec=60)
    end
end

@testitem "XCSP3 QCOP+ bounds the terminal existential domain of example 185" tags=[:qcop] begin
    entry = coverage_entry(:qcop, :terminal_existential_constant_element_bound)
    @test entry.verify_assignment && :exact_finite_quantified_optimization in entry.execution_profiles
    xml = """
        <instance format="XCSP3" type="QCOP+">
          <variables><var id="x">0 1</var><var id="i">0..9</var><var id="z">0..+infinity</var></variables>
          <constraints>
            <intension id="res">eq(mod(i,2),x)</intension>
            <element id="goal"><list>12 5 6 9 4 3 13 10 12 5</list><index>i</index><value>z</value></element>
          </constraints>
          <quantification>
            <exists><vars>x</vars><minimize>s</minimize></exists>
            <forall><vars>i</vars><ctrs>res</ctrs><aggregate id="s">sum(z)</aggregate></forall>
            <exists><vars>z</vars></exists>
          </quantification>
        </instance>
        """
    source = parse_instance(xml)
    prefix = XCSP3._instance_section(XCSP3._instance_metadata(source, "source"), "quantification")
    generated = generate_framework_instance("QCOP+", prefix;
        variables=source.variables, constraints=source.constraints)
    for model in (source, generated, parse_instance(write_instance(source; preserve_structure=false)),
            parse_instance_json(write_instance_json(source; preserve_structure=false)))
        solved = solve_quantified_optimization(model; time_limit_sec=60)
        @test solved.status === :optimal && solved.objective_value == 32
        @test solved.optimality_proven && solved.proof.root.choices == [[1]]
        universal = only(solved.proof.root.children)
        @test universal.choices == [[1], [3], [5], [7], [9]]
        @test [only(only(child.choices)) for child in universal.children] == [5, 9, 3, 10, 5]
        @test verify_quantified_proof(model, solved.proof; time_limit_sec=60)
        @test verify_quantified_optimum(model, solved.optimum; time_limit_sec=60)
        @test !verify_quantified_optimum(model, solved.optimum; max_nodes=1, time_limit_sec=60)
        forged = deepcopy(solved.proof)
        only(forged.root.children).children[1].choices[1][1] = 100
        @test !verify_quantified_proof(model, forged; time_limit_sec=60)
        wrong_score = deepcopy(solved.optimum)
        wrong_score.values["s"] = 31
        @test !verify_quantified_optimum(model, wrong_score; time_limit_sec=60)
    end
    maximum = solve_quantified_optimization(parse_instance(replace(xml, "minimize" => "maximize")); time_limit_sec=60)
    @test maximum.optimality_proven && maximum.objective_value == 47
    @test !verify_quantified_optimum(source, maximum.optimum; time_limit_sec=60)
    impossible = parse_instance(replace(xml, "0..+infinity" => "14..+infinity"))
    failed = solve_quantified_optimization(impossible; time_limit_sec=60)
    @test failed.status === :infeasible && failed.truth === false
    @test verify_quantified_proof(impossible, failed.proof; time_limit_sec=60)
    @test solve_quantified_optimization(source; max_nodes=1, time_limit_sec=60).status === :node_limit

    matrix = parse_instance("""
        <instance format="XCSP3" type="QCOP">
          <variables>
            <var id="r">-2..-1</var><var id="c">5..6</var><var id="z">0..+infinity</var>
          </variables>
          <constraints>
            <element><matrix startRowIndex="-2" startColIndex="5">(-1,4)(7,2)</matrix>
              <index>r c</index><condition>(eq,z)</condition>
            </element>
          </constraints>
          <quantification><exists><vars>r c z</vars><minimize>z</minimize></exists></quantification>
        </instance>
        """)
    replay = parse_instance_json(write_instance_json(matrix; preserve_structure=false))
    result = solve_quantified_optimization(replay; time_limit_sec=60)
    @test result.optimality_proven && result.objective_value == 2
    @test result.proof.root.choices == [[-1, 6, 2]]
    @test verify_quantified_optimum(matrix, result.optimum; time_limit_sec=60)
    @test verify_quantified_proof(matrix, result.proof; time_limit_sec=60)
    forged = deepcopy(result.proof)
    forged.root.choices[1] .= [-2, 5, -1]
    @test !verify_quantified_proof(matrix, forged; time_limit_sec=60)

    for input in (
            replace(xml, "<element id=\"goal\">" => "<element id=\"goal\" hreifiedFrom=\"x\">"),
            replace(xml, "<exists><vars>z</vars></exists>" => "<exists><vars>z</vars><ctrs>goal</ctrs></exists>"),
            replace(xml, "<element id=\"goal\">" => "<or><intension>eq(x,0)</intension><element id=\"goal\">",
                "</element>" => "</element></or>"),
            replace(xml, "<list>12 5 6" => "<list>x 5 6"),
            replace(xml, "0..9" => "0..+infinity"))
        @test_throws ArgumentError solve_quantified_optimization(parse_instance(input); time_limit_sec=60)
    end
    # An earlier existential can win by making the subsequent forall vacuous,
    # even with a value outside the global element list.
    vacuous = parse_instance("""
        <instance format="XCSP3" type="QCOP+">
          <variables><var id="z">0..+infinity</var><var id="i">0</var></variables>
          <constraints><intension id="res">ne(z,99)</intension><element><list>0 1</list><value>z</value></element>
            <intension>lt(i,0)</intension></constraints>
          <quantification>
            <exists><vars>z</vars><minimize>z</minimize></exists>
            <forall><vars>i</vars><ctrs>res</ctrs><aggregate id="n">count(i)</aggregate></forall>
          </quantification>
        </instance>
        """)
    @test_throws ArgumentError solve_quantified_optimization(vacuous; time_limit_sec=60)
end
