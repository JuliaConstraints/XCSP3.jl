const _IntegerTransition = Tuple{String,Union{Int,BigInt},String}

_is_language_state(state) = state isa AbstractString &&
    occursin(r"\A[A-Za-z][A-Za-z_0-9]*\z", state)

_language_transitions(text::AbstractString) = _language_transitions(text, _IntegerTransition, _tryparse_exact_integer)

function _language_transitions(text::AbstractString, ::Type{T}, parse_label) where {T}
    transitions = T[]
    text = strip(text)
    position = firstindex(text)
    pattern = r"\G\s*\(\s*([A-Za-z][A-Za-z0-9_]*)\s*,\s*([+-]?[0-9]+(?:[./][0-9]+)?|[A-Za-z][A-Za-z0-9_]*)\s*,\s*([A-Za-z][A-Za-z0-9_]*)\s*\)"
    while position <= lastindex(text)
        record = match(pattern, text, position)
        isnothing(record) && throw(ArgumentError("invalid XCSP3 transition triple"))
        source = record.captures[1]::AbstractString
        label = record.captures[2]::AbstractString
        destination = record.captures[3]::AbstractString
        value = parse_label(label)
        isnothing(value) && return nothing
        push!(transitions, (String(source), value, String(destination)))
        position = record.offset + ncodeunits(record.match)
    end
    return transitions
end

function _mdd_endpoints(transitions)
    sources = Set(source for (source, _, _) in transitions)
    destinations = Set(destination for (_, _, destination) in transitions)
    roots = setdiff(sources, destinations)
    terminals = setdiff(destinations, sources)
    length(roots) == length(terminals) == 1 ||
        throw(ArgumentError("mdd requires exactly one root and one terminal"))
    return only(roots), only(terminals)
end

function _parse_language_constraint(node, semantic, arrays, attributes; parse_transitions=_language_transitions)
    untyped() = (element = _core_element(node),)
    all(name -> name in ("id", "class"), keys(attributes)) || return untyped()
    children = EzXML.elements(node)
    expected = semantic === :regular ? ["list", "transitions", "start", "final"] :
               ["list", "transitions"]
    EzXML.nodename.(children) == expected &&
        all(child -> !EzXML.haselement(child), children) &&
        isempty(_direct_text(node)) || return untyped()
    all(==("id"), keys(_attributes(first(children)))) &&
        all(child -> iszero(EzXML.countattributes(child)), @view children[2:end]) || return untyped()
    list = _parsed_scalar_list(EzXML.nodecontent(children[1]), arrays)
    isnothing(list) && return untyped()
    transitions = parse_transitions(EzXML.nodecontent(children[2]))
    isnothing(transitions) && return untyped()
    if semantic === :regular
        start = String(strip(EzXML.nodecontent(children[3])))
        final = String.(split(EzXML.nodecontent(children[4])))
        return (; list, transitions, start, final)
    end
    root, terminal = _mdd_endpoints(transitions)
    return (; list, transitions, root, terminal)
end

function _validate_mdd_layers(transitions, root, terminal, scope_length)
    _is_language_state(root) && _is_language_state(terminal) && root != terminal ||
        throw(ArgumentError("mdd requires distinct root and terminal states"))
    outgoing = Dict{String,Vector{String}}()
    for (source, _, destination) in transitions
        destination != root && source != terminal ||
            throw(ArgumentError("mdd root cannot have incoming edges and terminal cannot have outgoing edges"))
        push!(get!(() -> String[], outgoing, source), destination)
    end
    levels = Dict(root => 0)
    frontier = [root]
    while !isempty(frontier)
        source = pop!(frontier)
        level = levels[source] + 1
        source == terminal && continue
        destinations = get(outgoing, source, nothing)
        isnothing(destinations) && throw(ArgumentError("mdd has a nonterminal node without outgoing edges"))
        for destination in destinations
            if haskey(levels, destination)
                levels[destination] == level ||
                    throw(ArgumentError("mdd contains a cycle or inconsistent layers"))
            else
                levels[destination] = level
                push!(frontier, destination)
            end
        end
    end
    length(levels) == length(outgoing) + 1 ||
        throw(ArgumentError("mdd contains nodes unreachable from its root"))
    get(levels, terminal, -1) == scope_length ||
        throw(ArgumentError("mdd path length must equal the scope length"))
    return nothing
end

function _validate_language_constraint(semantic, arguments; valid_label = value -> value isa Integer && !(value isa Bool))
    !isempty(arguments.list) && all(_is_scalar_reference, arguments.list) ||
        throw(ArgumentError("language constraint requires scalar variable references"))
    isempty(arguments.transitions) && throw(ArgumentError("language constraint requires transitions"))
    for transition in arguments.transitions
        transition isa Tuple && length(transition) == 3 ||
            throw(ArgumentError("language transition must be a triple"))
        source, value, destination = transition
        _is_language_state(source) && _is_language_state(destination) &&
            valid_label(value) ||
            throw(ArgumentError("language transition requires two state names and a valid label"))
    end
    if semantic === :regular
        start = get(arguments, :start, nothing)
        isnothing(start) && throw(ArgumentError("regular requires a declared start and declared final states"))
        final = get(arguments, :final, nothing)
        isnothing(final) && throw(ArgumentError("regular requires a declared start and declared final states"))
        # With few final states, bounded scans avoid building a temporary set.
        if length(final) <= 3
            declared(state) = any(t -> state == t[1] || state == t[3], arguments.transitions)
            declared(start) && !isempty(final) && all(declared, final) ||
                throw(ArgumentError("regular requires a declared start and declared final states"))
            return nothing
        end
        states = Set{String}()
        for (source, _, destination) in arguments.transitions
            push!(states, source, destination)
        end
        start in states && !isempty(final) &&
            all(state -> state in states, final) ||
            throw(ArgumentError("regular requires a declared start and declared final states"))
    else
        root = get(arguments, :root, nothing)
        isnothing(root) && throw(ArgumentError("mdd requires root and terminal states"))
        terminal = get(arguments, :terminal, nothing)
        isnothing(terminal) && throw(ArgumentError("mdd requires root and terminal states"))
        _validate_mdd_layers(arguments.transitions, root, terminal, length(arguments.list))
    end
    return nothing
end

"""
Convert a programmatically constructed regular automaton to the XCSP3 XML carrier.
"""
function CoreConstraint(constraint::RegularConstraint)
    id = isempty(constraint.id) ? nothing : constraint.id
    arguments = (list = constraint.variables, transitions = constraint.transitions,
                 start = constraint.start, final = constraint.final)
    return CoreConstraint(id, :regular, arguments)
end

"""
Convert a programmatically constructed MDD to the XCSP3 XML carrier.
"""
function CoreConstraint(constraint::MDDConstraint)
    id = isempty(constraint.id) ? nothing : constraint.id
    arguments = (list = constraint.variables, transitions = constraint.transitions,
                 root = constraint.root, terminal = constraint.terminal)
    return CoreConstraint(id, :mdd, arguments)
end

function _write_language_constraint!(io, semantic, arguments)
    _write_child!(io, "list", _token_list(arguments.list))
    transitions = join(("($source,$value,$destination)" for (source, value, destination) in arguments.transitions))
    _write_child!(io, "transitions", transitions)
    if semantic === :regular
        _write_child!(io, "start", _xml_escape(arguments.start))
        _write_child!(io, "final", _token_list(arguments.final))
    end
    return nothing
end

# A prepared NFA lends its two frontiers to at most one call at a time.
# Nested and concurrent calls can compute independently without blocking.
mutable struct _LanguageFrontiers
    const first::Set{String}
    const second::Set{String}
end

mutable struct _LanguageScratch
    @atomic frontiers::Union{Nothing,_LanguageFrontiers}
end

struct PreparedLanguageConstraint{T}
    variables::Vector{String}
    outgoing::Dict{Tuple{String,T},Vector{String}}
    start::String
    accepting::Set{String}
    scratch::Union{Nothing,_LanguageScratch}
end

"""
    prepare_language_constraint(constraint)

Validate a regular automaton or layered MDD and index its transitions for
repeated assignment checks. Deterministic paths need only the current state.
Nondeterministic checks reuse private frontiers after the first call.
The prepared constraint can be shared across concurrent read-only checks.
"""
function prepare_language_constraint(constraint::CoreConstraint)
    semantic = constraint.semantic
    arguments = constraint.arguments
    if !(semantic in (:regular, :mdd)) || hasproperty(arguments, :element) ||
            any(name -> !(name in ("id", "class")), keys(constraint.attributes))
        throw(ArgumentError("expected a typed integer regular or mdd constraint"))
    end
    _validate_language_constraint(semantic, arguments)
    label_type = all(t -> t[2] isa Int, arguments.transitions) ? Int : Integer
    outgoing = _language_transition_index(label_type, arguments.transitions)
    scratch = any(d -> length(d) > 1, values(outgoing)) ? _LanguageScratch(nothing) : nothing
    start = semantic === :regular ? arguments.start : arguments.root
    accepting = semantic === :regular ? arguments.final : (arguments.terminal,)
    return PreparedLanguageConstraint(String.(arguments.list), outgoing, start, Set{String}(accepting), scratch)
end

function _language_transition_index(::Type{T}, transitions) where {T}
    outgoing = Dict{Tuple{String,T},Vector{String}}()
    for (source, value, destination) in transitions
        push!(get!(Vector{String}, outgoing, (source, value)), destination)
    end
    foreach(unique!, values(outgoing))
    return outgoing
end

prepare_language_constraint(constraint::Union{RegularConstraint,MDDConstraint}) =
    prepare_language_constraint(CoreConstraint(constraint))

"""
    satisfies_language_constraint(constraint, assignment)

Check whether the assigned integer sequence is accepted by a regular automaton
or follows a path from the root to the terminal of an MDD. Assignments are indexed
by variable name. Accepts the XML carrier, a legacy constructor value, or a
prepared constraint.
"""
function satisfies_language_constraint(prepared::PreparedLanguageConstraint, assignment)
    scratch = prepared.scratch
    if isnothing(scratch)
        state = prepared.start
        for name in prepared.variables
            # Keep checking missing or noninteger inputs even after rejection.
            value = _assigned_integer(assignment, name)
            isnothing(state) && continue
            destinations = get(prepared.outgoing, (state, value), nothing)
            state = isnothing(destinations) ? nothing : only(destinations)
        end
        return !isnothing(state) && state in prepared.accepting
    end
    buffers = @atomicswap scratch.frontiers = nothing
    if isnothing(buffers)
        buffers = _LanguageFrontiers(Set{String}(), Set{String}())
    end
    current, next = buffers.first, buffers.second
    try
        push!(current, prepared.start)
        for name in prepared.variables
            value = _assigned_integer(assignment, name)
            for state in current
                destinations = get(prepared.outgoing, (state, value), nothing)
                isnothing(destinations) || union!(next, destinations)
            end
            current, next = next, empty!(current)
        end
        return any(in(prepared.accepting), current)
    finally
        empty!(current)
        empty!(next)
        @atomic scratch.frontiers = buffers
    end
end

function _accepts_language_word(outgoing, start, accepting, values)
    current = Set([start])
    next = empty(current)
    for value in values
        for state in current
            destinations = get(outgoing, (state, value), nothing)
            isnothing(destinations) || union!(next, destinations)
        end
        isempty(next) && return false
        current, next = next, empty!(current)
    end
    return any(in(accepting), current)
end

satisfies_language_constraint(constraint::Union{CoreConstraint,RegularConstraint,MDDConstraint}, assignment) =
    satisfies_language_constraint(prepare_language_constraint(constraint), assignment)

"""Minimum Hamming or unit edit distance to an accepted word, or `nothing` if no path exists."""
function _regular_violation(outgoing, start, accepting, word, edit)
    states = length(outgoing)
    width = length(word)
    distances = fill(typemax(Int), (width + 1) * states)
    distances[start] = 0
    pending = DataStructures.Deque{Tuple{Int,Int}}()
    push!(pending, (start, 0))
    function relax(node, distance, cost)
        candidate = distance + cost
        candidate < distances[node] || return nothing
        distances[node] = candidate
        if iszero(cost)
            pushfirst!(pending, (node, candidate))
        else
            push!(pending, (node, candidate))
        end
        return nothing
    end
    while !isempty(pending)
        vertex, distance = popfirst!(pending)
        distance == distances[vertex] || continue
        layer, offset = divrem(vertex - 1, states)
        state = offset + 1
        layer == width && state in accepting && return distance
        if layer < width
            next = (layer + 1) * states
            edit && relax(next + state, distance, 1) # Delete a source symbol.
            for (label, destination) in outgoing[state]
                relax(next + destination, distance, Int(label != word[layer + 1]))
            end
        end
        if edit
            for (_, destination) in outgoing[state]
                relax(layer * states + destination, distance, 1) # Insert a target symbol.
            end
        end
    end
    return nothing
end

@testitem "XCSP3 integer regular and mdd forms" tags=[:constraints, :regular, :mdd, :core] begin
    using XCSP3

    parse_one(tag, flags, body) = only(parse_core_constraints(
        "<constraints><$tag $flags>$body</$tag></constraints>"))
    function language_body(scope, edges; states = "")
        return "<list>$scope</list><transitions>$edges</transitions>$states"
    end
    nfa = parse_one("regular", """id="nfa" class="rule" """,
        language_body("x y z", "(a, 0,b) (a,0,c) (b,1,f) (c,0,g) (f,1,f) (g,0,g)";
                      states = "<start>a</start><final>f g</final>"))
    generated = CoreConstraint("nfa", :regular,
        (list = ["x", "y", "z"], transitions = [("a",0,"b"), ("a",0,"c"), ("b",1,"f"),
          ("c",0,"g"), ("f",1,"f"), ("g",0,"g")], start = "a", final = ["f", "g"]))
    @test nfa.arguments == generated.arguments
    @test validate_core_constraint(generated)
    @test only(parse_core_constraints(write_core_constraints([generated]))) == generated
    @test only(parse_core_constraints(write_core_constraints([nfa]))) == nfa

    mdd = parse_one("mdd", """id="m1" """,
        language_body("x y z", "(g,1,t) (b,1,g) (r,0,b) (f,0,t) (c,0,f) (r,1,c)"))
    @test mdd.arguments.root == "r"
    @test mdd.arguments.terminal == "t"
    @test only(parse_core_constraints(write_core_constraints([mdd]))) == mdd
    @test !occursin("<root>", write_core_constraints([mdd]))
    prepared_nfa = prepare_language_constraint(nfa)
    prepared_mdd = prepare_language_constraint(mdd)
    yes = Dict("x" => 0, "y" => 1, "z" => 1)
    no = Dict("x" => 0, "y" => 1, "z" => 0)
    for prepared in (prepared_nfa, prepared_mdd)
        @test_throws KeyError satisfies_language_constraint(prepared, Dict("x" => 42))
        @test_throws ArgumentError satisfies_language_constraint(prepared, Dict("x" => 42, "y" => 1.5))
        @test satisfies_language_constraint(prepared, yes)
        @test !satisfies_language_constraint(prepared, no)
        @test satisfies_language_constraint(prepared, Dict(k => big(v) for (k,v) in yes))
    end

    # Pause with a live NFA frontier while another task uses the same plan.
    struct PausedWord
        values::Dict{String,Int}
        entered::Channel{Nothing}
        resume::Channel{Nothing}
    end
    function Base.getindex(word::PausedWord, name)
        if name == "y"
            put!(word.entered, nothing)
            take!(word.resume)
        end
        return word.values[name]
    end
    word = PausedWord(yes, Channel{Nothing}(1), Channel{Nothing}(1))
    task = Threads.@spawn satisfies_language_constraint(prepared_nfa, word)
    bind(word.entered, task)
    take!(word.entered)
    try
        @test !satisfies_language_constraint(prepared_nfa, no)
    finally
        put!(word.resume, nothing)
    end
    @test fetch(task)
    @test_throws KeyError satisfies_language_constraint(prepared_nfa, Dict("x" => 0))
    @test satisfies_language_constraint(prepared_nfa, yes)
    for word in Iterators.product(ntuple(_ -> 0:1, 3)...)
        assignment = Dict(zip(["x", "y", "z"], word))
        @test satisfies_language_constraint(nfa, assignment) == (word in ((0,0,0), (0,1,1)))
        @test satisfies_language_constraint(mdd, assignment) == (word in ((0,1,1), (1,0,0)))
        @test satisfies_language_constraint(prepared_nfa, assignment) == (word in ((0,0,0), (0,1,1)))
        @test satisfies_language_constraint(prepared_mdd, assignment) == (word in ((0,1,1), (1,0,0)))
    end

    dfa = RegularConstraint(; id = "dfa", variables = ["x", "y"],
        transitions = [("a", 0, "a"), ("a", 1, "b"), ("b", 1, "b")],
        start = "a", final = ["b"])
    legacy_mdd = MDDConstraint(; variables = ["x", "y"],
        transitions = [("r", 0, "q"), ("r", 1, "q"), ("q", 1, "t")],
        root = "r", terminal = "t")
    for language in (dfa, legacy_mdd)
        core = CoreConstraint(language)
        @test validate_core_constraint(core)
        @test only(parse_core_constraints(write_core_constraints([core]))) == core
        @test satisfies_language_constraint(language, Dict("x" => 0, "y" => 1))
        @test !satisfies_language_constraint(language, Dict("x" => 1, "y" => 0))
    end

    big_label = big(typemax(Int)) + 1
    shifted = parse_one("mdd", "", language_body("x", "(r,$big_label,t)"))
    @test satisfies_language_constraint(shifted, Dict("x" => big_label))
    @test !satisfies_language_constraint(shifted, Dict("x" => big_label - 1))
    @test only(parse_core_constraints(write_core_constraints([shifted]))) == shifted
    @test_throws ArgumentError satisfies_language_constraint(shifted, Dict("x" => 1.0))

    for invalid in (
        "(r,0,t) (r,1,a) (a,1,t)",     # Different path lengths
        "(r,0,t) (s,1,t)",             # Multiple roots
        "(r,0,t) (r,1,u)",             # Multiple terminals
        "(r,0,t) (a,0,b) (b,0,a)",     # Disconnected cycle
        "(r,0,a) (a,1,a) (a,0,t)",     # Reachable cycle
        "(r,0,a) (a,1,t)",             # Scope length mismatch
        "(r,0,t), (r,1,t)",            # Unexpected text between tuples
    )
        @test_throws ArgumentError parse_one("mdd", "", language_body("x", invalid))
    end
    @test_throws ArgumentError parse_one("regular", "",
        language_body("x", "(q,0,f)"; states = "<start>missing</start><final>f</final>"))
    @test_throws ArgumentError parse_one("regular", "",
        language_body("x", "(q,0,f)"; states = "<start>q</start><final>missing</final>"))

    grouped = """
    <instance format="XCSP3" type="CSP">
      <variables><array id="b" size="[2]">0..1</array></variables>
      <constraints><group>
        <mdd><list>%...</list><transitions>(r,0,q)(q,1,t)</transitions></mdd>
        <args>b[]</args>
      </group></constraints>
    </instance>
    """
    group_mdd = only(parse_instance(grouped).constraints)
    @test group_mdd == only(parse_constraints(grouped)) == only(parse_core_constraints(grouped))
    @test satisfies_language_constraint(group_mdd, Dict("b[0]" => 0, "b[1]" => 1))

    symbolic = parse_one("regular", "", language_body("x", "(q, red,f)";
        states = "<start>q</start><final>f</final>"))
    @test hasproperty(symbolic.arguments, :element)
    @test occursin("(q, red,f)", write_core_constraints([symbolic]))
    @test_throws ArgumentError satisfies_language_constraint(symbolic, Dict("x" => "red"))

    for (semantic, variant) in ((:regular, :deterministic), (:regular, :nondeterministic), (:mdd, :layered_integer))
        entry = coverage_entry(semantic, variant)
        @test entry.read_xml && entry.generate && entry.validate && entry.write_xml && entry.verify_assignment
        @test entry.execution_profiles == (:finite_integer_reference, :moi_layered_flow,
            :jump_layered_flow, :z3_exact_affine_integer)
    end
end
