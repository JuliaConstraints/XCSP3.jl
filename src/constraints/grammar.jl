const _GrammarSymbol = Union{String,DomainInteger}
const _GrammarWord = Vector{_GrammarSymbol}
const _GrammarItem = NTuple{3,Int}
const _DEFAULT_GRAMMAR_WORK = 100000

struct _GrammarWorkLimit <: Exception
    limit::Int
end

Base.showerror(io::IO, error::_GrammarWorkLimit) =
    print(io, "XCSP3 general grammar exceeded its rewrite work budget of ", error.limit)

function _validate_grammar_work(limit)
    _is_xcsp_integer(limit) && 0 <= limit <= typemax(Int) ||
        throw(ArgumentError("invalid XCSP3 grammar work budget"))
    return Int(limit)
end

function _grammar_word(text)
    return _GrammarSymbol[_is_language_state(token) ? String(token) : _parse_integer_literal(token)
        for token in split(text)]
end

function _grammar_rules(text; parse_word=_grammar_word, word_type=_GrammarWord)
    rules = Tuple{word_type,word_type}[]
    position = firstindex(text)
    while position <= lastindex(text)
        record = match(r"\G\s*\(([^(),]*),([^(),]*)\)", text, position)
        if isnothing(record)
            all(isspace, SubString(text, position)) && break
            throw(ArgumentError("expected a parenthesized XCSP3 production"))
        end
        head, body = record.captures
        push!(rules, (parse_word(something(head)), parse_word(something(body))))
        position = record.offset + ncodeunits(record.match)
    end
    return rules
end

function _parse_grammar(node, arrays; parse_word=_grammar_word, word_type=_GrammarWord)
    children = EzXML.elements(node)
    tags = ["list", "terminal", "rules", "start"]
    EzXML.nodename.(children) == tags &&
        _is_core_argument_shape(node, tags) || return (element = _core_element(node),)
    list = _parsed_scalar_list(EzXML.nodecontent(children[1]), arrays)
    isnothing(list) && return (element = _core_element(node),)
    terminal_text = EzXML.nodecontent(children[2])
    rules_text = EzXML.nodecontent(children[3])
    rational = r"[0-9][./][0-9]"
    if parse_word === _grammar_word && (occursin(rational, terminal_text) || occursin(rational, rules_text))
        return (element = _core_element(node),)
    end
    terminals = parse_word(terminal_text)
    any(token -> token isa String, terminals) && return (element = _core_element(node),)
    rules = _grammar_rules(rules_text; parse_word, word_type)
    start = String(strip(EzXML.nodecontent(children[4])))
    return (; list, terminals, rules, start)
end

function _validate_grammar(arguments; valid_terminal=_is_xcsp_integer)
    !isempty(arguments.list) && all(_is_scalar_reference, arguments.list) ||
        throw(ArgumentError("grammar requires scalar variable references"))
    !isempty(arguments.terminals) && all(valid_terminal, arguments.terminals) ||
        throw(ArgumentError("grammar requires valid numeric terminals"))
    _is_language_state(arguments.start) && !isempty(arguments.rules) ||
        throw(ArgumentError("grammar requires a start symbol and production rules"))
    terminals = Set(arguments.terminals)
    valid_symbol(token) = _is_language_state(token) || (valid_terminal(token) && token in terminals)
    for (head, body) in arguments.rules
        any(_is_language_state, head) ||
            throw(ArgumentError("a production head requires a nonterminal"))
        all(valid_symbol, head) && all(valid_symbol, body) ||
            throw(ArgumentError("grammar production contains an undeclared terminal or invalid symbol"))
    end
    return nothing
end

function _write_grammar!(io, arguments)
    _write_child!(io, "list", _token_list(arguments.list))
    _write_child!(io, "terminal", _token_list(arguments.terminals))
    rules = join("($(_token_list(head)),$(_token_list(body)))" for (head, body) in arguments.rules)
    _write_child!(io, "rules", rules)
    _write_child!(io, "start", _xml_escape(arguments.start))
    return nothing
end

function _prepare_grammar(arguments; max_grammar_work=_DEFAULT_GRAMMAR_WORK,
        valid_terminal=_is_xcsp_integer, word_type=_GrammarWord)
    _validate_grammar(arguments; valid_terminal)
    work_limit = _validate_grammar_work(max_grammar_work)
    if any(rule -> length(first(rule)) > 1, arguments.rules)
        noncontracting = all(rule -> length(last(rule)) >= length(first(rule)), arguments.rules)
        return (; rules=arguments.rules, terminals=Set(arguments.terminals), noncontracting, work_limit)
    end
    heads = String[]
    bodies = word_type[]
    by_head = Dict{String,Vector{Int}}()
    for (head, body) in arguments.rules
        name = String(only(head)::AbstractString)
        push!(heads, name)
        push!(bodies, body)
        push!(get!(() -> Int[], by_head, name), length(heads))
    end
    nullable = Set{String}()
    while true
        before = length(nullable)
        for (head, body) in zip(heads, bodies)
            all(in(nullable), body) && push!(nullable, head)
        end
        length(nullable) == before && break
    end
    return (; heads, bodies, by_head, nullable)
end

function _visit_general_grammar_words(visit, prepared, start, word_length; check_time = Returns(nothing))
    remaining = Ref(prepared.work_limit)
    function charge(work)
        check_time()
        work <= remaining[] || throw(_GrammarWorkLimit(prepared.work_limit))
        remaining[] -= work
        return nothing
    end
    charge(1)
    initial = _GrammarSymbol[start]
    seen = Set([initial])
    agenda = [initial]
    for form in agenda
        charge(length(form))
        any(_is_language_state, form) || continue
        for (head, body) in prepared.rules
            charge(1)
            width = length(form) - length(head) + length(body)
            prepared.noncontracting && width > word_length && continue
            for position in 1:(length(form) - length(head) + 1)
                charge(length(head))
                stop = position + length(head) - 1
                view(form, position:stop) == head || continue
                charge(1 + width)
                next = [view(form, 1:position-1); body; view(form, stop+1:length(form))]
                next in seen && continue
                push!(seen, next)
                if width == word_length && !any(_is_language_state, next) && visit(next)
                    return true
                end
                push!(agenda, next)
            end
        end
    end
    return false
end

function _general_grammar_accepts(prepared, start, word)
    all(in(prepared.terminals), word) || return false
    return _visit_general_grammar_words(==(word), prepared, start, length(word))
end

function _grammar_enqueue!(column, item)
    item in column.seen && return nothing
    push!(column.seen, item)
    push!(column.agenda, item)
    return nothing
end

# Earley items retain the production, the next symbol and the origin column.
function _satisfies_grammar(arguments, assignment)
    word = [_assigned_integer(assignment, name) for name in arguments.list]
    return _accepts_grammar_word(arguments.prepared, arguments.start, word)
end

function _accepts_grammar_word(prepared, start, word)
    hasproperty(prepared, :rules) && return _general_grammar_accepts(prepared, start, word)
    chart = [(agenda = _GrammarItem[], seen = Set{_GrammarItem}()) for _ in 1:length(word)+1]
    for rule in get(prepared.by_head, start, Int[])
        _grammar_enqueue!(first(chart), (rule, 1, 1))
    end
    for (position, column) in enumerate(chart)
        for (rule, dot, origin) in column.agenda
            body = prepared.bodies[rule]
            if dot > length(body)
                head = prepared.heads[rule]
                position == length(chart) && origin == 1 && head == start && return true
                for (waiting, next, left) in chart[origin].agenda
                    symbols = prepared.bodies[waiting]
                    next <= length(symbols) && symbols[next] == head &&
                        _grammar_enqueue!(column, (waiting, next + 1, left))
                end
            else
                symbol = body[dot]
                if symbol isa String
                    for predicted in get(prepared.by_head, symbol, Int[])
                        _grammar_enqueue!(column, (predicted, 1, position))
                    end
                    symbol in prepared.nullable && _grammar_enqueue!(column, (rule, dot + 1, origin))
                elseif position <= length(word) && word[position] == symbol
                    _grammar_enqueue!(chart[position+1], (rule, dot + 1, origin))
                end
            end
        end
    end
    return false
end

@testitem "XCSP3 integer context-free grammars verify recursive and nullable rules" tags=[:full, :grammar] begin
    using XCSP3
    instance(rules; start = "S") = parse_instance("""
        <instance format="XCSP3" type="CSP"><variables><array id="x" size="[4]">0..1</array></variables>
          <constraints><grammar id="cfg"><list>x[]</list><terminal>0 1</terminal>
            <rules>$rules</rules><start>$start</start></grammar></constraints></instance>
        """)
    rules = "(S,S S)(S,0 S 1)(S,E)(E,E)(E,)"
    source = instance(rules)
    grammar = only(source.constraints)
    @test validate_core_constraint(grammar)
    @test only(parse_instance(write_instance(source; preserve_structure = false)).constraints) == grammar
    generated = CoreConstraint("authored", :grammar, grammar.arguments)
    @test only(parse_core_constraints(write_core_constraints([generated]))) == generated
    names = ["x[$i]" for i in 0:3]
    for word in Iterators.product(fill(0:1, 4)...)
        result = IntegerSolution(:solution, names, word)
        @test verify_solution(source, result).feasible == (word in ((0,0,1,1), (0,1,0,1)))
    end
    @test solve_integer(source; time_limit_sec = 30).status == :feasible
    @test solve_integer(instance("(Z,0)"; start = "S"); time_limit_sec = 30).infeasibility_proven
    wider_head = instance("(S,0 A)(0 A,0 1)(A,)")
    @test parse_instance(write_instance(wider_head; preserve_structure = false)).constraints == wider_head.constraints
    @test solve_integer(wider_head; max_assignments=0).status === :assignment_limit
    @test solve_integer(wider_head; time_limit_sec=30).infeasibility_proven
    @test_throws ArgumentError instance("(0,1)")
    @test_throws ArgumentError instance("(S,2)")
    @test_throws ArgumentError instance("(S,0), (E,)")
end

@testitem "XCSP3 general grammar separates exhausted derivations from resource limits" tags=[:full, :grammar] begin
    using XCSP3
    fixture(rules) = parse_instance("""
      <instance format="XCSP3" type="CSP"><variables><array id="x" size="[2]">0..1</array></variables>
        <constraints><grammar><list>x[]</list><terminal>0 1</terminal>
          <rules>$rules</rules><start>S</start></grammar></constraints></instance>
      """)
    for rules in ("(S,A B)(A B,0 1)", "(S,A B B)(A B,B)(B B,0 1)")
        model = fixture(rules)
        roundtrip = parse_instance(write_instance(model; preserve_structure=false))
        @test model.constraints == roundtrip.constraints
        @test solve_integer(roundtrip; time_limit_sec=30).assignment == Dict("x[0]"=>0, "x[1]"=>1)
        for word in ((0,0),(0,1),(1,0),(1,1))
            answer = IntegerSolution(:solution, ["x[0]","x[1]"], word)
            @test verify_solution(roundtrip, answer).feasible == (word == (0,1))
        end
    end
    unresolved = fixture("(S,A)(A,A A)(A A,A)")
    limited = solve_integer(unresolved; time_limit_sec=30, max_grammar_work=60)
    @test limited.status === :resource_limit && !limited.infeasibility_proven && !limited.optimality_proven
    answer = IntegerSolution(:solution, ["x[0]","x[1]"], (0,1))
    @test_throws XCSP3._GrammarWorkLimit verify_solution(unresolved, answer; max_grammar_work=60)
end
