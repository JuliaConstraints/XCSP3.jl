const _LOGICAL_CONSTRAINTS = (:and, :or, :not, :xor, :iff, :if_then, :if_then_else)

function _parse_clause(node, arrays)
    _is_core_argument_shape(node, ("list",)) || return (element = _core_element(node),)
    text = _list_text(node)
    isnothing(text) && throw(ArgumentError("an XCSP3 clause needs a nonempty list of literals"))
    literals = Tuple{String,Bool}[]
    for token in split(text)
        negative = match(r"\Anot\(([^()]+)\)\z", token)
        reference = isnothing(negative) ? token : something(only(negative.captures))
        names = something(_parsed_scalar_list(reference, arrays), String[])
        isempty(names) && throw(ArgumentError("invalid XCSP3 clause literal: $token"))
        for name in names
            push!(literals, (name, isnothing(negative)))
        end
    end
    return (; literals, inline = !EzXML.haselement(node))
end

function _validate_clause(arguments)
    !isempty(arguments.literals) &&
        all(literal -> literal isa Tuple{AbstractString,Bool} && _is_scalar_reference(first(literal)),
            arguments.literals) && arguments.inline isa Bool ||
        throw(ArgumentError("an XCSP3 clause needs a nonempty list of Boolean literals"))
    return nothing
end

function _write_clause!(io, arguments)
    literals = [positive ? name : "not($name)" for (name, positive) in arguments.literals]
    text = _token_list(literals)
    if arguments.inline
        println(io, "    ", text)
    else
        _write_child!(io, "list", text)
    end
    return nothing
end

function _parse_logical_arguments(node, arrays)
    isempty(_direct_text(node)) || throw(ArgumentError("a logical XCSP3 form expects child constraints"))
    children = collect(EzXML.eachelement(node))
    all(child -> haskey(CORE_TAG_TO_SEMANTIC, EzXML.nodename(child)), children) ||
        return (element = _core_element(node),)
    return (children = CoreConstraint[_parse_core_constraint(child, arrays) for child in children],)
end

function _source_logical_children(constraint, layouts)
    arguments = constraint.arguments
    hasproperty(arguments, :children) && return arguments.children
    root = EzXML.root(_parse_xml(_element_xml(arguments.element); huge = true))
    return map(EzXML.elements(root)) do child::EzXML.Node
        haskey(CORE_TAG_TO_SEMANTIC, EzXML.nodename(child)) ?
            _parse_core_constraint(child, layouts) : _parse_generic_constraint(child)
    end
end

_logical_arity(semantic, count) = semantic === :not ? count == 1 :
    semantic === :if_then ? count == 2 : semantic === :if_then_else ? count == 3 : count >= 2

function _validate_logical_shape(semantic, children)
    _logical_arity(semantic, length(children)) && all(child -> child isa CoreConstraint, children) ||
        throw(ArgumentError("invalid children for XCSP3 logical form $semantic"))
    return nothing
end

function _validate_logical_arguments(semantic, arguments)
    children = arguments.children
    _validate_logical_shape(semantic, children)
    foreach(validate_core_constraint, children)
    return nothing
end

function _require_binary_domain(domains, name)
    domain = isnothing(domains) ? nothing : get(domains, name, nothing)
    !isnothing(domain) && !(domain isa _UnboundedSolutionDomain) &&
        all(entry -> 0 <= first(_domain_bounds(entry)) <= last(_domain_bounds(entry)) <= 1, domain) ||
        throw(ArgumentError("$name needs a declared 0/1 domain"))
    return nothing
end

function _validate_constraint_domains(constraint::CoreConstraint, domains)
    semantic = constraint.semantic
    if semantic === :clause
        for (name, _) in constraint.arguments.literals
            _require_binary_domain(domains, name)
        end
    elseif semantic === :sum_costs
        _validate_sum_cost_domains(constraint.arguments, domains)
    elseif semantic in _LOGICAL_CONSTRAINTS
        for child in constraint.arguments.children
            _validate_constraint_domains(child, domains)
        end
    elseif semantic === :slide
        arguments = constraint.arguments
        if _constraint_needs_domains(arguments.compiled)
            _compiled_slide_windows(arguments) do names, template
                local_domains = isnothing(domains) ? nothing : _SlideLookup(domains, names)
                _validate_constraint_domains(template, local_domains)
            end
        end
    elseif semantic === :seqbin
        arguments = constraint.arguments
        if !_is_xcsp_integer(arguments.number)
            !isnothing(domains) && haskey(domains, arguments.number) ||
                throw(ArgumentError("seqbin number needs a declared integer domain"))
        end
        if _constraint_needs_domains(arguments.hard.compiled) || _constraint_needs_domains(arguments.soft.compiled)
            _compiled_seqbin_windows(arguments) do names, hard, soft
                local_domains = isnothing(domains) ? nothing : _SlideLookup(domains, names)
                _validate_constraint_domains(hard, local_domains)
                _validate_constraint_domains(soft, local_domains)
            end
        end
    end
    return nothing
end

function _satisfies_clause(arguments, assignment)
    return any(_assigned_integer(assignment, name) == Int(positive) for (name, positive) in arguments.literals)
end

function _satisfies_logical(constraint, assignment, domains)
    # Check every child so a malformed operand cannot hide behind another's truth value.
    truth = map(child -> _verify_core_constraint(child, assignment, domains), constraint.arguments.children)
    return _logical_truth(constraint.semantic, truth)
end

function _logical_truth(semantic, truth)
    semantic === :and && return all(truth)
    semantic === :or && return any(truth)
    semantic === :not && return !only(truth)
    semantic === :xor && return isodd(count(truth))
    semantic === :iff && return allequal(truth)
    semantic === :if_then && return !truth[1] || truth[2]
    return truth[1] ? truth[2] : truth[3]
end

@testitem "XCSP3 clauses and logical combinations preserve source semantics" tags=[:full, :logic] begin
    using XCSP3

    variables = "<var id=\"a\">0..1</var><var id=\"b\">0..1</var><var id=\"c\">0..1</var>"
    instance(body; variables = variables) = parse_instance("""
        <instance format="XCSP3" type="CSP">
          <variables>$variables</variables><constraints>$body</constraints>
        </instance>
        """)
    a, b, c = ["<intension>eq($name,1)</intension>" for name in ("a", "b", "c")]
    forms = (
        ("<clause>a not(b)</clause>", (a,b,c) -> a == 1 || b == 0),
        ("<clause><list>a not(b)</list></clause>", (a,b,c) -> a == 1 || b == 0),
        ("<and>$a$b</and>", (a,b,c) -> a == b == 1),
        ("<or>$a<not>$b</not></or>", (a,b,c) -> a == 1 || b == 0),
        ("<not>$a</not>", (a,b,c) -> a == 0),
        ("<xor>$a$b$c</xor>", (a,b,c) -> a+b+c in (1,3)),
        ("<iff>$a$b$c</iff>", (a,b,c) -> a == b == c),
        ("<ifThen>$a$b</ifThen>", (a,b,c) -> a <= b),
        ("<ifThenElse>$a$b$c</ifThenElse>", (a,b,c) -> (a == 1 ? b == 1 : c == 1)),
    )
    for (xml, oracle) in forms
        source = instance(xml)
        source_constraint = only(source.constraints)
        @test validate_core_constraint(source_constraint)
        generated = CoreConstraint("authored", semantic_id(source_constraint), source_constraint.arguments)
        @test only(parse_core_constraints(write_core_constraints([generated]))) == generated
        @test parse_instance(write_instance(source; preserve_structure = false)).constraints == source.constraints
        for values in Iterators.product(0:1, 0:1, 0:1)
            result = IntegerSolution(:solution, ["a", "b", "c"], values)
            @test verify_solution(source, result).feasible == oracle(values...)
        end
        solved = solve_integer(source; max_assignments = 8, time_limit_sec = 30)
        @test !isnothing(solved.assignment)
        @test oracle((solved.assignment[name] for name in ("a", "b", "c"))...)
    end

    compact = instance("<clause>not(x[]) a</clause>";
        variables = variables * "<array id=\"x\" size=\"[2]\">0..1</array>")
    @test only(compact.constraints).arguments.literals == [("x[0]", false), ("x[1]", false), ("a", true)]
    bad_domain = instance("<or>$a<clause>b</clause></or>";
        variables = replace(variables, "<var id=\"b\">0..1" => "<var id=\"b\">0..2"))
    @test_throws ArgumentError solve_integer(bad_domain; max_assignments = 0)
    @test_throws ArgumentError verify_solution(bad_domain, IntegerSolution(:solution, ["a", "b", "c"], [1, 0, 0]))
    @test_throws ArgumentError instance("<clause><list/></clause>")
    @test_throws ArgumentError instance("<clause>not(not(a))</clause>")
    @test_throws ArgumentError instance("<ifThenElse>$a$b</ifThenElse>")
    retained = instance("<or>$a<grammar id=\"external\"/></or>")
    @test occursin("<grammar id=\"external\"/>", write_instance(retained; preserve_structure = false))
    @test_throws ArgumentError solve_integer(retained; max_assignments = 0)
end

@testitem "XCSP3 constructs the seven finite integer logical forms" tags=[:full, :logic, :generation] begin
    using XCSP3: IntegerVariable

    names = ["a", "b", "c"]
    a, b, c = [CoreConstraint(IntensionConstraint("", "eq($name,1)")) for name in names]
    logical(semantic, children...) = CoreConstraint(nothing, semantic, (; children=CoreConstraint[children...]))
    negated_b = logical(:not, b)
    variables = [IntegerVariable(name, [0, 1]) for name in names]
    forms = (
        (:and, "and", (a,b), (a,b,c) -> a == b == 1, (a,)),
        (:or, "or", (a,negated_b), (a,b,c) -> a == 1 || b == 0, (a,)),
        (:not, "not", (a,), (a,b,c) -> a == 0, (a,b)),
        (:xor, "xor", (a,b,c), (a,b,c) -> isodd(a+b+c), (a,)),
        (:iff, "iff", (a,b,c), (a,b,c) -> a == b == c, (a,)),
        (:if_then, "ifThen", (a,b), (a,b,c) -> a <= b, (a,)),
        (:if_then_else, "ifThenElse", (a,b,c), (a,b,c) -> (a == 1 ? b == 1 : c == 1), (a,b)),
    )
    for (semantic, tag, children, oracle, malformed) in forms
        authored = logical(semantic, children...)
        @test validate_core_constraint(authored)
        @test_throws ArgumentError validate_core_constraint(logical(semantic, malformed...))
        instance = Instance(; type="CSP", variables, constraints=[authored])
        xml = write_instance(instance; preserve_structure=false)
        @test occursin("<$tag>", xml) && occursin("</$tag>", xml)
        @test occursin(r"<intension>\s*eq\(a,1\)\s*</intension>", xml)
        for model in (instance, parse_instance(xml), parse_instance_json(write_instance_json(instance)))
            @test only(model.constraints) == authored
            for values in Iterators.product(0:1, 0:1, 0:1)
                @test verify_solution(model, IntegerSolution(:solution, names, values)).feasible == oracle(values...)
            end
        end
    end
end
