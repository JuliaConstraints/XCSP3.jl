const _SET_EXPRESSION_ARITY = Dict(
    :card => 1, :hull => 1, :convex => 1, :union => -2, :inter => -2, :sdiff => -2,
    :diff => 2, :djoint => 2, :subset => 2, :subseq => 2, :supseq => 2, :supset => 2,
    :min => -1, :max => -1,
)

function _check_set_arity(operator, operands)
    arity = get(_SET_EXPRESSION_ARITY, operator, get(_EXPRESSION_ARITY, operator, nothing))
    isnothing(arity) && throw(ArgumentError("unsupported XCSP3 set-expression operator $operator"))
    length(operands) >= (arity == 0 ? 0 : abs(arity)) &&
        (arity <= 0 || length(operands) == arity) ||
        throw(ArgumentError("invalid arity for XCSP3 set-expression operator $operator"))
    return nothing
end

_set_expression_type(expression::ExpressionLiteral, kinds) = :integer
function _set_expression_type(expression::ExpressionReference, kinds)
    name = expression.name
    if haskey(kinds, name)
        return kinds[name]
    end
    return (_symbolic_atom(name); :symbol)
end

function _set_expression_type(expression::ExpressionCall, kinds)
    op = expression.operator
    types = [_set_expression_type(operand, kinds) for operand in expression.operands]
    if op === :set
        isempty(types) || (allequal(types) && first(types) in (:integer, :symbol)) ||
            throw(ArgumentError("XCSP3 set constructors require homogeneous scalar operands"))
        return isempty(types) ? :any_set : first(types) === :symbol ? :symbolic_set : :set
    end
    if op === :in
        scalar, collection = types
        ((scalar === :integer && collection in (:set, :any_set)) ||
         (scalar === :symbol && collection in (:symbolic_set, :any_set))) ||
            throw(ArgumentError("XCSP3 membership operand types differ"))
        return :integer
    end
    concrete = filter(!=(:any_set), types)
    homogeneous = allequal(concrete)
    all_sets = all(type -> type in (:set, :symbolic_set, :any_set), types)
    if op in (:union, :inter, :diff, :sdiff, :djoint, :subset, :subseq, :supseq, :supset) ||
            (op in (:eq, :ne) && any(type -> type in (:set, :symbolic_set, :any_set), types))
        homogeneous && all_sets || throw(ArgumentError("XCSP3 set operands require matching element types"))
        return op in (:union, :inter, :diff, :sdiff) ?
            (isempty(concrete) ? :any_set : first(concrete)) : :integer
    elseif op in (:card, :hull, :convex) || (op in (:min, :max) && length(types) == 1)
        valid = only(types) in (:set, :any_set) || (op === :card && only(types) === :symbolic_set)
        valid || throw(ArgumentError("XCSP3 set operator $op requires a compatible set operand"))
        return op === :hull ? :set : :integer
    end
    all(==(:integer), types) || throw(ArgumentError("XCSP3 operator $op requires integer operands"))
    return :integer
end

_collect_set_references!(names, expression::ExpressionLiteral) = nothing
_collect_set_references!(names, expression::ExpressionReference) = push!(names, expression.name)
_collect_set_references!(names, expression::ExpressionCall) =
    foreach(operand -> _collect_set_references!(names, operand), expression.operands)

function _parse_set_intension(element, sets, integers)
    tags = [child.tag for child in element.children]
    text = if isempty(tags)
        element.text
    elseif tags == ["function"] && isempty(element.text) && isempty(only(element.children).children) &&
            isempty(only(element.children).attributes)
        only(element.children).text
    else
        throw(ArgumentError("invalid XCSP3 set intension syntax"))
    end
    any(name -> haskey(sets, name), _expression_reference_tokens(text)) || return nothing
    tokens = _expression_tokens(text)
    expression, stop = _read_expression(tokens, 1, 1, _check_set_arity)
    stop == length(tokens) + 1 || throw(ArgumentError("trailing tokens in XCSP3 set intension"))
    names = Set{String}()
    _collect_set_references!(names, expression)
    any(name -> haskey(sets, name), names) || return nothing
    all(name -> name in ("id", "class", _REIFICATION_ATTRIBUTES...), keys(element.attributes)) ||
        throw(ArgumentError("unsupported XCSP3 set intension attributes"))
    marker = _reification(element.attributes)
    reification = if isnothing(marker)
        nothing
    else
        attribute, flag = marker
        _require_binary_domain(integers, flag)
        push!(names, flag)
        Symbol(attribute) => flag
    end
    kinds = Dict(name => haskey(sets, name) ? sets[name].kind : :integer
        for name in names if haskey(sets, name) || haskey(integers, name))
    _set_expression_type(expression, kinds) === :integer ||
        throw(ArgumentError("XCSP3 set intension requires a Boolean result"))
    return (; expression, kinds, reification)
end

function _satisfies_set_intension(parameter, assignment)
    (; expression, value_limit, reification) = parameter
    valid = _satisfies_set_intension(expression, assignment, value_limit)
    isnothing(reification) && return valid
    kind, flag = reification
    return _reified_truth(kind, _assigned_integer(assignment, flag) == 1, valid)
end

function _lower_set_intension!(context, relation, members, domains)
    (; kinds) = relation.parameter
    scalar_names = filter(name -> kinds[name] === :integer, relation.list)
    set_names = filter(name -> kinds[name] !== :integer, relation.list)
    bit_names = Set{String}()
    for name in set_names
        union!(bit_names, (bit for bit in values(members[name]) if bit isa String))
    end
    encoded_names = [scalar_names; sort!(collect(bit_names))]
    widths = [sum(_domain_cardinality, domains[name]; init = big(0)) for name in scalar_names]
    combinations = prod(widths; init = big(1)) * (big(1) << length(bit_names))
    context.charge(combinations)
    choices = [DomainInteger[value for entry in domains[name]
        for value in first(_domain_bounds(entry)):last(_domain_bounds(entry))] for name in scalar_names]
    append!(choices, [DomainInteger[0,1] for _ in bit_names])
    rows = Tuple[]
    for row in Iterators.product(choices...)
        encoded = Dict(zip(encoded_names, row))
        source = Dict{String,Any}(name => encoded[name] for name in scalar_names)
        for name in set_names
            source[name] = Set{_SetAtom}(atom for (atom, bit) in members[name]
                if (bit isa Int ? bit : encoded[bit]) == 1)
        end
        _satisfies_set_intension(relation.parameter, source) && push!(rows, row)
    end
    if isempty(encoded_names)
        isempty(rows) && _set_sum!(context.constraints, _SetTerm[0], :eq, 1)
    else
        sort!(rows)
        entries = length(encoded_names) == 1 ? only.(rows) : rows
        push!(context.constraints, CoreConstraint(nothing, :extension,
            (list = encoded_names, positive = true, entries = entries)))
    end
    return nothing
end

_eval_set_expression(expression::ExpressionLiteral, assignment, limit) = big(expression.value)
_eval_set_expression(expression::ExpressionReference, assignment, limit) =
    get(assignment, expression.name, expression.name)

function _eval_set_expression(expression::ExpressionCall, assignment, limit)
    op = expression.operator
    evaluate(operand) = _eval_set_expression(operand, assignment, limit)
    if op === :if
        choice = _expression_boolean(evaluate(expression.operands[1])) ? 2 : 3
        return evaluate(expression.operands[choice])
    end
    args = map(evaluate, expression.operands)
    op === :set && return Set(args)
    op === :in && return args[1] in args[2]
    op === :union && return union(args...)
    op === :inter && return intersect(args...)
    op === :diff && return setdiff(args...)
    op === :sdiff && return foldl(symdiff, args)
    op === :card && return length(only(args))
    op === :djoint && return isdisjoint(args...)
    op === :eq && return allequal(args)
    op === :ne && return args[1] != args[2]
    if op in (:subset, :subseq, :supseq, :supset)
        left, right = op in (:supseq, :supset) ? reverse(args) : args
        return issubset(left, right) && (op in (:subseq, :supseq) || length(left) < length(right))
    end
    if op in (:hull, :convex) || (op in (:min, :max) && length(args) == 1)
        set = only(args)
        if isempty(set)
            op === :hull && return set
            op === :convex && return true
            throw(DomainError(set, "XCSP3 set extrema require a nonempty set"))
        end
        lower, upper = extrema(set)
        op === :min && return lower
        op === :max && return upper
        width = big(upper) - lower + 1
        op === :convex && return width == length(set)
        width <= limit || throw(ArgumentError("XCSP3 set hull exceeds the atom budget"))
        return Set(lower:upper)
    end
    if op in (:not, :and, :or, :xor, :iff, :imp)
        flags = _expression_boolean.(args)
        op === :not && return !only(flags)
        op === :and && return all(flags)
        op === :or && return any(flags)
        op === :xor && return isodd(count(flags))
        op === :iff && return allequal(flags)
        return !flags[1] || flags[2]
    end
    return _eval_integer_operator(op, big.(_expression_integer.(args)))
end

function _satisfies_set_intension(expression, assignment, limit)
    try
        return _expression_boolean(_eval_set_expression(expression, assignment, limit))
    catch error
        error isa Union{DomainError,DivideError} || rethrow()
        return false
    end
end

@testitem "XCSP3 set intension operators verify source sets with exact arithmetic" tags=[:sets, :intension] begin
    function fixture(expressions; sets = """
            <var id="s" type="set"><required>0 2</required><possible/></var>
            <var id="t" type="set"><required>1 2</required><possible/></var>
            <var id="u" type="set"><required>0..2</required><possible/></var>
        """)
        body = join("<intension>$expression</intension>" for expression in expressions)
        return parse_instance("""
            <instance format="XCSP3" type="CSP"><variables>$sets<var id="k">1</var></variables>
                <constraints>$body</constraints>
            </instance>
            """)
    end
    expressions = [
        "eq(card(s),2)", "and(eq(min(s),0),eq(max(s),2))", "eq(union(s,t),u)",
        "eq(inter(s,t),set(2))", "eq(diff(s,t),set(0))", "eq(sdiff(s,t,set(3)),set(0,1,3))",
        "eq(hull(s),u)", "and(not(convex(s)),convex(u))",
        "and(in(k,t),djoint(s,set(k)),subset(s,u),subseq(s,s),supset(u,s),supseq(t,t),ne(s,t))",
        "eq(add(card(s),mul(k,2)),4)", "if(eq(card(s),2),1,div(1,0))",
    ]
    expected = Dict("s"=>Set([0,2]),"t"=>Set([1,2]),"u"=>Set([0,1,2]),"k"=>1)
    source = fixture(expressions)
    replay = parse_instance_json(write_instance_json(source; preserve_structure = false))
    @test verify_set_solution(replay, expected)
    @test solve_set(replay; time_limit_sec = 60).assignment == expected
    @test solve_set(fixture(["eq(card(s),9)"]); time_limit_sec = 60).infeasibility_proven
    @test_throws ArgumentError solve_set(fixture(["in(red,s)"]); time_limit_sec = 60)
    wide = fixture(["eq(card(hull(s)),101)"]; sets =
        """<var id="s" type="set"><required>0 100</required><possible/></var>""")
    @test_throws ArgumentError solve_set(wide; max_domain_values = 16, time_limit_sec = 60)
    symbolic = fixture(["and(in(red,s),eq(union(s,set(blue)),set(blue,red)))"]; sets =
        """<var id="s" type="symbolic set"><required>red</required><possible/></var>""")
    @test solve_set(symbolic; time_limit_sec = 60).assignment["s"] == Set(["red"])
    empty = fixture(["eq(min(s),0)"]; sets = """<var id="s" type="set"><possible/></var>""")
    @test solve_set(empty; time_limit_sec = 60).infeasibility_proven
end

@testitem "XCSP3 set intension reification survives exact translation" tags=[:sets, :intension] begin
    using XCSP3: IntegerVariable

    function fixture(marker, expression; required = "1", possible = "2", flags = "0..1")
        parse_instance("""
            <instance format="XCSP3" type="CSP">
              <variables><var id="s" type="set"><required>$required</required><possible>$possible</possible></var>
                <var id="flag">$flags</var></variables>
              <constraints><intension $marker>$expression</intension></constraints>
            </instance>
            """)
    end
    element(tag, text = ""; attrs = Dict{String,String}(), children = CoreElement[]) =
        CoreElement(tag, attrs, text, children)
    function generated(mode, required, flag)
        set = GenericVariable("s", :set,
            element("var"; attrs = Dict("id" => "s", "type" => "set"),
                children = [element("required", required), element("possible")]))
        attrs = Dict("id" => "relation", mode => "flag")
        node = element("intension", "in(2,s)"; attrs)
        relation = CoreConstraint("relation", :intension, (element = node,), copy(attrs))
        return Instance(; type = "CSP",
            variables = XCSP3.AbstractVariable[set, IntegerVariable("flag", [flag])], constraints = [relation])
    end
    function check(model, assignment, valid)
        @test verify_set_solution(model, assignment) == valid
        result = solve_set(model; time_limit_sec = 60)
        @test result.status === (valid ? :feasible : :infeasible)
        @test valid ? result.assignment == assignment : result.infeasibility_proven
    end
    # Columns are (predicate, flag) = (false,0), (false,1), (true,0), (true,1).
    modes = (("reifiedBy", :set_intension_equivalent, (true, false, false, true)),
        ("hreifiedFrom", :set_intension_from_variable, (true, false, true, true)),
        ("hreifiedTo", :set_intension_to_variable, (true, true, false, true)))
    for (mode, variant, expected) in modes
        entry = coverage_entry(:reification, variant)
        @test entry.full_section == "5.1 / 10.3"
        @test entry.read_xml && entry.generate && entry.validate && entry.write_xml && entry.verify_assignment
        @test :finite_set_membership in entry.execution_profiles
        marker = mode * "=\"flag\""
        for (predicate, flag) in Iterators.product(0:1, 0:1)
            valid = expected[2 * predicate + flag + 1]
            required = predicate == 1 ? "1 2" : "1"
            assignment = Dict("s" => (predicate == 1 ? Set([1, 2]) : Set([1])), "flag" => flag)
            direct = generated(mode, required, flag)
            check(direct, assignment, valid)
            source = fixture(marker, "in(2,s)"; required, possible = "", flags = string(flag))
            check(source, assignment, valid)
            xml = parse_instance(write_instance(direct))
            json = parse_instance_json(write_instance_json(direct))
            for model in (xml, json)
                @test only(model.constraints).id == "relation"
                @test only(model.constraints).attributes[mode] == "flag"
                check(model, assignment, valid)
            end
        end
    end
    # One optional atom and the 0/1 flag require four combinations, even
    # when the flag is also referenced by the intension itself.
    for expression in ("in(2,s)", "and(in(2,s),eq(flag,1))")
        model = fixture("reifiedBy=\"flag\"", expression)
        @test solve_set(model; max_domain_values = 4, time_limit_sec = 60).status === :feasible
        @test_throws ArgumentError solve_set(model; max_domain_values = 3, time_limit_sec = 60)
        @test verify_set_solution(model, Dict("s" => Set([1, 2]), "flag" => 1))
    end
    @test_throws ArgumentError solve_set(fixture("reifiedBy=\"flag\"", "in(2,s)"; flags = "0..2"))
    @test_throws ArgumentError solve_set(fixture("reifiedBy=\"absent\"", "in(2,s)"))
    @test_throws ArgumentError solve_set(fixture("hreifiedFrom=\"flag\" hreifiedTo=\"flag\"", "in(2,s)"))
end
