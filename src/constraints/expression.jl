abstract type IntegerExpression end

struct ExpressionLiteral <: IntegerExpression
    value::Union{Int,BigInt}
end

struct ExpressionReference <: IntegerExpression
    name::String
end

struct ExpressionCall <: IntegerExpression
    operator::Symbol
    operands::Vector{IntegerExpression}
end

Base.:(==)(a::ExpressionLiteral, b::ExpressionLiteral) = a.value == b.value
Base.:(==)(a::ExpressionReference, b::ExpressionReference) = a.name == b.name
Base.:(==)(a::ExpressionCall, b::ExpressionCall) =
    a.operator === b.operator && a.operands == b.operands

const _EXPRESSION_ARITY = Dict(
    :neg => 1, :abs => 1, :sqr => 1, :not => 1,
    :sub => 2, :div => 2, :mod => 2, :pow => 2, :dist => 2,
    :lt => 2, :le => 2, :gt => 2, :ge => 2, :ne => 2, :in => 2, :imp => 2,
    :if => 3, :set => 0,
    :add => -2, :mul => -2, :min => -2, :max => -2, :eq => -2,
    :and => -2, :or => -2, :xor => -2, :iff => -2,
)

function _validate_expression_call(operator, operands)
    arity = get(_EXPRESSION_ARITY, operator, nothing)
    isnothing(arity) && throw(ArgumentError("unsupported XCSP3 integer operator $operator"))
    n = length(operands)
    if operator === :set
        all(operand -> operand isa ExpressionLiteral, operands) ||
            throw(ArgumentError("XCSP3 set operands must be integer literals"))
    elseif !(arity >= 0 ? n == arity : n >= -arity)
        throw(ArgumentError("wrong arity for XCSP3 operator $operator"))
    end
    if operator === :in
        set = operands[2]
        set isa ExpressionCall && set.operator === :set ||
            throw(ArgumentError("XCSP3 membership requires a literal integer set"))
    end
    return nothing
end

_validate_expression(::Union{ExpressionLiteral,ExpressionReference}) = nothing
function _validate_expression(expression::ExpressionCall)
    _validate_expression_call(expression.operator, expression.operands)
    foreach(_validate_expression, expression.operands)
    return nothing
end

function _expression_tokens(text)
    text = strip(text)
    tokens = String[]
    position = firstindex(text)
    pattern = r"\G\s*([+-]?[0-9]+|[A-Za-z][A-Za-z_0-9]*(?:\[[0-9]+\])*|[(),])"
    while position <= lastindex(text)
        token = match(pattern, text, position)
        isnothing(token) && throw(ArgumentError("invalid character in XCSP3 expression"))
        push!(tokens, String(token.captures[1]::AbstractString))
        position = token.offset + ncodeunits(token.match)
    end
    return tokens
end

function _read_expression(tokens, position, depth, check_call = _validate_expression_call)
    depth <= 256 || throw(ArgumentError("XCSP3 expression nesting exceeds 256 levels"))
    position <= length(tokens) || throw(ArgumentError("missing XCSP3 expression"))
    token = tokens[position]
    position += 1
    if !_is_scalar_reference(token)
        return ExpressionLiteral(_parse_integer_literal(token)), position
    end
    if position > length(tokens) || tokens[position] != "("
        return ExpressionReference(token), position
    end

    operator = Symbol(token)
    position += 1
    operands = IntegerExpression[]
    if position <= length(tokens) && tokens[position] != ")"
        while true
            operand, position = _read_expression(tokens, position, depth + 1, check_call)
            push!(operands, operand)
            position <= length(tokens) && tokens[position] == "," || break
            position += 1
        end
    end
    position <= length(tokens) && tokens[position] == ")" ||
        throw(ArgumentError("unclosed XCSP3 operator $operator"))
    check_call(operator, operands)
    return ExpressionCall(operator, operands), position + 1
end

"""Parse a core XCSP3 integer expression using the functional operator notation."""
function parse_expression(text::AbstractString)
    tokens = _expression_tokens(text)
    expression, position = _read_expression(tokens, 1, 1)
    position == length(tokens) + 1 || throw(ArgumentError("trailing tokens in XCSP3 expression"))
    return expression
end

_expression_text(expression::ExpressionLiteral) = string(expression.value)
_expression_text(expression::ExpressionReference) = expression.name
_expression_text(expression::ExpressionCall) =
    string(expression.operator, '(', join(_expression_text.(expression.operands), ','), ')')

function _parse_intension_arguments(node, attributes)
    untyped() = (element = _core_element(node),)
    all(name -> name in ("id", "class"), keys(attributes)) || return untyped()
    wrapped = EzXML.haselement(node)
    if wrapped
        _is_core_argument_shape(node, ("function",)) || return untyped()
        text = _child_text(node, "function")
    else
        text = _direct_text(node)
    end
    # Preserve expressions whose operators or literals require another XCSP3 profile.
    for call in eachmatch(r"([A-Za-z][A-Za-z_0-9]*)\s*\(", text)
        haskey(_EXPRESSION_ARITY, Symbol(call.captures[1]::AbstractString)) || return untyped()
    end
    (occursin(r"[0-9]\.[0-9]", text) || occursin('/', text)) && return untyped()
    return (expression = parse_expression(text), wrapped = wrapped)
end

function CoreConstraint(constraint::IntensionConstraint)
    id = isempty(constraint.id) ? nothing : constraint.id
    return CoreConstraint(id, :intension, (expression = parse_expression(constraint.expression), wrapped = false))
end

function _expression_integer(value)
    value isa Integer || throw(ArgumentError("XCSP3 operator requires an integer operand"))
    return value
end

function _expression_boolean(value)
    value isa Integer && (value == 0 || value == 1) ||
        throw(ArgumentError("XCSP3 operator requires a 0/1 operand"))
    return value == 1
end

_check_expression_scope(::ExpressionLiteral, assignment) = nothing
_check_expression_scope(expression::ExpressionReference, assignment) =
    _assigned_integer(assignment, expression.name)
function _check_expression_scope(expression::ExpressionCall, assignment)
    for operand in expression.operands
        _check_expression_scope(operand, assignment)
    end
    return nothing
end

_eval_expression(expression::ExpressionLiteral, assignment) = big(expression.value)
_eval_expression(expression::ExpressionReference, assignment) = big(_assigned_integer(assignment, expression.name))

# A comparison needs no arithmetic widening. Keep the original integers
# (including BigInt) until an arithmetic operation actually needs them.
_expression_atom(x::ExpressionLiteral, assignment) = x.value
_expression_atom(x::ExpressionReference, assignment) = _assigned_integer(assignment, x.name)

function _eval_expression(expression::ExpressionCall, assignment)
    operator = expression.operator
    operands = expression.operands
    if operator in (:eq, :ne, :lt, :le, :gt, :ge) && length(operands) == 2
        left, right = operands
        if left isa Union{ExpressionLiteral,ExpressionReference} &&
                right isa Union{ExpressionLiteral,ExpressionReference}
            return _compare_integer_condition(operator, _expression_atom(left, assignment),
                _expression_atom(right, assignment))
        end
    end
    boolean(operand) = _expression_boolean(_eval_expression(operand, assignment))
    if operator === :if
        branch = boolean(operands[1]) ? 2 : 3
        return _expression_integer(_eval_expression(operands[branch], assignment))
    end
    operator === :not && return !boolean(only(operands))
    operator === :and && return all(boolean.(operands))
    operator === :or && return any(boolean.(operands))
    operator === :xor && return isodd(count(boolean, operands))
    if operator === :imp
        left, right = boolean.(operands)
        return !left || right
    end
    if operator === :iff
        values = boolean.(operands)
        return allequal(values)
    end
    if operator === :in
        value = _expression_integer(_eval_expression(operands[1], assignment))
        collection = _eval_expression(operands[2], assignment)
        collection isa Set || throw(ArgumentError("XCSP3 membership requires a literal integer set"))
        return value in collection
    end

    values = [_expression_integer(_eval_expression(operand, assignment)) for operand in operands]
    return _eval_integer_operator(operator, values)
end

function _eval_integer_operator(operator, values)
    operator === :set && return Set(values)
    operator === :neg && return -only(values)
    operator === :abs && return abs(only(values))
    operator === :sqr && return only(values)^2
    operator === :add && return sum(values)
    operator === :mul && return prod(values)
    operator === :min && return minimum(values)
    operator === :max && return maximum(values)
    operator === :eq && return allequal(values)
    left, right = values
    operator === :sub && return left - right
    operator === :div && return div(left, right)
    operator === :mod && return rem(left, right)
    operator === :dist && return abs(left - right)
    if operator === :pow
        right >= 0 || throw(ArgumentError("integer XCSP3 power requires a nonnegative exponent"))
        return left^right
    end
    return _compare_integer_condition(operator, left, right)
end

"""Evaluate a parsed integer expression with exact arithmetic and named assignments."""
function evaluate_expression(expression::IntegerExpression, assignment)
    _validate_expression(expression)
    _check_expression_scope(expression, assignment)
    return _eval_expression(expression, assignment)
end

"""Evaluate a core integer intension predicate on a complete named assignment."""
function satisfies_intension(constraint::CoreConstraint, assignment)
    constraint.semantic === :intension && !hasproperty(constraint.arguments, :element) &&
        all(name -> name in ("id", "class"), keys(constraint.attributes)) ||
        throw(ArgumentError("expected a typed integer intension predicate"))
    return _expression_boolean(evaluate_expression(constraint.arguments.expression, assignment))
end

satisfies_intension(constraint::IntensionConstraint, assignment) =
    satisfies_intension(CoreConstraint(constraint), assignment)

@testitem "XCSP3-core constructs integer predicates and functional objectives" tags=[:constraints, :intension, :core] begin
    using XCSP3: IntegerVariable

    variables = [IntegerVariable("x", [1, 2]), IntegerVariable("y", [2, 3])]
    witness = Dict("x" => 2, "y" => 3)
    for (expression, expected, rejected) in (
        ("abs(sub(x,4))", 2, Dict("x" => 1, "y" => 3)),
        ("div(x,y)", 0, Dict("x" => 2, "y" => 2)),
        ("mul(x,y)", 6, Dict("x" => 1, "y" => 3)),
        ("pow(x,y)", 8, Dict("x" => 2, "y" => 2)),
    ), wrapped in (false, true)
        predicate = "eq($expression,$expected)"
        constraint = CoreConstraint("predicate", :intension,
            (; expression=parse_expression(predicate), wrapped))
        @test validate_core_constraint(constraint)
        source = Instance(; type="COP", variables, constraints=[constraint],
            objectives=[MinimizeObjective("cost", expression)])
        xml = write_instance(source)
        @test occursin(wrapped ? "<function>$predicate</function>" : "\n    $predicate\n", xml)
        @test occursin("<minimize id=\"cost\">$expression</minimize>", xml)
        for replay in (parse_instance(xml), parse_instance_json(write_instance_json(source)))
            @test verify_integer_assignment(replay, witness; objective_value=expected)
            @test !verify_integer_assignment(replay, witness; objective_value=expected+1)
            @test !verify_integer_assignment(replay, rejected)
        end
    end
end

@testitem "XCSP3 integer expression syntax and semantics" tags=[:constraints, :intension, :core] begin
    using XCSP3

    huge = big(typemax(Int)) + 1
    assignment = Dict("x" => huge, "y" => 3, "b[0]" => 1)
    for (text, expected) in (
        ("add(x, mul(y,2), sqr(3))", huge + 15),
        ("sub(neg(x), abs(-2))", -huge - 2),
        ("dist(min(-2,3), max(y,2))", 5),
        ("div(-7,3)", -2), ("div(7,-3)", -2), ("mod(-7,3)", -1), ("mod(7,-3)", 1),
        ("pow(x,2)", huge^2), ("pow(-2,3)", -8),
        ("eq(3,3,y)", true), ("ne(y,4)", true),
        ("and(lt(1,2),le(2,2),gt(3,2),ge(4,4))", true),
        ("or(0,not(0))", true), ("xor(1,1,b[0])", true),
        ("iff(1,b[0],0)", false), ("imp(0,0)", true),
        ("in(y,set(-1,3))", true), ("in(y,set())", false),
        ("if(b[0],x,div(1,0))", huge), ("add(eq(y,3),1)", 2),
    )
        @test evaluate_expression(parse_expression(text), assignment) == expected
    end
    for invalid in ("", "add(1)", "sub(1,2,3)", "set(x)", "in(x,3)", "add(1,)", "eq(1,2", "x[]", "x y")
        @test_throws ArgumentError parse_expression(invalid)
    end
    @test_throws ArgumentError evaluate_expression(parse_expression("not(y)"), assignment)
    @test_throws ArgumentError evaluate_expression(parse_expression("pow(2,-1)"), assignment)
    @test_throws KeyError evaluate_expression(parse_expression("if(1,2,missing)"), assignment)

    wrapped = "<function> eq(add(y,2),5) </function>"
    inline = "eq(add(y,2),5)"
    for body in (wrapped, inline)
        parsed = only(parse_core_constraints("<constraints><intension id=\"c\">$body</intension></constraints>"))
        @test validate_core_constraint(parsed)
        @test satisfies_intension(parsed, assignment)
        @test only(parse_core_constraints(write_core_constraints([parsed]))) == parsed
    end
    @test satisfies_intension(IntensionConstraint("c", inline), assignment)

    foreign = only(parse_core_constraints("<constraints><intension>gt(sqrt(x),1.5)</intension></constraints>"))
    @test hasproperty(foreign.arguments, :element)
    @test_throws ArgumentError satisfies_intension(foreign, assignment)

    instance = parse_instance("""
    <instance format="XCSP3" type="COP">
      <variables><var id="x">0..3</var><var id="y">0..3</var></variables>
      <constraints><intension>ge(add(x,y),3)</intension></constraints>
      <objectives><minimize>add(sqr(x),sqr(y))</minimize></objectives>
    </instance>
    """)
    solution = IntegerSolution(:optimum, ["x","y"], [1,2]; cost = 5)
    @test verify_solution(instance, solution; optimality_budget = 16, time_limit_sec = 60.0).optimality === :proven
    @test verify_solution(instance, IntegerSolution(:optimum, ["x","y"], [3,0]; cost = 9);
                          optimality_budget = 16, time_limit_sec = 60.0).optimality === :refuted

    hidden_reference = parse_instance("""
    <instance format="XCSP3" type="COP">
      <variables><var id="x">0..1</var><var id="y">0..1</var></variables>
      <constraints/><objectives><minimize>if(eq(x,0),5,y)</minimize></objectives>
    </instance>
    """)
    @test_throws ArgumentError verify_solution(hidden_reference,
        IntegerSolution(:optimum, ["x"], [0]; cost = 5); optimality_budget = 2)
end
