const _SumOperand = Union{AbstractString,Integer,IntegerExpression}
const _SUM_REPETITION = r"\A([+-]?[0-9]+)x([0-9]+)\z"

function _sum_operand(token)
    _is_scalar_reference(token) && return token
    value = _tryparse_exact_integer(token)
    isnothing(value) || return value
    call = match(r"\A([A-Za-z][A-Za-z_0-9]*)\s*\(", token)
    if !isnothing(call) && haskey(_EXPRESSION_ARITY, Symbol(only(call.captures)::AbstractString))
        return parse_expression(token)
    end
    return nothing
end

function _sum_tokens(text, arrays)
    text isa AbstractString || throw(ArgumentError("XCSP3 sum operands require a text list"))
    return _counting_tokens(replace(text, r"([A-Za-z][A-Za-z_0-9]*)\s+\(" => s"\1("), arrays)
end

function _sum_coefficients(text, arrays, arity)
    coefficients = _SumOperand[]
    for token in _sum_tokens(text, arrays)
        repeated = match(_SUM_REPETITION, token)
        if isnothing(repeated)
            operand = _sum_operand(token)
            isnothing(operand) && return nothing
            length(coefficients) < arity || throw(DimensionMismatch("too many sum coefficients"))
            push!(coefficients, operand)
        else
            count = tryparse(Int, repeated.captures[2]::AbstractString)
            !isnothing(count) && 0 < count <= arity - length(coefficients) ||
                throw(DimensionMismatch("invalid sum coefficient repetition count"))
            value = _parse_integer_literal(repeated.captures[1]::AbstractString)
            append!(coefficients, Iterators.repeated(value, count::Int))
        end
    end
    return coefficients
end

function _parse_sum_arguments(node, arrays)
    untyped() = (element = _core_element(node),)
    _is_core_argument_shape(node, ("list", "coeffs", "condition")) || return untyped()
    operands = _sum_operand.(_sum_tokens(_child_text(node, "list"), arrays))
    any(isnothing, operands) && return untyped()
    list = _SumOperand[operand for operand in operands]
    text = _child_text(node, "coeffs"; required = false)
    coeffs = isnothing(text) ? nothing : _sum_coefficients(text, arrays, length(list))
    !isnothing(text) && isnothing(coeffs) && return untyped()
    condition_text = _child_text(node, "condition")
    # Preserve non-integer numeric conditions as XML for other XCSP3 profiles.
    (occursin(r",\s*(?:[+-]?[0-9]+(?:\.[0-9]+(?:[eE][+-]?[0-9]+)?|/[0-9]+)\s*\)|[\[\]])", condition_text)) &&
        return untyped()
    return (; list, coeffs, condition = _counting_condition(condition_text))
end

function _validate_sum_operand(operand)
    _is_counting_atom(operand) && return nothing
    operand isa IntegerExpression || throw(ArgumentError("expected an integer sum operand"))
    _validate_expression(operand)
    operand isa ExpressionCall && operand.operator === :set &&
        throw(ArgumentError("sum operands must be scalar"))
    return nothing
end

function _validate_sum_arguments(arguments)
    isempty(arguments.list) && throw(ArgumentError("sum requires at least one operand"))
    foreach(_validate_sum_operand, arguments.list)
    if !isnothing(arguments.coeffs)
        length(arguments.coeffs) == length(arguments.list) ||
            throw(DimensionMismatch("sum requires one coefficient per operand"))
        foreach(_validate_sum_operand, arguments.coeffs)
    end
    _validate_counting_condition(arguments.condition)
    return nothing
end

_sum_operand_text(value) = string(value)
_sum_operand_text(value::IntegerExpression) = _expression_text(value)

function _write_sum!(io, arguments)
    _write_child!(io, "list", _token_list(_sum_operand_text.(arguments.list)))
    isnothing(arguments.coeffs) ||
        _write_child!(io, "coeffs", _token_list(_sum_operand_text.(arguments.coeffs)))
    _write_child!(io, "condition", _xml_escape(_schedule_condition_text(arguments.condition)))
    return nothing
end

_sum_value(value, assignment) = _integer_operand(value, assignment)
_sum_value(value::IntegerExpression, assignment) =
    _expression_integer(evaluate_expression(value, assignment))

# Two signed 64-bit factors fit in Int128. The accumulated sum may not.
@inline function _small_sum_atom(@nospecialize(term), assignment)
    if term isa String
        value = _assigned_integer(assignment, term)
    elseif term isa Union{Int,BigInt}
        value = term
    else
        return nothing
    end
    return typemin(Int64) <= value <= typemax(Int64) ? Int128(value) : nothing
end

function _small_sum(arguments, assignment)
    condition = arguments.condition
    condition.operator in _RELATIONAL_OPERATORS || return nothing
    total = zero(Int128)
    for (i, term) in enumerate(arguments.list)
        value = _small_sum_atom(term, assignment)
        isnothing(value) && return nothing
        if !isnothing(arguments.coeffs)
            weight = _small_sum_atom(arguments.coeffs[i], assignment)
            isnothing(weight) && return nothing
            value *= weight
        end
        total, overflow = Base.Checked.add_with_overflow(total, value)
        overflow && return nothing
    end
    target = _small_sum_atom(condition.target, assignment)
    isnothing(target) && return nothing
    return _compare_integer_condition(condition.operator, total, target)
end

function _satisfies_sum(arguments, assignment)
    result = _small_sum(arguments, assignment)
    isnothing(result) || return result
    list = arguments.list
    coefficients = arguments.coeffs
    total = if isnothing(coefficients)
        sum(_sum_value(term, assignment) for term in list)
    else
        sum(_sum_value(term, assignment) * _sum_value(coefficient, assignment)
            for (term, coefficient) in zip(list, coefficients))
    end
    return _satisfies_counting_condition(arguments.condition, total, assignment)
end

"""Check a typed XCSP3 integer sum against an assignment using exact arithmetic."""
function satisfies_sum(constraint::CoreConstraint, assignment)
    arguments = constraint.arguments
    constraint.semantic === :sum && !hasproperty(arguments, :element) &&
        all(name -> name in ("id", "class"), keys(constraint.attributes)) ||
        throw(ArgumentError("expected a typed XCSP3 integer sum constraint"))
    _validate_sum_arguments(arguments)
    return _satisfies_sum(arguments, assignment)
end

@testitem "XCSP3 integer sums and coefficients" tags=[:constraints, :sum, :core] begin
    using XCSP3

    decode(contents) = only(parse_core_constraints("<constraints><sum>$contents</sum></constraints>"))
    # Three products fit separately in Int128, but their sum does not.
    large = decode("<list>x y z</list><coeffs>w w w</coeffs><condition>(gt,0)</condition>")
    for factor in (typemin(Int64), typemax(Int64), big(2)^130)
        values = Dict("x" => factor, "y" => factor, "z" => factor, "w" => factor)
        @test satisfies_sum(large, values)
        @test !satisfies_sum(large, merge(values, Dict("w" => -big(factor))))
    end
    implicit = decode("<list>x y</list><condition>(le,z)</condition>")
    constant = decode("<list>x y</list><coeffs>2 -1</coeffs><condition>(ge,0)</condition>")
    variable = decode("<list>x y</list><coeffs>z w</coeffs><condition>(eq,0)</condition>")
    repeated = decode("<list>x y</list><coeffs>-2x2</coeffs><condition>(in,-2..2)</condition>")
    list_views = decode("<list>eq (x,0) gt(y,0)</list><condition>(eq,z)</condition>")
    coeff_views = decode("<list>x y</list><coeffs>abs(z) sub(w,1)</coeffs><condition>(notin,-1..1)</condition>")
    constraints = (implicit, constant, variable, repeated, list_views, coeff_views)
    for constraint in constraints
        @test validate_core_constraint(constraint)
        @test parse_core_constraints(write_core_constraints([constraint])) == [constraint]
    end
    for (x,y,z,w) in Iterators.product(-1:1,-1:1,-1:1,-1:1)
        assignment = Dict("x" => x, "y" => y, "z" => z, "w" => w)
        expected = (x+y <= z, 2x-y >= 0, z*x+w*y == 0, -2 <= -2x-2y <= 2,
                    (x == 0) + (y > 0) == z, abs(x*abs(z)+y*(w-1)) > 1)
        @test map(c -> satisfies_sum(c, assignment), constraints) == expected
    end

    limit = big(typemax(Int)) + 1
    exact = CoreConstraint("large", :sum,
        (list = ["x","y"], coeffs = [limit,limit], condition = (operator = :eq, target = -limit)))
    @test only(parse_core_constraints(write_core_constraints([exact]))) == exact
    @test satisfies_sum(exact, Dict("x" => limit, "y" => -limit-1))
    @test !satisfies_sum(exact, Dict("x" => limit, "y" => -limit))
    @test_throws DimensionMismatch decode("<list>x y</list><coeffs>1x999999999999999999999</coeffs><condition>(eq,0)</condition>")
    @test_throws DimensionMismatch decode("<list>x y</list><coeffs>1x0 2 3</coeffs><condition>(eq,0)</condition>")
    @test_throws ArgumentError decode("<list>x y</list><condition>(in,3..1)</condition>")
    @test_throws ArgumentError decode("<list>set(x,y) x</list><condition>(eq,0)</condition>")

    instance = parse_instance("""
        <instance format="XCSP3" type="CSP">
          <variables><array id="a" size="[3]">0..3</array></variables>
          <constraints><sum><list>a[]</list><coeffs>2x2 -1</coeffs><condition>(in,1..3)</condition></sum></constraints>
        </instance>
        """)
    solution(xs) = IntegerSolution(:solution, ["a[0]","a[1]","a[2]"], xs)
    @test verify_solution(instance, solution([1,1,1])).feasible
    @test !verify_solution(instance, solution([1,1,0])).feasible
end

@testitem "XCSP3 constructs nonlinear real sums from Julia declarations" tags=[:full, :generation] begin
    declare(name, domain) = GenericVariable(name, :real,
        CoreElement("var", Dict("id" => name, "type" => "real"), domain, CoreElement[]))
    variables = [declare("x", "[1/2,4]"), declare("y", "[1/4,2]")]
    function lower(model)
        references = Set{String}()
        prepared = XCSP3._polynomial_model(model; max_variables=2, max_rows=128, references)
        @test references == Set(["x", "y"])
        return XCSP3._polynomial_smtlib(prepared)
    end
    polynomial = (list = [parse_expression("sqr(sub(x,2))"), "y"],
        coeffs = [1, 2], condition = (operator = :le, target = 4))
    variable = (list = ["x", "y"], coeffs = ["y", 2], condition = (operator = :ge, target = 4))
    cases = (
        (polynomial, (; list = [parse_expression("set(0,1)"), "y"]),
            ArgumentError, "<list>sqr(sub(x,2)) y</list>"),
        (variable, (; coeffs = ["y"]), DimensionMismatch, "<coeffs>y 2</coeffs>"),
    )
    for (arguments, malformed, error_type, fragment) in cases
        constraint = CoreConstraint(nothing, :sum, arguments)
        @test validate_core_constraint(constraint)
        source = Instance(; type = "NCSP", variables, constraints = [constraint])
        xml = write_instance(source; preserve_structure=false)
        @test occursin(fragment, xml)
        replay = parse_instance(xml)
        @test only(replay.constraints).arguments.list == arguments.list
        @test lower(replay) == lower(source)
        @test_throws error_type validate_core_constraint(
            CoreConstraint(nothing, :sum, merge(arguments, malformed)))
    end
end

@testitem "XCSP3 sum tokenization requires text operand lists" tags=[:constraints, :sum, :core] begin
    using XCSP3
    using XCSP3: _sum_tokens

    layouts = Dict{String,NamedTuple{(:dimensions,:starts),Tuple{Vector{Int},Vector{Int}}}}()
    @test _sum_tokens("x y", layouts) == ["x", "y"]
    @test _sum_tokens("add (x,1) y", layouts) == ["add(x,1)", "y"]
    @test _sum_tokens(SubString("xx x y", 4:6), layouts) == ["x", "y"]
    layouts["a"] = (dimensions = [2], starts = [0])
    @test _sum_tokens("a[] x", layouts) == ["a[0]", "a[1]", "x"]
    @test_throws ArgumentError _sum_tokens(nothing, layouts)
    @test_throws ArgumentError _sum_tokens(42, layouts)
end
