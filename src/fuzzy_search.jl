const _FUZZY_BOOL_OPERATORS = (:lt, :le, :ge, :gt, :ne, :eq, :not, :and, :or, :xor, :iff, :imp)
const _FUZZY_LOGICAL_OPERATORS = (:not, :and, :or, :xor, :iff, :imp)
const _FUZZY_NUMBER_ARITY = Dict(:neg => 1, :abs => 1, :sqr => 1, :sqrt => 1, :add => -2, :mul => -2,
    :min => -2, :max => -2, :sub => 2, :fdiv => 2, :fmod => 2, :pow => 2, :nroot => 2, :if => 3)

function _fuzzy_degree(value)
    0 <= value <= 1 || throw(ArgumentError("XCSP3 membership degrees must be in [0,1]"))
    return value
end

_parse_fuzzy_degree(text) = _fuzzy_degree(_exact_real(text))

"""
    FuzzySolution(kind, list, values; degree)

An integer FCSP result with an exact rational degree in `[0,1]`. Its XML
`cost` represents the minimum membership degree. Use `:solution` or
`:optimum` and use `nothing` for a wildcard on an unused variable.
"""
struct FuzzySolution
    kind::Symbol
    list::Vector{String}
    values::Vector{_InstantiationValue}
    degree::_RealNumber

    function FuzzySolution(kind::Symbol, list, values; degree)
        kind in (:solution, :optimum) || throw(ArgumentError("unknown XCSP3 solution type"))
        (degree isa Rational || _is_xcsp_integer(degree)) ||
            throw(ArgumentError("XCSP3 solution degree must be an integer or rational"))
        integers = IntegerSolution(:solution, list, values)
        return new(kind, integers.list, integers.values, _fuzzy_degree(_RealNumber(degree)))
    end
end

Base.:(==)(left::FuzzySolution, right::FuzzySolution) =
    left.kind === right.kind && left.list == right.list &&
    left.values == right.values && left.degree == right.degree

function _validate_solution_kind(::FuzzySolution, instance)
    instance.type == "FCSP" || throw(ArgumentError("a fuzzy solution requires an FCSP instance"))
    return nothing
end

function validate_solution(solution::FuzzySolution; instance::Union{Nothing,Instance} = nothing)
    return _validate_solution(solution, instance, _solution_array_layouts(instance))
end

function write_solution(solution::FuzzySolution)
    validate_solution(solution)
    return _write_integer_solution(solution, _real_solution_token(solution.degree))
end

function solution_assignment(solution::FuzzySolution)
    validate_solution(solution)
    return _integer_solution_assignment(solution)
end

function _validate_fuzzy_expression(value::_RealNumber, domains, boolean)
    boolean && throw(ArgumentError("XCSP3 fuzzy condition requires a predicate or 0/1 variable"))
    return nothing
end

function _validate_fuzzy_expression(name::String, domains, boolean)
    haskey(domains, name) || throw(ArgumentError("unknown XCSP3 fuzzy variable $name"))
    boolean && _require_binary_domain(domains, name)
    return nothing
end

function _validate_fuzzy_expression(call::_RealCall, domains, boolean)
    (; operator, arguments) = call
    allowed = boolean ? operator in _FUZZY_BOOL_OPERATORS : haskey(_FUZZY_NUMBER_ARITY, operator)
    allowed || throw(ArgumentError("unsupported XCSP3 rational fuzzy operator $operator"))
    arity = boolean ? _EXPRESSION_ARITY[operator] : _FUZZY_NUMBER_ARITY[operator]
    n = length(arguments)
    (arity < 0 ? n >= -arity : n == arity) ||
        throw(ArgumentError("wrong arity for XCSP3 fuzzy operator $operator"))
    logical = boolean && operator in _FUZZY_LOGICAL_OPERATORS
    for (i, argument) in enumerate(arguments)
        _validate_fuzzy_expression(argument, domains, logical || (operator === :if && i == 1))
    end
    return nothing
end

function _fuzzy_integer_root(value::BigInt, degree::BigInt)
    degree > 0 || throw(ArgumentError("XCSP3 fuzzy root requires a positive degree"))
    (degree == 1 || value == 0 || value == 1) && return value
    value < 0 && iseven(degree) && throw(ArgumentError("even root of a negative XCSP3 fuzzy value"))
    value == -1 && return value
    magnitude = abs(value)
    bits = ndigits(magnitude; base = 2)
    degree < bits || throw(ArgumentError("irrational root in an XCSP3 rational fuzzy expression"))
    p = Int(degree)
    low, high = big(1), big(1) << cld(bits, p)
    while low <= high
        candidate = (low + high) >> 1
        power = candidate^p
        power == magnitude && return value < 0 ? -candidate : candidate
        if power < magnitude
            low = candidate + 1
        else
            high = candidate - 1
        end
    end
    throw(ArgumentError("irrational root in an XCSP3 rational fuzzy expression"))
end

_fuzzy_root(value, degree) =
    _fuzzy_integer_root(numerator(value), degree) // _fuzzy_integer_root(denominator(value), degree)

_fuzzy_number(value::_RealNumber, assignment) = value
_fuzzy_number(name::String, assignment) = _RealNumber(_assigned_integer(assignment, name))

function _fuzzy_number(call::_RealCall, assignment)
    (; operator, arguments) = call
    if operator === :if
        branch = _fuzzy_boolean(arguments[1], assignment) ? 2 : 3
        return _fuzzy_number(arguments[branch], assignment)
    end
    numbers = (_fuzzy_number(argument, assignment) for argument in arguments)
    operator === :add && return sum(numbers)
    operator === :mul && return prod(numbers)
    operator === :min && return minimum(numbers)
    operator === :max && return maximum(numbers)
    operator === :neg && return -only(numbers)
    operator === :abs && return abs(only(numbers))
    operator === :sqr && return only(numbers)^2
    operator === :sqrt && return _fuzzy_root(only(numbers), big(2))
    left, right = numbers
    operator === :sub && return left - right
    if operator in (:fdiv, :fmod)
        iszero(right) && throw(ArgumentError("division by zero in an XCSP3 fuzzy expression"))
        return operator === :fdiv ? left / right : rem(left, right)
    elseif operator === :nroot
        denominator(right) == 1 || throw(ArgumentError("XCSP3 fuzzy root degree must be an integer"))
        return _fuzzy_root(left, numerator(right))
    end
    return _fuzzy_power(left, right)
end

function _fuzzy_power(left, right)
    exponent = numerator(right)
    typemin(Int) < exponent <= typemax(Int) ||
        throw(ArgumentError("XCSP3 rational fuzzy exponent exceeds the supported range"))
    rooted = _fuzzy_root(left, denominator(right))
    iszero(rooted) && exponent < 0 && throw(ArgumentError("negative power of zero in an XCSP3 fuzzy expression"))
    return rooted^Int(exponent)
end

_fuzzy_boolean(name::String, assignment) = _assigned_integer(assignment, name) == 1
_fuzzy_boolean(::_RealNumber, assignment) =
    throw(ArgumentError("XCSP3 fuzzy condition requires a predicate or 0/1 variable"))
function _fuzzy_boolean(call::_RealCall, assignment)
    (; operator, arguments) = call
    if operator in _FUZZY_LOGICAL_OPERATORS
        operands = (_fuzzy_boolean(argument, assignment) for argument in arguments)
        operator === :and && return all(operands)
        operator === :or && return any(operands)
        operator === :xor && return isodd(count(identity, operands))
        operator === :iff && return allequal(operands)
        operator === :not && return !only(operands)
        return !_fuzzy_boolean(arguments[1], assignment) || _fuzzy_boolean(arguments[2], assignment)
    end
    numbers = (_fuzzy_number(argument, assignment) for argument in arguments)
    operator === :eq && return allequal(numbers)
    left, right = numbers
    return _compare_integer_condition(operator, left, right)
end

struct _FuzzyIntension{E} <: Function
    expression::E
end

(term::_FuzzyIntension)(assignment) = _fuzzy_degree(_fuzzy_number(term.expression, assignment))

function _fuzzy_constraint(source, layouts, domains, rows_left)
    element = _valued_element(source)
    !isnothing(element) && get(element.attributes, "type", nothing) == "fuzzy" ||
        throw(ArgumentError("XCSP3 FCSP requires fuzzy constraints"))
    (; tag, attributes, children, text) = element
    if tag == "extension"
        isempty(text) && all(name -> name in ("id", "class", "type", "defaultDegree"), keys(attributes)) ||
            throw(ArgumentError("invalid XCSP3 fuzzy extension"))
        fallback = _parse_fuzzy_degree(get(attributes, "defaultDegree", "0"))
        return _valued_table(children, fallback, "degree", _parse_fuzzy_degree, layouts, domains, rows_left)
    end
    tag == "intension" && all(name -> name in ("id", "class", "type"), keys(attributes)) ||
        throw(ArgumentError("unsupported XCSP3 fuzzy constraint <$tag>"))
    if !isempty(children)
        length(children) == 1 && isempty(text) && only(children).tag == "function" && _weighted_scalar(only(children)) ||
            throw(ArgumentError("invalid XCSP3 fuzzy function"))
        text = only(children).text
    end
    expression = _parse_real_expression(text)
    _validate_fuzzy_expression(expression, domains, false)
    return _FuzzyIntension(expression)
end

function _prepare_fuzzy(instance, max_variables, max_table_entries; domain_type = Domain)
    instance.type == "FCSP" && (isnothing(instance.objectives) || isempty(instance.objectives)) ||
        throw(ArgumentError("expected an XCSP3 FCSP with an implicit objective"))
    for limit in (max_variables, max_table_entries)
        _is_xcsp_integer(limit) && 0 <= limit <= typemax(Int) ||
            throw(ArgumentError("invalid XCSP3 fuzzy input budget"))
    end
    attributes = _section_attributes(_instance_section(_instance_metadata(instance, "source"), "constraints"))
    isempty(attributes) || throw(ArgumentError("unsupported XCSP3 fuzzy container attribute"))
    layouts = _solution_array_layouts(instance)
    names, domains = _integer_model_domains(domain_type, instance, layouts, max_variables)
    isempty(names) && throw(ArgumentError("an XCSP3 FCSP needs at least one variable"))
    rows_left = Ref(Int(max_table_entries))
    terms = Function[_fuzzy_constraint(source, layouts, domains, rows_left) for source in instance.constraints]
    return (; names, domains, terms, table_entries_remaining = rows_left[])
end

function _fuzzy_value(plan, assignment)
    degree = one(_RealNumber)
    for evaluate in plan.terms
        degree = min(degree, evaluate(assignment))
    end
    return degree
end

function _fuzzy_incidence(terms, dynamic)
    incidence = _integer_incidence(dynamic)
    references = Set{String}()
    for term in terms
        scope = if term isa _FuzzyIntension
            empty!(references)
            _polynomial_references!(references, term.expression)
        elseif term isa _ValuedUnary
            (term.name,)
        else
            unique(term.scope)
        end
        _record_integer_scope!(incidence, scope)
    end
    return incidence
end

"""
    verify_fuzzy_solution(instance, assignment, degree; max_variables=10000, max_table_entries=100000)

Verify an integer FCSP assignment and its claimed exact minimum membership
degree. Supply the degree as an integer or rational. Unused variables with
nonempty domains may be omitted or assigned `nothing`. Use
`require_optimality=true` to certify the degree within the assignment and time budgets.
"""
function verify_fuzzy_solution(instance::Instance, assignment::AbstractDict, degree;
    max_variables::Integer = 10000, max_table_entries::Integer = 100000,
    require_optimality::Bool = false, max_assignments::Integer = 10000, time_limit_sec::Real = 1.0)
    _validate_valued_search_limits(max_assignments, time_limit_sec)
    plan = _prepare_fuzzy(instance, max_variables, max_table_entries;
        domain_type = _integer_witness_domain_type(instance))
    incidence = _fuzzy_incidence(plan.terms, false)
    (degree isa Rational || _is_xcsp_integer(degree)) &&
        _valid_valued_assignment(plan, assignment, incidence.degrees) || return false
    value = _fuzzy_value(plan, assignment)
    value == degree || return false
    (!require_optimality || isone(value)) && return true
    required = filter(name -> haskey(incidence.degrees, name), plan.names)
    return _prove_fuzzy_optimum(plan, required, value, max_assignments, time_limit_sec) === :proven
end

"""
    verify_solution(instance, solution::FuzzySolution; optimality_budget=0,
        smt_optimality=false, max_steps=100000, time_limit_sec=1.0)

Recompute the exact minimum membership degree of the reported integer assignment.
An optimum claim can be checked by finite enumeration under `optimality_budget`
or by the optional Z3 profile under its step limit. Both searches observe
`time_limit_sec`.
"""
function verify_solution(instance::Instance, solution::FuzzySolution; optimality_budget::Integer = 0,
    smt_optimality::Bool = false, max_steps::Integer = 100000, time_limit_sec::Real = 1.0)
    optimality_budget >= 0 || throw(ArgumentError("optimality budget must be nonnegative"))
    _validate_valued_search_limits(max_steps, time_limit_sec)
    validate_solution(solution; instance)
    plan = _prepare_fuzzy(instance, 10000, _DEFAULT_RELAXED_ENTRIES;
        domain_type = _integer_witness_domain_type(instance))
    incidence = _fuzzy_incidence(plan.terms, false)
    required = filter(name -> haskey(incidence.degrees, name), plan.names)
    assignment = solution_assignment(solution)
    for name in required
        haskey(assignment, name) || throw(ArgumentError("solution is missing a required value for $name"))
    end
    degree = _fuzzy_value(plan, assignment)
    cost_matches = degree == solution.degree
    optimality = solution.kind === :optimum ? :unverified : :not_claimed
    if solution.kind === :optimum && (smt_optimality || optimality_budget > 0)
        optimality = if !cost_matches
            :invalid_claim
        elseif isone(degree)
            :proven
        elseif smt_optimality
            _prove_smt_fuzzy_optimum(plan, degree, max_steps, time_limit_sec)
        else
            _prove_fuzzy_optimum(plan, required, degree, optimality_budget, time_limit_sec)
        end
    end
    return (; feasible = true, objective_value = degree, cost_matches, optimality)
end

function _prove_fuzzy_optimum(plan, required, degree, budget, time_limit_sec)
    started = time_ns()
    iszero(time_limit_sec) && return :budget_exceeded
    all(name -> plan.domains[name] isa Domain, required) || return :unverified
    domains = Dict{String,Domain}(name => plan.domains[name] for name in required)
    search = (; names = required, domains)
    function improvement(_, assignment)
        candidate = _fuzzy_value(plan, assignment)
        return candidate > degree ? candidate : nothing
    end
    result = _solve_valued(nothing, search, improvement, (>), started, min(budget, typemax(Int)), time_limit_sec;
        satisfaction = true)
    return _discrete_optimality_status(result, started, time_limit_sec)
end

"""
    solve_fuzzy(instance; max_assignments=10000, max_variables=10000,
        max_table_entries=100000, time_limit_sec=1.0, seed=0)

Maximize the least membership degree on finite integer domains, using exact
rational tables and expressions. Omitted table defaults have degree zero.
Zero is also a possible network score. A budget limit may return a verified
incumbent. Exhaustion proves the maximin optimum.
"""
function solve_fuzzy(instance::Instance; max_assignments::Integer = 10000, max_variables::Integer = 10000,
    max_table_entries::Integer = 100000, time_limit_sec::Real = 1.0, seed::Integer = 0)
    started = time_ns()
    _validate_valued_search_limits(max_assignments, time_limit_sec)
    plan = _prepare_fuzzy(instance, max_variables, max_table_entries)
    advice = _integer_search_advice(instance)
    incidence = _needs_integer_degrees(advice) ? _fuzzy_incidence(plan.terms, _needs_dynamic_degrees(advice)) : nothing
    return _solve_valued(advice, plan, _fuzzy_value, (>), started, max_assignments, time_limit_sec; seed, incidence)
end

@testitem "XCSP3 exact rational fuzzy maximin" tags = [:fuzzy] begin
    fixture(body; variables = """<var id="x">0..2</var><var id="y">0..2</var>""") = parse_instance("""
        <instance format="XCSP3" type="FCSP"><variables>$variables</variables><constraints>
        $body</constraints></instance>
        """)
    body = """
        <extension type="fuzzy" defaultDegree="2/5"><list>x</list>
          <tuples degree="0.9">0</tuples><tuples degree="2/3">1</tuples>
        </extension>
        <intension type="fuzzy"><function>if(eq(x,0),0.1,if(eq(x,1),3/5,1))</function></intension>
        <extension type="fuzzy" defaultDegree="1/2"><list>x y</list><tuples degree="9/10">(1,1)</tuples></extension>
        """
    model = fixture(body)
    result = solve_fuzzy(model; time_limit_sec = 60)
    expected = Dict("x" => 1, "y" => 1)
    @test result.status === :optimal && result.optimality_proven && !result.infeasibility_proven
    @test result.objective_value isa Rational{BigInt} && result.objective_value == 3//5
    @test result.assignment == expected && result.visited == result.search_space == 9
    for source in (model, parse_instance(write_instance(model; preserve_structure = false)),
            parse_instance_json(write_instance_json(model)))
        @test verify_fuzzy_solution(source, expected, 3//5)
        @test !verify_fuzzy_solution(source, expected, 0.6)
        @test !verify_fuzzy_solution(source, expected, 59//100)
        @test !verify_fuzzy_solution(source, Dict("x" => 1, "y" => 3), 3//5)
    end
    limited = solve_fuzzy(model; max_assignments = 3, time_limit_sec = 60)
    @test limited.status === :assignment_limit && limited.objective_value == 1//2 && !limited.optimality_proven
    @test verify_fuzzy_solution(model, limited.assignment, 1//2)
    @test solve_fuzzy(model; max_assignments = 0, time_limit_sec = 60).assignment === nothing
    @test solve_fuzzy(model; time_limit_sec = 0).status === :time_limit
    @test_throws ArgumentError solve_fuzzy(model; max_table_entries = 2)
    @test_throws ArgumentError solve_fuzzy(fixture("""<intension>eq(x,y)</intension>"""))
    @test_throws ArgumentError solve_fuzzy(fixture("""<intension type="fuzzy">if(x,1,0)</intension>"""))
    @test_throws ArgumentError solve_fuzzy(fixture("""<intension type="fuzzy">if(eq(x,0),1,3/2)</intension>"""); time_limit_sec=60)
    @test_throws ArgumentError solve_fuzzy(fixture("""<intension type="fuzzy">sqrt(1/2)</intension>"""); time_limit_sec=60)
    @test_throws ArgumentError solve_fuzzy(fixture("""<intension type="fuzzy">if(eq(x,0),1,unknown)</intension>"""))

    source = fixture("""
        <group><intension type="fuzzy">if(and(%0,ge(x,0)),fmod(5/6,1/2),0)</intension>
          <args>b</args></group>
        <intension type="fuzzy">min(pow(1/4,1/2),sqrt(4/9),nroot(1/8,3),fdiv(2,3),abs(nroot(-1,3)))</intension>
        <extension type="fuzzy"><list>x</list><tuples degree="1">1..2</tuples></extension>
        """; variables = """<var id="x">0..2</var><var id="b">0..1</var>""")
    result = solve_fuzzy(source; time_limit_sec = 60)
    @test result.objective_value == 1//3 && verify_fuzzy_solution(source, result.assignment, 1//3)
    @test result.assignment["b"] == 1 && result.assignment["x"] in 1:2

    tradeoff = fixture("""
        <intension type="fuzzy">if(eq(x,0),1,3/5)</intension>
        <intension type="fuzzy">if(eq(x,0),2/5,3/5)</intension>
        """; variables = """<var id="x">0..1</var>""")
    result = solve_fuzzy(tradeoff; time_limit_sec = 60)
    @test result.assignment["x"] == 1 && result.objective_value == 3//5

    for (expression, degree) in (
        ("max(add(1/7,2/7),sqr(1/2))", 3//7),
        ("mul(sub(1,1/4),neg(-1/2))", 3//8),
        ("pow(4,-1/2)", 1//2),
        ("if(iff(or(le(x,2),gt(x,2)),imp(eq(y,y),not(ne(y,y)))),7/9,0)", 7//9),
        ("if(xor(lt(x,3),gt(x,3),ne(x,x)),4/9,0)", 4//9),
    )
        term = fixture("<intension type=\"fuzzy\">$expression</intension>")
        term_result = solve_fuzzy(term; time_limit_sec = 60)
        @test term_result.optimality_proven && term_result.objective_value == degree
        @test verify_fuzzy_solution(term, term_result.assignment, degree)
    end

    zero_source = fixture("""<extension type="fuzzy"><list>x</list><tuples degree="1">3</tuples></extension>""")
    result = solve_fuzzy(zero_source; time_limit_sec = 60)
    @test result.optimality_proven && result.objective_value == 0 && verify_fuzzy_solution(zero_source, result.assignment, 0)
    @test solve_fuzzy(fixture(""); time_limit_sec = 60).objective_value == 1
    @test coverage_entry(:fcsp, :maximin).execution_profiles == (:exact_finite_fuzzy,)
end

@testitem "XCSP3 exact fuzzy degrees over unbounded integer domains" tags=[:fuzzy] begin
    using XCSP3
    huge = big(typemax(Int)) + 1
    xml = """
        <instance format="XCSP3" type="FCSP">
          <variables><var id="x">-infinity..+infinity</var></variables>
          <constraints>
            <extension type="fuzzy" defaultDegree="1/5"><list>x</list>
              <tuples degree="1">-infinity..-3</tuples>
              <tuples degree="2/3">5..+infinity</tuples>
            </extension>
            <intension type="fuzzy">if(le(x,-3),3/4,1)</intension>
          </constraints>
        </instance>
        """
    source = parse_instance(xml)
    for model in (source, parse_instance(write_instance(source; preserve_structure = false)),
            parse_instance_json(write_instance_json(source)))
        for (value, degree) in ((-huge, 3//4), (-3, 3//4), (-2, 1//5),
            (4, 1//5), (5, 2//3), (huge, 2//3))
            @test verify_fuzzy_solution(model, Dict("x" => value), degree)
        end
        @test !verify_fuzzy_solution(model, Dict("x" => -huge), 1)
        @test !verify_fuzzy_solution(model, Dict("x" => huge), 2/3)
    end
    @test_throws ArgumentError solve_fuzzy(source)
end

@testitem "XCSP3 constructs FCSP valued predicates on unbounded domains" tags=[:full, :fuzzy, :generation] begin
    import XCSP3: AbstractVariable, IntegerVariable

    leaf(tag, text; attributes=Dict{String,String}()) = CoreElement(tag, attributes, text, CoreElement[])
    unbounded(name, domain) = GenericVariable(name, :integer,
        leaf("var", domain; attributes=Dict("id" => name)))
    function fuzzy_constraint(kind, attributes, children)
        element = CoreElement(string(kind), attributes, "", children)
        return CoreConstraint(nothing, kind, (; element), attributes)
    end
    intension(expression) = fuzzy_constraint(:intension, Dict("type" => "fuzzy"), [leaf("function", expression)])
    function table(scope, fallback, degree, entries)
        attributes = Dict("type" => "fuzzy", "defaultDegree" => fallback)
        row = leaf("tuples", entries; attributes=Dict("degree" => degree))
        return fuzzy_constraint(:extension, attributes, [leaf("list", scope), row])
    end
    authored(variables, constraints) = Instance(; type = "FCSP", variables, constraints)
    function prepare(model)
        domain_type = XCSP3._integer_witness_domain_type(model)
        return XCSP3._prepare_fuzzy(model, 2, 32; domain_type)
    end
    function exercise(variables, constraints, malformed, fragment, witnesses)
        source = authored(variables, constraints)
        xml = write_instance(source; preserve_structure=false)
        @test occursin(fragment, xml)
        replay = parse_instance(xml)
        original = prepare(source)
        restored = prepare(replay)
        @test map(typeof, restored.terms) == map(typeof, original.terms)
        for (assignment, degree) in witnesses
            @test XCSP3._fuzzy_value(original, assignment) == XCSP3._fuzzy_value(restored, assignment) == degree
            @test verify_fuzzy_solution(replay, assignment, degree)
        end
        invalid = authored(variables, malformed)
        @test_throws ArgumentError prepare(parse_instance(write_instance(invalid; preserve_structure=false)))
    end

    origin = big(typemax(Int)) + 23
    x = unbounded("x", "$origin..+infinity")
    y = IntegerVariable("y", [(0, 2)])
    for (expression, degree) in (("nroot(fdiv(sub(x,$origin),9),y)", 2//3),
            ("pow(fdiv(sub(x,$origin),9),fdiv(add(y,1),2))", 8//27))
        constraint = intension(expression)
        invalid = intension(replace(expression, "y" => "unknown"))
        exercise(AbstractVariable[x, y], [constraint], [invalid],
            "<function>$expression</function>", [(Dict("x" => origin+4, "y" => 2), degree)])
    end

    composite = "fdiv(1,add(if(eq(x,$origin),1,2),if(eq(x,$origin),2,0)))"
    exercise([x], [intension(composite)], [intension("fdiv(1,add(if(eq(x,$origin),1,2)))")],
        "<function>$composite</function>", [(Dict("x" => origin), 1//3), (Dict("x" => origin+1), 1//2)])

    all_integers = unbounded("x", "-infinity..+infinity")
    remainder = "fdiv(1,add(3,fmod(x,2)))"
    exercise([all_integers], [intension(remainder)], [intension("fdiv(1,add(3,fmod(x)))")],
        "<function>$remainder</function>", [(Dict("x" => -1), 1//2), (Dict("x" => 1), 1//4)])

    unary = table("x", "1/5", "3/4", "$(origin+2)..+infinity")
    explicit = table("x y", "2/5", "11/15", "($(origin+3),$origin)")
    invalid_degree = table("x y", "2/5", "16/15", "($(origin+3),$origin)")
    function_term = intension("if(ge(x,$(origin+2)),5/6,1/3)")
    exercise(AbstractVariable[all_integers, IntegerVariable("y", [origin])],
        [unary, explicit, function_term], [unary, invalid_degree, function_term],
        "<tuples degree=\"11/15\">($(origin+3),$origin)</tuples>",
        [(Dict("x" => origin+3, "y" => origin), 11//15),
            (Dict("x" => origin+2, "y" => origin), 2//5), (Dict("x" => origin, "y" => origin), 1//5)])

    positive = unbounded("x", "2..+infinity")
    negative = unbounded("y", "-infinity..-3")
    finite_control = IntegerVariable("y", [0, 2, 4, 9])
    cases = (
        ([positive], "sqrt(fdiv(4,x))", Dict("x" => 9), 2//3),
        (AbstractVariable[positive, finite_control], "pow(y,-1/2)", Dict("x" => 2, "y" => 4), 1//2),
        ([positive], "fdiv(1,min(3,x))", Dict("x" => 4), 1//3),
        ([positive], "pow(x,-2)", Dict("x" => 2), 1//4),
        ([positive], "sqrt(fdiv(1,x))", Dict("x" => 4), 1//2),
        (AbstractVariable[positive, finite_control], "nroot(fdiv(4,x),y)", Dict("x" => 9, "y" => 2), 2//3),
        ([all_integers], "fdiv(add(mul(2,x),6),add(mul(3,x),9))", Dict("x" => 0), 2//3),
        ([all_integers], "if(lt(fdiv(1,x),1/2),3/4,1/4)", Dict("x" => -1), 3//4),
        ([all_integers], "if(eq(max(fdiv(1,x),min(fdiv(2,x),-1/4),-3/4),-1/2),3/4,1/4)",
            Dict("x" => -2), 3//4),
        ([positive, negative], "fdiv(-1,max(-2,mul(1/2,x,y)))", Dict("x" => 2, "y" => -3), 1//2),
        (AbstractVariable[all_integers, finite_control], "if(eq(y,0),1/4,min(1,max(0,fdiv(x,y))))",
            Dict("x" => 1, "y" => 2), 1//2),
        ([all_integers, negative], "if(eq(fmod(x,y),-2),3/5,1/4)", Dict("x" => -2, "y" => -3), 3//5),
    )
    for (variables, expression, assignment, degree) in cases
        exercise(variables, [intension(expression)], [intension(replace(expression, r"\b[xy]\b" => "unknown"))],
            "<function>$expression</function>", [(assignment, degree)])
    end

    function finite_model(unary_degree)
        variables = [IntegerVariable(name, [0, 1, 2]) for name in ("x", "y")]
        return authored(variables, [table("x", "1/5", unary_degree, "1..2"),
            table("x y", "1/3", "9/10", "(1,1)"), intension("if(eq(x,1),3/5,1/2)")])
    end
    finite = finite_model("2/3")
    xml = write_instance(finite; preserve_structure=false)
    @test occursin("<tuples degree=\"2/3\">1..2</tuples>", xml)
    @test occursin("<tuples degree=\"9/10\">(1,1)</tuples>", xml)
    @test occursin("<function>if(eq(x,1),3/5,1/2)</function>", xml)
    for model in (finite, parse_instance(xml), parse_instance_json(write_instance_json(finite)))
        result = solve_fuzzy(model; time_limit_sec=60)
        @test result.optimality_proven && result.objective_value == 3//5
        @test result.assignment == Dict("x" => 1, "y" => 1)
        @test verify_fuzzy_solution(model, result.assignment, 3//5)
        @test verify_fuzzy_solution(model, Dict("x" => 2, "y" => 1), 1//3)
    end
    @test_throws ArgumentError prepare(finite_model("7/6"))
end

@testitem "XCSP3 fuzzy XML exchanges exact degrees and verifies optima" tags=[:solution, :fuzzy] begin
    fixture(domain, body) = parse_instance("""
        <instance format="XCSP3" type="FCSP">
          <variables><var id="x">$domain</var><var id="unused">-infinity..+infinity</var></variables>
          <constraints>$body</constraints>
        </instance>
        """)
    report(value, degree; kind = "optimum", scope = "x unused") = """
        <instantiation type="$kind" cost="$degree"><list>$scope</list><values>$value</values></instantiation>
        """
    table = """
        <extension type="fuzzy" defaultDegree="1/5"><list>x</list>
          <tuples degree="2/3">1</tuples>
        </extension>
        """
    source = fixture("0..2", table)
    for instance in (source, parse_instance(write_instance(source; preserve_structure = false)),
            parse_instance_json(write_instance_json(source)))
        optimum = parse_solution(report("1 *", "2/3"); instance)
        @test optimum isa FuzzySolution
        @test optimum.degree == 2//3
        @test solution_assignment(optimum) == Dict("x" => 1)
        @test parse_solution(write_solution(optimum); instance) == optimum
        @test verify_solution(instance, optimum; optimality_budget = 3) ==
            (; feasible = true, objective_value = 2//3, cost_matches = true, optimality = :proven)
        for (names, values) in ((["x", "unused"], [1, -3]), (["x"], [1]))
            generated = FuzzySolution(:optimum, names, values; degree=2//3)
            @test validate_solution(generated; instance)
            @test parse_solution(write_solution(generated); instance) == generated
            @test verify_solution(instance, generated; optimality_budget=3) ==
                (; feasible=true, objective_value=2//3, cost_matches=true, optimality=:proven)
        end
        @test verify_solution(instance, optimum; optimality_budget = 1).optimality === :budget_exceeded
        @test verify_solution(instance, optimum; optimality_budget = 3, time_limit_sec = 0) ==
            (; feasible = true, objective_value = 2//3, cost_matches = true, optimality = :budget_exceeded)
        @test verify_fuzzy_solution(instance, Dict("x" => 1), 2//3; require_optimality = true,
            max_assignments = 3, time_limit_sec = 60)
        @test verify_fuzzy_solution(instance, Dict("x" => 1, "unused" => nothing), 2//3)
        @test !verify_fuzzy_solution(instance, Dict("x" => 1, "unknown" => nothing), 2//3)
        @test !verify_fuzzy_solution(instance, Dict("x" => nothing), 2//3)
        @test !verify_fuzzy_solution(instance, Dict("x" => 1), 2//3; require_optimality = true, max_assignments = 1)
        worse = parse_solution(report(0, "0.2"; scope = "x"); instance)
        @test verify_solution(instance, worse; optimality_budget = 3).optimality === :refuted
        @test verify_fuzzy_solution(instance, solution_assignment(worse), 1//5)
        @test !verify_fuzzy_solution(instance, solution_assignment(worse), 1//5;
            require_optimality = true, max_assignments = 3, time_limit_sec = 60)
        @test verify_solution(instance, worse; smt_optimality = true, max_steps = 0).optimality === :budget_exceeded
        wrong = parse_solution(report("1 *", "0.2"); instance)
        @test verify_solution(instance, wrong; optimality_budget = 3).optimality === :invalid_claim
        ordinary = parse_solution(report("1 *", "2/3"; kind = "solution"); instance)
        @test verify_solution(instance, ordinary; optimality_budget = 3).optimality === :not_claimed
        incomplete = parse_solution(report("* *", "2/3"); instance)
        @test_throws ArgumentError verify_solution(instance, incomplete)
        @test_throws ArgumentError parse_solution(report("1 *", "4/3"); instance)
        @test_throws ArgumentError parse_solution(replace(report("1 *", "2/3"; kind = "solution"),
            " cost=\"2/3\"" => ""); instance)
        @test_throws ArgumentError parse_solution(report("3 *", "2/3"); instance)
    end
    @test_throws ArgumentError FuzzySolution(:solution, ["x"], [1]; degree = 0.25)
    zero_model = fixture("0", "<intension type=\"fuzzy\">0</intension>")
    zero_report = FuzzySolution(:optimum, ["x"], [0]; degree = 0)
    @test verify_solution(zero_model, zero_report; optimality_budget = 1) ==
        (; feasible = true, objective_value = 0, cost_matches = true, optimality = :proven)

    scaled = fixture("0..+infinity", table)
    @test verify_solution(scaled, parse_solution(report("1 *", "2/3"); instance = scaled);
        optimality_budget = 10).optimality === :unverified
    begin
        import z3_jll
        n = big(10)^25
        fractional = fixture("$(n+2)..+infinity", """
            <intension type="fuzzy">fdiv(1,sub(x,$n))</intension>
            <extension type="fuzzy" defaultDegree="1/4"><list>x</list>
              <tuples degree="1">$(n+3)</tuples>
            </extension>
            """)
        for (instance, best, degree, worse, lower) in
                ((scaled, 1, "2/3", 0, "0.2"), (fractional, n+3, "1/3", n+2, "1/4"))
            for (value, reported, status) in ((best, degree, :proven), (worse, lower, :refuted))
                witness = parse_solution(report(value, reported; scope = "x"); instance)
                checked = verify_solution(instance, witness; smt_optimality = true, time_limit_sec = 60)
                @test checked.feasible && checked.cost_matches && checked.optimality === status
            end
        end
    end
end
