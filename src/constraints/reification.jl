const _REIFICATION_ATTRIBUTES = ("reifiedBy", "hreifiedFrom", "hreifiedTo")

function _reification(attributes)
    result = nothing
    for attribute in _REIFICATION_ATTRIBUTES
        variable = get(attributes, attribute, nothing)
        isnothing(variable) && continue
        isnothing(result) || throw(ArgumentError("a constraint can have only one reification attribute"))
        _is_scalar_reference(variable) ||
            throw(ArgumentError("$attribute requires a scalar 0/1 variable reference"))
        result = attribute => variable
    end
    return result
end

# Keep the XML-facing constraint intact and strip its marker once, before search.
struct _ReifiedConstraint{C<:AbstractConstraint} <: AbstractConstraint
    body::C
    variable::String
    kind::Symbol
end

_constraint_needs_domains(::_ReifiedConstraint) = true

function _validate_constraint_domains(constraint::_ReifiedConstraint, domains)
    _require_binary_domain(domains, constraint.variable)
    _validate_constraint_domains(constraint.body, domains)
    return nothing
end

function _verify_core_constraint(constraint::_ReifiedConstraint, assignment, domains)
    flag = _assigned_integer(assignment, constraint.variable) == 1
    valid = _verify_core_constraint(constraint.body, assignment, domains)
    return _reified_truth(constraint.kind, flag, valid)
end

function _reified_truth(kind, flag, valid)
    kind === :reifiedBy && return flag == valid
    kind === :hreifiedFrom && return !flag || valid
    return !valid || flag
end

_integer_required_predicate(constraint, domains) = (constraint, true)

function _integer_required_predicate(constraint::_ReifiedConstraint, domains)
    domain = domains[constraint.variable]
    has_zero = _solution_domain_contains(domain, 0)
    has_one = _solution_domain_contains(domain, 1)
    if has_one && !has_zero && constraint.kind in (:reifiedBy, :hreifiedFrom)
        return constraint.body, true
    elseif has_zero && !has_one && constraint.kind in (:reifiedBy, :hreifiedTo)
        return constraint.body, false
    end
    return nothing, true
end

function _integer_required_body(constraint, domains)
    body, required = _integer_required_predicate(constraint, domains)
    return required ? body : nothing
end

@testitem "XCSP3 full and half reification" tags=[:full, :logic] begin
    using XCSP3

    instance(body; controls = "0..1") = parse_instance("""
        <instance format="XCSP3" type="CSP">
          <variables><var id="x">0..2</var><array id="b" size="[2]">$controls</array></variables>
          <constraints>$body</constraints>
        </instance>
        """)
    names = ["x", "b[0]", "b[1]"]
    for (attribute, oracle) in (
        ("reifiedBy", (predicate, flag) -> predicate == flag),
        ("hreifiedFrom", (predicate, flag) -> !flag || predicate),
        ("hreifiedTo", (predicate, flag) -> !predicate || flag),
    )
        body = "<sum $attribute=\"b[0]\"><list>x</list><condition>(ge,1)</condition></sum>"
        parsed = instance(body)
        source = only(parsed.constraints)
        @test source.attributes[attribute] == "b[0]"
        @test parse_instance(write_instance(parsed; preserve_structure = false)).constraints == parsed.constraints
        generated = CoreConstraint("authored", :sum, source.arguments, Dict("id" => "authored", attribute => "b[0]"))
        @test validate_core_constraint(generated)
        @test only(parse_core_constraints(write_core_constraints([generated]))) == generated
        for x in 0:2, flag in 0:1
            result = IntegerSolution(:solution, names, [x, flag, 0])
            @test verify_solution(parsed, result).feasible == oracle(x >= 1, flag == 1)
        end
        solution = solve_integer(parsed; time_limit_sec = 30)
        @test oracle(solution.assignment["x"] >= 1, solution.assignment["b[0]"] == 1)
    end

    nested = instance("""
        <not reifiedBy="b[1]"><intension hreifiedTo="b[0]">eq(x,0)</intension></not>
        """)
    for (x, b, output) in Iterators.product(0:2, 0:1, 0:1)
        @test verify_solution(nested, IntegerSolution(:solution, names, [x, b, output])).feasible ==
            ((output == 1) == (x == 0 && b == 0))
    end
    source = "<intension reifiedBy=\"b[0]\">eq(x,0)</intension>"
    @test_throws ArgumentError solve_integer(instance(source; controls = "0..2"); max_assignments = 0)
    @test_throws ArgumentError verify_solution(instance(source; controls = "0..2"),
        IntegerSolution(:solution, names, [0, 1, 0]))
    @test_throws ArgumentError verify_solution(instance(source),
        IntegerSolution(:solution, names, [0, nothing, 0]))
    @test_throws ArgumentError solve_integer(instance(replace(source, "b[0]" => "missing")); max_assignments = 0)
    @test_throws ArgumentError instance(replace(source, "b[0]" => "b[]"))
    @test_throws ArgumentError instance(replace(source, "<intension " => "<intension hreifiedFrom=\"b[1]\" "))
end

@testitem "XCSP3 structural refutations respect fixed reification polarity" tags=[:mandatory_refutation] begin
    pair = """<var id="x">0..1</var><var id="y">0..1</var>"""
    fixtures = (
        ("allDifferent", pair * """<var id="z">0..1</var>""", "<allDifferent>x y z</allDifferent>",
            :hall_certificate, verify_all_different_infeasibility),
        ("extension", pair, "<extension><list>x y</list><supports>(2,0)</supports></extension>",
            :table_certificate, verify_table_infeasibility),
        ("regular", pair, "<regular><list>x</list><transitions>(root,2,end)</transitions><start>root</start><final>end</final></regular>",
            :language_certificate, verify_language_infeasibility),
        ("sum", pair, "<sum><list>x y</list><coeffs>2 2</coeffs><condition>(eq,1)</condition></sum>",
            :congruence_certificate, verify_sum_infeasibility),
        ("intension", pair, "<intension>lt(x,y)</intension><intension>le(y,x)</intension>",
            :difference_certificate, verify_integer_difference_infeasibility),
        ("element", pair, "<element><list>2 3</list><index>x</index><value>y</value></element>",
            :element_certificate, verify_element_infeasibility),
    )
    instance(variables, constraints, flag) = parse_instance("""
        <instance type="CSP">
          <variables>$variables<var id="flag">$flag</var></variables>
          <constraints>$constraints</constraints>
        </instance>
        """)
    mark(body, tag, mode) = replace(body, "<$tag>" => "<$tag $mode=\"flag\">"; count=1)
    for (tag, variables, body, property, check) in fixtures
        for mode in ("reifiedBy", "hreifiedFrom")
            reference = instance(variables, mark(body, tag, mode), 1)
            first_rule = first(reference.constraints)
            rule = CoreConstraint(first_rule.id, first_rule.semantic, first_rule.arguments, Dict(mode=>"flag"))
            @test validate_core_constraint(rule)
            authored = Instance(; type="CSP", reference.variables,
                constraints=AbstractConstraint[rule, reference.constraints[2:end]...])
            model = parse_instance(write_instance(authored; preserve_structure=false))
            invalid = Dict(variable.id => (variable.id == "flag" ? 1 : 0) for variable in model.variables)
            @test !verify_integer_assignment(authored, invalid)
            solved = solve_integer(model; max_assignments=0, time_limit_sec=60)
            @test solved.infeasibility_proven && solved.visited == 0
            proof = getproperty(solved, property)
            @test check(authored, proof; time_limit_sec=60)
            @test check(model, proof; time_limit_sec=60)
            @test check(parse_instance_json(write_instance_json(model)), proof; time_limit_sec=60)
            @test !check(instance(variables, mark(body, tag, mode), "0..1"), proof; time_limit_sec=60)
            @test !check(instance(variables, mark(body, tag, mode), 0), proof; time_limit_sec=60)
            @test !check(instance(variables, mark(body, tag, "hreifiedTo"), 1), proof; time_limit_sec=60)
        end
    end
    negative = "<extension><list>x y</list><conflicts>(2,0)</conflicts></extension>"
    for mode in ("reifiedBy", "hreifiedTo")
        model = instance(pair, mark(negative, "extension", mode), 0)
        solved = solve_integer(model; max_assignments=0, time_limit_sec=60)
        @test solved.infeasibility_proven && solved.table_certificate.blocking_columns == [1]
        @test verify_table_infeasibility(model, solved.table_certificate; time_limit_sec=60)
        @test verify_table_infeasibility(parse_instance(write_instance(model; preserve_structure=false)),
            solved.table_certificate; time_limit_sec=60)
        @test !verify_table_infeasibility(instance(pair, mark(negative, "extension", mode), 1),
            solved.table_certificate; time_limit_sec=60)
        @test !verify_table_infeasibility(instance(pair, mark(negative, "extension", "hreifiedFrom"), 0),
            solved.table_certificate; time_limit_sec=60)
    end
end
