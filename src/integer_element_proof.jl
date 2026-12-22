"""A source element equality refutation, with one reason for each list or matrix cell."""
struct ElementSupportRefutation
    constraint::Int
    blockers::Vector{Symbol}
end

function _element_proof_arguments(constraint, domains)
    constraint = _integer_required_body(constraint, domains)
    constraint isa CoreConstraint && constraint.semantic === :element || return nothing
    args = constraint.arguments
    return args.condition.operator === :eq ? args : nothing
end

function _element_proof_cells(args)
    if args.matrix
        return ((i, j, entry) for (i, row) in pairs(args.entries) for (j, entry) in pairs(row))
    end
    return ((i, 1, entry) for (i, entry) in pairs(args.entries))
end

function _element_equality_possible(left, right, domains, step!)
    left == right && return true
    if _is_xcsp_integer(left)
        _is_xcsp_integer(right) && return false
        return _integer_proof_interval_possible(left, left, domains[right], step!)
    elseif _is_xcsp_integer(right)
        return _integer_proof_interval_possible(right, right, domains[left], step!)
    end
    for (lower, upper) in _proof_domain_intervals(domains[left])
        step!()
        _integer_proof_interval_possible(lower, upper, domains[right], step!) && return true
    end
    return false
end

function _element_cell_blocker(args, cell, domains, step!)
    step!()
    row, column, entry = cell
    target = args.condition.target
    if !isempty(args.indices)
        first_name = first(args.indices)
        row_value = big(first(args.starts)) + row - 1
        _integer_proof_interval_possible(row_value, row_value, domains[first_name], step!) || return :first_index
        if args.matrix
            second_name = args.indices[2]
            column_value = big(args.starts[2]) + column - 1
            _integer_proof_interval_possible(column_value, column_value, domains[second_name], step!) ||
                return :second_index
            first_name == second_name && row_value != column_value && return :index_alias
            entry == second_name && (entry = column_value)
            target == second_name && (target = column_value)
        end
        entry == first_name && (entry = row_value)
        target == first_name && (target = row_value)
    end
    return _element_equality_possible(entry, target, domains, step!) ? nothing : :equality
end

function _find_element_refutation(plan, max_relation_work, check_time)
    step! = _integer_proof_stepper(max_relation_work, check_time)
    for (index, constraint) in pairs(plan.constraints)
        args = _element_proof_arguments(constraint, plan.domains)
        isnothing(args) && continue
        blockers = Symbol[]
        possible = false
        for cell in _element_proof_cells(args)
            blocker = _element_cell_blocker(args, cell, plan.domains, step!)
            if isnothing(blocker)
                possible = true
                break
            end
            push!(blockers, blocker)
        end
        possible || return ElementSupportRefutation(index, blockers)
    end
    return nothing
end

"""
    verify_element_infeasibility(instance, proof; max_variables=10000,
        max_relation_work=100000, time_limit_sec=1.0)

Verify that each cell of a required integer element equality is
unreachable by the source indices or cannot equal the target. Check index
offsets, repeated names and exact domain intersections without expanding
integer intervals. Matrix cells are listed in row order.
"""
function verify_element_infeasibility(instance::Instance, proof::ElementSupportRefutation;
    max_variables::Integer = 10000, max_relation_work::Integer = 100000, time_limit_sec::Real = 1.0,
    max_grammar_work::Integer = _DEFAULT_GRAMMAR_WORK)
    started = time_ns()
    _validate_valued_search_limits(max_relation_work, time_limit_sec)
    plan = _prepare_integer_search(instance, max_variables; max_grammar_work,
        domain_type = _integer_witness_domain_type(instance))
    1 <= proof.constraint <= length(plan.constraints) || return false
    args = _element_proof_arguments(plan.constraints[proof.constraint], plan.domains)
    isnothing(args) && return false
    count = args.matrix ? sum(length, args.entries) : length(args.entries)
    length(proof.blockers) == count || return false
    check_time = _integer_bound_deadline(started, time_limit_sec)
    step! = _integer_proof_stepper(max_relation_work, check_time)
    try
        for (cell, declared) in zip(_element_proof_cells(args), proof.blockers)
            _element_cell_blocker(args, cell, plan.domains, step!) === declared || return false
        end
        check_time()
        return true
    catch error
        error isa _IntegerBoundLimit || rethrow()
        return false
    end
end

@testitem "XCSP3 element certificates check exact shifted indices and repeated names" tags=[:element_proof] begin
    import XCSP3: IntegerVariable

    wide = big(typemax(Int)) + 15
    matrix = """
        <instance type="CSP">
          <variables><var id="i">-infinity..+infinity</var><var id="t">1 3</var></variables>
          <constraints>
            <element><matrix startRowIndex="$wide" startColIndex="$(wide+1)">(0,0)(t,0)</matrix>
              <index>i i</index><value>i</value></element>
          </constraints>
        </instance>
        """
    source = parse_instance(matrix)
    variables = [IntegerVariable("i", [(wide, wide+2)]), IntegerVariable("t", [1, 3])]
    arguments = (entries = [(0, 0), ("t", 0)], indices = ["i", "i"], starts = (wide, wide+1),
        condition = (operator = :eq, target = "i"), matrix = true, value_form = true)
    constraint = CoreConstraint(nothing, :element, arguments)
    @test validate_core_constraint(constraint)
    @test_throws DimensionMismatch validate_core_constraint(
        CoreConstraint(nothing, :element, merge(arguments, (; indices = ["i"]))))
    authored = Instance(; type = "CSP", variables, constraints = [constraint])
    generated = parse_instance(write_instance(authored))
    @test only(generated.constraints) == constraint
    @test !verify_integer_assignment(generated, Dict("i" => wide+1, "t" => 1))
    for model in (source, parse_instance_json(write_instance_json(source)),
            parse_instance(write_instance(source; preserve_structure=false)), generated)
        result = solve_integer(model; max_assignments=0, max_bound_pairs=0, time_limit_sec=60)
        @test result.infeasibility_proven && result.visited == 0
        proof = result.element_certificate
        @test proof.blockers == [:index_alias, :index_alias, :equality, :index_alias]
        @test verify_element_infeasibility(model, proof; time_limit_sec=60)
        @test !verify_element_infeasibility(model, ElementSupportRefutation(1, proof.blockers[1:3]); time_limit_sec=60)
        @test !verify_element_infeasibility(model, ElementSupportRefutation(1, fill(:index_alias, 4)); time_limit_sec=60)
        @test !verify_element_infeasibility(model, proof; max_relation_work=0, time_limit_sec=60)
        @test !verify_element_infeasibility(model, proof; time_limit_sec=0)
    end
    matrix_proof = solve_integer(source; time_limit_sec=60).element_certificate
    changed = parse_instance(replace(matrix, ">1 3</var>" => ">$(wide+1)</var>"))
    @test verify_integer_assignment(changed, Dict("i" => wide+1, "t" => wide+1))
    @test !verify_element_infeasibility(changed, matrix_proof; time_limit_sec=60)
    reified = parse_instance(replace(matrix, "</variables>" => "<var id=\"flag\">0..1</var></variables>",
        "<element>" => "<element reifiedBy=\"flag\">"))
    @test !verify_element_infeasibility(reified, matrix_proof; time_limit_sec=60)

    list = parse_instance("""
        <instance type="CSP"><variables><var id="i">-1 1</var></variables>
          <constraints><element><list startIndex="-2">9 0 8</list><index>i</index><condition>(eq,i)</condition>
          </element></constraints></instance>
        """)
    indexed = solve_integer(list; max_assignments=0, time_limit_sec=60)
    @test indexed.infeasibility_proven && indexed.element_certificate.blockers == [:first_index, :equality, :first_index]
    @test verify_element_infeasibility(list, indexed.element_certificate; time_limit_sec=60)
    @test !solve_integer(list; max_assignments=0, check_element_supports=false, time_limit_sec=60).infeasibility_proven

    sparse = parse_instance("""
        <instance type="CSP"><variables><var id="x">0 2</var><var id="y">0 4</var><var id="z">1 3</var></variables>
          <constraints><element><list>x y</list><value>z</value></element></constraints></instance>
        """)
    unindexed = solve_integer(sparse; max_assignments=0, time_limit_sec=60)
    @test unindexed.infeasibility_proven && unindexed.element_certificate.blockers == [:equality, :equality]
    @test verify_element_infeasibility(sparse, unindexed.element_certificate; time_limit_sec=60)
end
