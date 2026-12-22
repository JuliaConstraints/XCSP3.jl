"""A positive table refutation, with one incompatible column per source row."""
struct TableSupportRefutation
    constraint::Int
    blocking_columns::Vector{Int}
end

function _required_support_table(constraint, domains)
    constraint, required = _integer_required_predicate(constraint, domains)
    constraint isa CoreConstraint && constraint.semantic === :extension || return nothing
    args = constraint.arguments
    args.positive === required && !hasproperty(args, :hybrid) || return nothing
    return args
end

function _table_unary_possible(entry, domain, step!)
    lower, upper = _unary_table_bounds(entry)
    return _integer_proof_interval_possible(lower, upper, domain, step!)
end

function _table_column_groups(list, step!)
    groups = Dict{String,Vector{Int}}()
    for (column, name) in pairs(list)
        step!()
        push!(get!(Vector{Int}, groups, name), column)
    end
    return groups
end

function _table_group_possible(row, columns, domain, step!)
    # Repeated occurrences of the same variable must share one value.
    shortest = nothing
    for column in columns
        step!()
        cell = row[column]
        isnothing(cell) && continue
        cell = cell isa Integer ? (cell,) : cell
        if isnothing(shortest) || length(cell) < length(shortest)
            shortest = cell
        end
    end
    isnothing(shortest) && return true
    for value in shortest
        step!()
        _table_unary_possible(value, domain, step!) || continue
        supported = true
        for column in columns
            step!()
            cell = row[column]
            matches = if cell isa AbstractVector
                any(cell) do candidate
                    step!()
                    candidate == value
                end
            else
                _matches_table_entry(cell, value)
            end
            if !matches
                supported = false
                break
            end
        end
        supported && return true
    end
    return false
end

function _find_table_support_refutation(plan, max_relation_work, check_time)
    step! = _integer_proof_stepper(max_relation_work, check_time)
    for (index, constraint) in pairs(plan.constraints)
        args = _required_support_table(constraint, plan.domains)
        isnothing(args) && continue
        step!()
        (; list, entries) = args
        groups = _table_column_groups(list, step!)
        blocked = Int[]
        for row in entries
            blocker = if length(list) == 1
                _table_unary_possible(row, plan.domains[only(list)], step!) ? nothing : 1
            else
                findfirst(eachindex(list)) do column
                    name = list[column]
                    siblings = groups[name]
                    first(siblings) == column && !_table_group_possible(row, siblings, plan.domains[name], step!)
                end
            end
            isnothing(blocker) && break
            push!(blocked, blocker)
        end
        length(blocked) == length(entries) && return TableSupportRefutation(index, blocked)
    end
    return nothing
end

"""
    verify_table_infeasibility(instance, proof; max_variables=10000, max_relation_work=100000,
        time_limit_sec=1.0)

Check that every row of an integer table required to match is excluded
by the source domain and all occurrences of its certified blocking variable.
Unary intervals and compressed cells are checked without enumerating the
assignment space.
"""
function verify_table_infeasibility(instance::Instance, proof::TableSupportRefutation;
    max_variables::Integer = 10000, max_relation_work::Integer = 100000, time_limit_sec::Real = 1.0,
    max_grammar_work::Integer = _DEFAULT_GRAMMAR_WORK)
    started = time_ns()
    _validate_valued_search_limits(max_relation_work, time_limit_sec)
    plan = _prepare_integer_search(instance, max_variables; max_grammar_work,
        domain_type = _integer_witness_domain_type(instance))
    1 <= proof.constraint <= length(plan.constraints) || return false
    args = _required_support_table(plan.constraints[proof.constraint], plan.domains)
    isnothing(args) && return false
    (; list, entries) = args
    length(proof.blocking_columns) == length(entries) || return false
    check_time = _integer_bound_deadline(started, time_limit_sec)
    step! = _integer_proof_stepper(max_relation_work, check_time)
    try
        groups = _table_column_groups(list, step!)
        for (row, column) in zip(entries, proof.blocking_columns)
            1 <= column <= length(list) || return false
            name = list[column]
            possible = length(list) == 1 ? _table_unary_possible(row, plan.domains[name], step!) :
                _table_group_possible(row, groups[name], plan.domains[name], step!)
            possible && return false
        end
        check_time()
        return true
    catch error
        error isa _IntegerBoundLimit || rethrow()
        return false
    end
end

@testitem "XCSP3 table refutations exclude every compressed support from declared domains" tags=[:table_proof] begin
    import XCSP3: IntegerVariable

    wide = big(typemax(Int)) + 15
    xml = """
        <instance type="CSP">
          <variables><var id="x">0..$wide</var><var id="y">7..9</var></variables>
          <constraints>
            <extension><list>x y x</list><supports>(*,5,*)(0,*,1)({0,2},*,{1,3})(*,{},*)</supports></extension>
          </constraints>
        </instance>
        """
    source = parse_instance(xml)
    variables = [IntegerVariable("x", [(0, wide)]), IntegerVariable("y", [(7, 9)])]
    arguments = (list = ["x", "y", "x"], positive = true, entries = [
        [nothing, 5, nothing], [0, nothing, 1], [[0, 2], nothing, [1, 3]], [nothing, Int[], nothing]])
    constraint = CoreConstraint(nothing, :extension, arguments)
    @test validate_core_constraint(constraint)
    @test_throws DimensionMismatch validate_core_constraint(
        CoreConstraint(nothing, :extension, merge(arguments, (; entries = [[1]]))))
    authored = Instance(; type = "CSP", variables, constraints = [constraint])
    generated = parse_instance(write_instance(authored))
    @test only(generated.constraints) == constraint
    @test !verify_integer_assignment(generated, Dict("x" => 0, "y" => 7))
    for model in (source, parse_instance_json(write_instance_json(source)),
            parse_instance(write_instance(source; preserve_structure=false)), generated)
        result = solve_integer(model; max_assignments=0, time_limit_sec=60)
        @test result.infeasibility_proven && result.visited == 0
        @test result.table_certificate.blocking_columns == [2, 1, 1, 2]
        @test verify_table_infeasibility(model, result.table_certificate; time_limit_sec=60)
        @test !verify_table_infeasibility(model, TableSupportRefutation(1, [1, 1, 1, 2]); time_limit_sec=60)
        @test !verify_table_infeasibility(model, TableSupportRefutation(1, [2, 1, 1]); time_limit_sec=60)
        @test !verify_table_infeasibility(model, TableSupportRefutation(1, [2, 4, 1, 2]); time_limit_sec=60)
        @test !verify_table_infeasibility(model, result.table_certificate; max_relation_work=0, time_limit_sec=60)
        @test !verify_table_infeasibility(model, result.table_certificate; time_limit_sec=0)
        @test !solve_integer(model; max_assignments=0, max_relation_work=0, time_limit_sec=60).infeasibility_proven
        @test !solve_integer(model; max_assignments=0, check_table_supports=false, time_limit_sec=60).infeasibility_proven
    end
    changed = parse_instance(replace(xml, "(0,*,1)" => "(0,*,0)"))
    @test !verify_table_infeasibility(changed, TableSupportRefutation(1, [2, 1, 1, 2]); time_limit_sec=60)
    @test verify_integer_assignment(changed, Dict("x" => 0, "y" => 7))
    negative = parse_instance(replace(xml, "supports" => "conflicts"))
    @test !verify_table_infeasibility(negative, TableSupportRefutation(1, [2, 1, 1, 2]); time_limit_sec=60)
    reified = parse_instance(replace(xml, "</variables>" => "<var id=\"flag\">0..1</var></variables>",
        "<extension>" => "<extension reifiedBy=\"flag\">"))
    @test !verify_table_infeasibility(reified, TableSupportRefutation(1, [2, 1, 1, 2]); time_limit_sec=60)

    unary = parse_instance("""
        <instance type="CSP"><variables><var id="x">0 $wide</var></variables>
          <constraints><extension><list>x</list><supports>-infinity..-1 1..$(wide-1) $(wide+1)..+infinity</supports>
          </extension></constraints></instance>
        """)
    result = solve_integer(unary; max_assignments=0, time_limit_sec=60)
    @test result.infeasibility_proven && result.table_certificate.blocking_columns == [1, 1, 1]
    @test verify_table_infeasibility(unary, result.table_certificate; time_limit_sec=60)
end
