"""A sequence of source clauses forcing Boolean literals and ending in a conflict."""
struct UnitClauseRefutation
    clauses::Vector{Int}
end

function _clause_proof_body(constraint)
    if constraint isa _ReifiedConstraint
        constraint.kind in (:reifiedBy, :hreifiedFrom) || return nothing
        constraint = constraint.body
    end
    constraint isa CoreConstraint && constraint.semantic === :clause || return nothing
    return constraint
end

function _required_clause(constraint, domains, bindings)
    body = _clause_proof_body(constraint)
    isnothing(body) && return nothing
    if constraint isa _ReifiedConstraint
        flag = get(bindings, constraint.variable, nothing)
        required = isnothing(flag) ? !isnothing(_integer_required_body(constraint, domains)) : flag
        required || return nothing
    end
    return body.arguments.literals
end

function _unit_clause_status(literals, bindings, domains, step!)
    unresolved = nothing
    for (name, positive) in literals
        step!()
        value = get(bindings, name, nothing)
        if isnothing(value)
            has_zero = _solution_domain_contains(domains[name], 0)
            has_one = _solution_domain_contains(domains[name], 1)
            has_zero == has_one || (value = has_one)
        end
        if isnothing(value)
            current = (name, positive)
            if isnothing(unresolved)
                unresolved = current
            elseif unresolved != current
                return :pending, nothing
            end
        elseif value == positive
            return :satisfied, nothing
        end
    end
    return isnothing(unresolved) ? (:conflict, nothing) : (:unit, unresolved)
end

function _find_unit_clause_refutation(plan, max_relation_work, check_time)
    step! = _integer_proof_stepper(max_relation_work, check_time)
    incident = Dict{String,Vector{Int}}()
    queue = Int[]
    for (index, constraint) in pairs(plan.constraints)
        body = _clause_proof_body(constraint)
        isnothing(body) && continue
        step!()
        push!(queue, index)
        if constraint isa _ReifiedConstraint
            push!(get!(Vector{Int}, incident, constraint.variable), index)
        end
        for (name, _) in body.arguments.literals
            step!()
            push!(get!(Vector{Int}, incident, name), index)
        end
    end
    pending = Set(queue)
    bindings = Dict{String,Bool}()
    trace = Int[]
    for index in queue
        step!()
        delete!(pending, index)
        literals = _required_clause(plan.constraints[index], plan.domains, bindings)
        isnothing(literals) && continue
        status, unit = _unit_clause_status(literals, bindings, plan.domains, step!)
        status === :unit || status === :conflict || continue
        push!(trace, index)
        status === :conflict && return UnitClauseRefutation(trace)
        name, positive = unit
        bindings[name] = positive
        for neighbor in incident[name]
            step!()
            if neighbor ∉ pending
                push!(pending, neighbor)
                push!(queue, neighbor)
            end
        end
    end
    return nothing
end

"""
    verify_clause_infeasibility(instance, proof; max_variables=10000,
        max_relation_work=100000, time_limit_sec=1.0)

Replay unit propagation on required source clauses. Each earlier clause
must force exactly one previously unset literal; the last clause must have
every literal false. Initial fixed values come from the declared Boolean domains.
An earlier unit may also enable a reified clause required by its controller.
"""
function verify_clause_infeasibility(instance::Instance, proof::UnitClauseRefutation;
    max_variables::Integer = 10000, max_relation_work::Integer = 100000, time_limit_sec::Real = 1.0,
    max_grammar_work::Integer = _DEFAULT_GRAMMAR_WORK)
    started = time_ns()
    _validate_valued_search_limits(max_relation_work, time_limit_sec)
    isempty(proof.clauses) && return false
    plan = _prepare_integer_search(instance, max_variables; max_grammar_work,
        domain_type = _integer_witness_domain_type(instance))
    check_time = _integer_bound_deadline(started, time_limit_sec)
    step! = _integer_proof_stepper(max_relation_work, check_time)
    bindings = Dict{String,Bool}()
    try
        for (position, index) in pairs(proof.clauses)
            step!()
            1 <= index <= length(plan.constraints) || return false
            literals = _required_clause(plan.constraints[index], plan.domains, bindings)
            isnothing(literals) && return false
            status, unit = _unit_clause_status(literals, bindings, plan.domains, step!)
            if position == length(proof.clauses)
                check_time()
                return status === :conflict
            end
            status === :unit || return false
            name, positive = unit
            bindings[name] = positive
        end
        return false
    catch error
        error isa _IntegerBoundLimit || rethrow()
        return false
    end
end

@testitem "XCSP3 unit clause refutations verify source implications and controller activation" tags=[:unit_clause_proof] begin
    xml = """
        <instance type="CSP">
          <variables>
            <var id="a">0..1</var><var id="b">0..1</var><var id="c">0..1</var>
            <var id="flag">0..1</var><var id="lock">0</var><var id="unused">-infinity..+infinity</var>
          </variables>
          <constraints>
            <clause>not(a) b b</clause>
            <clause><list>not(b) c</list></clause>
            <clause hreifiedFrom="flag">not(c) lock</clause>
            <clause>a</clause>
            <clause>flag</clause>
            <clause>b not(b)</clause>
          </constraints>
        </instance>
        """
    reference = parse_instance(xml)
    clause(literals; inline=true, attributes=Dict{String,String}()) =
        CoreConstraint(nothing, :clause, (; literals, inline), attributes)
    constraints = [
        clause([("a", false), ("b", true), ("b", true)]),
        clause([("b", false), ("c", true)]; inline=false),
        clause([("c", false), ("lock", true)]; attributes=Dict("hreifiedFrom"=>"flag")),
        clause([("a", true)]),
        clause([("flag", true)]),
        clause([("b", true), ("b", false)]),
    ]
    @test all(validate_core_constraint, constraints)
    source = Instance(; type="CSP", reference.variables, constraints)
    @test write_instance(source; preserve_structure=false) == write_instance(reference; preserve_structure=false)
    for model in (source, parse_instance_json(write_instance_json(source)),
            parse_instance(write_instance(source; preserve_structure=false)))
        result = solve_integer(model; max_assignments=0, max_bound_pairs=0, time_limit_sec=60)
        @test result.infeasibility_proven && result.visited == 0
        proof = result.clause_certificate
        @test proof.clauses == [4, 5, 1, 3, 2]
        @test verify_clause_infeasibility(model, proof; time_limit_sec=60)
        @test !verify_integer_assignment(model, Dict("a"=>1, "b"=>1, "c"=>1, "flag"=>1, "lock"=>0))
        @test !verify_clause_infeasibility(model, UnitClauseRefutation([4, 1, 3, 2]); time_limit_sec=60)
        @test !verify_clause_infeasibility(model, UnitClauseRefutation(proof.clauses[1:4]); time_limit_sec=60)
        @test !verify_clause_infeasibility(model, UnitClauseRefutation([4, 5, 1, 3, 999]); time_limit_sec=60)
        @test !verify_clause_infeasibility(model, UnitClauseRefutation([6, 4, 5, 1, 3, 2]); time_limit_sec=60)
        @test !verify_clause_infeasibility(model, proof; max_relation_work=0, time_limit_sec=60)
        @test !verify_clause_infeasibility(model, proof; time_limit_sec=0)
    end
    reversed = parse_instance(replace(xml, "hreifiedFrom" => "hreifiedTo"))
    @test verify_integer_assignment(reversed, Dict("a" => 1, "b" => 1, "c" => 1, "flag" => 1, "lock" => 0))
    @test !verify_clause_infeasibility(reversed, UnitClauseRefutation([4, 5, 1, 3, 2]); time_limit_sec=60)
    finite = parse_instance(replace(xml, "-infinity..+infinity" => "0..1"))
    @test !solve_integer(finite; max_assignments=0, check_unit_clauses=false, time_limit_sec=60).infeasibility_proven
    @test !solve_integer(finite; max_assignments=0, max_relation_work=0, time_limit_sec=60).infeasibility_proven
end
