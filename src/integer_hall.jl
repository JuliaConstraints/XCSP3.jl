"""A subset of scalar allDifferent positions with too few distinct domain values."""
struct AllDifferentHallProof
    constraint::Int
    positions::Vector{Int}
end

function _plain_all_different(constraint, domains)
    constraint = _integer_required_body(constraint, domains)
    constraint isa CoreConstraint && constraint.semantic === :all_different || return nothing
    args = constraint.arguments
    hasproperty(args, :list) && all(key -> key in (:list, :matrix, :except), keys(args)) &&
        isnothing(get(args, :matrix, nothing)) && isnothing(get(args, :except, nothing)) || return nothing
    return args.list
end

function _hall_deficient_positions(adjacency, work, check_time)
    owners = Dict{DomainInteger,Int}()
    matched = Dict{Int,DomainInteger}()
    for root in sort!(collect(keys(adjacency)))
        reached = Set([root])
        queue = [root]
        parents = Dict{DomainInteger,Int}()
        free = nothing
        for position in queue
            for value in adjacency[position]
                work[] > 0 || return nothing
                work[] -= 1
                check_time()
                haskey(parents, value) && continue
                parents[value] = position
                owner = get(owners, value, nothing)
                if isnothing(owner)
                    free = value
                    break
                elseif owner ∉ reached
                    push!(reached, owner)
                    push!(queue, owner)
                end
            end
            isnothing(free) || break
        end
        isnothing(free) && return sort!(collect(reached))
        while !isnothing(free)
            position = parents[free]
            previous = get(matched, position, nothing)
            matched[position] = free
            owners[free] = position
            free = previous
        end
    end
    return nothing
end

function _find_hall_refutation(plan, max_relation_work, check_time)
    work = Ref(max_relation_work)
    for (index, constraint) in pairs(plan.constraints)
        work[] > 0 || return nothing
        check_time()
        list = _plain_all_different(constraint, plan.domains)
        isnothing(list) && continue
        adjacency = Dict{Int,Vector{DomainInteger}}()
        for (position, name) in pairs(list)
            check_time()
            domain = plan.domains[name]
            domain isa Domain || continue
            width = sum(_domain_cardinality, domain; init=big(0))
            # A deficient subset cannot include a domain as wide as the scope.
            width < length(list) || continue
            width <= work[] || break
            work[] -= Int(width)
            values = DomainInteger[]
            for entry in domain
                lower, upper = _domain_bounds(entry)
                for value in big(lower):big(upper)
                    check_time()
                    push!(values, _domain_integer(value))
                end
            end
            adjacency[position] = values
        end
        positions = _hall_deficient_positions(adjacency, work, check_time)
        isnothing(positions) || return AllDifferentHallProof(index, positions)
    end
    return nothing
end

"""
    verify_all_different_infeasibility(instance, proof; max_variables=10000, time_limit_sec=1.0)

Verify a Hall refutation against the declared integer domains of a
required scalar `allDifferent` without exceptions. The proof names
positions in the prepared constraint order. Count the domain union exactly
without expanding integer intervals or searching assignments.
"""
function verify_all_different_infeasibility(instance::Instance, proof::AllDifferentHallProof;
    max_variables::Integer = 10000, time_limit_sec::Real = 1.0,
    max_grammar_work::Integer = _DEFAULT_GRAMMAR_WORK)
    started = time_ns()
    _validate_valued_search_limits(0, time_limit_sec)
    plan = _prepare_integer_search(instance, max_variables; max_grammar_work,
        domain_type = _integer_witness_domain_type(instance))
    1 <= proof.constraint <= length(plan.constraints) || return false
    list = _plain_all_different(plan.constraints[proof.constraint], plan.domains)
    isnothing(list) && return false
    positions = proof.positions
    !isempty(positions) && length(positions) <= length(list) && allunique(positions) || return false
    ranges = Tuple{DomainInteger,DomainInteger}[]
    check_time = _integer_bound_deadline(started, time_limit_sec)
    try
        for position in positions
            check_time()
            1 <= position <= length(list) || return false
            domain = plan.domains[list[position]]
            domain isa Domain || return false
            append!(ranges, _domain_bounds.(domain))
        end
        sort!(ranges)
        count = big(0)
        upper = nothing
        for (left, right) in ranges
            check_time()
            first_new = isnothing(upper) ? big(left) : max(big(left), big(upper) + 1)
            if first_new <= right
                count += big(right) - first_new + 1
                upper = right
            end
            count < length(positions) || return false
        end
        check_time()
        return true
    catch error
        error isa _IntegerBoundLimit || rethrow()
        return false
    end
end

@testitem "XCSP3 Hall certificates refute scalar allDifferent without enumerating assignments" tags=[:hall] begin
    import XCSP3: IntegerVariable

    wide = big(typemax(Int)) + 15
    xml = """
        <instance type="CSP">
          <variables>
            <var id="wide">0..$wide</var><var id="a">0 $wide</var><var id="b">0 $wide</var>
            <var id="c">0 $wide</var><var id="d">3 4</var>
          </variables>
          <constraints><allDifferent>wide a b c d</allDifferent></constraints>
        </instance>
        """
    source = parse_instance(xml)
    variables = [IntegerVariable("wide", [(0, wide)]), IntegerVariable("a", [0, wide]),
        IntegerVariable("b", [0, wide]), IntegerVariable("c", [0, wide]), IntegerVariable("d", [3, 4])]
    arguments = (list = ["wide", "a", "b", "c", "d"], matrix = nothing, except = nothing)
    constraint = CoreConstraint(nothing, :all_different, arguments)
    @test validate_core_constraint(constraint)
    @test_throws ArgumentError validate_core_constraint(
        CoreConstraint(nothing, :all_different, merge(arguments, (; list = ["a"]))))
    authored = Instance(; type = "CSP", variables, constraints = [constraint])
    @test isnothing(authored.annotations)
    generated = parse_instance(write_instance(authored))
    @test only(generated.constraints) == constraint
    for model in (source, parse_instance_json(write_instance_json(source)),
            parse_instance(write_instance(source; preserve_structure=false)), generated)
        result = solve_integer(model; max_assignments=0, time_limit_sec=60)
        @test result.infeasibility_proven && result.visited == 0
        @test result.hall_certificate.positions == [2, 3, 4]
        @test verify_all_different_infeasibility(model, result.hall_certificate; time_limit_sec=60)
        @test !verify_all_different_infeasibility(model, AllDifferentHallProof(1, [2, 3]); time_limit_sec=60)
        @test !verify_all_different_infeasibility(model, AllDifferentHallProof(1, [2, 2, 3]); time_limit_sec=60)
        @test !verify_all_different_infeasibility(model, AllDifferentHallProof(1, [2, 3, 6]); time_limit_sec=60)
        @test !verify_all_different_infeasibility(model, AllDifferentHallProof(1, [1, 2, 3]); time_limit_sec=60)
        @test !verify_all_different_infeasibility(model, result.hall_certificate; time_limit_sec=0)
        @test !solve_integer(model; max_assignments=0, max_relation_work=0, time_limit_sec=60).infeasibility_proven
        @test !solve_integer(model; max_assignments=0, check_hall=false, time_limit_sec=60).infeasibility_proven
    end
    @test !verify_integer_assignment(generated, Dict("wide" => 1, "a" => 0, "b" => wide, "c" => 0, "d" => 3))
    exempt = parse_instance(replace(xml, "wide a b c d</allDifferent>" =>
        "<list>wide a b c d</list><except>0</except></allDifferent>"))
    @test !solve_integer(exempt; max_assignments=0, time_limit_sec=60).infeasibility_proven
    @test !verify_all_different_infeasibility(exempt, AllDifferentHallProof(1, [2, 3, 4]); time_limit_sec=60)
    reified = parse_instance(replace(xml, "</variables>" => "<var id=\"flag\">0..1</var></variables>",
        "<allDifferent>" => "<allDifferent reifiedBy=\"flag\">"))
    @test !verify_all_different_infeasibility(reified, AllDifferentHallProof(1, [2, 3, 4]); time_limit_sec=60)
    augmenting = parse_instance("""
        <instance type="CSP">
          <variables><var id="a">0 2</var><var id="b">0</var><var id="c">2 3</var><var id="d">3 4</var></variables>
          <constraints><allDifferent>a b c d</allDifferent></constraints>
        </instance>
        """)
    solved = solve_integer(augmenting; time_limit_sec=60)
    @test solved.status === :feasible && verify_integer_assignment(augmenting, solved.assignment)
end
