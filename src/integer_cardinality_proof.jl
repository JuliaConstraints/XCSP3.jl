"""A cut whose capacity is smaller than the demand of a closed integer cardinality network."""
struct CardinalityCutRefutation
    constraint::Int
    vertices::Vector{Int}
    capacity::BigInt
    demand::BigInt
end

function _closed_cardinality_network(constraint, domains, step!)
    constraint = _integer_required_body(constraint, domains)
    constraint isa CoreConstraint && constraint.semantic === :cardinality || return nothing
    args = constraint.arguments
    !hasproperty(args, :matrix) && !hasproperty(args, :increasing) && args.closed || return nothing
    variables = [expression.name for expression in args.list]
    allunique(variables) || return nothing
    for value in args.values
        step!()
        _is_xcsp_integer(value) || return nothing
    end
    allunique(args.values) || return nothing
    bounds = Tuple{BigInt,BigInt}[]
    for occurrence in args.occurs
        step!()
        bound = _is_xcsp_integer(occurrence) ? (occurrence, occurrence) : occurrence
        bound isa Tuple{Integer,Integer} && 0 <= first(bound) <= last(bound) || return nothing
        push!(bounds, big.(bound))
    end
    n = length(variables)
    sink = n + length(bounds) + 2
    source = 1
    balances = zeros(BigInt, sink)
    arcs = Tuple{Int,Int,BigInt}[]
    function add_bounded!(from, to, lower, upper)
        step!()
        balances[from] -= lower
        balances[to] += lower
        lower < upper && push!(arcs, (from, to, big(upper) - lower))
        return nothing
    end
    for (position, name) in pairs(variables)
        node = position + 1
        add_bounded!(source, node, 1, 1)
        for (index, value) in pairs(args.values)
            step!()
            if _integer_proof_interval_possible(value, value, domains[name], step!)
                add_bounded!(node, n + index + 1, 0, 1)
            end
        end
    end
    for (index, (lower, upper)) in pairs(bounds)
        add_bounded!(n + index + 1, sink, lower, upper)
    end
    add_bounded!(sink, source, n, n)
    # Lower bounds contribute a fixed flow. Balance its excesses by
    # routing the entire demand through the remaining arc capacities.
    start, finish = sink + 1, sink + 2
    demand = big(0)
    for (node, balance) in pairs(balances)
        step!()
        if balance > 0
            push!(arcs, (start, node, balance))
            demand += balance
        elseif balance < 0
            push!(arcs, (node, finish, -balance))
        end
    end
    return (; arcs, start, finish, demand)
end


function _find_cardinality_cut_refutation(plan, max_relation_work, check_time)
    step! = _integer_proof_stepper(max_relation_work, check_time)
    for (index, constraint) in pairs(plan.constraints)
        network = _closed_cardinality_network(constraint, plan.domains, step!)
        isnothing(network) && continue
        vertices = _integer_flow_residual_cut(network, step!)
        isnothing(vertices) && continue
        capacity = _integer_flow_cut_capacity(network.arcs, Set(vertices), step!)
        return CardinalityCutRefutation(index, vertices, capacity, network.demand)
    end
    return nothing
end

"""
    verify_cardinality_infeasibility(instance, proof; max_variables=10000,
        max_relation_work=100000, time_limit_sec=1.0)

Verify a cut for a required closed scalar integer `cardinality` with
distinct variables and values and constant occurrence bounds. Reconstruct the
network from the source domains and check that the cut capacity is below the
flow demand, without recomputing a flow.
"""
function verify_cardinality_infeasibility(instance::Instance, proof::CardinalityCutRefutation; kwargs...)
    return _verify_integer_capacity_cut(instance, proof, _closed_cardinality_network; kwargs...)
end

@testitem "XCSP3 closed cardinality cuts certify incompatible occurrence bounds" tags=[:cardinality_cut_proof] begin
    import XCSP3: IntegerVariable

    wide = big(typemax(Int)) + 15
    xml = """
        <instance type="CSP">
          <variables>
            <var id="a">0</var><var id="b">0</var><var id="c">0..$wide</var>
            <var id="unused">-infinity..+infinity</var>
          </variables>
          <constraints>
            <cardinality><list>a b c</list><values closed="true">0 1</values><occurs>0..1 0..2</occurs></cardinality>
          </constraints>
        </instance>
        """
    source = parse_instance(xml)
    variables = [IntegerVariable("a", [0]), IntegerVariable("b", [0]),
        IntegerVariable("c", [(0, wide)])]
    arguments = (list = parse_expression.(["a", "b", "c"]), values = [0, 1],
        occurs = [(0, 1), (0, 2)], closed = true)
    constraint = CoreConstraint(nothing, :cardinality, arguments)
    @test validate_core_constraint(constraint)
    @test_throws ArgumentError validate_core_constraint(
        CoreConstraint(nothing, :cardinality, merge(arguments, (; list = parse_expression.(["a"])))))
    authored = Instance(; type = "CSP", variables, constraints = [constraint])
    generated = parse_instance(write_instance(authored))
    @test only(generated.constraints) == constraint
    @test !verify_integer_assignment(generated, Dict("a" => 0, "b" => 0, "c" => 1))
    for model in (source, parse_instance_json(write_instance_json(source)),
            parse_instance(write_instance(source; preserve_structure=false)), generated)
        result = solve_integer(model; max_assignments=0, max_bound_pairs=0, time_limit_sec=60)
        @test result.infeasibility_proven && result.visited == 0
        proof = result.cardinality_certificate
        @test proof.capacity == 2 && proof.demand == 3
        @test verify_cardinality_infeasibility(model, proof; time_limit_sec=60)
        @test !verify_cardinality_infeasibility(model,
            CardinalityCutRefutation(1, proof.vertices, proof.capacity + 1, proof.demand); time_limit_sec=60)
        @test !verify_cardinality_infeasibility(model,
            CardinalityCutRefutation(1, [0], proof.capacity, proof.demand); time_limit_sec=60)
        @test !verify_cardinality_infeasibility(model,
            CardinalityCutRefutation(1, vcat(proof.vertices, proof.vertices), proof.capacity, proof.demand);
            time_limit_sec=60)
        @test !verify_cardinality_infeasibility(model, proof; max_relation_work=0, time_limit_sec=60)
        @test !verify_cardinality_infeasibility(model, proof; time_limit_sec=0)
    end
    proof = solve_integer(source; time_limit_sec=60).cardinality_certificate
    repaired = parse_instance(replace(xml, "id=\"b\">0" => "id=\"b\">1"))
    @test verify_integer_assignment(repaired, Dict("a" => 0, "b" => 1, "c" => 1))
    @test !verify_cardinality_infeasibility(repaired, proof; time_limit_sec=60)
    open = parse_instance(replace(xml, "closed=\"true\"" => "closed=\"false\""))
    @test !verify_cardinality_infeasibility(open, proof; time_limit_sec=60)
    finite = parse_instance(replace(xml, "-infinity..+infinity" => "0..1"))
    @test !solve_integer(finite; max_assignments=0, check_count_supports=false, time_limit_sec=60).infeasibility_proven

    demand = parse_instance("""
        <instance type="CSP">
          <variables><var id="a">0..1</var><var id="b">0..1</var><var id="c">2</var><var id="d">2</var></variables>
          <constraints>
            <cardinality><list>a b c d</list><values closed="true">0 1 2</values><occurs>2 2 0..4</occurs></cardinality>
          </constraints>
        </instance>
        """)
    deficient = solve_integer(demand; max_assignments=0, time_limit_sec=60)
    @test deficient.infeasibility_proven && deficient.cardinality_certificate.capacity == 2
    @test verify_cardinality_infeasibility(demand, deficient.cardinality_certificate; time_limit_sec=60)
end
