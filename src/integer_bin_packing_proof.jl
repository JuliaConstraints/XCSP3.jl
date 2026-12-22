"""A cut whose capacity cannot carry the total size of an indexed binPacking."""
struct BinPackingCutRefutation
    constraint::Int
    vertices::Vector{Int}
    capacity::BigInt
    demand::BigInt
end

function _bin_packing_capacity_network(constraint, domains, step!)
    constraint = _integer_required_body(constraint, domains)
    constraint isa CoreConstraint && constraint.semantic === :bin_packing || return nothing
    args = constraint.arguments
    args.mode === :condition && return nothing
    demand = big(0)
    for size in args.sizes
        step!()
        size >= 0 || return nothing
        demand += size
    end
    iszero(demand) && return nothing
    bins = BigInt[]
    capacities = BigInt[]
    for (index, condition) in pairs(args.conditions)
        step!()
        push!(bins, big(args.start_index) + index - 1)
        upper = something(_integer_resource_upper(condition, domains), demand)
        push!(capacities, clamp(upper, big(0), demand))
    end
    n = length(args.list)
    start, finish = 1, n + length(bins) + 2
    arcs = Tuple{Int,Int,BigInt}[]
    for (index, (name, value)) in enumerate(zip(args.list, args.sizes))
        step!()
        iszero(value) && continue
        size = big(value)
        item = index + 1
        push!(arcs, (start, item, size))
        for (position, bin) in pairs(bins)
            step!()
            # Every occupied bin must carry the item's entire size.
            size <= capacities[position] || continue
            _integer_proof_interval_possible(bin, bin, domains[name], step!) || continue
            push!(arcs, (item, n + position + 1, size))
        end
    end
    for (index, capacity) in pairs(capacities)
        step!()
        push!(arcs, (n + index + 1, finish, capacity))
    end
    return (; arcs, start, finish, demand)
end

function _find_bin_packing_cut_refutation(plan, max_relation_work, check_time)
    step! = _integer_proof_stepper(max_relation_work, check_time)
    for (index, constraint) in pairs(plan.constraints)
        network = _bin_packing_capacity_network(constraint, plan.domains, step!)
        isnothing(network) && continue
        vertices = _integer_flow_residual_cut(network, step!)
        isnothing(vertices) && continue
        capacity = _integer_flow_cut_capacity(network.arcs, Set(vertices), step!)
        return BinPackingCutRefutation(index, vertices, capacity, network.demand)
    end
    return nothing
end

"""
    verify_bin_packing_infeasibility(instance, proof; max_variables=10000,
        max_relation_work=100000, time_limit_sec=1.0)

Verify a cut for a required indexed integer `binPacking` with nonnegative
item sizes. Derive each bin's upper capacity from its condition and source
domains. The cut proves that even a divisible relaxation of the admissible
item loads cannot fit.
"""
function verify_bin_packing_infeasibility(instance::Instance, proof::BinPackingCutRefutation; kwargs...)
    return _verify_integer_capacity_cut(instance, proof, _bin_packing_capacity_network; kwargs...)
end

@testitem "XCSP3 indexed binPacking cuts verify shortages in reachable bins" tags=[:bin_packing_proof] begin
    wide = big(typemax(Int)) + 15
    xml = """
        <instance type="CSP">
          <variables>
            <var id="a">$wide</var><var id="b">$wide</var><var id="c">$(wide+1)</var>
            <var id="cap">3..5</var><var id="unused">-infinity..+infinity</var>
          </variables>
          <constraints>
            <binPacking><list>a b c</list><sizes>3 3 1</sizes>
              <conditions startIndex="$wide">(le,cap)(lt,101)</conditions></binPacking>
          </constraints>
        </instance>
        """
    reference = parse_instance(xml)
    conditions = [(operator=:le, target="cap"), (operator=:lt, target=101)]
    rule = CoreConstraint(nothing, :bin_packing,
        (; list=["a", "b", "c"], sizes=[3, 3, 1], mode=:conditions, conditions, start_index=wide))
    @test validate_core_constraint(rule)
    source = Instance(; type="CSP", reference.variables, constraints=[rule])
    @test write_instance(source; preserve_structure=false) == write_instance(reference; preserve_structure=false)
    for model in (source, parse_instance_json(write_instance_json(source)),
            parse_instance(write_instance(source; preserve_structure=false)))
        result = solve_integer(model; max_assignments=0, max_bound_pairs=0, time_limit_sec=60)
        @test result.infeasibility_proven && result.visited == 0
        proof = result.bin_packing_certificate
        @test proof.capacity == 6 && proof.demand == 7
        @test verify_bin_packing_infeasibility(model, proof; time_limit_sec=60)
        @test !verify_integer_assignment(model, Dict("a"=>wide, "b"=>wide, "c"=>wide+1, "cap"=>5))
        @test !verify_bin_packing_infeasibility(model,
            BinPackingCutRefutation(1, proof.vertices, proof.capacity - 1, proof.demand); time_limit_sec=60)
        @test !verify_bin_packing_infeasibility(model,
            BinPackingCutRefutation(1, Int[], proof.capacity, proof.demand); time_limit_sec=60)
        @test !verify_bin_packing_infeasibility(model, proof; max_relation_work=0, time_limit_sec=60)
        @test !verify_bin_packing_infeasibility(model, proof; time_limit_sec=0)
    end
    proof = solve_integer(source; time_limit_sec=60).bin_packing_certificate
    repaired = parse_instance(replace(xml, "3..5" => "3..6"))
    @test verify_integer_assignment(repaired, Dict("a" => wide, "b" => wide, "c" => wide+1, "cap" => 6))
    @test !verify_bin_packing_infeasibility(repaired, proof; time_limit_sec=60)
    signed = parse_instance(replace(xml, "<sizes>3 3 1</sizes>" => "<sizes>6 -1 1</sizes>"))
    @test verify_integer_assignment(signed, Dict("a" => wide, "b" => wide, "c" => wide+1, "cap" => 5))
    @test !verify_bin_packing_infeasibility(signed, proof; time_limit_sec=60)

    oversized = parse_instance("""
        <instance type="CSP"><variables><var id="a">0..1</var><var id="b">0..1</var></variables>
          <constraints><binPacking><list>a b</list><sizes>6 1</sizes><limits>4 4</limits></binPacking>
          </constraints></instance>
        """)
    large_item = solve_integer(oversized; max_assignments=0, time_limit_sec=60)
    @test large_item.infeasibility_proven && large_item.bin_packing_certificate.capacity == 1
    @test verify_bin_packing_infeasibility(oversized, large_item.bin_packing_certificate; time_limit_sec=60)
    @test !solve_integer(oversized; max_assignments=0,
        check_bin_packing_capacity=false, time_limit_sec=60).infeasibility_proven

    loads = parse_instance("""
        <instance type="CSP"><variables><var id="a">0</var><var id="b">0</var></variables>
          <constraints><binPacking><list>a b</list><sizes>$wide $wide</sizes><loads>$(2wide-1) 0</loads></binPacking>
          </constraints></instance>
        """)
    exact = solve_integer(loads; max_assignments=0, time_limit_sec=60)
    @test exact.infeasibility_proven && exact.bin_packing_certificate.capacity == 2wide - 1
    @test verify_bin_packing_infeasibility(loads, exact.bin_packing_certificate; time_limit_sec=60)
end
