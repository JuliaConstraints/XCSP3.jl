"""A negative cycle of integer difference bounds derived from source rows and domains."""
struct IntegerDifferenceProof
    cycle::Vector{Int}
end

function _integer_difference_edge(row)
    if isempty(row.terms)
        row.upper < 0 || (iszero(row.upper) && row.strict) || return nothing
        from = to = 1
        magnitude = one(_RealNumber)
    elseif length(row.terms) == 1
        index, coefficient = first(row.terms)
        from, to = coefficient > 0 ? (1, index + 1) : (index + 1, 1)
        magnitude = abs(coefficient)
    elseif length(row.terms) == 2
        term, rest = iterate(row.terms)
        other, _ = iterate(row.terms, rest)
        i, a = term
        j, b = other
        a == -b || return nothing
        from, to = a > 0 ? (j + 1, i + 1) : (i + 1, j + 1)
        magnitude = abs(a)
    else
        return nothing
    end
    quotient = row.upper / magnitude
    bound = row.strict ? ceil(BigInt, quotient) - 1 : floor(BigInt, quotient)
    return _TemporalEdge(from, to, bound, false)
end

function _integer_difference_graph(plan, step!)
    required = (_integer_required_body(constraint, plan.domains) for constraint in plan.constraints)
    rows = _integer_bound_rows(required, plan.names, step!)
    edges = _TemporalEdge[]
    coordinates = Set{Int}()
    for row in rows
        step!()
        edge = _integer_difference_edge(row)
        isnothing(edge) && continue
        push!(edges, edge)
        push!(coordinates, edge.from, edge.to)
    end
    for index in sort!(collect(coordinates))
        index == 1 && continue
        step!()
        lower, upper = _integer_hull(plan.domains[plan.names[index - 1]])
        if !isnothing(lower)
            push!(edges, _TemporalEdge(index, 1, -big(lower), false))
            push!(coordinates, 1)
        end
        if !isnothing(upper)
            push!(edges, _TemporalEdge(1, index, big(upper), false))
            push!(coordinates, 1)
        end
    end
    dense = Dict(index => rank for (rank, index) in enumerate(sort!(collect(coordinates))))
    for (index, edge) in pairs(edges)
        step!()
        edges[index] = _TemporalEdge(dense[edge.from], dense[edge.to], edge.bound, false)
    end
    return edges, length(dense)
end

function _find_integer_difference_refutation(plan, max_relation_work, check_time)
    step! = _integer_proof_stepper(max_relation_work, check_time)
    edges, coordinates = _integer_difference_graph(plan, step!)
    isempty(edges) && return nothing
    result = _temporal_potentials(edges, coordinates, check_time, step!)
    return hasproperty(result, :cycle) ? IntegerDifferenceProof(result.cycle) : nothing
end

"""
    verify_integer_difference_infeasibility(instance, proof; max_variables=10000,
        max_relation_work=100000, time_limit_sec=1.0)

Reconstruct integer difference bounds from the required source
rows and declared domain endpoints. Round strict and fractional bounds inward
for integer differences. Check the certified cycle's connectivity and
negative total weight without inferring finite search domains.
"""
function verify_integer_difference_infeasibility(instance::Instance, proof::IntegerDifferenceProof;
    max_variables::Integer = 10000, max_relation_work::Integer = 100000, time_limit_sec::Real = 1.0,
    max_grammar_work::Integer = _DEFAULT_GRAMMAR_WORK)
    started = time_ns()
    _validate_valued_search_limits(max_relation_work, time_limit_sec)
    plan = _prepare_integer_search(instance, max_variables; max_grammar_work,
        domain_type = _integer_witness_domain_type(instance))
    check_time = _integer_bound_deadline(started, time_limit_sec)
    step! = _integer_proof_stepper(max_relation_work, check_time)
    try
        edges, _ = _integer_difference_graph(plan, step!)
        verified = _verify_temporal_cycle(edges, proof.cycle, step!)
        check_time()
        return verified
    catch error
        error isa _IntegerBoundLimit || rethrow()
        return false
    end
end

@testitem "XCSP3 integer difference certificates verify exact rounded cycles" tags=[:integer_difference_proof] begin
    wide = big(typemax(Int)) + 15
    xml = """
        <instance type="CSP"><variables>
          <var id="x">-infinity..+infinity</var><var id="y">-infinity..+infinity</var>
          <var id="z">-infinity..+infinity</var>
        </variables><constraints>
          <intension>le(sub(x,y),$wide)</intension>
          <sum><list>y z</list><coeffs>1 -1</coeffs><condition>(le,-$wide)</condition></sum>
          <intension>lt(z,x)</intension>
        </constraints></instance>
        """
    reference = parse_instance(xml)
    relation(text) = CoreConstraint(nothing, :intension, (; expression=parse_expression(text), wrapped=false))
    constraints = [
        relation("le(sub(x,y),$wide)"),
        CoreConstraint(nothing, :sum, (; list=["y", "z"], coeffs=[1, -1], condition=(operator=:le, target=-wide))),
        relation("lt(z,x)"),
    ]
    @test all(validate_core_constraint, constraints)
    source = Instance(; type="CSP", reference.variables, constraints)
    @test write_instance(source; preserve_structure=false) == write_instance(reference; preserve_structure=false)
    for model in (source, parse_instance_json(write_instance_json(source)),
            parse_instance(write_instance(source; preserve_structure=false)))
        result = solve_integer(model; max_assignments=0, max_bound_pairs=0, time_limit_sec=60)
        @test result.infeasibility_proven && result.visited == 0
        proof = result.difference_certificate
        @test length(proof.cycle) == 3
        @test verify_integer_difference_infeasibility(model, proof; time_limit_sec=60)
        @test !verify_integer_assignment(model, Dict("x"=>0, "y"=>-wide, "z"=>0))
        @test !verify_integer_difference_infeasibility(model, IntegerDifferenceProof([0]); time_limit_sec=60)
        @test !verify_integer_difference_infeasibility(model, IntegerDifferenceProof(proof.cycle[1:2]); time_limit_sec=60)
        @test !verify_integer_difference_infeasibility(model, proof; max_relation_work=0, time_limit_sec=60)
        @test !verify_integer_difference_infeasibility(model, proof; time_limit_sec=0)
    end
    result = solve_integer(source; time_limit_sec=60)
    relaxed = parse_instance(replace(xml, "lt(z,x)" => "le(z,x)"))
    @test verify_integer_assignment(relaxed, Dict("x" => 0, "y" => -wide, "z" => 0))
    @test !verify_integer_difference_infeasibility(relaxed, result.difference_certificate; time_limit_sec=60)

    rounding = parse_instance("""
        <instance type="CSP"><variables><var id="x">0..$wide</var><var id="y">0..$wide</var></variables>
          <constraints>
            <sum><list>x y</list><coeffs>2 -2</coeffs><condition>(lt,1)</condition></sum>
            <intension>gt(x,y)</intension>
          </constraints></instance>
        """)
    rounded = solve_integer(rounding; max_assignments=0, time_limit_sec=60)
    @test rounded.infeasibility_proven && length(rounded.difference_certificate.cycle) == 2
    @test verify_integer_difference_infeasibility(rounding, rounded.difference_certificate; time_limit_sec=60)
    @test !solve_integer(rounding; max_assignments=0, check_difference_cycles=false, time_limit_sec=60).infeasibility_proven

    endpoints = parse_instance("""
        <instance type="CSP"><variables><var id="x">0..+infinity</var><var id="y">-infinity..0</var></variables>
          <constraints><intension>lt(x,y)</intension></constraints></instance>
        """)
    bounded = solve_integer(endpoints; max_assignments=0, max_bound_pairs=0, time_limit_sec=60)
    @test bounded.infeasibility_proven && length(bounded.difference_certificate.cycle) == 3
    @test verify_integer_difference_infeasibility(endpoints, bounded.difference_certificate; time_limit_sec=60)
    reified = parse_instance(replace(xml,
        "</variables>" => "<var id=\"flag\">0..1</var></variables>",
        "<intension>lt(z,x)" => "<intension reifiedBy=\"flag\">lt(z,x)"))
    @test !verify_integer_difference_infeasibility(reified, result.difference_certificate; time_limit_sec=60)
end
