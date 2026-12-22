"""Upper covers of the achievable probability vectors in source traversal postorder."""
struct StochasticInfeasibilityProof
    project_unused::Bool
    frontiers::Vector{Vector{Vector{_RealNumber}}}
end

struct _StochasticProofFrame
    cursor::_QuantifiedCursor
    bounds::Vector{_StochasticCandidate{Nothing}}
end

function _stochastic_proof_frame(stage, dimensions)
    bounds = _StochasticCandidate{Nothing}[]
    stage.random && push!(bounds, _StochasticCandidate(nothing, zeros(_RealNumber, dimensions)))
    return _StochasticProofFrame(_QuantifiedCursor(stage), bounds)
end

function _check_stochastic_frontier(plan, proof, visit!)
    dimensions = length(plan.thresholds)
    stages = plan.stages
    assignment = Dict{String,DomainInteger}()
    frames = [_stochastic_proof_frame(first(stages), dimensions)]
    completed = 0
    children = nothing
    while !isempty(frames)
        level = length(frames)
        stage, frame = stages[level], frames[level]
        if isnothing(children)
            if !_advance_quantified!(frame.cursor, stage, plan.search_choices, assignment)
                visit!()
                completed += 1
                completed <= length(proof.frontiers) || return false
                children = proof.frontiers[completed]
                for upper in children
                    visit!()
                    length(upper) == dimensions && all(p -> 0 <= p <= 1, upper) || return false
                end
                for candidate in frame.bounds
                    covered = false
                    for upper in children
                        visit!()
                        if all(upper .>= candidate.values)
                            covered = true
                            break
                        end
                    end
                    covered || return false
                end
                _clear_quantified!(assignment, stage)
                pop!(frames)
                continue
            end
            visit!()
            if level < length(stages)
                push!(frames, _stochastic_proof_frame(stages[level + 1], dimensions))
                continue
            end
            leaf = _stochastic_leaf(plan, assignment, _stochastic_node_type(plan))
            children = [leaf.values[1:dimensions]]
        end
        if stage.random
            mass = _stochastic_mass(plan, stage, frame.cursor)
            next = _StochasticCandidate{Nothing}[]
            for previous in frame.bounds, upper in children
                _stochastic_insert!(next, nothing, previous.values + mass * upper, visit!)
            end
            empty!(frame.bounds)
            append!(frame.bounds, next)
        else
            for upper in children
                _stochastic_insert!(frame.bounds, nothing, upper, visit!)
            end
        end
        children = nothing
    end
    return completed == length(proof.frontiers) && !any(p -> _stochastic_feasible(plan, p), children)
end

"""
    verify_stochastic_infeasibility(instance, proof; max_variables=10000,
        max_nodes=100000, time_limit_sec=1.0)

Check a probability upper cover at every history of a finite SCSP or SCOP.
The checker follows all source decisions and positive-probability observations,
checks each leaf event and each rational weighted combination, and confirms
that every root vector misses at least one chance threshold.
"""
function verify_stochastic_infeasibility(instance::Instance, proof::StochasticInfeasibilityProof;
    max_variables::Integer = 10000, max_nodes::Integer = 100000, time_limit_sec::Real = 1.0)
    started = time_ns()
    _, visit! = _quantified_visit_counter(started, max_nodes, time_limit_sec)
    plan = _prepare_stochastic(instance, max_variables; project_unused=proof.project_unused)
    try
        return _check_stochastic_frontier(plan, proof, visit!)
    catch failure
        failure isa _QuantifiedSearchLimit || rethrow()
        return false
    end
end

@testitem "XCSP3 stochastic infeasibility certificates verify rational probability frontiers" tags=[:stochastic_proof] begin
    xml = """
        <instance format="XCSP3" type="SCSP">
          <variables>
            <var id="x">0..1</var><var id="spare">0..999</var>
            <var id="r" type="stochastic">0:2/3 1:1/3 2:0</var>
          </variables>
          <constraints threshold="1"><intension>eq(x,r)</intension></constraints>
          <stages><decision>x spare</decision><stochastic>r</stochastic></stages>
        </instance>
        """
    source = parse_instance(xml)
    witness = solve_stochastic(source; certify_infeasibility=true, max_nodes=64, time_limit_sec=60)
    @test witness.infeasibility_proven && isnothing(witness.policy)
    proof = witness.proof
    @test proof.project_unused
    @test only(last(proof.frontiers)) == [2//3]
    for model in (source, parse_instance_json(write_instance_json(source)),
            parse_instance(write_instance(source; preserve_structure=false)))
        @test verify_stochastic_infeasibility(model, proof; time_limit_sec=60)
        @test !verify_stochastic_infeasibility(model, proof; max_nodes=1, time_limit_sec=60)
        omitted = deepcopy(proof)
        deleteat!(omitted.frontiers, 1)
        @test !verify_stochastic_infeasibility(model, omitted; time_limit_sec=60)
        understated = deepcopy(proof)
        only(last(understated.frontiers))[1] = 1//3
        @test !verify_stochastic_infeasibility(model, understated; time_limit_sec=60)
    end
    relaxed = parse_instance(replace(xml, "threshold=\"1\"" => "threshold=\"2/3\""))
    @test !verify_stochastic_infeasibility(relaxed, proof; time_limit_sec=60)
    @test isnothing(solve_stochastic(relaxed; certify_infeasibility=true, time_limit_sec=60).proof)
    adaptive = parse_instance(replace(xml, "<decision>x spare</decision><stochastic>r</stochastic>" =>
        "<stochastic>r</stochastic><decision>x spare</decision>"))
    @test !verify_stochastic_infeasibility(adaptive, proof; time_limit_sec=60)

    tradeoff = replace(xml,
        "<constraints threshold=\"1\"><intension>eq(x,r)</intension></constraints>" => """
        <constraints>
          <intension threshold="1">eq(x,0)</intension>
          <intension threshold="1">eq(x,1)</intension>
        </constraints>
        """)
    for model in (parse_instance(tradeoff),
            parse_instance(replace(tradeoff, "SCSP" => "SCOP",
                "</constraints>" => "</constraints><objectives><maximize>x</maximize></objectives>")))
        result = solve_stochastic(model; certify_infeasibility=true, time_limit_sec=60)
        @test result.infeasibility_proven
        @test Set(Tuple.(last(result.proof.frontiers))) == Set([(1, 0), (0, 1)])
        @test verify_stochastic_infeasibility(model, result.proof; time_limit_sec=60)
        erased = deepcopy(result.proof)
        pop!(last(erased.frontiers))
        @test !verify_stochastic_infeasibility(model, erased; time_limit_sec=60)
    end
end
