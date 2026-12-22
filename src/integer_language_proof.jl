"""Layer cuts of an integer regular automaton or MDD with no accepting path."""
struct LanguageCutProof
    constraint::Int
    layers::Vector{Vector{String}}
end

function _language_proof_constraint(constraint, domains)
    constraint = _integer_required_body(constraint, domains)
    constraint isa CoreConstraint && constraint.semantic in (:regular, :mdd) || return nothing
    return constraint.arguments.prepared
end

function _language_proof_index(language, step!)
    outgoing = Dict{String,Vector{Tuple{DomainInteger,String}}}()
    states = Set([language.start])
    for ((source, label), targets) in language.outgoing
        step!()
        edges = get!(Vector{Tuple{DomainInteger,String}}, outgoing, source)
        push!(states, source)
        for target in targets
            step!()
            push!(edges, (label, target))
            push!(states, target)
        end
    end
    return outgoing, states
end

function _visit_language_proof_edges(visit!, outgoing, current, domain, step!)
    for state in current
        step!()
        edges = get(outgoing, state, nothing)
        isnothing(edges) && continue
        for (label, target) in edges
            step!()
            if _integer_proof_interval_possible(label, label, domain, step!)
                visit!(target) || return false
            end
        end
    end
    return true
end

function _find_language_refutation(plan, max_relation_work, check_time)
    step! = _integer_proof_stepper(max_relation_work, check_time)
    for (index, constraint) in pairs(plan.constraints)
        language = _language_proof_constraint(constraint, plan.domains)
        isnothing(language) && continue
        outgoing, _ = _language_proof_index(language, step!)
        layers = [[language.start]]
        current = Set(first(layers))
        for name in language.variables
            step!()
            next = Set{String}()
            _visit_language_proof_edges(outgoing, current, plan.domains[name], step!) do target
                push!(next, target)
                return true
            end
            push!(layers, sort!(collect(next)))
            current = next
        end
        isdisjoint(current, language.accepting) && return LanguageCutProof(index, layers)
    end
    return nothing
end

"""
    verify_language_infeasibility(instance, proof; max_variables=10000,
        max_relation_work=100000, time_limit_sec=1.0)

Check a required integer `regular` or `mdd` cut against the source
transitions and declared domains. The first layer contains the start state,
each layer covers every enabled successor of the preceding layer, and the
last layer excludes accepting states. A cut remains valid for repeated source
variables because every feasible word must respect each position's domain.
"""
function verify_language_infeasibility(instance::Instance, proof::LanguageCutProof;
    max_variables::Integer = 10000, max_relation_work::Integer = 100000, time_limit_sec::Real = 1.0,
    max_grammar_work::Integer = _DEFAULT_GRAMMAR_WORK)
    started = time_ns()
    _validate_valued_search_limits(max_relation_work, time_limit_sec)
    plan = _prepare_integer_search(instance, max_variables; max_grammar_work,
        domain_type = _integer_witness_domain_type(instance))
    1 <= proof.constraint <= length(plan.constraints) || return false
    language = _language_proof_constraint(plan.constraints[proof.constraint], plan.domains)
    isnothing(language) && return false
    length(proof.layers) == length(language.variables) + 1 &&
        length(first(proof.layers)) == 1 && only(first(proof.layers)) == language.start || return false
    check_time = _integer_bound_deadline(started, time_limit_sec)
    step! = _integer_proof_stepper(max_relation_work, check_time)
    try
        outgoing, states = _language_proof_index(language, step!)
        # The previous layer has already been checked for duplicates.
        next = Set{String}()
        for (position, name) in pairs(language.variables)
            step!()
            empty!(next)
            for state in proof.layers[position + 1]
                step!()
                state in states && !(state in next) || return false
                push!(next, state)
            end
            _visit_language_proof_edges(in(next), outgoing, proof.layers[position], plan.domains[name], step!) || return false
        end
        check_time()
        return isdisjoint(last(proof.layers), language.accepting)
    catch error
        error isa _IntegerBoundLimit || rethrow()
        return false
    end
end

@testitem "XCSP3 language cuts verify unreachable accepting states against declared domains" tags=[:language_proof] begin
    import XCSP3: IntegerVariable

    wide = big(typemax(Int)) + 15
    fixture(body) = """
        <instance type="CSP">
          <variables><var id="x">0..$wide</var><var id="y">0 $wide</var></variables>
          <constraints>$body</constraints>
        </instance>
        """
    automaton = """
        <regular><list>x y</list>
          <transitions>(root,0,middle)(middle,1,accepting)(middle,$wide,dead)</transitions>
          <start>root</start><final>accepting</final></regular>
        """
    mdd = """
        <mdd><list>x y</list>
          <transitions>(root,0,left)(root,$wide,right)(left,1,accepting)(right,2,accepting)</transitions>
        </mdd>
        """
    regular_constraint = CoreConstraint(nothing, :regular,
        (list = ["x", "y"], transitions = [("root", 0, "middle"),
            ("middle", 1, "accepting"), ("middle", wide, "dead")],
            start = "root", final = ["accepting"]))
    mdd_constraint = CoreConstraint(nothing, :mdd,
        (list = ["x", "y"], transitions = [("root", 0, "left"), ("root", wide, "right"),
            ("left", 1, "accepting"), ("right", 2, "accepting")],
            root = "root", terminal = "accepting"))
    variables = [IntegerVariable("x", [(0, wide)]), IntegerVariable("y", [0, wide])]
    for (body, constraint, expected) in (
            (automaton, regular_constraint, [["root"], ["middle"], ["dead"]]),
            (mdd, mdd_constraint, [["root"], ["left", "right"], String[]]))
        xml = fixture(body)
        source = parse_instance(xml)
        @test validate_core_constraint(constraint)
        @test_throws ArgumentError validate_core_constraint(CoreConstraint(nothing,
            constraint.semantic, merge(constraint.arguments, (; transitions = []))))
        authored = Instance(; type = "CSP", variables, constraints = [constraint])
        generated = parse_instance(write_instance(authored))
        @test only(generated.constraints) == constraint
        @test !verify_integer_assignment(generated, Dict("x" => 0, "y" => wide))
        for model in (source, parse_instance_json(write_instance_json(source)),
                parse_instance(write_instance(source; preserve_structure=false)), generated)
            result = solve_integer(model; max_assignments=0, time_limit_sec=60)
            @test result.infeasibility_proven && result.visited == 0
            @test result.language_certificate.layers == expected
            for layer in (1, 2)
                duplicate = deepcopy(expected)
                push!(duplicate[layer], first(duplicate[layer]))
                @test !verify_language_infeasibility(model, LanguageCutProof(1, duplicate); time_limit_sec=60)
            end
            @test verify_language_infeasibility(model, result.language_certificate; time_limit_sec=60)
            @test !verify_language_infeasibility(model, LanguageCutProof(1, expected[1:2]); time_limit_sec=60)
            forged = deepcopy(result.language_certificate)
            empty!(forged.layers[2])
            @test !verify_language_infeasibility(model, forged; time_limit_sec=60)
            forged = deepcopy(result.language_certificate)
            push!(last(forged.layers), "accepting")
            @test !verify_language_infeasibility(model, forged; time_limit_sec=60)
            @test !verify_language_infeasibility(model, result.language_certificate; max_relation_work=0, time_limit_sec=60)
            @test !verify_language_infeasibility(model, result.language_certificate; time_limit_sec=0)
            @test !solve_integer(model; max_assignments=0, check_language_paths=false, time_limit_sec=60).infeasibility_proven
        end
        supported = parse_instance(replace(xml, "0 $wide" => "0 1 $wide"))
        @test verify_integer_assignment(supported, Dict("x" => 0, "y" => 1))
        @test !verify_language_infeasibility(supported, LanguageCutProof(1, expected); time_limit_sec=60)
    end
    repeated = parse_instance(replace(fixture(automaton), "<list>x y</list>" => "<list>x x</list>"))
    @test !solve_integer(repeated; max_assignments=0, time_limit_sec=60).infeasibility_proven
    reified = parse_instance(replace(fixture(automaton), "</variables>" => "<var id=\"flag\">0..1</var></variables>",
        "<regular>" => "<regular reifiedBy=\"flag\">"))
    @test !verify_language_infeasibility(reified, LanguageCutProof(1, [["root"], ["middle"], ["dead"]]);
        time_limit_sec=60)
end
