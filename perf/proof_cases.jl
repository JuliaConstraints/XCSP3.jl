module ProofWorkloads

using XCSP3

const operations = (:verify_certificate,)

# Keep the domains small enough to independently check every assignment.
# Proof generation belongs to setup. Only the public verifier is measured.
function proof_cases()
    cases = NamedTuple[]
    function add(family, variant, field, proof_type, verifier, domains, body)
        vars = join("<var id=\"$name\">$(join(values, ' '))</var>"
            for (name, values) in pairs(domains))
        xml = """<instance format="XCSP3" type="CSP"><variables>$vars</variables><constraints>$body</constraints></instance>"""
        push!(cases, (; family, variant, field, proof_type, verifier, domains, xml))
    end

    add(:all_equal, :domain_intersection_refutation, :all_equal_certificate,
        AllEqualDomainRefutation, verify_all_equal_infeasibility,
        (a = 0:1, b = [0, 2], c = 1:2), "<allEqual>a b c</allEqual>")
    add(:all_different, :hall_refutation, :hall_certificate,
        AllDifferentHallProof, verify_all_different_infeasibility,
        (a = 0:1, b = 0:1, c = 0:1), "<allDifferent>a b c</allDifferent>")
    add(:sum, :affine_congruence_refutation, :congruence_certificate,
        AffineCongruenceProof, verify_sum_infeasibility,
        (x = 0:2, y = 0:2),
        "<sum><list>x y</list><coeffs>2 4</coeffs><condition>(eq,3)</condition></sum>")
    add(:count, :occurrence_refutation, :count_certificate,
        CountSupportRefutation, verify_count_infeasibility,
        (x = 0:1, y = 0:1),
        "<count><list>x x y y</list><values>0</values><condition>(eq,1)</condition></count>")
    add(:cardinality, :closed_cut_refutation, :cardinality_certificate,
        CardinalityCutRefutation, verify_cardinality_infeasibility,
        (a = [0], b = [0], c = 0:1),
        """<cardinality><list>a b c</list><values closed="true">0 1</values><occurs>0..1 0..2</occurs></cardinality>""")

    add(:no_overlap, :inseparable_pair_refutation, :no_overlap_certificate,
        NoOverlapPairRefutation, verify_no_overlap_infeasibility,
        (x = 0:2, y = 0:1, z = 0:1),
        "<noOverlap><origins>(x,y)(x,z)</origins><lengths>(2,2)(2,2)</lengths></noOverlap>")
    add(:no_overlap, :overloaded_window_refutation, :no_overlap_certificate,
        NoOverlapWindowRefutation, verify_no_overlap_infeasibility,
        (a = 0:2, b = 0:2, c = 0:2),
        "<noOverlap><origins>a b c</origins><lengths>2 2 2</lengths></noOverlap>")
    add(:cumulative, :mandatory_overload_refutation, :cumulative_certificate,
        CumulativeLoadRefutation, verify_cumulative_infeasibility,
        (a = 0:1, b = 0:1),
        "<cumulative><origins>a b</origins><lengths>2 2</lengths><heights>3 3</heights><condition>(le,5)</condition></cumulative>")
    add(:element, :support_refutation, :element_certificate,
        ElementSupportRefutation, verify_element_infeasibility,
        (i = [-1, 1],),
        """<element><list startIndex="-2">9 0 8</list><index>i</index><condition>(eq,i)</condition></element>""")
    add(:channel, :reciprocal_support_refutation, :channel_certificate,
        ChannelSupportRefutation, verify_channel_infeasibility,
        (a = [1], b = [0]), "<channel>a a b</channel>")
    add(:precedence, :covered_prefix_refutation, :precedence_certificate,
        CoveredPrecedenceRefutation, verify_precedence_infeasibility,
        (a = 0:1, b = [2], c = [3], d = [0, 2]),
        """<precedence><list>a b c d</list><values covered="true">0 3 1</values></precedence>""")
    add(:knapsack, :fractional_bound_refutation, :knapsack_certificate,
        KnapsackProfitRefutation, verify_knapsack_infeasibility,
        (a = 0:1, b = 0:2, target = 7:8),
        "<knapsack><list>a b</list><weights>3 4</weights><condition>(le,4)</condition><profits>5 6</profits><condition>(ge,target)</condition></knapsack>")

    add(:extension, :support_refutation, :table_certificate,
        TableSupportRefutation, verify_table_infeasibility,
        (x = 0:2, y = 7:9),
        "<extension><list>x y x</list><supports>(*,5,*)(0,*,1)({0,2},*,{1,3})(*,{},*)</supports></extension>")
    add(:regular, :domain_cut_refutation, :language_certificate,
        LanguageCutProof, verify_language_infeasibility,
        (x = 0:3, y = [0, 3]),
        "<regular><list>x y</list><transitions>(root,0,middle)(middle,1,accepting)(middle,3,dead)</transitions><start>root</start><final>accepting</final></regular>")
    add(:mdd, :domain_cut_refutation, :language_certificate,
        LanguageCutProof, verify_language_infeasibility,
        (x = 0:3, y = [0, 3]),
        "<mdd><list>x y</list><transitions>(root,0,left)(root,3,right)(left,1,accepting)(right,2,accepting)</transitions></mdd>")
    add(:circuit, :forced_cycle_refutation, :circuit_certificate,
        CircuitRefutation, verify_circuit_infeasibility,
        (a = [1], b = [0], c = 0:1, n = 2:3),
        """<circuit><list startIndex="0">a b c</list><size>n</size></circuit>""")
    return cases
end

function prepare(case)
    instance = parse_instance(case.xml)
    result = solve_integer(instance; max_assignments=0, time_limit_sec=60)
    proof = getproperty(result, case.field)
    result.infeasibility_proven && result.visited == 0 && proof isa case.proof_type ||
        error("Missing $(case.proof_type) for $(case.family)/$(case.variant)")
    return (; instance, proof, case.verifier)
end

verify_certificate(ctx) = ctx.verifier(ctx.instance, ctx.proof; time_limit_sec=60)

function make_case(params)
    family, variant = Symbol(params["family"]), Symbol(params["variant"])
    op = Symbol(get(params, "operation", "verify_certificate"))
    op in operations || throw(ArgumentError("Unknown operation $op"))
    case = only(c for c in proof_cases() if c.family == family && c.variant == variant)
    return (; prepare = () -> prepare(case), operation = verify_certificate,
        verify = (ctx, result) -> result === true)
end

end
