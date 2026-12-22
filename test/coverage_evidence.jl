module CoverageEvidence

using Test
using TestItemRunner
using XCSP3

const Key = Tuple{Symbol,Symbol,Symbol,Symbol}
const XML_OPERATIONS = (:read_xml, :generate, :validate, :write_xml)
const OPERATIONS = (XML_OPERATIONS..., :verify_assignment)

function integer_annotation_case(test, variants; operations=(:read_xml, :expected_result))
    forms = Tuple((:annotations, variant) for variant in variants)
    return (file="src/integer_search.jl", test, forms, operations, profiles=(:finite_integer_reference,))
end

function smt_case(test, forms; profile=:z3_exact_affine_integer,
    operations=(:read_xml, :verify_assignment, :expected_result))
    return (file="src/integer_smt.jl", test, forms, operations, profiles=(profile,), requires_z3=true)
end

function real_polynomial_case(test, forms; affine=false)
    polynomial = (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)
    profiles = affine ? (:exact_rational_affine, polynomial...) : polynomial
    return (file="src/real_polynomial.jl", test, forms,
        operations=(:read_xml, :write_xml, :verify_assignment, :expected_result), profiles, requires_z3=true)
end

function certificate_case(file, test, forms; profile=:finite_integer_reference, xml_roundtrip=false,
        generated_model=false, assignment_checked=false)
    operations = xml_roundtrip ? (:read_xml, :write_xml, :expected_result) : (:read_xml, :expected_result)
    generated_model && (operations = (operations..., :generate, :validate))
    assignment_checked && (operations = (operations..., :verify_assignment))
    return (file=joinpath("src", file), test, forms, operations, profiles=(profile,))
end

# Map named tests to the assertions they actually execute. An inventory flag
# alone does not qualify an operation, and one backend does not qualify another.
const CASES = (
    (file="src/constraints/logic.jl", test="XCSP3 constructs the seven finite integer logical forms",
        forms=Tuple((family, :finite_integer_children) for family in (:and, :or, :not, :xor, :iff, :if_then, :if_then_else)),
        operations=(:generate, :validate), profiles=()),
    (file="src/temporal_search.jl", test="XCSP3 point, Allen and temporal difference networks",
        forms=((:qualitative_reasoning, :points), (:qualitative_reasoning, :allen_intervals),
            (:point, :implicit_domain), (:point, :base_relation_union), (:interval, :implicit_domain),
            (:interval, :allen_relation_union), (:dbd, :unary_interval_union), (:dbd, :binary_interval_union),
            (:tcsp, :rational_difference_network)),
        operations=(OPERATIONS..., :expected_result), profiles=(:exact_temporal_difference_graph,)),
    (file="src/rcc8_search.jl", test="RCC8 exact atomic scenarios",
        forms=((:qualitative_reasoning, :rcc8_atomic_scenario), (:region, :implicit_domain), (:rcc8, :base_relation_union)),
        operations=(OPERATIONS..., :expected_result), profiles=(:exact_rcc8_atomic,)),
    (file="src/distributed_agents.jl", test="XCSP3 distributed symbolic agents solve comparisons and mixed reification",
        forms=((:distributed_csp, :symbolic_agent_states), (:distributed_csp, :projected_agent_states)),
        operations=(OPERATIONS..., :expected_result), profiles=(:exact_finite_distributed_simulation,)),
    (file="src/distributed_agents.jl", test="XCSP3 distributed agents resolve ownership, knowledge and directed costs",
        forms=((:distributed_csp, :agents), (:distributed_csp, :integer_agent_states),
            (:distributed_csp, :directed_scope_routes)),
        operations=(OPERATIONS..., :expected_result), profiles=(:exact_finite_distributed_simulation,)),
    (file="src/distributed_agents.jl", test="XCSP3 distributed weighted search minimizes source costs and routes cost variables",
        forms=((:distributed_wcsp, :agents), (:distributed_wcsp, :finite_integer_costs),
            (:distributed_wcsp, :routed_cost_conditions), (:distributed_wcsp, :projected_agent_states)),
        operations=(OPERATIONS..., :expected_result), profiles=(:exact_finite_distributed_simulation,)),
    (file="src/distributed_agents.jl", test="XCSP3 distributed SMT preserves routes and exact costs on infinite domains",
        forms=((:distributed_csp, :unbounded_integer_agent_states), (:distributed_wcsp, :unbounded_integer_agent_states),
            (:distributed_wcsp, :projected_agent_states)),
        operations=(OPERATIONS..., :expected_result), profiles=(:z3_exact_affine_integer,), requires_z3=true),
    (file="src/quantified_optimization.jl", test="XCSP3 QCOP certifies an explicit cost predicate",
        forms=((:qcop, :explicit_cost_predicates),),
        operations=(OPERATIONS..., :expected_result), profiles=(:exact_finite_quantified_optimization,)),
    (file="src/quantified_optimization.jl", test="XCSP3 quantified optimization and rational aggregate summaries",
        forms=((:qcop, :quantifier_prefix), (:qcop, :rational_aggregates), (:qcop, :optimal_strategy)),
        operations=(OPERATIONS..., :expected_result), profiles=(:exact_finite_quantified_optimization,)),
    (file="src/quantified_optimization.jl", test="XCSP3 QCOP+ bounds the terminal existential domain of example 185",
        forms=((:qcop, :terminal_existential_constant_element_bound),),
        operations=(OPERATIONS..., :expected_result), profiles=(:exact_finite_quantified_optimization,)),
    (file="src/quantified_optimization.jl", test="XCSP3 quantified optimization projects only unused existential domains",
        forms=((:qcop, :projected_existential_domains),),
        operations=(OPERATIONS..., :expected_result), profiles=(:exact_finite_quantified_optimization,)),
    (file="src/quantified_optimization.jl", test="XCSP3 quantified optimization retains ties and respects scope",
        forms=((:qcop, :finite_nested_preferences),),
        operations=(OPERATIONS..., :expected_result), profiles=(:exact_finite_quantified_optimization,)),
    (file="src/instance_xml.jl", test="XCSP3 constructs variable and value heuristic annotations",
        forms=Tuple((:annotations, variant) for variant in (
            :integer_lexical_variable_order, :integer_domain_size_variable_order, :integer_numeric_value_order,
            :integer_static_variable_degree, :integer_domain_degree_ratio, :integer_heuristic_tie_breaks,
            :integer_last_conflict_search, :integer_weighted_degree_search, :integer_conflict_value_order,
            :integer_online_activity, :integer_online_impact, :integer_dynamic_variable_degree,
            :integer_dynamic_domain_degree_ratio, :integer_brelaz_order, :integer_seeded_random_order,
            :integer_composed_heuristic_ratios)),
        operations=(:generate, :validate), profiles=()),
    (file="src/instance_xml.jl", test="XCSP3 constructs variable and value heuristic annotations",
        forms=Tuple((:annotations, variant) for variant in (
            :integer_lexical_variable_order, :integer_domain_size_variable_order, :integer_heuristic_tie_breaks,
            :integer_last_conflict_search, :integer_weighted_degree_search, :integer_conflict_value_order,
            :integer_online_activity, :integer_online_impact, :integer_dynamic_variable_degree,
            :integer_dynamic_domain_degree_ratio, :integer_brelaz_order)),
        operations=(:write_xml,), profiles=()),
    integer_annotation_case("XCSP3 dynamic degree follows the remaining constraint scopes",
        (:integer_brelaz_order,); operations=(:read_xml, :verify_assignment, :expected_result)),
    (file="src/instance_xml.jl", test="XCSP3 constructs weighted directional consistency annotations",
        forms=((:annotations, :weighted_binary_full_directional_arc_consistency),
            (:annotations, :weighted_binary_existential_directional_arc_consistency),
            (:annotations, :weighted_binary_virtual_arc_consistency)),
        operations=(:generate, :validate, :write_xml), profiles=()),
    (file="src/instance_xml.jl", test="XCSP3 constructs integer filtering, branching and restart annotations",
        forms=Tuple((:annotations, variant) for variant in (
            :integer_named_forward_checking, :integer_default_arc_consistency, :integer_forward_checking_delay,
            :integer_bounds_domain_consistency, :integer_bounds_integer_consistency,
            :integer_affine_bounds_real_consistency, :integer_preprocessing_fc_bc_ac_sac,
            :integer_search_fc_bc_ac_sac, :integer_binary_and_multiway_branching,
            :integer_binary_projection_path_consistency, :integer_full_pairwise_consistency,
            :integer_conservative_dual_consistency, :integer_luby_restart_search, :integer_geometric_restart_search)),
        operations=(:generate, :validate, :write_xml), profiles=()),
    integer_annotation_case("XCSP3 binary branching refutes values and restores domains",
        (:integer_binary_and_multiway_branching,); operations=(:read_xml, :verify_assignment, :expected_result)),
    (file="src/solution.jl", test="XCSP3 constructs mixed ordered output metadata",
        forms=((:annotations, :ordered_integer_solution_output), (:annotations, :ordered_set_solution_output)),
        operations=(:generate,), profiles=()),
    (file="src/solution.jl", test="XCSP3 constructs mixed ordered output metadata",
        forms=((:annotations, :ordered_graph_solution_output),),
        operations=(:generate, :write_xml), profiles=()),
    (file="src/graph_search.jl", test="XCSP3 logical constraints with graph operands",
        forms=Tuple((family, :graph_and_integer_children) for family in (:and, :or, :not, :xor, :iff, :if_then, :if_then_else)),
        operations=(OPERATIONS..., :expected_result), profiles=(:finite_graph_membership,)),
    (file="src/graph_search.jl", test="XCSP3 constructs graph declarations and validates finite domains",
        forms=Tuple((:graph_variables, variant) for variant in (:directed_bounds, :undirected_bounds,
            :empty_domain, :mixed_array_domains, :domain_alias)),
        operations=(:generate, :validate), profiles=()),
    integer_annotation_case("XCSP3 lexical domain and numeric value advice orders finite search",
        (:integer_lexical_variable_order, :integer_domain_size_variable_order);
        operations=(:read_xml, :verify_assignment, :expected_result)),
    integer_annotation_case("XCSP3 lexical domain and numeric value advice orders finite search",
        (:integer_numeric_value_order,);
        operations=(:read_xml, :write_xml, :verify_assignment, :expected_result)),
    integer_annotation_case("XCSP3 static degree and exact ratios honor constraint scope and tie breaks",
        (:integer_static_variable_degree, :integer_domain_degree_ratio);
        operations=(:read_xml, :write_xml, :verify_assignment, :expected_result)),
    integer_annotation_case("XCSP3 static degree and exact ratios honor constraint scope and tie breaks",
        (:integer_heuristic_tie_breaks,); operations=(:read_xml, :verify_assignment, :expected_result)),
    integer_annotation_case("XCSP3 last-conflict advice tests failed variables before the default order",
        (:integer_last_conflict_search,); operations=(:read_xml, :verify_assignment, :expected_result)),
    integer_annotation_case("XCSP3 weighted degree learns from failed integer decisions",
        (:integer_weighted_degree_search,); operations=(:read_xml, :verify_assignment, :expected_result)),
    integer_annotation_case("XCSP3 orders integer values by conflicts with neighbors",
        (:integer_conflict_value_order,); operations=(:read_xml, :verify_assignment, :expected_result)),
    integer_annotation_case("XCSP3 forward checking filters domains and restores sibling branches",
        (:integer_named_forward_checking,); operations=(:read_xml, :verify_assignment, :expected_result)),
    integer_annotation_case("XCSP3 forward checking filters domains and restores sibling branches",
        (:integer_default_arc_consistency, :integer_forward_checking_delay);
        operations=(:read_xml, :verify_assignment, :expected_result)),
    integer_annotation_case("XCSP3 distinguishes integer bounds consistencies across domain holes",
        (:integer_bounds_domain_consistency,); operations=(:read_xml, :verify_assignment, :expected_result)),
    integer_annotation_case("XCSP3 distinguishes integer bounds consistencies across domain holes",
        (:integer_bounds_integer_consistency,);
        operations=(:read_xml, :verify_assignment, :expected_result)),
    integer_annotation_case("XCSP3 boundsR projects affine real supports onto integer endpoints",
        (:integer_affine_bounds_real_consistency,); operations=(:read_xml, :verify_assignment, :expected_result)),
    integer_annotation_case("XCSP3 exact search honors preprocessing and search consistency independently",
        (:integer_preprocessing_fc_bc_ac_sac, :integer_search_fc_bc_ac_sac);
        operations=(:read_xml, :verify_assignment, :expected_result)),
    integer_annotation_case("XCSP3 restarts retain incumbents and explored regions",
        (:integer_luby_restart_search, :integer_geometric_restart_search); operations=(:read_xml, :verify_assignment, :expected_result)),
    integer_annotation_case("XCSP3 activity and impact learn from domain reductions",
        (:integer_online_activity, :integer_online_impact); operations=(:read_xml, :verify_assignment, :expected_result)),
    integer_annotation_case("XCSP3 relational consistency detects contradictions with arc supports",
        (:integer_binary_projection_path_consistency, :integer_full_pairwise_consistency); operations=(:read_xml, :verify_assignment, :expected_result)),
    integer_annotation_case("XCSP3 conservative dual consistency removes unsupported pairs",
        (:integer_conservative_dual_consistency,);
        operations=(:read_xml, :verify_assignment, :expected_result)),
    integer_annotation_case("XCSP3 dynamic degree follows the remaining constraint scopes",
        (:integer_dynamic_variable_degree, :integer_dynamic_domain_degree_ratio); operations=(:read_xml, :verify_assignment, :expected_result)),
    integer_annotation_case("XCSP3 random advice is seeded and exhausts finite integer domains",
        (:integer_seeded_random_order,);
        operations=(:read_xml, :write_xml, :verify_assignment, :expected_result)),
    integer_annotation_case("XCSP3 composes numeric variable heuristic ratios and tie breakers",
        (:integer_composed_heuristic_ratios,);
        operations=(:read_xml, :write_xml, :verify_assignment, :expected_result)),
    (file="src/constraints/comparison.jl", test="XCSP3 lifted equality and distinctness use collection identity",
        forms=((:all_equal, :integer_tuples), (:all_equal, :integer_tuple_exceptions),
            (:all_equal, :integer_sets), (:all_equal, :integer_set_exceptions),
            (:all_equal, :integer_multisets), (:all_equal, :integer_multiset_exceptions),
            (:all_different, :integer_sets), (:all_different, :integer_set_exceptions),
            (:all_different, :integer_multisets), (:all_different, :integer_multiset_exceptions),
            (:all_different_lists, :integer_tuple_exceptions)),
        operations=(:read_xml, :validate, :write_xml, :verify_assignment), profiles=()),
    (file="src/constraints/counting.jl", test="XCSP3 lifted nValues preserves collection identities and exceptions",
        forms=Tuple((:nvalues, variant) for variant in (:integer_tuples, :integer_tuple_exceptions,
            :integer_sets, :integer_set_exceptions, :integer_multisets, :integer_multiset_exceptions)),
        operations=(:read_xml, :validate, :write_xml, :verify_assignment), profiles=()),
    (file="src/constraints/comparison.jl", test="XCSP3 lifted allIncomparable uses the declared collection order",
        forms=((:all_incomparable, :product_order_lists), (:all_incomparable, :set_inclusion),
            (:all_incomparable, :multiplicity_inclusion)),
        operations=(:read_xml, :validate, :write_xml, :verify_assignment), profiles=()),
    (file="src/constraints/comparison.jl", test="XCSP3 allDistant compares every pair with exact distances",
        forms=((:all_distant, :integer_relational), (:all_distant, :integer_interval),
            (:all_distant, :integer_set_membership)),
        operations=(:read_xml, :validate, :write_xml, :verify_assignment), profiles=()),
    (file="src/constraints/comparison.jl", test="XCSP3 lifted allDistant uses the normative distance for each collection",
        forms=((:all_distant, :tuple_hamming), (:all_distant, :set_minimum_distance),
            (:all_distant, :multiset_manhattan)),
        operations=(:read_xml, :validate, :write_xml, :verify_assignment), profiles=()),
    (file="src/constraints/comparison.jl", test="XCSP3 restricted allDifferent respects indices and consecutive values",
        forms=((:all_different, :convex), (:all_different, :symmetric), (:all_different, :symmetric_irreflexive)),
        operations=(:read_xml, :generate, :validate, :write_xml, :verify_assignment), profiles=()),
    smt_case("XCSP3 SMT certifies lifted comparisons and counting on integer collections",
        ((:all_distant, :tuple_hamming), (:all_distant, :set_minimum_distance),
            (:all_distant, :multiset_manhattan), (:all_equal, :integer_tuple_exceptions),
            (:all_equal, :integer_sets), (:all_equal, :integer_multisets),
            (:all_different, :integer_set_exceptions), (:all_different, :integer_multiset_exceptions),
            (:all_incomparable, :product_order_lists), (:all_incomparable, :set_inclusion),
            (:all_incomparable, :multiplicity_inclusion), (:nvalues, :integer_tuple_exceptions),
            (:nvalues, :integer_sets), (:nvalues, :integer_multisets),
            (:all_different, :convex), (:all_different, :symmetric), (:all_different, :symmetric_irreflexive));
        operations=(:read_xml, :write_xml, :verify_assignment, :expected_result)),
    smt_case("XCSP3 SMT certifies lifted comparisons and counting on integer collections",
        ((:all_distant, :overlapping_sets), (:all_distant, :disjoint_sets))),
    (file="src/constraints/core.jl", test="XCSP3-core constructs templates, aliases and remaining integer operands",
        forms=((:slide, :circular), (:slide, :linear_offset), (:slide, :integer_intension),
            (:slide, :integer_extension), (:lex_lists, :integer_tuples), (:lex_matrix, :integer_matrix),
            (:sum, :repeated_coefficients), (:view, :integer_expression_operand), (:alias, :table_content)),
        operations=(:generate,), profiles=()),
    (file="src/constraints/sum.jl", test="XCSP3 integer sums and coefficients",
        forms=((:sum, :unit_coefficients), (:sum, :integer_coefficients),
            (:sum, :variable_coefficients), (:sum, :repeated_coefficients),
            (:sum, :interval_condition), (:sum, :scope_views),
            (:sum, :coefficient_views)),
        operations=(:validate, :write_xml), profiles=()),
    (file="src/constraints/relations.jl", test="XCSP3 integer channel and precedence",
        forms=((:channel, :involution), (:channel, :inline_involution),
            (:channel, :equal_inverse), (:channel, :partial_inverse),
            (:channel, :boolean_selection), (:precedence, :explicit),
            (:precedence, :covered), (:precedence, :implicit),
            (:precedence, :inline_implicit)),
        operations=(:validate, :write_xml), profiles=()),
    (file="src/constraints/packing.jl", test="XCSP3 integer binPacking and knapsack",
        forms=((:bin_packing, :uniform_condition), (:bin_packing, :limits),
            (:bin_packing, :loads), (:knapsack, :integer_quantities)),
        operations=(:validate,), profiles=()),
    (file="src/constraints/slide.jl", test="XCSP3 slide windows and templates",
        forms=((:slide, :circular), (:slide, :linear_offset),
            (:slide, :integer_intension), (:slide, :integer_extension)),
        operations=(:validate, :write_xml), profiles=()),
    (file="src/constraints/expression.jl", test="XCSP3 integer expression syntax and semantics",
        forms=((:intension, :integer_inline), (:intension, :integer_wrapped)),
        operations=(:validate, :write_xml), profiles=()),
    (file="src/constraints/comparison.jl", test="XCSP3 integer comparisons on lists, tuples and matrices",
        forms=((:all_different_lists, :integer_tuples), (:all_different_matrix, :integer_matrix),
            (:lex_lists, :integer_tuples)),
        operations=(:validate, :write_xml), profiles=()),
    (file="src/constraints/connection.jl", test="XCSP3 integer extrema and element",
        forms=((:minimum, :integer_views), (:maximum, :integer_views),
            (:element, :member), (:element, :indexed_variables),
            (:element, :integer_matrix_values),
            (:element, :legacy_value), (:element, :legacy_matrix_value)),
        operations=(:validate,), profiles=()),
    (file="src/constraints/scheduling.jl", test="XCSP3 integer packing and scheduling",
        forms=((:no_overlap, :mixed_integer_task_widths), (:no_overlap, :mixed_integer_box_widths),
            (:no_overlap, :zero_not_ignored), (:cumulative, :integer_tasks)),
        operations=(:validate,), profiles=()),
    (file="src/constraints/scheduling.jl", test="XCSP3-core constructs integer scheduling constraints from Julia declarations",
        forms=((:no_overlap, :integer_tasks), (:no_overlap, :integer_boxes)),
        operations=(:generate, :validate), profiles=()),
    (file="src/constraints/scheduling.jl", test="XCSP3-core constructs integer scheduling constraints from Julia declarations",
        forms=((:no_overlap, :mixed_integer_task_widths), (:no_overlap, :mixed_integer_box_widths),
            (:no_overlap, :zero_not_ignored), (:cumulative, :integer_tasks)),
        operations=(:generate,), profiles=()),
    (file="src/constraints/scheduling.jl", test="XCSP3-core constructs integer scheduling constraints from Julia declarations",
        forms=((:cumulative, :integer_tasks),),
        operations=(:write_xml,), profiles=()),
    (file="src/constraints/packing.jl", test="XCSP3-core constructs integer packing constraints from Julia declarations",
        forms=((:bin_packing, :uniform_condition), (:bin_packing, :limits),
            (:bin_packing, :loads), (:knapsack, :integer_quantities)),
        operations=(:generate,), profiles=()),
    (file="src/constraints/packing.jl", test="XCSP3-core constructs integer packing constraints from Julia declarations",
        forms=((:bin_packing, :uniform_condition), (:bin_packing, :limits), (:bin_packing, :loads)),
        operations=(:write_xml,), profiles=()),
    (file="src/constraints/sum.jl", test="XCSP3 integer sums and coefficients",
        forms=((:sum, :integer_coefficients),),
        operations=(:generate,), profiles=()),
    (file="src/constraints/connection.jl", test="XCSP3 integer extrema and element",
        forms=((:minimum, :integer_list),),
        operations=(:generate, :validate, :write_xml), profiles=()),
    (file="src/constraints/connection.jl", test="XCSP3-core constructs integer extrema and element declarations",
        forms=((:maximum, :integer_list), (:element, :indexed_values), (:element, :integer_matrix)),
        operations=(:generate, :validate, :write_xml), profiles=()),
    (file="src/constraints/connection.jl", test="XCSP3-core constructs integer extrema and element declarations",
        forms=((:maximum, :integer_views), (:minimum, :integer_views), (:element, :member),
            (:element, :indexed_variables), (:element, :legacy_value), (:element, :integer_matrix_values),
            (:element, :legacy_matrix_value)),
        operations=(:generate, :write_xml), profiles=()),
    (file="src/constraints/expression.jl", test="XCSP3-core constructs integer predicates and functional objectives",
        forms=((:intension, :integer_inline), (:intension, :integer_wrapped)),
        operations=(:generate,), profiles=()),
    (file="src/constraints/expression.jl", test="XCSP3-core constructs integer predicates and functional objectives",
        forms=Tuple((family, variant) for family in (:intension, :functional_objective)
            for variant in (:piecewise_linear_integer, :nonzero_variable_integer_divisor,
                :integer_nonlinear_products, :bounded_integer_exponent)),
        operations=(:generate, :validate), profiles=()),
    (file="src/solution.jl", test="XCSP3-core constructs fixed and posted integer instantiations",
        forms=((:instantiation, :integer), (:instantiation, :posted_integer_solution)),
        operations=(:generate, :validate, :write_xml), profiles=()),
    (file="src/solution.jl", test="XCSP3-core constructs fixed and posted integer instantiations",
        forms=((:instantiation, :posted_integer_solution),),
        operations=(:read_xml, :verify_assignment), profiles=()),
    (file="src/constraints/core.jl", test="XCSP3-core constructs integer sums and relations from Julia declarations",
        forms=((:sum, :unit_coefficients), (:sum, :variable_coefficients),
            (:sum, :interval_condition), (:sum, :scope_views),
            (:sum, :coefficient_views), (:channel, :involution),
            (:channel, :inline_involution), (:channel, :equal_inverse),
            (:channel, :partial_inverse), (:channel, :boolean_selection),
            (:precedence, :explicit), (:precedence, :covered),
            (:precedence, :implicit), (:precedence, :inline_implicit)),
        operations=(:generate,), profiles=()),
    (file="src/verify.jl", test="XCSP3 exact solution verification and objective costs",
        forms=((:solution, :integer_csp), (:solution, :integer_cop_solution),
            (:solution, :integer_cop_optimum)),
        operations=(:generate, :read_xml, :write_xml, :verify_assignment, :expected_result), profiles=()),
    (file="src/solution.jl", test="XCSP3 integer result exchange and instantiation constraints",
        forms=((:solution, :integer_csp), (:solution, :integer_cop_solution), (:solution, :integer_cop_optimum)),
        operations=(:validate,), profiles=()),
    (file="src/weighted_search.jl", test="XCSP3 weighted XML results verify source costs and optimum claims",
        forms=((:solution, :weighted_integer_witness), (:solution, :projected_weighted_witness)),
        operations=(OPERATIONS..., :expected_result), profiles=(:exact_finite_weighted,)),
    (file="src/weighted_search.jl", test="XCSP3 SMT checks weighted XML optima over infinite domains",
        forms=((:solution, :weighted_integer_witness),), operations=(),
        profiles=(:z3_exact_affine_integer,), requires_z3=true),
    (file="src/fuzzy_search.jl", test="XCSP3 fuzzy XML exchanges exact degrees and verifies optima",
        forms=((:solution, :fuzzy_integer_witness), (:solution, :projected_fuzzy_witness)),
        operations=(OPERATIONS..., :expected_result), profiles=(:exact_finite_fuzzy,), requires_z3=true),
    (file="src/fuzzy_search.jl", test="XCSP3 fuzzy XML exchanges exact degrees and verifies optima",
        forms=((:solution, :fuzzy_integer_witness),), operations=(),
        profiles=(:z3_exact_affine_integer,), requires_z3=true),
    smt_case("XCSP3 constructs and certifies shifted unbounded integer arrays",
        ((:array, :unbounded_integer_domains),); operations=(OPERATIONS..., :expected_result)),
    smt_case("XCSP3 SMT certifies affine integer problems with infinite domains",
        ((:solution, :unbounded_integer_witness), (:integer, :unbounded_domain),
            (:integer, :affine_smt_infinite_domains), (:cop, :affine_unbounded_integer_objective));
        operations=(OPERATIONS..., :expected_result)),
    (file="src/solution.jl", test="XCSP3 integer result exchange and instantiation constraints",
        forms=((:instantiation, :compact_integer_values),),
        operations=(:generate, :read_xml, :validate, :verify_assignment), profiles=()),
    (file="src/verify.jl", test="XCSP3 exact solution verification and objective costs",
        forms=((:undefined_variables, :omitted_or_wildcard_useless_result),),
        operations=(:generate, :read_xml, :validate, :write_xml, :verify_assignment, :expected_result), profiles=()),
    (file="src/parser.jl", test="XCSP3 aliases share element content across table polarities",
        forms=((:alias, :table_content),),
        operations=(:read_xml, :validate, :write_xml, :verify_assignment), profiles=()),
    (file="src/coverage.jl", test="XCSP3 restricted counting and cost arguments survive generated XML",
        forms=((:nvalues, :increasing), (:cardinality, :increasing), (:sum_costs, :all_different)),
        operations=XML_OPERATIONS, profiles=()),
    (file="src/constraints/reification.jl", test="XCSP3 full and half reification",
        forms=((:reification, :equivalent), (:reification, :from_variable),
            (:reification, :to_variable)),
        operations=(:generate, :validate, :write_xml), profiles=()),
    (file="src/graph_search.jl", test="XCSP3 graph constraints preserve full and half reification",
        forms=((:reification, :graph_equivalent), (:reification, :graph_from_variable),
            (:reification, :graph_to_variable)),
        operations=(OPERATIONS..., :expected_result),
        profiles=(:finite_graph_membership,)),
    (file="src/set_intension.jl", test="XCSP3 set intension reification survives exact translation",
        forms=((:reification, :set_intension_equivalent), (:reification, :set_intension_from_variable),
            (:reification, :set_intension_to_variable)),
        operations=(:read_xml, :generate, :write_xml, :verify_assignment, :expected_result),
        profiles=(:finite_set_membership,)),
    (file="src/stochastic_search.jl", test="XCSP3 stochastic policies preserve symbolic outcome labels",
        forms=((:stochastic, :finite_scalar_symbolic_distribution),),
        operations=(OPERATIONS..., :expected_result), profiles=(:exact_finite_stochastic,)),
    (file="src/stochastic_search.jl", test="XCSP3 symbolic stochastic arrays preserve shifted selectors and aliases",
        forms=((:stochastic, :finite_symbolic_array_distribution),),
        operations=(OPERATIONS..., :expected_result), profiles=(:exact_finite_stochastic,)),
    (file="src/instance_json.jl", test="XCSP3 Appendix D XML and JSON exchange",
        forms=((:xml_json, :ordered_document_exchange),),
        operations=(:read_xml, :generate, :validate, :write_xml), profiles=()),
    (file="src/instance_xml.jl", test="XCSP3-core generated finite domains, aliases and bounded instances",
        forms=((:integer, :finite_domain), (:array, :finite_mixed_domains), (:alias, :finite_integer_domain)),
        operations=(OPERATIONS..., :expected_result), profiles=(:finite_integer_reference,)),
    (file="src/instance_xml.jl", test="XCSP3-core generated finite domains, aliases and bounded instances",
        forms=((:undefined_variables, :sparse_integer_array),
            (:instance, :generated_integer_csp), (:instance, :bounded_integer_csp),
            (:instance, :generated_integer_cop), (:instance, :bounded_integer_cop),
            (:instance, :retained_integer_csp), (:block, :classed_block_with_group),
            (:group, :positional_constraint_template)),
        operations=(:read_xml, :generate, :write_xml, :verify_assignment, :expected_result),
        profiles=(:finite_integer_reference,)),
    (file="src/instance_xml.jl", test="XCSP3-core generated objectives preserve integer views and exact costs",
        forms=((:functional_objective, :integer_atom), (:functional_objective, :integer_expression),
            (:specialized_objective, :sum), (:specialized_objective, :minimum), (:specialized_objective, :maximum),
            (:specialized_objective, :nvalues), (:specialized_objective, :lex)),
        operations=(:read_xml, :generate, :write_xml, :verify_assignment, :expected_result),
        profiles=(:finite_integer_reference,)),
    (file="src/instance_xml.jl", test="XCSP3-core generated objectives preserve integer views and exact costs",
        forms=((:view, :integer_expression_operand),),
        operations=(:read_xml, :validate, :write_xml, :verify_assignment, :expected_result),
        profiles=(:finite_integer_reference,)),
    (file="src/instance_xml.jl", test="XCSP3-core generated objectives preserve integer views and exact costs",
        forms=Tuple((:specialized_objective, variant) for variant in (:sum, :minimum, :maximum, :nvalues, :lex)),
        operations=(:validate,), profiles=()),
    (file="src/instance_xml.jl", test="Variable annotation scopes and heuristic orders round-trip",
        forms=((:annotations, :decision_metadata), (:annotations, :static_value_order_metadata),
            (:annotations, :output_metadata), (:annotations, :variable_order_metadata),
            (:annotations, :value_order_metadata), (:annotations, :last_conflict_metadata)),
        operations=(:read_xml, :validate, :write_xml), profiles=()),
    (file="src/instance_xml.jl", test="Constraint filtering advice round-trips and validates references",
        forms=((:annotations, :constraint_filtering), (:annotations, :default_filtering),
            (:annotations, :forward_checking_delay)),
        operations=(:read_xml, :validate, :write_xml), profiles=()),
    (file="src/instance_xml.jl", test="Preprocessing, branching and restart advice round-trip as metadata",
        forms=((:annotations, :preprocessing_consistency), (:annotations, :search_consistency_and_branching),
            (:annotations, :geometric_restarts)),
        operations=(:read_xml, :validate, :write_xml), profiles=()),
    (file="src/instance_xml.jl", test="Preprocessing, branching and restart advice round-trip as metadata",
        forms=((:annotations, :luby_restarts),), operations=(:read_xml, :validate), profiles=()),
    (file="src/instance_xml.jl", test="Constructed XCSP3 annotation metadata survives XML and JSON generation",
        forms=((:annotations, :decision_metadata), (:annotations, :static_value_order_metadata),
            (:annotations, :output_metadata), (:annotations, :variable_order_metadata),
            (:annotations, :value_order_metadata), (:annotations, :last_conflict_metadata),
            (:annotations, :constraint_filtering), (:annotations, :default_filtering),
            (:annotations, :forward_checking_delay), (:annotations, :preprocessing_consistency),
            (:annotations, :search_consistency_and_branching), (:annotations, :geometric_restarts)),
        operations=(:generate,), profiles=()),
    (file="src/instance_xml.jl", test="Constructed XCSP3 annotation metadata survives XML and JSON generation",
        forms=((:annotations, :luby_restarts),), operations=(:generate, :write_xml), profiles=()),
    (file="src/weighted_search.jl", test="XCSP3 valued integer search respects annotation advice and source proofs",
        forms=((:annotations, :static_integer_search_order),),
        operations=(:read_xml, :verify_assignment, :expected_result, :write_xml),
        profiles=(:exact_finite_weighted, :exact_finite_fuzzy, :exact_finite_distributed_simulation)),
    (file="src/weighted_search.jl", test="XCSP3 valued integer search respects annotation advice and source proofs",
        forms=((:annotations, :integer_numeric_value_order),),
        operations=(:read_xml, :verify_assignment, :expected_result),
        profiles=(:exact_finite_weighted, :exact_finite_fuzzy, :exact_finite_distributed_simulation)),
    (file="src/weighted_search.jl", test="XCSP3 valued and distributed degree advice uses source cost scopes",
        forms=((:annotations, :integer_domain_degree_ratio),),
        operations=(:read_xml, :expected_result),
        profiles=(:exact_finite_weighted, :exact_finite_fuzzy, :exact_finite_distributed_simulation)),
    (file="src/weighted_search.jl", test="XCSP3 dynamic degree uses remaining valued and distributed scopes",
        forms=((:annotations, :integer_dynamic_variable_degree),),
        operations=(:read_xml, :expected_result),
        profiles=(:exact_finite_weighted, :exact_finite_fuzzy, :exact_finite_distributed_simulation)),
    (file="src/weighted_search.jl", test="XCSP3 valued and distributed variable heuristics change visited assignments",
        forms=Tuple((:annotations, variant) for variant in (:integer_lexical_variable_order,
            :integer_domain_size_variable_order, :integer_static_variable_degree, :integer_heuristic_tie_breaks,
            :integer_dynamic_domain_degree_ratio, :integer_brelaz_order, :integer_seeded_random_order)),
        operations=(), profiles=(:exact_finite_weighted, :exact_finite_fuzzy, :exact_finite_distributed_simulation)),
    (file="src/integer_search.jl", test="XCSP3 decision scopes prioritize outer search variables",
        forms=((:annotations, :integer_decision_priority),),
        operations=(:generate, :read_xml, :validate, :verify_assignment, :expected_result, :write_xml),
        profiles=(:finite_integer_reference, :exact_finite_weighted)),
    (file="src/weighted_search.jl", test="XCSP3 weighted FDAC preserves costs and filters branches",
        forms=((:annotations, :weighted_binary_full_directional_arc_consistency),),
        operations=(:read_xml, :verify_assignment, :expected_result),
        profiles=(:exact_finite_weighted,)),
    (file="src/weighted_search.jl", test="XCSP3 weighted EDAC projects conflicting existential supports",
        forms=((:annotations, :weighted_binary_existential_directional_arc_consistency),),
        operations=(:read_xml, :verify_assignment, :expected_result),
        profiles=(:exact_finite_weighted,)),
    (file="src/weighted_search.jl", test="XCSP3 weighted VAC transfers exact fractional costs",
        forms=((:annotations, :weighted_binary_virtual_arc_consistency),),
        operations=(:read_xml, :verify_assignment, :expected_result),
        profiles=(:exact_finite_weighted,)),
    (file="src/solution.jl", test="XCSP3 output advice projects an ordered integer view",
        forms=((:annotations, :ordered_integer_solution_output),),
        operations=(:read_xml, :validate, :write_xml, :verify_assignment),
        profiles=()),
    (file="src/solution.jl", test="XCSP3 output advice projects typed symbolic and set values",
        forms=((:annotations, :ordered_set_solution_output),),
        operations=(:read_xml, :validate, :write_xml),
        profiles=()),
    (file="src/graph_search.jl", test="XCSP3 projected graph witnesses may omit unused integers",
        forms=((:annotations, :ordered_graph_solution_output),),
        operations=(:read_xml, :verify_assignment, :expected_result, :validate),
        profiles=(:finite_graph_membership,)),
    (file="src/graph_search.jl", test="XCSP3 projected graph witnesses may omit unused integers",
        forms=((:solution, :omitted_or_wildcard_unused_integer_in_graph_model),),
        operations=(:validate, :verify_assignment, :expected_result), profiles=(:finite_graph_membership,)),
    (file="src/graph_search.jl", test="XCSP3 graph witnesses may omit unused graphs",
        forms=((:solution, :omitted_or_wildcard_unused_graph),),
        operations=(:validate, :verify_assignment, :expected_result), profiles=(:finite_graph_membership,)),
    (file="src/constraints/extension_table.jl", test="XCSP3 integer extension tables",
        forms=Tuple((:extension, variant) for variant in (
            :unary_positive, :unary_negative, :ordinary_positive, :ordinary_negative,
            :short_positive, :short_negative, :unbounded_unary_positive, :unbounded_unary_negative,
            :compressed_positive, :compressed_negative)),
        operations=OPERATIONS, profiles=()),
    (file="src/constraints/hybrid_table.jl", test="XCSP3 hybrid table relations and position-scoped group references",
        forms=((:hybrid_extension, :integer_unary_supports), (:hybrid_extension, :integer_unary_conflicts),
            (:hybrid_extension, :integer_relational_supports), (:hybrid_extension, :integer_relational_conflicts)),
        operations=OPERATIONS, profiles=()),
    (file="src/constraints/circuit.jl", test="XCSP3 circuit variants and exact semantics",
        forms=Tuple((:circuit, variant) for variant in (:inline_list, :list, :constant_size, :variable_size,
            :shifted_list, :shifted_constant_size, :shifted_variable_size)),
        operations=OPERATIONS, profiles=()),
    (file="src/constraints/language.jl", test="XCSP3 integer regular and mdd forms",
        forms=((:regular, :deterministic), (:regular, :nondeterministic), (:mdd, :layered_integer)),
        operations=OPERATIONS, profiles=()),
    (file="src/constraints/comparison.jl", test="XCSP3 integer comparisons on lists, tuples and matrices",
        forms=((:all_different, :integer_list),), operations=OPERATIONS, profiles=()),
    (file="src/constraints/comparison.jl", test="XCSP3 integer comparisons on lists, tuples and matrices",
        forms=((:all_equal, :integer_list), (:all_different, :integer_except), (:all_equal, :integer_except),
            (:all_different, :integer_views), (:all_equal, :integer_views), (:all_different_lists, :integer_tuple_exceptions),
            (:all_different_matrix, :integer_exceptions), (:ordered, :integer_list), (:ordered, :integer_lengths),
            (:ordered, :variable_lengths), (:lex_lists, :constant_integer_tuple), (:lex_matrix, :integer_matrix)),
        operations=(:read_xml, :validate, :write_xml, :verify_assignment), profiles=()),
    (file="src/constraints/counting.jl", test="XCSP3 integer counting families",
        forms=((:count, :constant_values),), operations=OPERATIONS, profiles=()),
    (file="src/constraints/counting.jl", test="XCSP3 integer counting families",
        forms=((:count, :variable_values), (:count, :integer_views),
            (:nvalues, :integer_list), (:nvalues, :integer_except), (:nvalues, :integer_views),
            (:cardinality, :open), (:cardinality, :closed), (:cardinality, :interval_occurrences),
            (:cardinality, :variable_occurrences), (:cardinality, :distribute)),
        operations=(:read_xml, :validate, :write_xml, :verify_assignment), profiles=()),
    (file="src/constraints/counting.jl", test="XCSP3-core constructs integer counting declarations",
        forms=((:count, :variable_values), (:count, :integer_views),
            (:nvalues, :integer_list), (:nvalues, :integer_except), (:nvalues, :integer_views),
            (:cardinality, :open), (:cardinality, :closed), (:cardinality, :interval_occurrences),
            (:cardinality, :variable_occurrences), (:cardinality, :distribute)),
        operations=(:generate,), profiles=()),
    (file="src/constraints/comparison.jl", test="XCSP3-core constructs integer comparison declarations",
        forms=((:all_equal, :integer_list), (:all_equal, :integer_except), (:all_equal, :integer_views),
            (:all_different, :integer_except), (:all_different, :integer_views),
            (:all_different_lists, :integer_tuples), (:all_different_matrix, :integer_matrix),
            (:ordered, :integer_list), (:ordered, :integer_lengths), (:ordered, :variable_lengths)),
        operations=(:generate,), profiles=()),
    (file="src/constraints/comparison.jl", test="XCSP3 constructs tuple and matrix distinctness exceptions",
        forms=((:all_different_lists, :integer_tuple_exceptions), (:all_different_matrix, :integer_exceptions)),
        operations=(:generate, :expected_result), profiles=(:finite_integer_reference,)),
    smt_case("XCSP3 SMT certifies lifted comparisons and counting on integer collections",
        ((:all_different_lists, :integer_tuple_exceptions), (:all_different, :integer_multisets),
            (:all_different, :integer_sets), (:all_equal, :integer_multiset_exceptions),
            (:all_equal, :integer_set_exceptions), (:all_equal, :integer_tuples)); operations=()),
    (file="src/constraints/flow.jl", test="XCSP3 flow with capacities and integer or variable costs and balances",
        forms=((:flow, :integer_balances), (:flow, :variable_balances), (:flow, :capacities),
            (:flow, :integer_weights), (:flow, :variable_weights)),
        operations=(:read_xml, :validate, :write_xml, :verify_assignment), profiles=()),
    (file="src/constraints/flow.jl", test="XCSP3 constructs the five integer Flow forms from Julia declarations",
        forms=((:flow, :integer_balances), (:flow, :variable_balances), (:flow, :capacities),
            (:flow, :integer_weights), (:flow, :variable_weights)),
        operations=OPERATIONS, profiles=()),
    smt_case("XCSP3 SMT verifies integer extension tables on infinite domains",
        ((:extension, :interval_and_compressed_cells_on_infinite_domains),
            (:hybrid_extension, :integer_relations_on_infinite_domains))),
    (file="src/integer_smt.jl", test="XCSP3 SMT verifies integer extension tables on infinite domains",
        forms=((:extension, :interval_and_compressed_cells_on_infinite_domains),
            (:hybrid_extension, :integer_relations_on_infinite_domains)),
        operations=(:generate, :validate, :write_xml), profiles=(), requires_z3=true),
    smt_case("XCSP3 SMT certifies table windows and violation counts on infinite domains",
        ((:slide, :hybrid_integer_windows_on_infinite_domains), (:seqbin, :integer_violation_count_on_infinite_domains))),
    (file="src/integer_smt.jl", test="XCSP3 SMT certifies table windows and violation counts on infinite domains",
        forms=((:slide, :hybrid_integer_windows_on_infinite_domains), (:seqbin, :integer_violation_count_on_infinite_domains)),
        operations=(:generate, :validate, :write_xml), profiles=(), requires_z3=true),
    smt_case("XCSP3 SMT certifies global integer comparisons and clauses on infinite domains",
        ((:all_different, :matrix_and_tuple_lists_on_infinite_domains), (:all_equal, :scalar_exceptions_on_infinite_domains),
            (:ordered, :scalar_lengths_and_tuple_order_on_infinite_domains), (:lex, :integer_matrix_on_infinite_domains),
            (:all_distant, :scalar_interval_on_infinite_domains), (:clause, :boolean_clause_with_infinite_integer_domains))),
    (file="src/integer_smt.jl", test="XCSP3 SMT certifies global integer comparisons and clauses on infinite domains",
        forms=((:ordered, :scalar_lengths_and_tuple_order_on_infinite_domains), (:lex, :integer_matrix_on_infinite_domains),
            (:all_different, :matrix_and_tuple_lists_on_infinite_domains), (:all_equal, :scalar_exceptions_on_infinite_domains),
            (:clause, :boolean_clause_with_infinite_integer_domains)),
        operations=(:generate, :validate, :write_xml), profiles=(), requires_z3=true),
    smt_case("XCSP3 SMT certifies affine counts and cardinalities on infinite domains",
        ((:count, :affine_views_and_variable_values_on_infinite_domains), (:nvalues, :increasing_scalar_exceptions_on_infinite_domains),
            (:cardinality, :closed_variable_occurrences_on_infinite_domains), (:cardinality, :matrix_occurrences_on_infinite_domains))),
    (file="src/integer_smt.jl", test="XCSP3 SMT certifies affine counts and cardinalities on infinite domains",
        forms=((:count, :affine_views_and_variable_values_on_infinite_domains),
            (:nvalues, :increasing_scalar_exceptions_on_infinite_domains),
            (:cardinality, :closed_variable_occurrences_on_infinite_domains), (:cardinality, :matrix_occurrences_on_infinite_domains)),
        operations=(:generate, :validate, :write_xml), profiles=(), requires_z3=true),
    smt_case("XCSP3 SMT certifies integer scheduling on infinite domains",
        ((:no_overlap, :mixed_integer_task_widths), (:no_overlap, :mixed_integer_box_widths));
        operations=(:read_xml, :write_xml, :verify_assignment, :expected_result)),
    smt_case("XCSP3 SMT certifies integer scheduling on infinite domains",
        ((:no_overlap, :zero_not_ignored), (:no_overlap, :integer_tasks), (:no_overlap, :integer_boxes),
            (:cumulative, :integer_tasks), (:cumulative, :explicit_ends), (:cumulative, :indexed_machines))),
    smt_case("XCSP3 SMT certifies integer packing on infinite domains",
        ((:bin_packing, :uniform_condition), (:bin_packing, :indexed_conditions), (:bin_packing, :loads),
            (:bin_packing, :limits), (:knapsack, :integer_quantities))),
    smt_case("XCSP3 SMT certifies affine extrema and element on infinite domains",
        ((:minimum, :integer_views), (:maximum, :integer_views), (:minimum_arg, :first), (:minimum_arg, :last),
            (:maximum_arg, :any), (:element, :member), (:element, :shifted_integer_list), (:element, :shifted_integer_matrix))),
    smt_case("XCSP3 SMT certifies channel and precedence on infinite domains",
        ((:precedence, :explicit), (:precedence, :covered), (:precedence, :implicit),
            (:precedence, :inline_implicit), (:precedence, :unbounded_implicit_order))),
    smt_case("XCSP3 SMT certifies channel and precedence on infinite domains",
        ((:channel, :shifted_involution), (:channel, :shifted_inverse), (:channel, :shifted_boolean_selection));
        operations=(OPERATIONS..., :expected_result)),
    (file="src/integer_smt.jl", test="XCSP3 SMT certifies channel and precedence on infinite domains",
        forms=((:precedence, :unbounded_implicit_order),), operations=(:generate, :validate, :write_xml),
        profiles=(), requires_z3=true),
    smt_case("XCSP3 SMT certifies language and circuit constraints on infinite domains",
        ((:regular, :deterministic), (:regular, :nondeterministic), (:mdd, :layered_integer),
            ((:circuit, variant) for variant in (:inline_list, :list, :constant_size, :variable_size,
                :shifted_list, :shifted_constant_size, :shifted_variable_size))...)),
    smt_case("XCSP3 SMT certifies specialized objective groups on infinite domains",
        ((:specialized_objective, :minimum), (:specialized_objective, :maximum), (:specialized_objective, :nvalues),
            (:specialized_objective, :lex))),
    smt_case("XCSP3 SMT certifies specialized objective groups on infinite domains",
        ((:cop, :affine_lexicographic_infinite_domains), (:cop, :affine_pareto_infinite_domains));
        operations=(OPERATIONS..., :expected_result)),
    smt_case("XCSP3 SMT certifies piecewise integer expressions on infinite domains",
        ((:intension, :piecewise_linear_integer), (:functional_objective, :piecewise_linear_integer))),
    smt_case("XCSP3 SMT certifies integer dispersion on infinite domains",
        ((:balance, :integer_dispersion_on_infinite_domains), (:deviation, :integer_dispersion_on_infinite_domains))),
    smt_case("XCSP3 SMT certifies integer dispersion on infinite domains",
        ((:spread, :integer_dispersion_on_infinite_domains),); profile=:z3_exact_nonlinear_integer),
    (file="src/integer_smt.jl", test="XCSP3 SMT certifies integer dispersion on infinite domains",
        forms=Tuple((family, :integer_dispersion_on_infinite_domains) for family in (:balance, :deviation, :spread)),
        operations=(:generate, :validate, :write_xml), profiles=(), requires_z3=true),
    smt_case("XCSP3 SMT certifies flow and sumCosts on infinite domains",
        ((:sum_costs, :unbounded_default_cost), (:sum_costs, :integer_literals));
        operations=(:read_xml, :write_xml, :verify_assignment, :expected_result)),
    smt_case("XCSP3 SMT certifies flow and sumCosts on infinite domains",
        ((:sum_costs, :integer_distinct_values), (:sum_costs, :integer_matrix),
            (:flow, :integer_balances), (:flow, :capacities), (:flow, :integer_weights))),
    smt_case("XCSP3 SMT certifies flow and sumCosts on infinite domains",
        ((:flow, :variable_weights),); profile=:z3_exact_nonlinear_integer),
    smt_case("XCSP3 SMT certifies permutations and runs on infinite domains",
        ((:permutation, :integer_multiset), (:permutation, :increasing_mapping));
        operations=(:read_xml, :write_xml, :verify_assignment, :expected_result)),
    smt_case("XCSP3 SMT certifies permutations and runs on infinite domains",
        ((:sequence, :integer_relational_target), (:sequence, :integer_set_membership),
            (:stretch, :integer_widths), (:stretch, :integer_directed_patterns))),
    smt_case("XCSP3 SMT certifies successor paths and components on infinite domains",
        (((family, variant) for family in (:path, :tree) for variant in
            (:integer_successors, :variable_endpoints, :constant_size, :variable_size, :shifted_indices))...,
            ((family, variant) for family in (:n_paths, :n_trees, :n_circuits) for variant in
                (:integer_successors, :count_condition, :excluding_isolated_loops))...)),
    (file="src/constraints/successor_graph.jl", test="XCSP3 paths and rooted trees on shifted successor lists",
        forms=Tuple((family, variant) for family in (:path, :tree) for variant in
            (:integer_successors, :variable_endpoints, :constant_size, :variable_size, :shifted_indices)),
        operations=(:generate, :validate, :write_xml), profiles=()),
    (file="src/graph_search.jl", test="XCSP3 finite graph labels, bounds, paths, circuits and arborescences",
        forms=Tuple((family, :graph_variable) for family in (:path, :circuit, :arbo)),
        operations=(:generate, :validate), profiles=()),
    (file="src/graph_search.jl", test="XCSP3 graph component counts preserve direction, shape and isolates",
        forms=Tuple((family, :graph_variable) for family in (:n_circuits, :n_paths, :n_arbos, :n_cliques)),
        operations=(:generate, :validate), profiles=()),
    smt_case("XCSP3 SMT certifies recursive integer grammars on infinite domains", ((:grammar, :integer_context_free),)),
    smt_case("XCSP3 SMT certifies general integer grammars within a rewrite budget", ((:grammar, :integer_general_productions),)),
    (file="src/symbolic_search.jl", test="XCSP3 symbolic automata preserve language semantics through exchange",
        forms=((:regular, :symbolic_labels), (:mdd, :symbolic_labels)),
        operations=(OPERATIONS..., :expected_result), profiles=(:finite_symbolic_reference,)),
    (file="src/symbolic_search.jl", test="XCSP3 symbolic grammars accept recursive and general productions",
        forms=((:grammar, :symbolic_terminals),),
        operations=(OPERATIONS..., :expected_result), profiles=(:finite_symbolic_reference,)),
    (file="src/real_polynomial.jl", test="XCSP3 constructs real comparison and language constraints from Julia declarations",
        forms=((:all_equal, :real_scalar_exceptions), (:all_different, :real_scalar_exceptions),
            (:all_different_lists, :real_tuple_exceptions), (:all_different_matrix, :real_row_and_column_distinctness),
            (:lex_matrix, :real_row_and_column_order), (:regular, :real_rational_transition_labels),
            (:mdd, :real_rational_layered_paths), (:grammar, :real_context_free_rational_terminals),
            (:stretch, :real_rational_runs), (:all_equal, :real_list_and_multiset_exceptions)),
        operations=(:generate, :validate), profiles=()),
    real_polynomial_case("XCSP3 real equality families certify scalar exceptions",
        ((:all_equal, :real_scalar_exceptions), (:all_different, :real_scalar_exceptions))),
    real_polynomial_case("XCSP3 real allEqual certifies collection identity with rational exceptions",
        ((:all_equal, :real_list_and_multiset_exceptions),)),
    real_polynomial_case("XCSP3 real allDifferent certifies tuple exceptions",
        ((:all_different_lists, :real_tuple_exceptions),)),
    real_polynomial_case("XCSP3 real allDifferent matrix certifies row and column distinctness",
        ((:all_different_matrix, :real_row_and_column_distinctness),)),
    real_polynomial_case("XCSP3 real lex matrix certifies both row and column order",
        ((:lex_matrix, :real_row_and_column_order),); affine=true),
    real_polynomial_case("XCSP3 real regular certifies exact rational transition labels",
        ((:regular, :real_rational_transition_labels),)),
    real_polynomial_case("XCSP3 real mdd certifies rational paths with consistent layers",
        ((:mdd, :real_rational_layered_paths),)),
    real_polynomial_case("XCSP3 real grammar certifies nullable productions with rational terminals",
        ((:grammar, :real_context_free_rational_terminals),)),
    (file="src/real_polynomial.jl", test="XCSP3 constructs real flow and permutation constraints from Julia declarations",
        forms=((:flow, :real_balances_capacities_and_costs), (:flow, :real_rational_capacity_intervals),
            (:permutation, :real_multiset_and_mapping)),
        operations=(:generate, :validate), profiles=()),
    real_polynomial_case("XCSP3 real flow certifies balances capacities and rational cost",
        ((:flow, :real_balances_capacities_and_costs),)),
    real_polynomial_case("XCSP3 real flow certifies open and closed rational capacities",
        ((:flow, :real_rational_capacity_intervals),)),
    real_polynomial_case("XCSP3 real permutation certifies multiplicities and shifted mappings",
        ((:permutation, :real_multiset_and_mapping),)),
    (file="src/real_polynomial.jl", test="XCSP3 constructs real element constraints from Julia declarations",
        forms=((:element, :real_indexed_selection), (:element, :real_indexed_matrix_selection),
            (:element, :real_list_membership)),
        operations=(:generate, :validate), profiles=()),
    real_polynomial_case("XCSP3 real element certifies mixed indexed selection",
        ((:element, :real_indexed_selection),); affine=true),
    real_polynomial_case("XCSP3 real element matrix preserves shifted coordinates",
        ((:element, :real_indexed_matrix_selection),); affine=true),
    real_polynomial_case("XCSP3 real element without an index certifies rational membership",
        ((:element, :real_list_membership),); affine=true),
    (file="src/real_polynomial.jl", test="XCSP3 constructs real noOverlap from Julia declarations",
        forms=((:no_overlap, :real_scalar_tasks), (:no_overlap, :real_boxes),
            (:no_overlap, :real_literal_dimensions)),
        operations=(:generate, :validate), profiles=()),
    real_polynomial_case("XCSP3 real noOverlap certifies separation along one box axis",
        ((:no_overlap, :real_boxes),); affine=true),
    real_polynomial_case("XCSP3 real noOverlap preserves literal dimensions without rounding",
        ((:no_overlap, :real_literal_dimensions),); affine=true),
    (file="src/coverage.jl", test="XCSP3 constructs real counts and precedence from Julia declarations",
        forms=((:count, :real_scalar_occurrences), (:nvalues, :real_rational_exceptions),
            (:precedence, :real_explicit_rational_values)),
        operations=(:generate, :validate), profiles=()),
    real_polynomial_case("XCSP3 real count certifies occurrence multiplicities",
        ((:count, :real_scalar_occurrences),)),
    (file="src/real_polynomial.jl", test="XCSP3 real extremum indices certify exact ranked ties",
        forms=((:minimum_arg, :real_extremum_indices), (:maximum_arg, :real_extremum_indices)),
        operations=(:generate, :validate), profiles=(), requires_z3=true),
    real_polynomial_case("XCSP3 real nValues certifies rational exclusions before counting",
        ((:nvalues, :real_rational_exceptions),)),
    real_polynomial_case("XCSP3 real precedence certifies explicit rational occurrence order",
        ((:precedence, :real_explicit_rational_values),)),
    (file="src/coverage.jl", test="XCSP3 constructs real instantiation and dispersion from Julia declarations",
        forms=((:instantiation, :real_rational_values), (:spread, :real_scalar_dispersion),
            (:deviation, :real_scalar_dispersion)),
        operations=(:generate, :validate), profiles=()),
    (file="src/constraints/sum_costs.jl", test="XCSP3 constructs real sumCosts from Julia declarations",
        forms=((:sum_costs, :real_explicit_cost_groups),), operations=(:generate, :validate), profiles=()),
    (file="src/coverage.jl", test="XCSP3 constructs real tables and integer-valued precedence from Julia declarations",
        forms=((:extension, :real_rational_point_tables), (:precedence, :real_explicit_integer_values)),
        operations=(:generate, :validate), profiles=()),
    (file="src/constraints/sum.jl", test="XCSP3 constructs nonlinear real sums from Julia declarations",
        forms=((:sum, :real_polynomial_operands), (:sum, :real_variable_coefficients)),
        operations=(:generate, :validate), profiles=()),
    (file="src/constraints/comparison.jl", test="XCSP3 compact ordered cases normalize to scalar operators",
        forms=((:ordered, :case_increasing), (:ordered, :case_strictly_increasing),
            (:ordered, :case_decreasing), (:ordered, :case_strictly_decreasing)),
        operations=(:generate, :validate), profiles=()),
    (file="src/set_search.jl", test="XCSP3 constructs indicator and bounds set orders from Julia declarations",
        forms=((:ordered, :set_indicator), (:ordered, :set_indicator_lists), (:ordered, :set_bounds)),
        operations=(:generate, :validate), profiles=()),
    (file="src/set_search.jl", test="XCSP3 constructs native set relations from Julia declarations",
        forms=((:ordered, :set_inclusion), (:partition, :set_target), (:all_different, :set_list),
            (:all_intersecting, :set_cardinality_comparison)),
        operations=(:generate, :validate), profiles=()),
    smt_case("XCSP3 SMT certifies soft list and slide violation measures",
        ((:soft_constraints, :all_different_var), (:soft_constraints, :all_different_dec),
            (:soft_constraints, :slide_violations)); operations=()),
    (file="src/weighted_search.jl", test="XCSP3 constructs soft constraints with explicit costs from Julia declarations",
        forms=((:soft_constraints, :fixed_violation_condition), (:soft_constraints, :intension_explicit_cost),
            (:soft_constraints, :extension_explicit_cost)),
        operations=(:generate, :validate), profiles=()),
    (file="src/weighted_search.jl", test="XCSP3 unary valued intervals over unbounded integer domains",
        forms=((:soft_constraints, :unbounded_unary_cost_intervals),),
        operations=(:generate, :validate, :read_xml, :write_xml, :verify_assignment, :expected_result), profiles=()),
    smt_case("XCSP3 SMT certifies explicit soft costs on infinite domains",
        ((:soft_constraints, :unbounded_unary_cost_intervals),); operations=()),
    smt_case("XCSP3 fuzzy SMT certifies rational roots and fractional powers",
        ((:fcsp, :finite_controls_for_roots_and_powers),);
        operations=(:read_xml, :write_xml, :verify_assignment, :expected_result)),
    smt_case("XCSP3 fuzzy SMT certifies negative rational powers on finite value sets",
        ((:fcsp, :finitely_valued_composite_operands),);
        operations=(:read_xml, :write_xml, :verify_assignment, :expected_result)),
    smt_case("XCSP3 fuzzy SMT certifies finitely valued signed remainders on infinite domains",
        ((:fcsp, :finitely_valued_remainders_on_infinite_domains),);
        operations=(:read_xml, :write_xml, :verify_assignment, :expected_result)),
    smt_case("XCSP3 SMT certifies exact fuzzy maximin on infinite domains",
        ((:fcsp, :unbounded_integer_witness), (:fcsp, :unbounded_scaled_rational_maximin));
        operations=(:read_xml, :write_xml, :verify_assignment, :expected_result)),
    (file="src/weighted_search.jl", test="XCSP3 constructs reified and nested explicit cost predicates",
        forms=((:soft_constraints, :reified_cost_condition), (:soft_constraints, :nested_explicit_cost_predicate)),
        operations=(:generate, :validate), profiles=()),
    (file="src/fuzzy_search.jl", test="XCSP3 constructs FCSP valued predicates on unbounded domains",
        forms=((:fcsp, :finite_controls_for_roots_and_powers), (:fcsp, :finitely_valued_composite_operands),
            (:fcsp, :finitely_valued_remainders_on_infinite_domains), (:fcsp, :unbounded_integer_witness),
            (:fcsp, :unbounded_scaled_rational_maximin)),
        operations=(:generate, :validate), profiles=()),
    (file="src/fuzzy_search.jl", test="XCSP3 constructs FCSP valued predicates on unbounded domains",
        forms=Tuple((:fcsp, variant) for variant in (
            :unbounded_exact_rational_roots, :negative_rational_power_with_finite_base,
            :finitely_valued_extrema_on_infinite_domains, :negative_constant_powers_on_unbounded_domains,
            :fixed_radicals_with_variable_denominators, :finite_radical_controls_with_infinite_bases,
            :fixed_affine_quotients, :fractional_predicates_with_unbounded_divisors,
            :fractional_predicates_with_conditionals_and_extrema, :finitely_valued_extrema_with_signed_products,
            :finite_divisor_and_variable_remainder, :maximin, :rational_intensional_degrees,
            :extensional_tuple_degrees, :unary_interval_degrees)),
        operations=(:generate, :validate), profiles=()),
    (file="src/fuzzy_search.jl", test="XCSP3 constructs FCSP valued predicates on unbounded domains",
        forms=((:fcsp, :unary_interval_degrees),), operations=(:write_xml,), profiles=()),
    (file="src/integer_smt.jl", test="XCSP3 certifies FCSP quotient optima by exact rational thresholds",
        forms=((:fcsp, :fractional_degrees_by_strict_improvement),),
        operations=(:generate, :validate), profiles=(), requires_z3=true),
    (file="src/symbolic_search.jl", test="XCSP3 nested meta-constraints compose source domain types",
        forms=Tuple((family, :symbolic_and_integer_children) for family in (:and, :or, :not, :xor, :iff, :if_then, :if_then_else)),
        operations=(:generate, :validate, :write_xml), profiles=()),
    (file="src/symbolic_search.jl", test="XCSP3 constructs symbolic tables, list predicates and reification",
        forms=Tuple((:symbolic_constraints, variant) for variant in (
            :unary_supports, :unary_conflicts, :tuple_supports, :tuple_conflicts, :short_tuples, :compressed_tuples,
            :all_equal_list, :all_different_list, :list_exceptions, :instantiation, :integer_reification,
            :integer_half_reification_from, :integer_half_reification_to)),
        operations=(:generate, :validate, :write_xml), profiles=()),
    (file="src/symbolic_search.jl", test="XCSP3 constructs symbolic domains and table-content aliases",
        forms=((:symbolic_variables, :finite_scalar), (:symbolic_variables, :finite_array),
            (:symbolic_variables, :domain_alias), (:alias, :symbolic_table_content)),
        operations=(:generate, :validate, :write_xml), profiles=()),
    (file="src/symbolic_search.jl", test="XCSP3 constructs explicit costs of symbolic predicates",
        forms=((:symbolic_constraints, :explicit_fixed_violation_cost),
            (:symbolic_constraints, :mixed_conjunction_cost)),
        operations=(:generate, :validate), profiles=()),
    (file="src/symbolic_search.jl", test="XCSP3 symbolic counting supports references and exceptions",
        forms=((:nvalues, :symbolic_exceptions),),
        operations=(OPERATIONS..., :expected_result), profiles=(:finite_symbolic_reference,)),
    (file="src/symbolic_search.jl", test="XCSP3 symbolic nValues counts distinct collections",
        forms=((:nvalues, :symbolic_lifted_collections),),
        operations=(:read_xml, :write_xml, :verify_assignment, :expected_result), profiles=(:finite_symbolic_reference,)),
    (file="src/symbolic_search.jl", test="XCSP3 symbolic counting supports references and exceptions",
        forms=((:count, :symbolic_values),),
        operations=(OPERATIONS..., :expected_result), profiles=(:finite_symbolic_reference,)),
    (file="src/symbolic_search.jl", test="XCSP3 symbolic cardinality preserves open and closed value lists",
        forms=((:cardinality, :symbolic_occurrences),),
        operations=(OPERATIONS..., :expected_result), profiles=(:finite_symbolic_reference,)),
    (file="src/symbolic_search.jl", test="XCSP3 symbolic cardinality-matrix constrains both axes",
        forms=((:cardinality_matrix, :symbolic_occurrences),),
        operations=(:read_xml, :write_xml, :verify_assignment, :expected_result), profiles=(:finite_symbolic_reference,)),
    (file="src/symbolic_search.jl", test="XCSP3 symbolic allDifferent supports matrices and tuple lists",
        forms=((:all_different_matrix, :symbolic_exceptions), (:all_different_lists, :symbolic_tuple_exceptions)),
        operations=(:read_xml, :write_xml, :verify_assignment, :expected_result), profiles=(:finite_symbolic_reference,)),
    (file="src/symbolic_search.jl", test="XCSP3 symbolic comparisons distinguish lists, sets, and multisets",
        forms=((:all_equal, :symbolic_lifted_collections), (:all_different, :symbolic_lifted_sets_multisets)),
        operations=(:read_xml, :write_xml, :verify_assignment, :expected_result), profiles=(:finite_symbolic_reference,)),
    (file="src/symbolic_search.jl", test="XCSP3 constructs symbolic comparison, counting and selection constraints",
        forms=((:nvalues, :symbolic_lifted_collections), (:cardinality_matrix, :symbolic_occurrences),
            (:all_different_matrix, :symbolic_exceptions), (:all_different_lists, :symbolic_tuple_exceptions),
            (:all_equal, :symbolic_lifted_collections), (:all_different, :symbolic_lifted_sets_multisets),
            (:element, :symbolic_value_selection), (:element_matrix, :symbolic_value_selection),
            (:precedence, :symbolic_explicit_order)),
        operations=(:generate, :validate), profiles=()),
    (file="src/symbolic_search.jl", test="XCSP3 symbolic element selects indexed values and matrix entries",
        forms=((:element, :symbolic_value_selection), (:element_matrix, :symbolic_value_selection)),
        operations=(:read_xml, :write_xml, :verify_assignment, :expected_result), profiles=(:finite_symbolic_reference,)),
    (file="src/symbolic_search.jl", test="XCSP3 symbolic precedence follows explicit declaration order",
        forms=((:precedence, :symbolic_explicit_order),),
        operations=(:read_xml, :write_xml, :verify_assignment, :expected_result), profiles=(:finite_symbolic_reference,)),
    (file="src/set_search.jl", test="XCSP3 constructs range and roots from Julia declarations",
        forms=Tuple((family, variant) for family in (:range, :roots) for variant in (
            :literal_index_literal_image, :literal_index_variable_image, :variable_index_literal_image,
            :variable_index_variable_image, :empty_and_shifted_sets)),
        operations=(:generate, :validate), profiles=()),
    (file="src/discrete_solution.jl", test="XCSP3 symbolic and set results use their declared source types",
        forms=((:solution, :symbolic_discrete_witness),),
        operations=(OPERATIONS..., :expected_result), profiles=(:finite_symbolic_reference,)),
    (file="src/discrete_solution.jl", test="XCSP3 symbolic and set results use their declared source types",
        forms=((:solution, :set_discrete_witness),),
        operations=(OPERATIONS..., :expected_result), profiles=(:finite_set_membership,)),
    (file="src/discrete_solution.jl", test="XCSP3 discrete result documents certify bounded optimum claims",
        forms=((:solution, :discrete_optimum_claim),),
        operations=(OPERATIONS..., :expected_result), profiles=(:finite_symbolic_reference, :finite_set_membership)),
    (file="src/symbolic_search.jl", test="XCSP3 projected symbolic witnesses certify source costs",
        forms=((:solution, :projected_symbolic_witness),),
        operations=(OPERATIONS..., :expected_result), profiles=(:finite_symbolic_reference,)),
    (file="src/real_solution.jl", test="XCSP3 constructs rational affine satisfaction and optimization instances",
        forms=((:ncsp, :rational_affine), (:ncop, :rational_affine)),
        operations=(OPERATIONS..., :expected_result), profiles=(:exact_rational_affine,)),
    (file="src/real_transcendental_interval.jl", test="XCSP3 constructs real instances for interval certificates",
        forms=((:intension, :real_exponential_rational_root), (:intension, :real_exponential_rational_comparison),
            (:intension, :real_exponential_multivariate_affine_comparison), (:intension, :real_logarithmic_objective_bound)),
        operations=(:generate, :validate), profiles=()),
    (file="src/real_transcendental_interval.jl", test="XCSP3 constructs real instances for interval certificates",
        forms=((:intension, :real_exponential_rational_comparison),
            (:intension, :real_exponential_multivariate_affine_comparison)),
        operations=(:write_xml,), profiles=()),
    (file="src/real_polynomial.jl", test="XCSP3 constructs nonlinear real predicates from Julia declarations",
        forms=Tuple((:intension, variant) for variant in (
            :polynomial_real_predicate, :real_quotient_with_defined_denominator, :bounded_negative_integer_real_power,
            :direct_fixed_degree_real_root_comparison, :shifted_fixed_degree_real_root_comparison,
            :fixed_degree_radicals_in_arithmetic, :constant_rational_real_power, :bounded_affine_real_remainder,
            :bounded_affine_product_real_remainder_dividend, :bounded_polynomial_real_remainder_operands,
            :real_finite_domain_power_exponents, :real_finite_domain_root_degrees,
            :exact_transcendental_comparison_reductions,
            :real_named_constant_comparison_reductions,
            :real_exact_logarithmic_constants,
            :real_shared_variable_logarithm_base,
            :real_variable_logarithm_base_rational_threshold,
            :real_variable_base_logarithmic_sums,
            :real_rationally_weighted_logarithmic_sums,
            :real_shared_positive_power_base,
            :real_shared_power_exponent_positive_bases,
            :real_rational_pi_angles,
            :real_arcsine_arctangent_comparison,
            :real_arccosine_cross_comparison,
            :real_principal_trigonometric_comparisons,
            :real_shifted_trigonometric_comparisons,
            :real_cross_trigonometric_compositions,
            :real_hyperbolic_shared_or_opposite_arguments,
            :real_hyperbolic_sum_bounds,
            :real_positive_transcendental_quotient_to_one,
            :real_transcendental_difference_to_zero,
            :real_hyperbolic_square_difference,
            :real_atan_sum_angle_threshold,
            :real_asin_sum_half_pi,
            :real_acos_sum_half_pi,
            :real_asin_acos_sum_half_pi,
            :real_trigonometric_square_sum,
            :real_sine_cosine_phase_equivalence,
            :real_atan_sum_variable_threshold,
            :real_inverse_trigonometric_sum_identity,
            :real_certified_trig_branch_endpoints,
            :real_logarithm_power_related_bases)),
        operations=(:generate, :validate, :write_xml), profiles=(), requires_z3=true),
    certificate_case("real_transcendental_interval.jl", "XCSP3 unary exponential equations carry exact rational enclosure certificates",
        ((:intension, :real_exponential_rational_root),); profile=:exact_rational_transcendental_interval, xml_roundtrip=true),
    certificate_case("real_transcendental_interval.jl", "XCSP3 unary exponential comparisons certify strict and reversed predicates",
        ((:intension, :real_exponential_rational_comparison),); profile=:exact_rational_transcendental_interval),
    certificate_case("real_transcendental_interval.jl", "XCSP3 multivariate exponential comparisons certify exact affine images",
        ((:intension, :real_exponential_multivariate_affine_comparison),); profile=:exact_rational_transcendental_interval),
    certificate_case("real_transcendental_objective.jl", "XCSP3 real NCOP certifies exact logarithmic objective bounds separately from points",
        ((:intension, :real_logarithmic_objective_bound),); profile=:exact_rational_transcendental_interval, xml_roundtrip=true),
    certificate_case("integer_hall.jl", "XCSP3 Hall certificates refute scalar allDifferent without enumerating assignments",
        ((:all_different, :hall_refutation),); xml_roundtrip=true, generated_model=true, assignment_checked=true),
    certificate_case("integer_equal_proof.jl", "XCSP3 allEqual proves empty common domains through holey and unbounded intervals",
        ((:all_equal, :domain_intersection_refutation),); xml_roundtrip=true, generated_model=true, assignment_checked=true),
    certificate_case("integer_bin_packing_proof.jl", "XCSP3 indexed binPacking cuts verify shortages in reachable bins",
        ((:bin_packing, :indexed_capacity_cut_refutation),); xml_roundtrip=true, generated_model=true, assignment_checked=true),
    certificate_case("integer_cardinality_proof.jl", "XCSP3 closed cardinality cuts certify incompatible occurrence bounds",
        ((:cardinality, :closed_cut_refutation),); xml_roundtrip=true, generated_model=true, assignment_checked=true),
    certificate_case("integer_channel_proof.jl", "XCSP3 inverse channel checks domain support for reciprocal links",
        ((:channel, :reciprocal_support_refutation),); xml_roundtrip=true, generated_model=true, assignment_checked=true),
    certificate_case("integer_circuit_proof.jl", "XCSP3 forced circuit cycles prove exclusion and size contradictions",
        ((:circuit, :forced_cycle_refutation),); xml_roundtrip=true, generated_model=true, assignment_checked=true),
    certificate_case("integer_clause_proof.jl", "XCSP3 unit clause refutations verify source implications and controller activation",
        ((:clause, :unit_refutation),); xml_roundtrip=true, generated_model=true, assignment_checked=true),
    certificate_case("integer_implication_proof.jl", "XCSP3 binary clause implication cycles certify refutations without any unit",
        ((:clause, :implication_cycle_refutation),); xml_roundtrip=true, generated_model=true, assignment_checked=true),
    certificate_case("integer_count_proof.jl", "XCSP3 count certificates preserve repeated-variable gaps and correlated targets",
        ((:count, :occurrence_refutation),); xml_roundtrip=true, generated_model=true, assignment_checked=true),
    certificate_case("integer_cumulative_proof.jl", "XCSP3 cumulative overload certificates use compulsory source intervals",
        ((:cumulative, :mandatory_overload_refutation),); xml_roundtrip=true, generated_model=true, assignment_checked=true),
    certificate_case("integer_element_proof.jl", "XCSP3 element certificates check exact shifted indices and repeated names",
        ((:element, :support_refutation),); xml_roundtrip=true, generated_model=true, assignment_checked=true),
    certificate_case("integer_table_proof.jl", "XCSP3 table refutations exclude every compressed support from declared domains",
        ((:extension, :support_refutation),); xml_roundtrip=true, generated_model=true, assignment_checked=true),
    certificate_case("integer_knapsack_proof.jl", "XCSP3 knapsack certificates verify mandatory weight and fractional profit bounds",
        ((:knapsack, :fractional_bound_refutation),); xml_roundtrip=true, generated_model=true, assignment_checked=true),
    certificate_case("integer_language_proof.jl", "XCSP3 language cuts verify unreachable accepting states against declared domains",
        ((:regular, :domain_cut_refutation), (:mdd, :domain_cut_refutation));
        xml_roundtrip=true, generated_model=true, assignment_checked=true),
    certificate_case("integer_no_overlap_proof.jl", "XCSP3 noOverlap certificates check packed windows and inseparable boxes",
        ((:no_overlap, :overloaded_window_refutation),); xml_roundtrip=true, generated_model=true, assignment_checked=true),
    certificate_case("integer_no_overlap_proof.jl", "XCSP3 noOverlap certificates check packed windows and inseparable boxes",
        ((:no_overlap, :inseparable_pair_refutation),); xml_roundtrip=true, generated_model=true, assignment_checked=true),
    certificate_case("integer_precedence_proof.jl", "XCSP3 covered precedence checks earliest positions without enumeration",
        ((:precedence, :covered_prefix_refutation),); xml_roundtrip=true, generated_model=true, assignment_checked=true),
    certificate_case("rcc8_search.jl", "RCC8 exact atomic scenarios",
        ((:qualitative_reasoning, :rcc8_refutation_certificate),); profile=:exact_rcc8_atomic,
        xml_roundtrip=true, generated_model=true, assignment_checked=true),
    certificate_case("temporal_search.jl", "XCSP3 temporal infeasibility certificates check cycles and complete prefix coverage",
        ((:qualitative_reasoning, :temporal_cycle_certificate),); profile=:exact_temporal_difference_graph,
        xml_roundtrip=true, generated_model=true, assignment_checked=true),
    certificate_case("temporal_search.jl", "XCSP3 temporal infeasibility certificates check cycles and complete prefix coverage",
        ((:tcsp, :prefix_cycle_certificate),); profile=:exact_temporal_difference_graph,
        xml_roundtrip=true, generated_model=true, assignment_checked=true),
    certificate_case("constraints/reification.jl", "XCSP3 structural refutations respect fixed reification polarity",
        ((:reification, :fixed_controller_structural_refutation),); xml_roundtrip=true,
        generated_model=true, assignment_checked=true),
    (file="src/quantified_search.jl", test="XCSP3 constructs and verifies finite quantified satisfaction models",
        forms=Tuple((:qcsp, variant) for variant in (:quantifier_prefix, :unrestricted_finite_blocks,
            :restricted_finite_blocks, :strategy_and_counterstrategy, :explicit_cost_predicates,
            :projected_unused_domains)),
        operations=(OPERATIONS..., :expected_result), profiles=(:exact_finite_quantified,)),
    (file="src/stochastic_search.jl", test="XCSP3 constructs stochastic satisfaction policies and probability refutations",
        forms=((:scsp, :stages), (:scsp, :finite_global_threshold), (:scsp, :finite_local_thresholds),
            (:scsp, :finite_integer_policy), (:scsp, :explicit_cost_events), (:stochastic, :finite_integer_distribution)),
        operations=(OPERATIONS..., :expected_result), profiles=(:exact_finite_stochastic,)),
    (file="src/stochastic_search.jl", test="XCSP3 constructs stochastic satisfaction policies and probability refutations",
        forms=((:scsp, :probability_frontier_refutation),),
        operations=(:generate, :validate, :verify_assignment), profiles=()),
    (file="src/stochastic_search.jl", test="XCSP3 constructs stochastic optimization models and verifies exact policies",
        forms=((:scop, :stages), (:scop, :single_integer_expected_objective),
            (:scop, :explicit_cost_events), (:scop, :projected_decision_domains)),
        operations=(OPERATIONS..., :expected_result), profiles=(:exact_finite_stochastic,)),
    (file="src/stochastic_search.jl", test="XCSP3 constructs stochastic optimization models and verifies exact policies",
        forms=((:scop, :probability_frontier_refutation),),
        operations=(:generate, :validate, :verify_assignment, :write_xml), profiles=()),
    certificate_case("stochastic_proof.jl", "XCSP3 stochastic infeasibility certificates verify rational probability frontiers",
        ((:scsp, :probability_frontier_refutation),); profile=:exact_finite_stochastic, xml_roundtrip=true),
    certificate_case("stochastic_proof.jl", "XCSP3 stochastic infeasibility certificates verify rational probability frontiers",
        ((:scop, :probability_frontier_refutation),); profile=:exact_finite_stochastic),
    certificate_case("integer_difference_proof.jl", "XCSP3 integer difference certificates verify exact rounded cycles",
        ((:solution, :integer_difference_cycle_refutation),); xml_roundtrip=true, generated_model=true, assignment_checked=true),
    certificate_case("integer_congruence_proof.jl", "XCSP3 sum congruence certificates verify affine contradictions without finite bounds",
        ((:sum, :affine_congruence_refutation),); xml_roundtrip=true, generated_model=true, assignment_checked=true),
    (file="src/weighted_search.jl", test="XCSP3 weighted finite optimization",
        forms=((:wcsp, :finite_integer_fixed_and_tabulated_costs), (:soft_constraints, :fixed_violation_cost),
            (:soft_constraints, :integer_cost_function), (:soft_constraints, :default_and_tuple_costs)),
        operations=(:read_xml, :write_xml, :verify_assignment, :expected_result), profiles=(:exact_finite_weighted,)),
    (file="src/weighted_search.jl", test="XCSP3 constructs finite weighted penalties and tabulated costs",
        forms=((:wcsp, :finite_integer_fixed_and_tabulated_costs),),
        operations=(:generate, :validate), profiles=()),
    (file="src/weighted_search.jl", test="XCSP3 constructs finite weighted penalties and tabulated costs",
        forms=((:soft_constraints, :fixed_violation_cost), (:soft_constraints, :default_and_tuple_costs)),
        operations=(:generate, :validate), profiles=()),
    (file="src/weighted_search.jl", test="XCSP3 constructs native finite violation measures",
        forms=Tuple((:soft_constraints, variant) for variant in (:integer_cost_function, :all_different_var,
            :all_different_dec, :cardinality_var, :cardinality_val, :permutation_var, :regular_var, :regular_edit,
            :conjunction_violations, :slide_violations, :change, :smooth, :sliding_sum_violations)),
        operations=(:generate, :validate), profiles=()),
    smt_case("XCSP3 SMT certifies the implicit global weighted cost",
        ((:wcsp, :unbounded_global_table_and_integer_costs), (:wcsp, :unbounded_integer_witness));
        operations=(OPERATIONS..., :expected_result)),
    (file="src/weighted_search.jl", test="XCSP3 weighted global measures and relaxed extension",
        forms=((:soft_constraints, :all_different_dec), (:soft_constraints, :conjunction_violations),
            (:soft_constraints, :slide_violations)),
        operations=(:read_xml, :verify_assignment, :expected_result), profiles=(:exact_finite_weighted,)),
    (file="src/fuzzy_search.jl", test="XCSP3 exact rational fuzzy maximin",
        forms=((:fcsp, :maximin), (:fcsp, :extensional_tuple_degrees), (:fcsp, :rational_intensional_degrees)),
        operations=(:read_xml, :write_xml, :verify_assignment, :expected_result), profiles=(:exact_finite_fuzzy,)),
    (file="src/fuzzy_search.jl", test="XCSP3 exact rational fuzzy maximin",
        forms=((:fcsp, :unary_interval_degrees),),
        operations=(:read_xml, :verify_assignment, :expected_result), profiles=(:exact_finite_fuzzy,)),
)

function requirements(entries)
    declared = Set{Key}()
    undeclared = Set{Key}()
    forms = Dict{Tuple{Symbol,Symbol},XCSP3.CoverageEntry}()
    for entry in entries
        entry.variant === :section && continue
        form = (entry.family, entry.variant)
        forms[form] = entry
        for operation in OPERATIONS
            claims = getproperty(entry, operation) ? declared : undeclared
            push!(claims, (form..., :operation, operation))
        end
        if !isempty(entry.execution_profiles)
            push!(declared, (form..., :operation, :expected_result))
            for profile in entry.execution_profiles
                push!(declared, (form..., :profile, profile))
            end
        end
    end
    return (; declared, undeclared, forms)
end

case_id(case) = (normpath(case.file), case.test)

function evidence_report(entries, cases, passed)
    (; declared, undeclared, forms) = requirements(entries)
    covered = Dict{Key,Set{Tuple{String,String}}}()
    mapped = Set{Tuple{Key,Tuple{String,String}}}()
    for case in cases
        source = case_id(case)
        claims = ((:operation, operation) for operation in case.operations)
        profiles = ((:profile, profile) for profile in case.profiles)
        for form in case.forms, (kind, name) in Iterators.flatten((claims, profiles))
            key = (form..., kind, name)
            key in declared || throw(ArgumentError("Unrecognized coverage claim $(key) in $(source)."))
            (key, source) in mapped && throw(ArgumentError("Duplicate coverage claim $(key) in $(source)."))
            push!(mapped, (key, source))
            source in passed && push!(get!(Set{Tuple{String,String}}, covered, key), source)
        end
    end
    return (; covered, unresolved=setdiff(declared, keys(covered)), undeclared, forms)
end

function passed_tests!(passed, testset::Test.DefaultTestSet, selected)
    if haskey(selected, testset.description)
        counts = Test.get_test_counts(testset)
        if iszero(counts.fails + counts.errors + counts.broken +
                counts.cumulative_fails + counts.cumulative_errors + counts.cumulative_broken) &&
                counts.passes + counts.cumulative_passes > 0
            push!(passed, selected[testset.description])
        end
    end
    for child in testset.results
        child isa Test.DefaultTestSet && passed_tests!(passed, child, selected)
    end
    return passed
end

function replay_tests(cases=CASES; root=pkgdir(XCSP3))
    has_z3 = Base.find_package("z3_jll") !== nothing
    active_cases = filter(case -> has_z3 || !get(case, :requires_z3, false), cases)
    if any(case -> get(case, :requires_z3, false), active_cases)
        @eval import z3_jll
        Base.get_extension(XCSP3, :XCSP3Z3Ext) !== nothing ||
            error("XCSP3 Z3 extension did not load for the registry evidence tests.")
    end
    ids = Set(case_id(case) for case in active_cases)
    selected = Dict(name => (file, name) for (file, name) in ids)
    length(selected) == length(ids) || throw(ArgumentError("Duplicate evidence test names across files."))
    found = Set{Tuple{String,String}}()
    run = TestItemRunner.run_tests(root; filter=item -> begin
        id = (relpath(item.filename, root), item.name)
        get(selected, item.name, nothing) == id || return false
        id in found && error("Evidence test occurs twice: $(id).")
        push!(found, id)
        return true
    end)
    passed = passed_tests!(Set{Tuple{String,String}}(), run, selected)
    missing = setdiff(Set(values(selected)), intersect(passed, found))
    isempty(missing) || error("Evidence tests did not pass or were not found: $(missing).")
    return passed
end

# Replay the same Core suites used by Pkg.test. Match each named test set
# to its own file so one passing variant cannot stand in for another.
function replay_core(; root=pkgdir(XCSP3), z3=false)
    entries = coverage_registry().entries
    sandbox = Module()
    Core.eval(sandbox, :(using Test, XCSP3))
    isdefined(sandbox, :include) || Core.eval(sandbox, :(include(p) = Base.include(@__MODULE__, p)))
    cases = NamedTuple[]
    passed = Set{Tuple{String,String}}()
    files = z3 ? ("test/core_z3.jl",) : ("test/core_variants.jl", "test/core_proofs.jl")
    for file in files
        selected = Dict{String,Tuple{String,String}}()
        for e in entries
            e.variant === :section && continue
            e.proof_only == (file == "test/core_proofs.jl") || continue
            occursin(r"^[456]\.", something(e.core_section, "")) || continue
            if z3
                profiles = filter(p -> p in (:z3_exact_affine_integer, :z3_exact_nonlinear_integer),
                    e.execution_profiles)
                isempty(profiles) && continue
                operations = (:read_xml, :verify_assignment, :expected_result)
            else
                profiles = (:finite_integer_reference,)
                operations = (OPERATIONS..., :expected_result)
            end
            name = "$(e.family) / $(e.variant)"
            haskey(selected, name) && error("Duplicate Core witness: $name")
            selected[name] = case_id((; file, test=name))
            push!(cases, (; file, test=name, forms=((e.family, e.variant),), operations, profiles))
        end
        run = @testset "$file" begin
            Base.include(sandbox, joinpath(root, file))
        end
        passed_tests!(passed, run, selected)
        missing = setdiff(Set(values(selected)), passed)
        isempty(missing) || error("Missing or unsuccessful Core witnesses: $missing")
    end
    return cases, passed
end

const HAS_PROJECTIONS = all(name -> !isnothing(Base.find_package(name)),
    ("HiGHS", "JuMP", "MathOptInterface"))
if HAS_PROJECTIONS
    include("core_projection.jl")
end

function replay_projections!(cases, passed)
    file = "test/core_projection.jl"
    selected = Dict{String,Tuple{String,String}}()
    for c in CoreProjection.variant_cases()
        entry = coverage_entry(c.family, c.variant)
        for profile in entry.execution_profiles
            occursin(r"^(jump|moi)_", String(profile)) || continue
            test = "$(c.family) / $(c.variant) / $profile"
            haskey(selected, test) && error("Duplicate projection witness $test")
            selected[test] = case_id((; file, test))
            push!(cases, (; file, test, forms=((c.family, c.variant),),
                operations=(), profiles=(profile,)))
        end
    end
    passed_tests!(passed, CoreProjection.replay(), selected)
    missing = setdiff(Set(values(selected)), passed)
    isempty(missing) || error("Missing projection witnesses $missing")
end

function replay()
    core, passed = replay_core()
    if Base.find_package("z3_jll") !== nothing
        smt, verified = replay_core(; z3=true)
        append!(core, smt)
        union!(passed, verified)
    end
    HAS_PROJECTIONS && replay_projections!(core, passed)
    union!(passed, replay_tests())
    return evidence_report(coverage_registry().entries, Iterators.flatten((CASES, core)), passed)
end

replay(cases) = evidence_report(coverage_registry().entries, cases, replay_tests(cases))

function write_report(io, report)
    println(io, "status\tfamily\tvariant\tkind\tclaim\tcore_section\tfull_section\tproof_only\ttest_file\ttest_name")
    for (status, claims) in (("verified", keys(report.covered)),
            ("unresolved", report.unresolved), ("undeclared", report.undeclared))
        for key in sort!(collect(claims); by=key -> string.(key))
            entry = report.forms[(key[1], key[2])]
            sources = haskey(report.covered, key) ? sort!(collect(report.covered[key])) : Tuple{String,String}[]
            paths = join(first.(sources), " | ")
            tests = join(last.(sources), " | ")
            println(io, join((status, key..., something(entry.core_section, ""),
                something(entry.full_section, ""), entry.proof_only, paths, tests), '\t'))
        end
    end
    return nothing
end

end

if abspath(PROGRAM_FILE) == abspath(@__FILE__)
    isempty(ARGS) || ARGS == ["--require-complete"] ||
        error("Usage: coverage_evidence.jl [--require-complete]")
    report = redirect_stdout(stderr) do
        CoverageEvidence.replay()
    end
    CoverageEvidence.write_report(stdout, report)
    if ARGS == ["--require-complete"] && !isempty(report.unresolved)
        exit(1)
    end
end
