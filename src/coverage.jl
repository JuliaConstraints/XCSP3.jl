"""
A normative XCSP3 form or section and the operations qualified for that entry.

The entry is identified by `(family, variant)`. Section entries are inventory
anchors. An empty qualification records work still required for the entry;
it does not describe the parser's tag recognition policy. Annotation metadata
profiles qualify exchange and preservation of model semantics. A proof-only entry
qualifies an inference over an existing constraint form.
"""
struct CoverageEntry
    family::Symbol
    variant::Symbol
    core_section::Union{Nothing,String}
    full_section::Union{Nothing,String}
    read_xml::Bool
    generate::Bool
    validate::Bool
    write_xml::Bool
    verify_assignment::Bool
    execution_profiles::Tuple{Vararg{Symbol}}
    proof_only::Bool
end

function CoverageEntry(family, variant, core_section, full_section, read_xml, generate, validate,
        write_xml, verify_assignment, execution_profiles; proof_only::Bool = false)
    return CoverageEntry(family, variant, core_section, full_section, read_xml, generate, validate,
        write_xml, verify_assignment, execution_profiles, proof_only)
end

const _XCSP3_CORE_SECTIONS = (
    (:boolean, "2.1"), (:integer, "2.2"), (:array, "2.3"),
    (:undefined_variables, "2.4"), (:solution, "2.5"),
    (:functional_objective, "3.1"), (:specialized_objective, "3.2"),
    (:intension, "4.1.1.1"), (:extension, "4.1.1.2"),
    (:regular, "4.1.2.1"), (:mdd, "4.1.2.2"),
    (:all_different, "4.1.3.1"), (:all_equal, "4.1.3.2"),
    (:ordered, "4.1.3.3"), (:precedence, "4.1.3.4"),
    (:sum, "4.1.4.1"), (:count, "4.1.4.2"), (:nvalues, "4.1.4.3"),
    (:cardinality, "4.1.4.4"), (:maximum, "4.1.5.1"), (:minimum, "4.1.5.2"),
    (:element, "4.1.5.3"), (:channel, "4.1.5.4"), (:no_overlap, "4.1.6.1"),
    (:cumulative, "4.1.6.2"), (:bin_packing, "4.1.6.3"), (:knapsack, "4.1.6.4"),
    (:circuit, "4.1.7.1"), (:instantiation, "4.1.8.1"),
    (:all_different_lists, "5.1.1"), (:lex_lists, "5.1.2"),
    (:all_different_matrix, "5.2.1"), (:lex_matrix, "5.2.2"), (:element_matrix, "5.2.3"),
    (:slide, "6.1"), (:group, "7.1"), (:block, "7.2"), (:view, "7.3"), (:alias, "7.4"),
    (:csp, "8.1"), (:cop, "8.2"), (:annotations, "9"),
)

const _XCSP3_FULL_SECTIONS = (
    (:variables, "2"), (:objectives, "3"),
    (:integer_and_symbolic_constraints, "4"), (:set_and_graph_constraints, "5"),
    (:continuous_constraints, "6"), (:lifted_constraints, "7"), (:meta_constraints, "8"),
    (:soft_constraints, "9"), (:reification, "10.3"),
    (:hybrid_extension, "4.1.1.3"), (:grammar, "4.1.2.2"),
    (:all_distant, "4.1.3.3"), (:balance, "4.1.4.5"), (:spread, "4.1.4.6"),
    (:deviation, "4.1.4.7"), (:sum_costs, "4.1.4.8"),
    (:maximum_arg, "4.1.5.1"), (:minimum_arg, "4.1.5.2"),
    (:permutation, "4.1.5.5"), (:stretch, "4.1.6.1"), (:flow, "4.1.6.6"),
    (:n_circuits, "4.1.7.2"), (:path, "4.1.7.3"), (:n_paths, "4.1.7.4"),
    (:tree, "4.1.7.5"), (:n_trees, "4.1.7.6"), (:clause, "4.1.8.1"),
    (:symbolic_constraints, "4.2"), (:adhoc_constraints, "4.3"),
    (:all_intersecting, "5.1.2.3"), (:range, "5.1.3.3"), (:roots, "5.1.3.4"),
    (:partition, "5.1.4.4"), (:arbo, "5.2.5"), (:n_arbos, "5.2.6"), (:n_cliques, "5.2.7"),
    (:interval, "6.2.1"), (:point, "6.2.2"), (:rcc8, "6.2.3"), (:dbd, "6.2.4"),
    (:lifted_all_distant, "7.1.3"), (:lifted_ordered, "7.1.4"), (:all_incomparable, "7.1.5"),
    (:lifted_nvalues, "7.1.6"), (:cardinality_matrix, "7.2.4"),
    (:restricted_constraints, "7.3"),
    (:seqbin, "8.3"), (:and, "8.4"), (:or, "8.6"), (:not, "8.7"),
    (:sequence, "8.2.1"),
    (:xor, "8.8"), (:iff, "8.9"), (:if_then, "8.10"), (:if_then_else, "8.11"),
    (:wcsp, "11.3.1"), (:fcsp, "11.3.2"), (:qcsp, "11.4.1"), (:qcop, "11.4.2"),
    (:scsp, "11.5.1"), (:scop, "11.5.2"), (:qualitative_reasoning, "11.6"),
    (:ncsp, "11.7.1"), (:ncop, "11.7.2"), (:distributed_csp, "11.8.1"),
    (:distributed_wcsp, "11.8.2"), (:xml_json, "D"),
)

const _XCSP3_COVERAGE_ENTRIES = (
    (CoverageEntry(family, :section, section, nothing, false, false, false, false, false, ())
     for (family, section) in _XCSP3_CORE_SECTIONS)...,
    (CoverageEntry(family, :section, nothing, section, false, false, false, false, false, ())
     for (family, section) in _XCSP3_FULL_SECTIONS)...,
    (CoverageEntry(family, variant, core, full, true, true, true, true, true,
        (:finite_integer_reference, :moi_bounded_table, :jump_bounded_table))
     for (family, variant, core, full) in (
        (:boolean, :zero_one_domain, "2.1", "2.1"),
        (:undefined_variables, :sparse_integer_array, "2.4", "2.10"),
        (:undefined_variables, :omitted_or_wildcard_useless_result, "2.4", "2.10"),
        (:group, :positional_constraint_template, "7.1", "10.1"),
        (:block, :classed_block_with_group, "7.2", "10.2"),
        (:view, :integer_expression_operand, "7.3", "10.4"),
        (:annotations, :decision_metadata, "9", "12"),
        (:annotations, :static_value_order_metadata, "9", "12")))...,
    CoverageEntry(:integer, :finite_domain, "2.2", "2.2", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine)),
    CoverageEntry(:integer, :explicit_positive_sign, "B", "B", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine)),
    CoverageEntry(:integer, :affine_implied_finite_bounds, nothing, "2.2 / 4.1.1.1 / 4.1.4.1",
        true, true, true, true, true, (:finite_integer_reference, :moi_affine, :jump_affine)),
    CoverageEntry(:integer, :affine_smt_infinite_domains, nothing, "2.2 / 4.1.1.1 / 4.1.4.1",
        true, true, true, true, true, (:z3_exact_affine_integer,)),
    CoverageEntry(:cop, :affine_unbounded_integer_objective, nothing, "2.2 / 3.1",
        true, true, true, true, true, (:z3_exact_affine_integer,)),
    (CoverageEntry(family, variant, section, section, true, true, true, true, true,
        (:finite_integer_reference, variant === :piecewise_linear_integer ?
            :z3_exact_affine_integer : :z3_exact_nonlinear_integer, :moi_bounded_table, :jump_bounded_table))
     for (family, section) in ((:intension, "4.1.1.1"), (:functional_objective, "3.1"))
     for variant in (:piecewise_linear_integer, :nonzero_variable_integer_divisor,
        :integer_nonlinear_products, :bounded_integer_exponent))...,
    (CoverageEntry(:cop, variant, nothing, "2.2 / 3.3", true, true, true, true, true,
        (:z3_exact_affine_integer,))
     for variant in (:affine_lexicographic_infinite_domains, :affine_pareto_infinite_domains))...,
    (CoverageEntry(family, variant, nothing, section, true, true, true, true, true, (:z3_exact_affine_integer,))
     for (family, variant, section) in ((:integer, :unbounded_domain, "2.2"),
        (:array, :unbounded_integer_domains, "2.9.2")))...,
    CoverageEntry(:solution, :unbounded_integer_witness, nothing, "2.11", true, true, true, true, true,
        (:z3_exact_affine_integer,)),
    CoverageEntry(:reification, :fixed_controller_structural_refutation, nothing, "10.3",
        true, true, true, true, true, (:finite_integer_reference,); proof_only = true),
    CoverageEntry(:solution, :integer_difference_cycle_refutation, nothing, "4.1.1.1 / 4.1.4.1",
        true, true, true, true, true, (:finite_integer_reference,); proof_only = true),
    CoverageEntry(:solution, :symbolic_discrete_witness, nothing, "2.11", true, true, true, true, true,
        (:finite_symbolic_reference,)),
    CoverageEntry(:solution, :projected_symbolic_witness, nothing, "2.11", true, true, true, true, true,
        (:finite_symbolic_reference,)),
    CoverageEntry(:solution, :set_discrete_witness, nothing, "2.11", true, true, true, true, true,
        (:finite_set_membership,)),
    CoverageEntry(:solution, :projected_set_witness, nothing, "2.11", true, true, true, true, true,
        (:finite_set_membership, :moi_affine_membership, :jump_affine_membership)),
    CoverageEntry(:solution, :discrete_optimum_claim, nothing, "2.11", true, true, true, true, true,
        (:finite_symbolic_reference, :finite_set_membership)),
    CoverageEntry(:solution, :weighted_integer_witness, nothing, "2.11 / 11.3.1", true, true, true, true, true,
        (:exact_finite_weighted, :z3_exact_affine_integer)),
    CoverageEntry(:solution, :fuzzy_integer_witness, nothing, "2.11 / 11.3.2", true, true, true, true, true,
        (:exact_finite_fuzzy, :z3_exact_affine_integer)),
    CoverageEntry(:solution, :projected_weighted_witness, nothing, "2.11 / 11.3.1", true, true, true, true, true,
        (:exact_finite_weighted,)),
    CoverageEntry(:solution, :projected_fuzzy_witness, nothing, "2.11 / 11.3.2", true, true, true, true, true,
        (:exact_finite_fuzzy,)),
    (CoverageEntry(:solution, variant, nothing, "2.11", true, true, true, true, true,
        (:exact_rational_affine,))
     for variant in (:affine_real_point, :affine_real_enclosure))...,
    (CoverageEntry(:solution, variant, nothing, "2.11", true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
     for variant in (:polynomial_real_point, :polynomial_real_enclosure))...,
    (CoverageEntry(:annotations, variant, nothing, "12.1", true, true, true, true, false, ())
     for variant in (:output_metadata, :variable_order_metadata, :value_order_metadata, :last_conflict_metadata))...,
    CoverageEntry(:annotations, :static_integer_search_order, "9", "12.1", true, true, true, true, true,
        (:finite_integer_reference, :exact_finite_weighted, :exact_finite_fuzzy,
            :exact_finite_distributed_simulation)),
    CoverageEntry(:annotations, :integer_last_conflict_search, nothing, "12.1", true, true, true, true, true,
        (:finite_integer_reference,)),
    CoverageEntry(:annotations, :integer_weighted_degree_search, nothing, "12.1", true, true, true, true, true,
        (:finite_integer_reference,)),
    CoverageEntry(:annotations, :integer_conflict_value_order, nothing, "12.1", true, true, true, true, true,
        (:finite_integer_reference,)),
    (CoverageEntry(:annotations, variant, nothing, "12.1", true, true, true, true, true,
        (:finite_integer_reference, :exact_finite_weighted, :exact_finite_fuzzy,
            :exact_finite_distributed_simulation))
     for variant in (:integer_lexical_variable_order, :integer_domain_size_variable_order,
        :integer_numeric_value_order, :integer_seeded_random_order, :integer_static_variable_degree,
        :integer_domain_degree_ratio, :integer_heuristic_tie_breaks, :integer_dynamic_variable_degree,
        :integer_dynamic_domain_degree_ratio, :integer_brelaz_order))...,
    (CoverageEntry(:annotations, variant, nothing, "12.1", true, true, true, true, true,
        (:finite_integer_reference,))
     for variant in (:integer_online_activity, :integer_online_impact))...,
    CoverageEntry(:annotations, :integer_composed_heuristic_ratios, nothing, "12.1",
        true, true, true, true, true, (:finite_integer_reference,)),
    CoverageEntry(:annotations, :ordered_integer_solution_output, nothing, "12.1", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :z3_exact_affine_integer)),
    CoverageEntry(:annotations, :ordered_set_solution_output, nothing, "12.1", true, true, true, true, true,
        (:finite_set_membership, :moi_affine_membership, :jump_affine_membership)),
    CoverageEntry(:annotations, :ordered_graph_solution_output, nothing, "12.1", true, true, true, true, true,
        (:finite_graph_membership, :moi_sparse_graph, :jump_sparse_graph)),
    CoverageEntry(:annotations, :integer_decision_priority, "9", "12.1", true, true, true, true, true,
        (:finite_integer_reference, :exact_finite_weighted)),
    (CoverageEntry(:annotations, variant, nothing, "12.3", true, true, true, true, false, ())
     for variant in (:preprocessing_consistency, :search_consistency_and_branching,
        :luby_restarts, :geometric_restarts))...,
    (CoverageEntry(:annotations, variant, nothing, "12.3", true, true, true, true, true,
        (:finite_integer_reference,))
     for variant in (:integer_preprocessing_fc_bc_ac_sac, :integer_search_fc_bc_ac_sac,
        :integer_binary_and_multiway_branching, :integer_luby_restart_search,
        :integer_geometric_restart_search, :integer_binary_projection_path_consistency,
        :integer_full_pairwise_consistency, :integer_conservative_dual_consistency))...,
    CoverageEntry(:annotations, :weighted_binary_full_directional_arc_consistency, nothing, "12.3",
        true, true, true, true, true, (:exact_finite_weighted,)),
    CoverageEntry(:annotations, :weighted_binary_existential_directional_arc_consistency, nothing, "12.3",
        true, true, true, true, true, (:exact_finite_weighted,)),
    CoverageEntry(:annotations, :weighted_binary_virtual_arc_consistency, nothing, "12.3",
        true, true, true, true, true, (:exact_finite_weighted,)),
    (CoverageEntry(:annotations, variant, nothing, "12.2", true, true, true, true, false, ())
     for variant in (:constraint_filtering, :default_filtering, :forward_checking_delay))...,
    (CoverageEntry(:annotations, variant, nothing, "12.2", true, true, true, true, true,
        (:finite_integer_reference,))
     for variant in (:integer_named_forward_checking, :integer_default_arc_consistency,
        :integer_forward_checking_delay, :integer_bounds_domain_consistency,
        :integer_bounds_integer_consistency, :integer_affine_bounds_real_consistency))...,
    (CoverageEntry(:all_different, variant, nothing, section, true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :z3_exact_affine_integer))
     for (variant, section) in ((:symmetric, "7.3.1"), (:symmetric_irreflexive, "7.3.2"),
        (:convex, "7.3.3")))...,
    CoverageEntry(:nvalues, :increasing, nothing, "7.3.4", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_bounded_table, :jump_bounded_table)),
    CoverageEntry(:cardinality, :increasing, nothing, "7.3.5", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_bounded_table, :jump_bounded_table)),
    CoverageEntry(:sum_costs, :all_different, nothing, "7.3.7", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_bounded_table, :jump_bounded_table)),
    (CoverageEntry(:cop, variant, nothing, "3.3", true, true, true, true, true,
        (:finite_integer_reference, :moi_objective_vector, :jump_objective_vector,))
     for variant in (:lexicographic_integer_objectives, :pareto_integer_witness))...,
    (CoverageEntry(:real, variant, nothing, section, true, true, true, true, true, (:exact_rational_affine,))
     for (variant, section) in ((:rational_interval, "2.4"), (:open_or_unbounded_interval, "2.4"),
        (:interval_union, "2.4"), (:mixed_array_domains, "2.9.2"), (:domain_alias, "10.5")))...,
    CoverageEntry(:real, :bounded_extended_precision_interval, nothing, "2.4",
        true, true, true, true, true, (:exact_rational_affine, :cbls_affine_verified_witness)),
    CoverageEntry(:real, :bounded_exact_rational_interval, nothing, "2.4",
        true, true, true, true, true, (:exact_rational_affine, :cbls_affine_verified_witness)),
    CoverageEntry(:real, :affine_implied_finite_bounds, nothing, "2.4 / 6.1.1",
        true, true, true, true, true, (:exact_rational_affine, :cbls_affine_verified_witness)),
    CoverageEntry(:real, :coupled_affine_implied_finite_bounds, nothing, "2.4 / 6.1.1",
        true, true, true, true, true, (:exact_rational_affine, :cbls_affine_verified_witness)),
    CoverageEntry(:real, :disjunctive_affine_implied_finite_bounds, nothing, "2.4 / 6.1.1",
        true, true, true, true, true, (:exact_rational_affine, :cbls_affine_verified_witness)),
    CoverageEntry(:real, :mixed_finite_integer_domains, nothing, "2.2 / 2.4",
        true, true, true, true, true, (:exact_rational_affine,)),
    CoverageEntry(:slide, :real_intensional_windows, nothing, "6.1.1 / 8.1",
        true, true, true, true, true, (:exact_rational_affine, :z3_exact_polynomial_satisfaction)),
    CoverageEntry(:slide, :real_reified_circular_multiple_lists, nothing, "6.1.1 / 8.1 / 10.3",
        true, true, true, true, true, (:exact_rational_affine,)),
    CoverageEntry(:seqbin, :real_windows_integer_violation_count, nothing, "6.1.1 / 8.3",
        true, true, true, true, true, (:exact_rational_affine, :z3_exact_polynomial_optimization)),
    CoverageEntry(:soft_constraints, :real_fixed_penalty_explicit_cost, nothing, "6.1 / 9.1",
        true, true, true, true, true, (:exact_rational_affine, :z3_exact_polynomial_optimization)),
    CoverageEntry(:soft_constraints, :real_nested_logical_fixed_cost, nothing, "6.1 / 8.5 / 9.1",
        true, true, true, true, true, (:z3_exact_polynomial_optimization,)),
    CoverageEntry(:soft_constraints, :real_slide_fixed_penalty_explicit_cost, nothing, "6.1 / 8.1 / 9.1",
        true, true, true, true, true, (:exact_rational_affine,)),
    CoverageEntry(:soft_constraints, :real_explicit_cost_set_membership, nothing, "6.1 / 9.1",
        true, true, true, true, true, (:exact_rational_affine, :z3_exact_polynomial_optimization)),
    CoverageEntry(:intension, :real_finite_domain_power_exponents, nothing, "6.1.1",
        true, true, true, true, true, (:z3_exact_polynomial_optimization,)),
    CoverageEntry(:intension, :real_finite_domain_root_degrees, nothing, "6.1.1",
        true, true, true, true, true, (:z3_exact_polynomial_optimization,)),
    CoverageEntry(:intension, :real_hyperbolic_shared_or_opposite_arguments, nothing, "6.1.1",
        true, true, true, true, true, (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:intension, :real_hyperbolic_sum_bounds, nothing, "6.1.1",
        true, true, true, true, true, (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:intension, :real_hyperbolic_square_difference, nothing, "6.1.1",
        true, true, true, true, true, (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:intension, :real_trigonometric_square_sum, nothing, "6.1.1",
        true, true, true, true, true, (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:intension, :real_sine_cosine_phase_equivalence, nothing, "6.1.1",
        true, true, true, true, true, (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:intension, :real_certified_trig_branch_endpoints, nothing, "6.1.1",
        true, true, true, true, true, (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:intension, :real_exponential_rational_root, nothing, "6.1.1",
        true, true, true, true, false, (:exact_rational_transcendental_interval,)),
    CoverageEntry(:intension, :real_exponential_rational_comparison, nothing, "6.1.1",
        true, true, true, true, false, (:exact_rational_transcendental_interval,)),
    CoverageEntry(:intension, :real_exponential_multivariate_affine_comparison, nothing, "6.1.1",
        true, true, true, true, false, (:exact_rational_transcendental_interval,)),
    CoverageEntry(:intension, :real_logarithmic_objective_bound, nothing, "6.1.1 / 8",
        true, true, true, true, false, (:exact_rational_transcendental_interval,)),
    CoverageEntry(:intension, :real_logarithm_power_related_bases, nothing, "6.1.1",
        true, true, true, true, true, (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:intension, :real_binary_variable_predicate, nothing, "6.1.1 / B",
        true, true, true, true, true,
        (:exact_rational_affine, :z3_exact_polynomial_optimization, :cbls_affine_verified_witness)),
    CoverageEntry(:intension, :real_affine_numeric_conditional_comparison, nothing, "6.1.1 / B",
        true, true, true, true, true, (:exact_rational_affine,)),
    CoverageEntry(:intension, :real_affine_magnitude_comparison, nothing, "6.1.1 / 4.1.1.1",
        true, true, true, true, true, (:exact_rational_affine,)),
    CoverageEntry(:intension, :real_affine_extremum_comparison, nothing, "6.1.1 / B",
        true, true, true, true, true, (:exact_rational_affine,)),
    (CoverageEntry(:intension, variant, nothing, "6.1.1",
        true, true, true, true, true, (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
     for variant in (:real_transcendental_difference_to_zero, :real_positive_transcendental_quotient_to_one,
        :real_atan_sum_angle_threshold, :real_atan_sum_variable_threshold, :real_asin_sum_half_pi,
        :real_acos_sum_half_pi, :real_asin_acos_sum_half_pi,
        :real_inverse_trigonometric_sum_identity))...,
    (CoverageEntry(:soft_constraints, variant, nothing, section, true, true, true, true, true,
        (:exact_rational_affine, :z3_exact_polynomial_optimization))
     for (variant, section) in ((:real_slide_counted_cost, "6.1 / 9.4.2"),
        (:real_conjunction_counted_cost, "6.1 / 9.4.1")))...,
    (CoverageEntry(:reification, variant, nothing, "10.3", true, true, true, true, true,
        (:exact_rational_affine,))
     for variant in (:real_affine_from, :real_affine_to))...,
    CoverageEntry(:reification, :real_affine_full, nothing, "10.3", true, true, true, true, true,
        (:exact_rational_affine, :cbls_affine_verified_witness)),
    CoverageEntry(:reification, :real_polynomial_full, nothing, "10.3", true, true, true, true, true,
        (:z3_exact_polynomial_optimization,)),
    (CoverageEntry(:intension, variant, nothing, "6.1.1", true, true, true, true, true,
        (:exact_rational_affine, :cbls_affine_verified_witness))
     for variant in (:real_affine_xor, :real_affine_iff))...,
    (CoverageEntry(family, :real_affine_children, nothing, section, true, true, true, true, true,
        (:exact_rational_affine,))
     for (family, section) in ((:and, "8.5"), (:or, "8.6"), (:not, "8.7"),
        (:xor, "8.8"), (:iff, "8.9"), (:if_then, "8.10"), (:if_then_else, "8.11")))...,
    (CoverageEntry(family, :real_polynomial_children, nothing, section, true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
     for (family, section) in ((:and, "8.5"), (:or, "8.6"), (:not, "8.7"),
        (:xor, "8.8"), (:iff, "8.9"), (:if_then, "8.10"), (:if_then_else, "8.11")))...,
    (CoverageEntry(family, variant, nothing, section, true, true, true, true, true, (:exact_rational_affine,))
     for (family, variant, section) in ((:intension, :real_affine, "6.1.1"), (:sum, :real_affine, "6.1.2"),
        (:ncsp, :rational_affine, "11.7.1"), (:ncop, :rational_affine, "11.7.2")))...,
    CoverageEntry(:sum, :real_variable_coefficients, nothing, "6.1.2", true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:sum, :real_polynomial_operands, nothing, "6.1.2", true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:element, :real_indexed_selection, nothing, "4.1.5.3", true, true, true, true, true,
        (:exact_rational_affine, :z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:element, :real_list_membership, nothing, "4.1.5.3", true, true, true, true, true,
        (:exact_rational_affine, :z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:element, :real_indexed_matrix_selection, nothing, "5.2.3", true, true, true, true, true,
        (:exact_rational_affine, :z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:extension, :real_rational_point_tables, nothing, "4.1.1.2", true, true, true, true, true,
        (:exact_rational_affine, :z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:hybrid_extension, :real_column_relations, nothing, "4.1.1.3", true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:instantiation, :real_rational_values, nothing, "4.1.8.1", true, true, true, true, true,
        (:exact_rational_affine, :z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:all_different_lists, :real_tuple_exceptions, nothing, "7.1.1.1", true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:all_different_matrix, :real_row_and_column_distinctness, nothing, "7.2.1", true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:nvalues, :real_distinct_scalar_values, nothing, "4.1.4.3", true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:nvalues, :real_rational_exceptions, nothing, "4.1.4.3", true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:count, :real_scalar_occurrences, nothing, "4.1.4.2", true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:cardinality, :real_scalar_occurrences, nothing, "4.1.4.4", true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:cardinality_matrix, :real_rational_occurrences, nothing, "7.2.4", true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:precedence, :real_explicit_integer_values, nothing, "4.1.3.4", true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:precedence, :real_explicit_rational_values, nothing, "4.1.3.4", true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:balance, :real_occurrence_frequencies, nothing, "4.1.4.5", true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:permutation, :real_multiset_and_mapping, nothing, "4.1.5.5 / 7.3.6", true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:flow, :real_balances_capacities_and_costs, nothing, "4.1.6.6", true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:flow, :real_rational_capacity_intervals, nothing, "4.1.6.6", true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:sum_costs, :real_explicit_cost_groups, nothing, "4.1.4.8", true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:stretch, :real_rational_runs, nothing, "4.1.6.1", true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:regular, :real_rational_transition_labels, nothing, "4.1.2.1", true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:mdd, :real_rational_layered_paths, nothing, "4.1.2.3", true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:grammar, :real_context_free_rational_terminals, nothing, "4.1.2.2", true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:all_incomparable, :real_product_order_lists, nothing, "7.1.5.1", true, true, true, true, true,
        (:exact_rational_affine, :z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:all_equal, :real_list_and_multiset_exceptions, nothing, "7.1.2", true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    (CoverageEntry(family, :real_scalar_dispersion, nothing, section, true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
     for (family, section) in ((:spread, "4.1.4.6"), (:deviation, "4.1.4.7")))...,
    CoverageEntry(:ordered, :real_scalar_lengths, nothing, "4.1.3.4", true, true, true, true, true,
        (:exact_rational_affine, :z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:all_distant, :real_scalar_distance, nothing, "4.1.3.3", true, true, true, true, true,
        (:exact_rational_affine, :z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:lifted_all_distant, :real_list_hamming_distance, nothing, "7.1.3.1", true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:lex_lists, :real_scalar_lists, nothing, "7.1.4.1", true, true, true, true, true,
        (:exact_rational_affine, :z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:lex_matrix, :real_row_and_column_order, nothing, "7.2.2", true, true, true, true, true,
        (:exact_rational_affine, :z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:no_overlap, :real_scalar_tasks, nothing, "4.1.6.2", true, true, true, true, true,
        (:exact_rational_affine, :z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:no_overlap, :real_boxes, nothing, "4.1.6.2", true, true, true, true, true,
        (:exact_rational_affine, :z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:no_overlap, :real_literal_dimensions, nothing, "4.1.6.2", true, true, true, true, true,
        (:exact_rational_affine, :z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:cumulative, :real_single_resource_tasks, nothing, "4.1.6.3", true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:cumulative, :real_indexed_machines, nothing, "4.1.6.3", true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:bin_packing, :real_uniform_condition, nothing, "4.1.6.4", true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:bin_packing, :real_indexed_load_conditions, nothing, "4.1.6.4", true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:knapsack, :real_weighted_quantities, nothing, "4.1.6.5", true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    (CoverageEntry(family, :real_scalar_exceptions, nothing, section, true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
     for (family, section) in ((:all_different, "4.1.3.1"), (:all_equal, "4.1.3.2")))...,
    (CoverageEntry(family, :real_scalar_extremum, nothing, section, true, true, true, true, true,
        (:exact_rational_affine, :z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
     for (family, section) in ((:maximum, "4.1.5.1"), (:minimum, "4.1.5.2")))...,
    (CoverageEntry(family, :real_rational_conditions, nothing, section, true, true, true, true, true,
        (:exact_rational_affine, :z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
     for (family, section) in ((:maximum, "4.1.5.1"), (:minimum, "4.1.5.2")))...,
    (CoverageEntry(family, :real_extremum_indices, nothing, section, true, true, true, true, true,
        (:exact_rational_affine, :z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization))
     for (family, section) in ((:maximum_arg, "4.1.5.1"), (:minimum_arg, "4.1.5.2")))...,
    (CoverageEntry(family, variant, nothing, section, true, true, true, true, true, (:z3_exact_polynomial_satisfaction,))
     for (family, variant, section) in ((:intension, :polynomial_real_predicate, "6.1.1"),
        (:intension, :real_quotient_with_defined_denominator, "6.1.1"),
        (:intension, :bounded_negative_integer_real_power, "6.1.1"),
        (:intension, :direct_fixed_degree_real_root_comparison, "6.1.1"),
        (:intension, :shifted_fixed_degree_real_root_comparison, "6.1.1"),
        (:intension, :exact_transcendental_comparison_reductions, "6.1.1"),
        (:intension, :real_named_constant_comparison_reductions, "6.1.1"),
        (:intension, :real_exact_logarithmic_constants, "6.1.1"),
        (:intension, :real_shared_variable_logarithm_base, "6.1.1"),
        (:intension, :real_variable_logarithm_base_rational_threshold, "6.1.1"),
        (:intension, :real_variable_base_logarithmic_sums, "6.1.1"),
        (:intension, :real_rationally_weighted_logarithmic_sums, "6.1.1"),
        (:intension, :real_shared_positive_power_base, "6.1.1"),
        (:intension, :real_shared_power_exponent_positive_bases, "6.1.1"),
        (:intension, :real_rational_pi_angles, "6.1.1"),
        (:intension, :real_arcsine_arctangent_comparison, "6.1.1"),
        (:intension, :real_arccosine_cross_comparison, "6.1.1"),
        (:intension, :real_principal_trigonometric_comparisons, "6.1.1"),
        (:intension, :real_shifted_trigonometric_comparisons, "6.1.1"),
        (:intension, :real_cross_trigonometric_compositions, "6.1.1"),
        (:intension, :fixed_degree_radicals_in_arithmetic, "6.1.1"),
        (:intension, :constant_rational_real_power, "6.1.1"),
        (:intension, :bounded_affine_real_remainder, "6.1.1"),
        (:ncsp, :polynomial_algebraic_witness, "11.7.1")))...,
    CoverageEntry(:intension, :bounded_affine_product_real_remainder_dividend, nothing, "6.1.1 / B",
        true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    CoverageEntry(:intension, :bounded_polynomial_real_remainder_operands, nothing, "6.1.1 / B",
        true, true, true, true, true,
        (:z3_exact_polynomial_satisfaction, :z3_exact_polynomial_optimization)),
    (CoverageEntry(family, :symbolic_labels, nothing, "4.2", true, true, true, true, true,
        (:finite_symbolic_reference,)) for family in (:regular, :mdd))...,
    CoverageEntry(:count, :symbolic_values, nothing, "4.2", true, true, true, true, true,
        (:finite_symbolic_reference,)),
    CoverageEntry(:nvalues, :symbolic_exceptions, nothing, "4.2", true, true, true, true, true,
        (:finite_symbolic_reference,)),
    CoverageEntry(:grammar, :symbolic_terminals, nothing, "4.2", true, true, true, true, true,
        (:finite_symbolic_reference,)),
    CoverageEntry(:cardinality, :symbolic_occurrences, nothing, "4.2", true, true, true, true, true,
        (:finite_symbolic_reference,)),
    CoverageEntry(:cardinality_matrix, :symbolic_occurrences, nothing, "7.2.4", true, true, true, true, true,
        (:finite_symbolic_reference,)),
    CoverageEntry(:precedence, :symbolic_explicit_order, nothing, "4.2", true, true, true, true, true,
        (:finite_symbolic_reference,)),
    (CoverageEntry(family, :symbolic_value_selection, nothing, "4.2", true, true, true, true, true,
        (:finite_symbolic_reference,)) for family in (:element, :element_matrix))...,
    CoverageEntry(:all_different_matrix, :symbolic_exceptions, nothing, "4.2 / 7.2.1",
        true, true, true, true, true, (:finite_symbolic_reference,)),
    CoverageEntry(:all_different_lists, :symbolic_tuple_exceptions, nothing, "4.2 / 7.1.1.1",
        true, true, true, true, true, (:finite_symbolic_reference,)),
    CoverageEntry(:all_equal, :symbolic_lifted_collections, nothing, "7.1.2",
        true, true, true, true, true, (:finite_symbolic_reference,)),
    CoverageEntry(:nvalues, :symbolic_lifted_collections, nothing, "7.1.6",
        true, true, true, true, true, (:finite_symbolic_reference,)),
    CoverageEntry(:all_different, :symbolic_lifted_sets_multisets, nothing, "7.1.1.2 / 7.1.1.3",
        true, true, true, true, true, (:finite_symbolic_reference,)),
    CoverageEntry(:specialized_objective, :real_weighted_extrema, nothing, "3.2",
        true, true, true, true, true, (:exact_rational_affine, :z3_exact_polynomial_optimization)),
    CoverageEntry(:specialized_objective, :real_weighted_nvalues, nothing, "3.2",
        true, true, true, true, true, (:z3_exact_polynomial_optimization,)),
    CoverageEntry(:specialized_objective, :real_variable_weights, nothing, "3.2",
        true, true, true, true, true, (:z3_exact_polynomial_optimization,)),
    CoverageEntry(:specialized_objective, :real_mixed_weights, nothing, "3.2",
        true, true, true, true, true, (:z3_exact_polynomial_optimization,)),
    CoverageEntry(:specialized_objective, :real_lexicographic_terms, nothing, "3.2",
        true, true, true, true, true, (:z3_exact_polynomial_multiobjective,)),
    CoverageEntry(:specialized_objective, :real_polynomial_objective_terms, nothing, "3.2",
        true, true, true, true, true, (:z3_exact_polynomial_optimization, :z3_exact_polynomial_multiobjective)),
    (CoverageEntry(:ncop, variant, nothing, "11.7.2", true, true, true, true, true,
        (:z3_exact_polynomial_optimization,))
     for variant in (:attained_scalar_polynomial_cost, :path_certified_open_bound,
        :quantified_conditional_objective_bound,
        :path_certified_quadratic_open_bound,
        :path_certified_quadratic_unboundedness,
        :path_certified_coupled_unboundedness,
        :path_certified_guarded_quotient_bound, :path_certified_removable_quotient_bound,
        :path_certified_unboundedness, :path_certified_pole_unboundedness,
        :path_certified_bound_with_radical_auxiliaries))...,
    (CoverageEntry(:ncop, variant, nothing, "11.7.2", true, true, true, true, true,
        (:z3_exact_polynomial_multiobjective,))
     for variant in (:lexicographic_objective_priorities, :pareto_nondominated_witness))...,
    (CoverageEntry(family, variant, nothing, section, true, true, true, true, true, (:exact_temporal_difference_graph,);
        proof_only = variant in (:prefix_cycle_certificate, :temporal_cycle_certificate))
     for (family, variant, section) in ((:point, :implicit_domain, "2.8"), (:interval, :implicit_domain, "2.8"),
        (:point, :base_relation_union, "6.2.2"), (:interval, :allen_relation_union, "6.2.1"),
        (:dbd, :unary_interval_union, "6.2.4"), (:dbd, :binary_interval_union, "6.2.4"),
        (:qualitative_reasoning, :allen_intervals, "11.6.1"), (:qualitative_reasoning, :points, "11.6.2"),
        (:tcsp, :rational_difference_network, "11.6.4"),
        (:tcsp, :prefix_cycle_certificate, "11.6.4"),
        (:qualitative_reasoning, :temporal_cycle_certificate, "11.6.1 / 11.6.2")))...,
    (CoverageEntry(family, variant, nothing, section, true, true, true, true, true, (:exact_rcc8_atomic,);
        proof_only = variant === :rcc8_refutation_certificate)
     for (family, variant, section) in ((:region, :implicit_domain, "2.8"), (:rcc8, :base_relation_union, "6.2.3"),
        (:qualitative_reasoning, :rcc8_atomic_scenario, "11.6.3"),
        (:qualitative_reasoning, :rcc8_refutation_certificate, "11.6.3")))...,
    (CoverageEntry(family, variant, nothing, section, true, true, true, true, true, (:exact_finite_weighted,))
     for (family, variant, section) in ((:wcsp, :finite_integer_fixed_and_tabulated_costs, "11.3.1"),
        (:soft_constraints, :fixed_violation_cost, "9.2"), (:soft_constraints, :integer_cost_function, "9.3.1"),
        (:soft_constraints, :default_and_tuple_costs, "9.3.2")))...,
    (CoverageEntry(:soft_constraints, variant, nothing, "9.4.3", true, true, true, true, true,
        (:exact_finite_weighted, :finite_integer_reference, :moi_affine, :jump_affine,
            :moi_bounded_table, :jump_bounded_table,
            :z3_exact_affine_integer))
     for variant in (:all_different_var, :all_different_dec))...,
    (CoverageEntry(:soft_constraints, variant, nothing, "9.4.4", true, true, true, true, true,
        (:exact_finite_weighted, :finite_integer_reference, :moi_affine, :jump_affine,
            :moi_bounded_table, :jump_bounded_table, :z3_exact_affine_integer))
     for variant in (:cardinality_var, :cardinality_val))...,
    CoverageEntry(:soft_constraints, :permutation_var, nothing, "9.4.6", true, true, true, true, true,
        (:exact_finite_weighted, :finite_integer_reference, :moi_affine, :jump_affine,
            :moi_bounded_table, :jump_bounded_table, :z3_exact_affine_integer)),
    (CoverageEntry(:soft_constraints, variant, nothing, section, true, true, true, true, true,
        (:exact_finite_weighted, :finite_integer_reference, :moi_affine, :jump_affine,
            :moi_bounded_table, :jump_bounded_table, :z3_exact_affine_integer))
     for (variant, section) in ((:regular_var, "9.4.5"), (:regular_edit, "9.4.5")))...,
    CoverageEntry(:soft_constraints, :slide_violations, nothing, "9.4.2", true, true, true, true, true,
        (:exact_finite_weighted, :finite_integer_reference, :moi_affine, :jump_affine,
         :moi_window_tables, :jump_window_tables,
         :moi_bounded_table, :jump_bounded_table, :z3_exact_affine_integer)),
    (CoverageEntry(:soft_constraints, variant, nothing, "8.2.3 / 9.4.2", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_window_tables, :jump_window_tables))
     for variant in (:change, :smooth))...,
    CoverageEntry(:soft_constraints, :sliding_sum_violations, nothing, "9.4.2", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_window_tables, :jump_window_tables)),
    CoverageEntry(:soft_constraints, :conjunction_violations, nothing, "9.4.1", true, true, true, true, true,
        (:exact_finite_weighted, :finite_integer_reference, :moi_affine, :jump_affine,
         :moi_bounded_table, :jump_bounded_table)),
    (CoverageEntry(:soft_constraints, variant, nothing, section, true, true, true, true, true,
        (:finite_integer_reference, :moi_bounded_table, :jump_bounded_table, :z3_exact_affine_integer))
     for (variant, section) in ((:fixed_violation_condition, "9.2"),
        (:intension_explicit_cost, "9.3.1"), (:extension_explicit_cost, "9.3.2")))...,
    CoverageEntry(:soft_constraints, :reified_cost_condition, nothing, "10.3", true, true, true, true, true,
        (:finite_integer_reference, :moi_bounded_table, :jump_bounded_table, :exact_finite_weighted,
            :exact_finite_distributed_simulation)),
    CoverageEntry(:soft_constraints, :nested_explicit_cost_predicate, nothing, "8.4 / 9.4.1 / 10.3",
        true, true, true, true, true,
        (:finite_integer_reference, :moi_bounded_table, :jump_bounded_table, :exact_finite_weighted,
            :exact_finite_distributed_simulation)),
    (CoverageEntry(:fcsp, variant, nothing, "11.3.2", true, true, true, true, true, (:exact_finite_fuzzy,))
     for variant in (:unary_interval_degrees, :extensional_tuple_degrees, :rational_intensional_degrees, :maximin))...,
    CoverageEntry(:precedence, :unbounded_implicit_order, nothing, "4.1.3.5",
        true, true, true, true, true, (:z3_exact_affine_integer,)),
    CoverageEntry(:soft_constraints, :unbounded_unary_cost_intervals, nothing, "9.3.2",
        true, true, true, true, true, (:z3_exact_affine_integer,)),
    (CoverageEntry(family, :unbounded_integer_witness, nothing, section, true, true, true, true, true,
        (:z3_exact_affine_integer,))
     for (family, section) in ((:wcsp, "11.3.1"), (:fcsp, "11.3.2")))...,
    CoverageEntry(:wcsp, :unbounded_global_table_and_integer_costs, nothing, "11.3.1",
        true, true, true, true, true, (:z3_exact_affine_integer,)),
    CoverageEntry(:fcsp, :unbounded_scaled_rational_maximin, nothing, "11.3.2",
        true, true, true, true, true, (:z3_exact_affine_integer,)),
    CoverageEntry(:fcsp, :finite_divisor_and_variable_remainder, nothing, "11.3.2",
        true, true, true, true, true, (:z3_exact_affine_integer,)),
    (CoverageEntry(:fcsp, variant, nothing, "11.3.2", true, true, true, true, true,
        (:z3_exact_affine_integer,))
     for variant in (:unbounded_exact_rational_roots, :finite_controls_for_roots_and_powers,
        :negative_rational_power_with_finite_base, :finitely_valued_composite_operands,
        :finitely_valued_remainders_on_infinite_domains, :finitely_valued_extrema_on_infinite_domains,
        :finitely_valued_extrema_with_signed_products, :fractional_predicates_with_unbounded_divisors,
        :fractional_predicates_with_conditionals_and_extrema, :fixed_affine_quotients,
        :fractional_degrees_by_strict_improvement, :negative_constant_powers_on_unbounded_domains,
        :fixed_radicals_with_variable_denominators, :finite_radical_controls_with_infinite_bases))...,
    (CoverageEntry(:qcsp, variant, nothing, "11.4.1", true, true, true, true, true, (:exact_finite_quantified,))
     for variant in (:unrestricted_finite_blocks, :restricted_finite_blocks, :strategy_and_counterstrategy,
        :explicit_cost_predicates, :projected_unused_domains))...,
    (CoverageEntry(:qcop, variant, nothing, "11.4.2", true, true, true, true, true, (:exact_finite_quantified_optimization,))
     for variant in (:finite_nested_preferences, :rational_aggregates, :optimal_strategy,
        :explicit_cost_predicates, :terminal_existential_constant_element_bound, :projected_existential_domains))...,
    (CoverageEntry(family, variant, nothing, section, true, true, true, true, true, (:exact_finite_stochastic,))
     for (family, variant, section) in ((:stochastic, :finite_integer_distribution, "2.7"),
        (:scsp, :finite_global_threshold, "11.5.1"), (:scsp, :finite_local_thresholds, "11.5.1"),
        (:scsp, :finite_integer_policy, "11.5.1"), (:scsp, :explicit_cost_events, "11.5.1"),
        (:scop, :single_integer_expected_objective, "11.5.2"), (:scop, :explicit_cost_events, "11.5.2"),
        (:scop, :projected_decision_domains, "11.5.2")))...,
    (CoverageEntry(family, :probability_frontier_refutation, nothing, section, true, true, true, true, true,
        (:exact_finite_stochastic,); proof_only = true)
     for (family, section) in ((:scsp, "11.5.1"), (:scop, "11.5.2")))...,
    (CoverageEntry(:stochastic, variant, nothing, section, true, true, true, true, true, (:exact_finite_stochastic,))
     for (variant, section) in ((:finite_scalar_symbolic_distribution, "2.7"),
        (:finite_symbolic_array_distribution, "2.7 / 2.9")))...,
    (CoverageEntry(:distributed_csp, variant, nothing, "11.8.1", true, true, true, true, true,
        (:exact_finite_distributed_simulation,))
     for variant in (:integer_agent_states, :symbolic_agent_states, :directed_scope_routes,
        :projected_agent_states))...,
    (CoverageEntry(family, :unbounded_integer_agent_states, nothing, section, true, true, true, true, true,
        (:z3_exact_affine_integer,)) for (family, section) in
        ((:distributed_csp, "11.8.1"), (:distributed_wcsp, "11.8.2")))...,
    CoverageEntry(:intension, :symbolic_equality, nothing, "4.2", true, true, true, true, true,
        (:finite_symbolic_reference, :moi_affine, :jump_affine, :exact_finite_distributed_simulation)),
    CoverageEntry(:intension, :symbolic_equality_reification, nothing, "4.2 / 10.3", true, true, true, true, true,
        (:finite_symbolic_reference, :moi_affine, :jump_affine)),
    (CoverageEntry(:distributed_wcsp, variant, nothing, "11.8.2", true, true, true, true, true,
        (:exact_finite_distributed_simulation,))
     for variant in (:finite_integer_costs, :routed_cost_conditions))...,
    CoverageEntry(:distributed_wcsp, :projected_agent_states, nothing, "11.8.2", true, true, true, true, true,
        (:exact_finite_distributed_simulation, :z3_exact_affine_integer)),
    (CoverageEntry(family, variant, nothing, section, true, true, true, true, true, (profile,))
     for (family, variant, section, profile) in (
        (:qcsp, :quantifier_prefix, "11.4.1", :exact_finite_quantified),
        (:qcop, :quantifier_prefix, "11.4.2", :exact_finite_quantified_optimization),
        (:scsp, :stages, "11.5.1", :exact_finite_stochastic),
        (:scop, :stages, "11.5.2", :exact_finite_stochastic),
        (:distributed_csp, :agents, "11.8.1", :exact_finite_distributed_simulation),
        (:distributed_wcsp, :agents, "11.8.2", :exact_finite_distributed_simulation)))...,
    (CoverageEntry(:set_variables, variant, nothing, section, true, true, true, true, true,
        (:finite_set_membership, :moi_affine_membership, :jump_affine_membership))
     for (variant, section) in ((:integer_bounds, "2.5"),
        (:mixed_array_domains, "2.9.2"), (:domain_alias, "10.5"), (:empty_domain, "2.10")))...,
    CoverageEntry(:set_variables, :symbolic_bounds, nothing, "2.5", true, true, true, true, true,
        (:finite_set_membership, :moi_affine_membership, :jump_affine_membership)),
    (CoverageEntry(family, variant, nothing, section, true, true, true, true, true,
        (:finite_set_membership, :moi_affine_membership, :jump_affine_membership))
     for (family, variant, section) in ((:partition, :set_target, "5.1.4.4"),
        (:all_intersecting, :set_cardinality_comparison, "5.1.2.3"),
        (:all_different, :set_list, "5.1.2.1"), (:ordered, :set_inclusion, "5.1.2.4")))...,
    (CoverageEntry(family, variant, nothing, section, true, true, true, true, true,
        (:finite_set_membership, :moi_affine_membership, :jump_affine_membership))
     for (family, variant, section) in ((:all_intersecting, :set_disjoint, "5.1.2.3"),
        (:all_intersecting, :set_overlapping, "5.1.2.3"), (:all_equal, :set_list, "5.1.2.2")))...,
    (CoverageEntry(family, :set_list_exceptions, nothing, section, true, true, true, true, true,
        (:finite_set_membership, :moi_affine_membership, :jump_affine_membership))
     for (family, section) in ((:all_different, "5.1.2.1"), (:all_equal, "5.1.2.2")))...,
    CoverageEntry(:ordered, :set_bounds, nothing, "5.1.2.4", true, true, true, true, true,
        (:finite_set_membership, :moi_affine_membership, :jump_affine_membership)),
    CoverageEntry(:ordered, :set_indicator, nothing, "5.1.2.4", true, true, true, true, true,
        (:finite_set_membership, :moi_affine_membership, :jump_affine_membership)),
    CoverageEntry(:ordered, :set_indicator_lists, nothing, "5.1.2.4", true, true, true, true, true,
        (:finite_set_membership, :moi_affine_membership, :jump_affine_membership)),
    CoverageEntry(:functional_objective, :set_cardinality, nothing, "3.1 / 5.1.1.1",
        true, true, true, true, true, (:finite_set_membership, :moi_affine_membership, :jump_affine_membership)),
    CoverageEntry(:functional_objective, :affine_set_cardinalities, nothing, "3.1 / 5.1.1.1",
        true, true, true, true, true, (:finite_set_membership, :moi_affine_membership, :jump_affine_membership)),
    CoverageEntry(:functional_objective, :set_algebra_cardinalities, nothing, "3.1 / 5.1.1.1",
        true, true, true, true, true, (:finite_set_membership, :moi_affine_membership, :jump_affine_membership)),
    CoverageEntry(:functional_objective, :integer_set_extrema, nothing, "3.1 / 5.1.1.1",
        true, true, true, true, true, (:finite_set_membership, :moi_affine_membership, :jump_affine_membership)),
    CoverageEntry(:all_intersecting, :set_cardinality_interval, nothing, "5.1.2.3", true, true, true, true, true,
        (:finite_set_membership, :moi_affine_membership, :jump_affine_membership)),
    CoverageEntry(:all_intersecting, :set_cardinality_membership, nothing, "5.1.2.3", true, true, true, true, true,
        (:finite_set_membership, :moi_affine_membership, :jump_affine_membership)),
    (CoverageEntry(:intension, variant, nothing, "5.1.1.1", true, true, true, true, true,
        (:finite_set_membership, :moi_bounded_table, :jump_bounded_table))
     for variant in (:set_cardinality_and_extrema, :set_membership_and_disjointness, :set_inclusion_and_equality,
        :set_algebra, :set_hull_and_convexity, :symbolic_set_algebra))...,
    (CoverageEntry(family, variant, nothing, section, true, true, true, true, true,
        (:finite_set_membership, :moi_affine_membership, :jump_affine_membership))
     for (family, variant, section) in ((:element, :set_literal_member, "5.1.4.1"),
        (:element, :set_variable_member, "5.1.4.1"), (:precedence, :set_first_occurrence, "5.1.4.3"),
        (:precedence, :set_first_occurrence_covered, "5.1.4.3")))...,
    (CoverageEntry(:element, variant, nothing, "5.1.4.1", true, true, true, true, true,
        (:finite_set_membership, :moi_bounded_table, :jump_bounded_table))
     for variant in (:indexed_set_literal, :indexed_set_variable))...,
    (CoverageEntry(:channel, variant, nothing, "5.1.4.2", true, true, true, true, true,
        (:finite_set_membership, :moi_affine_membership, :jump_affine_membership))
     for variant in (:boolean_set_channel, :inverse_set_channel, :shifted_unequal_set_lists))...,
    (CoverageEntry(:channel, variant, nothing, "5.1.4.2", true, true, true, true, true,
        (:finite_set_membership, :moi_bounded_table, :jump_bounded_table))
     for variant in (:integer_set_channel, :singleton_integer_set_channel))...,
    (CoverageEntry(family, variant, nothing, section, true, true, true, true, true,
        (:finite_set_membership, :moi_affine_membership, :jump_affine_membership))
     for (family, variant, section) in (
        (:sum, :set_indexed_coefficients, "5.1.3.1"), (:sum, :set_shifted_coefficients, "5.1.3.1"),
        (:count, :integer_set_literal_targets, "5.1.3.2"), (:count, :integer_set_variable_targets, "5.1.3.2"),
        (:count, :empty_set_target, "5.1.3.2"), (:count, :symbolic_set_literal_targets, "5.1.3.2")))...,
    (CoverageEntry(:cardinality_matrix, variant, nothing, "7.2.4", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine))
     for variant in (:explicit_matrix, :compact_matrices, :constant_and_interval_occurrences))...,
    CoverageEntry(:all_incomparable, :product_order_lists, nothing, "7.1.5.1", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :z3_exact_affine_integer)),
    CoverageEntry(:all_incomparable, :set_inclusion, nothing, "7.1.5.2", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :z3_exact_affine_integer)),
    CoverageEntry(:all_incomparable, :multiplicity_inclusion, nothing, "7.1.5.3", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :z3_exact_affine_integer)),
    (CoverageEntry(family, variant, nothing, section, true, true, true, true, true,
        (:finite_set_membership, :moi_bounded_table, :jump_bounded_table))
     for (family, section) in ((:range, "5.1.3.3"), (:roots, "5.1.3.4"))
     for variant in (:literal_index_literal_image, :literal_index_variable_image,
        :variable_index_literal_image, :variable_index_variable_image, :empty_and_shifted_sets))...,
    (CoverageEntry(:symbolic_variables, variant, nothing, section, true, true, true, true, true,
        (:finite_symbolic_reference, :moi_bounded_symbolic_table, :jump_bounded_symbolic_table))
     for (variant, section) in ((:finite_scalar, "2.3"), (:finite_array, "2.9"), (:domain_alias, "10.5")))...,
    (CoverageEntry(:symbolic_constraints, variant, nothing, "4.2", true, true, true, true, true,
        (:finite_symbolic_reference, :moi_symbolic_row_projection, :jump_symbolic_row_projection,
            :moi_bounded_symbolic_table, :jump_bounded_symbolic_table))
     for variant in (:unary_supports, :unary_conflicts, :tuple_supports, :tuple_conflicts, :short_tuples,
        :compressed_tuples))...,
    (CoverageEntry(:symbolic_constraints, variant, nothing, "4.2", true, true, true, true, true,
        (:finite_symbolic_reference, :moi_affine, :jump_affine,
            :moi_bounded_symbolic_table, :jump_bounded_symbolic_table))
     for variant in (:all_equal_list, :all_different_list, :list_exceptions))...,
    CoverageEntry(:symbolic_constraints, :instantiation, nothing, "4.2", true, true, true, true, true,
        (:finite_symbolic_reference, :moi_affine, :jump_affine)),
    (CoverageEntry(:symbolic_constraints, variant, nothing, "10.3", true, true, true, true, true,
        (:finite_symbolic_reference, :moi_bounded_symbolic_table, :jump_bounded_symbolic_table))
     for variant in (:integer_reification, :integer_half_reification_from, :integer_half_reification_to))...,
    CoverageEntry(:alias, :symbolic_table_content, nothing, "4.2 / 10.5", true, true, true, true, true,
        (:finite_symbolic_reference, :moi_symbolic_row_projection, :jump_symbolic_row_projection,
            :moi_bounded_symbolic_table, :jump_bounded_symbolic_table)),
    (CoverageEntry(:symbolic_constraints, variant, nothing, section, true, true, true, true, true,
        (:finite_symbolic_reference, :moi_bounded_symbolic_table, :jump_bounded_symbolic_table,
            :exact_finite_distributed_simulation))
     for (variant, section) in ((:explicit_fixed_violation_cost, "9.2"), (:mixed_conjunction_cost, "9.4.1")))...,
    (CoverageEntry(family, variant, core, full, true, true, true, true, true,
        (:finite_integer_reference, :moi_bounded_table, :jump_bounded_table))
     for (family, variant, core, full) in ((:array, :finite_mixed_domains, "2.3.2", "2.9.2"),
        (:alias, :finite_integer_domain, "7.4", "10.5"), (:alias, :table_content, "7.4", "10.5")))...,
    CoverageEntry(:instance, :retained_integer_csp, "8.1", "11.1", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine)),
    CoverageEntry(:instance, :generated_integer_csp, "8.1", "11.1", true, true, true, true, true,
        (:finite_integer_reference, :moi_bounded_table, :jump_bounded_table)),
    CoverageEntry(:instance, :generated_integer_cop, "8.2", "11.2", true, true, true, true, true,
        (:finite_integer_reference, :moi_bounded_table, :jump_bounded_table)),
    (CoverageEntry(:instance, variant, core, full, true, true, true, true, true,
        (:finite_integer_reference, :moi_bounded_table, :jump_bounded_table))
     for (variant, core, full) in ((:bounded_integer_csp,"8.1","11.1"), (:bounded_integer_cop,"8.2","11.2")))...,
    CoverageEntry(:xml_json, :ordered_document_exchange, nothing, "D", true, true, true, true, false, ()),
    CoverageEntry(:functional_objective, :integer_atom, "3.1", "3.1", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine)),
    (CoverageEntry(:functional_objective, variant, "3.1", "3.1", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine))
     for variant in (:sparse_monotone_integer, :common_stride_affine_integer))...,
    CoverageEntry(:functional_objective, :integer_expression, "3.1", "3.1", true, true, true, true, true,
        (:finite_integer_reference, :moi_bounded_table, :jump_bounded_table)),
    (CoverageEntry(:intension, variant, "4.1.1.1", "4.1.1.1", true, true, true, true, true,
        (:finite_integer_reference, :moi_bounded_table, :jump_bounded_table))
     for variant in (:integer_inline, :integer_wrapped))...,
    CoverageEntry(:all_equal, :domain_intersection_refutation, "4.1.3.2", "4.1.3.2", true, true, true, true, true,
        (:finite_integer_reference,); proof_only = true),
    (CoverageEntry(:all_equal, variant, "4.1.3.2", "4.1.3.2", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :z3_exact_affine_integer))
     for variant in (:integer_list, :integer_except))...,
    CoverageEntry(:all_equal, :integer_views, "4.1.3.2", "4.1.3.2", true, true, true, true, true,
        (:finite_integer_reference, :moi_bounded_table, :jump_bounded_table, :z3_exact_affine_integer)),
    (CoverageEntry(:all_different, variant, "4.1.3.1", "4.1.3.1", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :z3_exact_affine_integer))
     for variant in (:integer_list, :integer_except))...,
    CoverageEntry(:all_different, :integer_views, "4.1.3.1", "4.1.3.1", true, true, true, true, true,
        (:finite_integer_reference, :moi_bounded_table, :jump_bounded_table, :z3_exact_affine_integer)),
    CoverageEntry(:all_different, :hall_refutation, "4.1.3.1", "4.1.3.1", true, true, true, true, true,
        (:finite_integer_reference,); proof_only = true),
    CoverageEntry(:all_different_lists, :integer_tuple_exceptions, nothing, "7.1.1.1", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :z3_exact_affine_integer)),
    (CoverageEntry(:all_different, variant, nothing, section, true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :z3_exact_affine_integer))
     for (section, variants) in (
        ("7.1.1.2", (:integer_sets, :integer_set_exceptions)),
        ("7.1.1.3", (:integer_multisets, :integer_multiset_exceptions)))
     for variant in variants)...,
    (CoverageEntry(:all_equal, variant, nothing, section, true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :z3_exact_affine_integer))
     for (section, variants) in (
        ("7.1.2.1", (:integer_tuples, :integer_tuple_exceptions)),
        ("7.1.2.2", (:integer_sets, :integer_set_exceptions)),
        ("7.1.2.3", (:integer_multisets, :integer_multiset_exceptions)))
     for variant in variants)...,
    (CoverageEntry(:ordered, variant, "4.1.3.3", "4.1.3.4", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :z3_exact_affine_integer))
     for variant in (:integer_list, :integer_lengths, :variable_lengths))...,
    (CoverageEntry(:ordered, variant, nothing, "4.1.3.4", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :z3_exact_affine_integer))
     for variant in (:case_increasing, :case_strictly_increasing, :case_decreasing, :case_strictly_decreasing))...,
    (CoverageEntry(:ordered, variant, nothing, "7.1.4.2", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :z3_exact_affine_integer))
     for variant in (:set_subset, :set_subseq, :set_supseq, :set_supset))...,
    (CoverageEntry(:ordered, variant, nothing, "7.1.4.3", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :z3_exact_affine_integer))
     for variant in (:multiset_subset, :multiset_subseq, :multiset_supseq, :multiset_supset))...,
    CoverageEntry(:lex_lists, :constant_integer_tuple, nothing, "7.1.4.1", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine)),
    (CoverageEntry(family, variant, core, full, true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine))
     for (family, variant, core, full) in (
        (:all_different_lists, :integer_tuples, "5.1.1", "7.1.1.1"),
        (:all_different_matrix, :integer_matrix, "5.2.1", "7.2.1"),
        (:all_different_matrix, :integer_exceptions, nothing, "7.2.1"),
        (:lex_lists, :integer_tuples, "5.1.2", "7.1.4.1"),
        (:lex_matrix, :integer_matrix, "5.2.2", "7.2.2")))...,
    (CoverageEntry(:sum, variant, "4.1.4.1", "4.1.4.1", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :z3_exact_affine_integer))
     for variant in (:unit_coefficients, :integer_coefficients, :repeated_coefficients))...,
    CoverageEntry(:sum, :affine_congruence_refutation, "4.1.4.1", "4.1.4.1", true, true, true, true, true,
        (:finite_integer_reference,); proof_only = true),
    CoverageEntry(:sum, :interval_condition, "4.1.4.1", "4.1.4.1", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :z3_exact_affine_integer)),
    (CoverageEntry(:sum, variant, "4.1.4.1", "4.1.4.1", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_bounded_table, :jump_bounded_table,
            variant === :scope_views ? :z3_exact_affine_integer : :z3_exact_nonlinear_integer))
     for variant in (:variable_coefficients, :scope_views, :coefficient_views))...,
    CoverageEntry(:count, :occurrence_refutation, "4.1.4.2", "4.1.4.2", true, true, true, true, true,
        (:finite_integer_reference,); proof_only = true),
    CoverageEntry(:cardinality, :closed_cut_refutation, "4.1.4.4", "4.1.4.4", true, true, true, true, true,
        (:finite_integer_reference,); proof_only = true),
    (CoverageEntry(:count, variant, "4.1.4.2", "4.1.4.2", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_bounded_table, :jump_bounded_table,
            :z3_exact_affine_integer))
     for variant in (:constant_values, :variable_values, :integer_views))...,
    (CoverageEntry(:nvalues, variant, "4.1.4.3", "4.1.4.3", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_bounded_table, :jump_bounded_table,
            :z3_exact_affine_integer))
     for variant in (:integer_list, :integer_except, :integer_views))...,
    (CoverageEntry(:nvalues, variant, nothing, section, true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_bounded_table,
            :jump_bounded_table, :z3_exact_affine_integer))
     for (section, variants) in (("7.1.6.1", (:integer_tuples, :integer_tuple_exceptions)),
        ("7.1.6.2", (:integer_sets, :integer_set_exceptions)),
        ("7.1.6.3", (:integer_multisets, :integer_multiset_exceptions))) for variant in variants)...,
    (CoverageEntry(:cardinality, variant, "4.1.4.4", "4.1.4.4", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_bounded_table, :jump_bounded_table,
            :z3_exact_affine_integer))
     for variant in (:open, :closed, :variable_occurrences, :interval_occurrences, :distribute))...,
    (CoverageEntry(:no_overlap, variant, "4.1.6.1", "4.1.6.2", true, true, true, true, true,
        (:finite_integer_reference,); proof_only = true) for variant in (:inseparable_pair_refutation, :overloaded_window_refutation))...,
    (CoverageEntry(:no_overlap, variant, "4.1.6.1", "4.1.6.2", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_bounded_table, :jump_bounded_table,
         :moi_pair_tables, :jump_pair_tables, :z3_exact_affine_integer))
     for variant in (:integer_tasks, :integer_boxes, :mixed_integer_task_widths,
        :mixed_integer_box_widths, :zero_not_ignored))...,
    CoverageEntry(:cumulative, :integer_tasks, "4.1.6.2", "4.1.6.3", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_bounded_table, :jump_bounded_table,
            :z3_exact_affine_integer)),
    CoverageEntry(:cumulative, :mandatory_overload_refutation, "4.1.6.2", "4.1.6.3", true, true, true, true, true,
        (:finite_integer_reference,); proof_only = true),
    CoverageEntry(:cumulative, :explicit_ends, nothing, "4.1.6.3", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_bounded_table, :jump_bounded_table,
            :z3_exact_affine_integer)),
    CoverageEntry(:cumulative, :indexed_machines, nothing, "4.1.6.3", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_bounded_table, :jump_bounded_table,
            :z3_exact_affine_integer)),
    (CoverageEntry(:minimum, variant, "4.1.5.2", "4.1.5.2", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_bounded_table, :jump_bounded_table,
            :z3_exact_affine_integer))
     for variant in (:integer_list, :integer_views))...,
    (CoverageEntry(:maximum, variant, "4.1.5.1", "4.1.5.1", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_bounded_table, :jump_bounded_table,
            :z3_exact_affine_integer))
     for variant in (:integer_list, :integer_views))...,
    (CoverageEntry(family, rank, nothing, section, true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_bounded_table, :jump_bounded_table,
            :z3_exact_affine_integer))
     for (family, section) in ((:minimum_arg, "4.1.5.2"), (:maximum_arg, "4.1.5.1"))
     for rank in (:any, :first, :last))...,
    (CoverageEntry(:element, variant, "4.1.5.3", "4.1.5.3", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_bounded_table, :jump_bounded_table,
            :z3_exact_affine_integer))
     for variant in (:member, :indexed_variables, :indexed_values, :legacy_value))...,
    (CoverageEntry(:element, variant, "5.2.3", "7.2.3", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_bounded_table, :jump_bounded_table,
            :z3_exact_affine_integer))
     for variant in (:integer_matrix, :integer_matrix_values, :legacy_matrix_value))...,
    CoverageEntry(:element, :support_refutation, "4.1.5.3", "4.1.5.3 / 7.2.3", true, true, true, true, true,
        (:finite_integer_reference,); proof_only = true),
    CoverageEntry(:element, :shifted_integer_list, nothing, "4.1.5.3", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_bounded_table, :jump_bounded_table,
            :z3_exact_affine_integer)),
    CoverageEntry(:element, :shifted_integer_matrix, nothing, "7.2.3", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_bounded_table, :jump_bounded_table,
            :z3_exact_affine_integer)),
    CoverageEntry(:channel, :reciprocal_support_refutation, "4.1.5.4", "4.1.5.4", true, true, true, true, true,
        (:finite_integer_reference,); proof_only = true),
    (CoverageEntry(:channel, variant, "4.1.5.4", "4.1.5.4", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :z3_exact_affine_integer))
     for variant in (:involution, :inline_involution, :equal_inverse, :partial_inverse, :boolean_selection))...,
    (CoverageEntry(:channel, variant, nothing, "4.1.5.4", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :z3_exact_affine_integer))
     for variant in (:shifted_involution, :shifted_inverse, :shifted_boolean_selection))...,
    CoverageEntry(:precedence, :covered_prefix_refutation, "4.1.3.4", "4.1.3.5", true, true, true, true, true,
        (:finite_integer_reference,); proof_only = true),
    (CoverageEntry(:precedence, variant, "4.1.3.4", "4.1.3.5", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :z3_exact_affine_integer))
     for variant in (:explicit, :covered, :implicit, :inline_implicit))...,
    (CoverageEntry(:bin_packing, variant, "4.1.6.3", "4.1.6.4", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_bounded_table, :jump_bounded_table,
            :z3_exact_affine_integer))
     for variant in (:uniform_condition, :limits, :loads))...,
    CoverageEntry(:bin_packing, :indexed_capacity_cut_refutation, nothing, "4.1.6.4", true, true, true, true, true,
        (:finite_integer_reference,); proof_only = true),
    CoverageEntry(:bin_packing, :indexed_conditions, nothing, "4.1.6.4", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_bounded_table, :jump_bounded_table,
            :z3_exact_affine_integer)),
    CoverageEntry(:knapsack, :fractional_bound_refutation, "4.1.6.4", "4.1.6.5", true, true, true, true, true,
        (:finite_integer_reference,); proof_only = true),
    CoverageEntry(:knapsack, :integer_quantities, "4.1.6.4", "4.1.6.5", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_bounded_table, :jump_bounded_table,
            :z3_exact_affine_integer)),
    CoverageEntry(:slide, :integer_extension, "6.1", "8.1", true, true, true, true, true,
        (:finite_integer_reference, :moi_window_tables, :jump_window_tables, :z3_exact_affine_integer)),
    (CoverageEntry(:slide, variant, "6.1", "8.1", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_window_tables, :jump_window_tables,
            :z3_exact_affine_integer))
     for variant in (:integer_intension, :linear_offset, :circular))...,
    CoverageEntry(:slide, :multiple_lists, nothing, "8.1", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_window_tables, :jump_window_tables,
            :z3_exact_affine_integer)),
    CoverageEntry(:slide, :integer_sliding_sum, nothing, "8.2.2", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_window_tables, :jump_window_tables,
         :z3_exact_affine_integer)),
    (CoverageEntry(:specialized_objective, variant, "3.2", "3.2", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_bounded_table, :jump_bounded_table,
            :z3_exact_affine_integer))
     for variant in (:minimum, :maximum, :nvalues))...,
    CoverageEntry(:specialized_objective, :sum, "3.2", "3.2", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_bounded_table, :jump_bounded_table,
            :z3_exact_affine_integer)),
    CoverageEntry(:specialized_objective, :lex, "3.2", "3.2", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_bounded_table, :jump_bounded_table,
            :z3_exact_affine_integer)),
    (CoverageEntry(:extension, variant, "4.1.1.2", "4.1.1.2", true, true, true, true, true,
        (:finite_integer_reference, :moi_bounded_table, :jump_bounded_table,
            :z3_exact_affine_integer))
     for variant in (:unary_positive, :ordinary_positive, :short_positive))...,
    (CoverageEntry(:extension, variant, "4.1.1.2", "4.1.1.2", true, true, true, true, true,
        (:finite_integer_reference, :moi_bounded_table, :jump_bounded_table,
            :z3_exact_affine_integer))
     for variant in (:unary_negative, :ordinary_negative, :short_negative))...,
    (CoverageEntry(:extension, variant, nothing, "4.1.1.2", true, true, true, true, true,
        (:finite_integer_reference, :moi_bounded_table, :jump_bounded_table,
            :z3_exact_affine_integer))
     for variant in (:compressed_positive, :unbounded_unary_positive))...,
    CoverageEntry(:extension, :support_refutation, "4.1.1.2", "4.1.1.2", true, true, true, true, true,
        (:finite_integer_reference,); proof_only = true),
    (CoverageEntry(:extension, variant, nothing, "4.1.1.2", true, true, true, true, true,
        (:finite_integer_reference, :moi_bounded_table, :jump_bounded_table,
            :z3_exact_affine_integer))
     for variant in (:compressed_negative, :unbounded_unary_negative))...,
    (CoverageEntry(family, variant, nothing, section, true, true, true, true, true,
        (:z3_exact_affine_integer,))
     for (family, variant, section) in (
        (:extension, :interval_and_compressed_cells_on_infinite_domains, "4.1.1.2"),
        (:hybrid_extension, :integer_relations_on_infinite_domains, "4.1.1.3"),
        (:slide, :hybrid_integer_windows_on_infinite_domains, "8.1"),
        (:seqbin, :integer_violation_count_on_infinite_domains, "8.3")))...,
    (CoverageEntry(family, variant, nothing, section, true, true, true, true, true,
        (:z3_exact_affine_integer,))
     for (family, variant, section) in (
        (:all_different, :matrix_and_tuple_lists_on_infinite_domains, "7.1.1 / 7.2.1"),
        (:all_equal, :scalar_exceptions_on_infinite_domains, "4.1.3.2"),
        (:ordered, :scalar_lengths_and_tuple_order_on_infinite_domains, "4.1.3.4 / 7.1.4"),
        (:lex, :integer_matrix_on_infinite_domains, "7.2.2"),
        (:all_distant, :scalar_interval_on_infinite_domains, "4.1.3.3"),
        (:all_distant, :scalar_relational_on_infinite_domains, "4.1.3.3"),
        (:all_distant, :scalar_set_membership_on_infinite_domains, "4.1.3.3"),
        (:clause, :boolean_clause_with_infinite_integer_domains, "4.1.8.1")))...,
    (CoverageEntry(family, variant, nothing, section, true, true, true, true, true,
        (:z3_exact_affine_integer,))
     for (family, variant, section) in (
        (:count, :affine_views_and_variable_values_on_infinite_domains, "4.1.4.2"),
        (:nvalues, :increasing_scalar_exceptions_on_infinite_domains, "4.1.4.3 / 7.3.4"),
        (:cardinality, :closed_variable_occurrences_on_infinite_domains, "4.1.4.4 / 7.3.5"),
        (:cardinality, :matrix_occurrences_on_infinite_domains, "7.2.4")))...,
    (CoverageEntry(family, :domain_cut_refutation, section, section, true, true, true, true, true,
        (:finite_integer_reference,); proof_only = true) for (family, section) in ((:regular, "4.1.2.1"), (:mdd, "4.1.2.2")))...,
    (CoverageEntry(:regular, variant, "4.1.2.1", "4.1.2.1", true, true, true, true, true,
        (:finite_integer_reference, :moi_layered_flow, :jump_layered_flow,
         :z3_exact_affine_integer))
     for variant in (:deterministic, :nondeterministic))...,
    CoverageEntry(:mdd, :layered_integer, "4.1.2.2", "4.1.2.3", true, true, true, true, true,
        (:finite_integer_reference, :moi_layered_flow, :jump_layered_flow,
         :z3_exact_affine_integer)),
    (CoverageEntry(:instantiation, variant, "4.1.8.1", "4.1.8.2", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :z3_exact_affine_integer))
     for variant in (:integer, :compact_integer_values, :posted_integer_solution))...,
    (CoverageEntry(:solution, variant, "2.5", "2.11", true, true, true, true, true,
        (:finite_integer_reference, :moi_bounded_table, :jump_bounded_table))
     for variant in (:integer_csp, :integer_cop_solution, :integer_cop_optimum))...,
    CoverageEntry(:circuit, :forced_cycle_refutation, "4.1.7.1", "4.1.7.1", true, true, true, true, true,
        (:finite_integer_reference,); proof_only = true),
    (CoverageEntry(:circuit, variant, "4.1.7.1", "4.1.7.1", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :z3_exact_affine_integer))
     for variant in (:inline_list, :list, :constant_size, :variable_size, :shifted_list,
                     :shifted_constant_size, :shifted_variable_size))...,
    (CoverageEntry(:graph_variables, variant, nothing, section, true, true, true, true, true,
        (:finite_graph_membership, :moi_sparse_graph, :jump_sparse_graph))
     for (variant, section) in ((:directed_bounds, "2.6"), (:undirected_bounds, "2.6"),
        (:empty_domain, "2.10"), (:mixed_array_domains, "2.9.2"), (:domain_alias, "10.5")))...,
    (CoverageEntry(family, :graph_variable, nothing, section, true, true, true, true, true,
        (:finite_graph_membership, :moi_sparse_graph, :jump_sparse_graph))
     for (family, section) in ((:circuit, "5.2.1"), (:path, "5.2.3"), (:arbo, "5.2.5")))...,
    (CoverageEntry(family, :graph_variable, nothing, section, true, true, true, true, true,
        (:finite_graph_membership, :moi_sparse_graph, :jump_sparse_graph))
     for (family, section) in ((:n_circuits, "5.2.2"), (:n_paths, "5.2.4"),
        (:n_arbos, "5.2.6"), (:n_cliques, "5.2.7")))...,
    CoverageEntry(:solution, :omitted_or_wildcard_unused_graph, nothing, "2.10 / 2.11",
        false, false, true, false, true, (:finite_graph_membership,)),
    CoverageEntry(:solution, :omitted_or_wildcard_unused_integer_in_graph_model, nothing, "2.10 / 2.11",
        false, false, true, false, true, (:finite_graph_membership,)),
    (CoverageEntry(:clause, variant, nothing, "4.1.8.1", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine))
     for variant in (:inline_literals, :wrapped_literals))...,
    CoverageEntry(:clause, :unit_refutation, nothing, "4.1.8.1", true, true, true, true, true,
        (:finite_integer_reference,); proof_only = true),
    CoverageEntry(:clause, :implication_cycle_refutation, nothing, "4.1.8.1", true, true, true, true, true,
        (:finite_integer_reference,); proof_only = true),
    (CoverageEntry(family, :finite_integer_children, nothing, section, true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_bounded_table, :jump_bounded_table))
     for (family, section) in ((:and, "8.4"), (:or, "8.6"), (:not, "8.7"), (:xor, "8.8"), (:iff, "8.9"),
        (:if_then, "8.10"), (:if_then_else, "8.11")))...,
    (CoverageEntry(:and, variant, nothing, section, true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine))
     for (variant, section) in ((:gen_sequence, "8.5.1"), (:global_sequencing, "8.5.2"),
        (:cardinality_with_costs, "8.5.3")))...,
    (CoverageEntry(:and, variant, nothing, "8.5.4", true, true, true, true, true,
        (:finite_integer_reference, :moi_layered_flow, :jump_layered_flow))
     for variant in (:cost_regular, :multicost_regular))...,
    (CoverageEntry(family, :symbolic_and_integer_children, nothing, section, true, true, true, true, true,
        (:finite_symbolic_reference, :moi_symbolic_leaf_tables, :jump_symbolic_leaf_tables))
     for (family, section) in ((:and, "8.4"), (:or, "8.6"), (:not, "8.7"), (:xor, "8.8"), (:iff, "8.9"),
        (:if_then, "8.10"), (:if_then_else, "8.11")))...,
    (CoverageEntry(family, :graph_and_integer_children, nothing, section, true, true, true, true, true,
        (:finite_graph_membership,))
     for (family, section) in ((:and, "8.4"), (:or, "8.6"), (:not, "8.7"), (:xor, "8.8"), (:iff, "8.9"),
        (:if_then, "8.10"), (:if_then_else, "8.11")))...,
    (CoverageEntry(family, :set_and_integer_children, nothing, section, true, true, true, true, true,
        (:finite_set_membership, :moi_bounded_table, :jump_bounded_table))
     for (family, section) in ((:and, "8.4"), (:or, "8.6"), (:not, "8.7"), (:xor, "8.8"), (:iff, "8.9"),
        (:if_then, "8.10"), (:if_then_else, "8.11")))...,
    (CoverageEntry(:reification, mode, nothing, "10.3", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_bounded_table, :jump_bounded_table))
     for mode in (:equivalent, :from_variable, :to_variable))...,
    (CoverageEntry(:reification, mode, nothing, "5.2 / 10.3", true, true, true, true, true,
        (:finite_graph_membership,))
     for mode in (:graph_equivalent, :graph_from_variable, :graph_to_variable))...,
    (CoverageEntry(:reification, mode, nothing, "5.2.3 / 10.3", true, true, true, true, true,
        (:finite_graph_membership, :moi_sparse_graph, :jump_sparse_graph))
     for mode in (:fixed_graph_path_equivalent, :fixed_graph_path_from_variable, :fixed_graph_path_to_variable))...,
    (CoverageEntry(:reification, mode, nothing, "5.2.2 / 5.2.4 / 5.2.6 / 5.2.7 / 10.3",
        true, true, true, true, true, (:finite_graph_membership, :moi_sparse_graph, :jump_sparse_graph))
     for mode in (:fixed_graph_count_equivalent, :fixed_graph_count_from_variable, :fixed_graph_count_to_variable))...,
    (CoverageEntry(:reification, mode, nothing, "5.2.3 / 10.3", true, true, true, true, true,
        (:finite_graph_membership, :moi_sparse_graph, :jump_sparse_graph))
     for mode in (:optional_dag_path_equivalent, :optional_dag_path_from_variable, :optional_dag_path_to_variable))...,
    CoverageEntry(:reification, :optional_dag_path_variable_operands, nothing, "5.2.3 / 10.3",
        true, true, true, true, true, (:finite_graph_membership, :moi_sparse_graph, :jump_sparse_graph)),
    (CoverageEntry(:reification, mode, nothing, "5.1 / 10.3", true, true, true, true, true,
        (:finite_set_membership, :moi_bounded_table, :jump_bounded_table))
     for mode in (:set_intension_equivalent, :set_intension_from_variable, :set_intension_to_variable))...,
    (CoverageEntry(:reification, mode, nothing, "5.1.4.4 / 10.3", true, true, true, true, true,
        (:finite_set_membership, :moi_affine_membership, :jump_affine_membership))
     for mode in (:set_partition_equivalent, :set_partition_from_variable, :set_partition_to_variable))...,
    CoverageEntry(:slide, :reified_integer_template, nothing, "8.1", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_window_tables, :jump_window_tables)),
    (CoverageEntry(family, :explicit_cost_template, nothing, section, true, true, true, true, true,
        (:finite_integer_reference, :moi_window_tables, :jump_window_tables))
     for (family, section) in ((:slide, "8.1"), (:seqbin, "8.3")))...,
    (CoverageEntry(:seqbin, variant, nothing, "8.3", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_window_tables, :jump_window_tables))
     for variant in (:integer_constant_count, :integer_variable_count))...,
    (CoverageEntry(:sequence, variant, nothing, "8.2.1", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :z3_exact_affine_integer))
     for variant in (:integer_interval, :integer_set_membership))...,
    CoverageEntry(:sequence, :integer_relational_target, nothing, "8.2.1", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_window_tables, :jump_window_tables,
         :z3_exact_affine_integer)),
    (CoverageEntry(:stretch, variant, nothing, "4.1.6.1", true, true, true, true, true,
        (:finite_integer_reference, :moi_layered_flow, :jump_layered_flow, :z3_exact_affine_integer))
     for variant in (:integer_widths, :integer_directed_patterns))...,
    CoverageEntry(:grammar, :integer_context_free, nothing, "4.1.2.2", true, true, true, true, true,
        (:finite_integer_reference, :moi_bounded_table, :jump_bounded_table, :z3_exact_affine_integer)),
    CoverageEntry(:adhoc_constraints, :registered_integer_expansion, nothing, "4.3",
        true, true, true, true, true, (:finite_integer_reference, :moi_bounded_table, :jump_bounded_table)),
    CoverageEntry(:adhoc_constraints, :registered_slide_template, nothing, "4.3 / 8.1",
        true, true, true, true, true, (:finite_integer_reference, :moi_affine, :jump_affine)),
    CoverageEntry(:adhoc_constraints, :registered_seqbin_templates, nothing, "4.3 / 8.3",
        true, true, true, true, true, (:finite_integer_reference, :moi_affine, :jump_affine)),
    CoverageEntry(:grammar, :integer_general_productions, nothing, "4.1.2.2", true, true, true, true, true,
        (:finite_general_grammar, :moi_bounded_table, :jump_bounded_table, :z3_exact_affine_integer)),
    (CoverageEntry(:all_distant, variant, nothing, "4.1.3.3", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_pair_tables, :jump_pair_tables,
            :z3_exact_affine_integer))
     for variant in (:integer_relational, :integer_interval))...,
    CoverageEntry(:all_distant, :integer_set_membership, nothing, "4.1.3.3", true, true, true, true, true,
        (:finite_integer_reference, :moi_pair_tables, :jump_pair_tables, :z3_exact_affine_integer)),
    (CoverageEntry(:all_distant, variant, nothing, section, true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_pair_tables, :jump_pair_tables,
            :z3_exact_affine_integer))
     for (variant, section) in ((:tuple_hamming, "7.1.3.1"), (:multiset_manhattan, "7.1.3.3")))...,
    CoverageEntry(:all_distant, :set_minimum_distance, nothing, "7.1.3.2", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_pair_tables, :jump_pair_tables,
            :z3_exact_affine_integer)),
    (CoverageEntry(:all_distant, variant, nothing, "7.1.3.2", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :z3_exact_affine_integer))
     for variant in (:disjoint_sets, :overlapping_sets))...,
    (CoverageEntry(:balance, variant, nothing, "4.1.4.5", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_bounded_table, :jump_bounded_table))
     for variant in (:observed_counts, :restricted_values))...,
    CoverageEntry(:spread, :integer_dispersion, nothing, "4.1.4.6", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_bounded_table, :jump_bounded_table)),
    CoverageEntry(:spread, :variable_total, nothing, "4.1.4.6", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine)),
    CoverageEntry(:deviation, :integer_dispersion, nothing, "4.1.4.7", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_bounded_table, :jump_bounded_table)),
    CoverageEntry(:deviation, :variable_total, nothing, "4.1.4.7", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine)),
    (CoverageEntry(family, :fixed_total, nothing, section, true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine))
     for (family, section) in ((:spread, "4.1.4.6"), (:deviation, "4.1.4.7")))...,
    (CoverageEntry(family, :integer_dispersion_on_infinite_domains, nothing, section, true, true, true, true, true, profiles)
     for (family, section, profiles) in ((:balance, "4.1.4.5", (:z3_exact_affine_integer,)),
        (:spread, "4.1.4.6", (:z3_exact_nonlinear_integer,)),
        (:deviation, "4.1.4.7", (:z3_exact_affine_integer,))))...,
    CoverageEntry(:sum_costs, :integer_matrix, nothing, "4.1.4.8", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :moi_bounded_table, :jump_affine, :jump_bounded_table,
         :z3_exact_affine_integer)),
    (CoverageEntry(:sum_costs, variant, nothing, "4.1.4.8", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :moi_bounded_table, :jump_affine, :jump_bounded_table,
         :z3_exact_affine_integer))
     for variant in (:integer_literals, :integer_values))...,
    CoverageEntry(:sum_costs, :integer_distinct_values, nothing, "4.1.4.8", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :moi_bounded_table, :jump_bounded_table,
            :z3_exact_affine_integer)),
    CoverageEntry(:sum_costs, :integer_default_value_group, nothing, "8.5.3",
        true, true, true, true, true, (:finite_integer_reference, :moi_affine, :jump_affine)),
    CoverageEntry(:sum_costs, :unbounded_default_cost, nothing, "4.1.4.8",
        true, true, true, true, true, (:z3_exact_affine_integer,)),
    (CoverageEntry(:permutation, variant, nothing, section, true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :z3_exact_affine_integer))
     for (variant, section) in ((:integer_multiset, "4.1.5.5"), (:integer_mapping, "4.1.5.5"),
        (:increasing, "7.3.6"), (:increasing_mapping, "7.3.6")))...,
    (CoverageEntry(:flow, variant, nothing, "4.1.6.6", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :moi_bounded_table, :jump_affine, :jump_bounded_table,
         :z3_exact_affine_integer))
     for variant in (:integer_balances, :capacities))...,
    (CoverageEntry(:flow, variant, nothing, "4.1.6.6", true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :moi_bounded_table, :jump_affine, :jump_bounded_table,
         :z3_exact_affine_integer))
     for variant in (:variable_balances, :integer_weights))...,
    CoverageEntry(:flow, :variable_weights, nothing, "4.1.6.6", true, true, true, true, true,
        (:finite_integer_reference, :moi_pair_tables, :moi_bounded_table, :jump_pair_tables, :jump_bounded_table,
         :z3_exact_nonlinear_integer)),
    (CoverageEntry(:hybrid_extension, variant, nothing, "4.1.1.3", true, true, true, true, true,
        (:finite_integer_reference, :moi_local_tables, :jump_local_tables))
     for variant in (:integer_unary_supports, :integer_unary_conflicts,
        :integer_relational_supports, :integer_relational_conflicts))...,
    (CoverageEntry(family, variant, nothing, section, true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :z3_exact_affine_integer))
     for (family, section) in ((:path, "4.1.7.3"), (:tree, "4.1.7.5"))
     for variant in (:integer_successors, :variable_endpoints, :constant_size, :variable_size, :shifted_indices))...,
    (CoverageEntry(family, variant, nothing, section, true, true, true, true, true,
        (:finite_integer_reference, :moi_affine, :jump_affine, :z3_exact_affine_integer))
     for (family, section) in ((:n_circuits, "4.1.7.2"), (:n_paths, "4.1.7.4"), (:n_trees, "4.1.7.6"))
     for variant in (:integer_successors, :excluding_isolated_loops, :count_condition))...,
)

"""
Return the versioned inventory and its qualified operations.

The section numbers refer to XCSP3 3.2 (arXiv:1611.03398v5) and XCSP3-core
(arXiv:2009.00514v4). Qualification of assignment verification and solver
execution is recorded independently.
"""
coverage_registry() = (
    version = XCSP3_SPEC_VERSION,
    full_reference = "https://arxiv.org/abs/1611.03398v5",
    core_reference = "https://arxiv.org/abs/2009.00514v4",
    entries = _XCSP3_COVERAGE_ENTRIES,
)

"""Find the specified family and variant, returning `nothing` when absent."""
function coverage_entry(family::Symbol, variant::Symbol)
    for entry in _XCSP3_COVERAGE_ENTRIES
        entry.family === family && entry.variant === variant && return entry
    end
    return nothing
end

@testitem "XCSP3 normative coverage inventory" tags=[:core, :coverage] begin
    using XCSP3

    registry = coverage_registry()
    @test registry.version == v"3.2"
    entries = registry.entries
    @test allunique((entries[i].family, entries[i].variant) for i in eachindex(entries))
    @test all(i -> !isnothing(entries[i].core_section) || !isnothing(entries[i].full_section), eachindex(entries))
    @test coverage_entry(:bin_packing, :section).core_section == "4.1.6.3"
    @test coverage_entry(:all_different, :hall_refutation).proof_only
    @test coverage_entry(:precedence, :covered_prefix_refutation).proof_only
    @test !coverage_entry(:all_equal, :integer_except).proof_only
    @test coverage_entry(:all_different_lists, :real_tuple_exceptions).core_section === nothing
    @test coverage_entry(:lex_matrix, :real_row_and_column_order).core_section === nothing
    @test coverage_entry(:stretch, :section).core_section === nothing
    @test coverage_entry(:stretch, :section).full_section == "4.1.6.1"
    @test coverage_entry(:circuit, :graph_variable).core_section === nothing
    @test coverage_entry(:circuit, :graph_variable).verify_assignment
    @test coverage_entry(:distributed_wcsp, :section).full_section == "11.8.2"
    for (family, variant) in ((:integer, :unbounded_domain), (:array, :unbounded_integer_domains),
            (:wcsp, :unbounded_integer_witness), (:fcsp, :unbounded_integer_witness))
        @test :z3_exact_affine_integer in coverage_entry(family, variant).execution_profiles
    end
    @test coverage_entry(:unknown, :section) === nothing
end

@testitem "XCSP3 restricted counting and cost arguments survive generated XML" tags=[:full, :restricted] begin
    for (family, variant, xml) in (
        (:nvalues, :increasing,
            """<nValues><list restriction="increasing">x y</list><condition>(eq,2)</condition></nValues>"""),
        (:cardinality, :increasing,
            """<cardinality><list restriction="increasing">x y</list><values>1</values><occurs>1</occurs></cardinality>"""),
        (:sum_costs, :all_different,
            """<sumCosts><list restriction="allDifferent">x y</list><costMatrix>(0,1)(1,0)</costMatrix><condition>(eq,0)</condition></sumCosts>"""),
    )
        entry = coverage_entry(family, variant)
        @test entry.read_xml && entry.generate && entry.validate && entry.write_xml
        @test entry.verify_assignment && :finite_integer_reference in entry.execution_profiles
        source = only(parse_core_constraints("<constraints>$xml</constraints>"))
        @test source.semantic == family && get(source.arguments, variant, false)
        generated = CoreConstraint("generated", family, source.arguments)
        @test validate_core_constraint(generated)
        @test only(parse_core_constraints(write_core_constraints([generated]))) == generated
    end
end

@testitem "XCSP3 constructs real counts and precedence from Julia declarations" tags=[:full, :generation] begin
    import XCSP3: AbstractVariable, IntegerVariable

    leaf(tag, text; attributes=Dict{String,String}()) = CoreElement(tag, attributes, text, CoreElement[])
    declare(name, domain) = GenericVariable(name, :real,
        leaf("var", domain; attributes=Dict("id" => name, "type" => "real")))
    function authored(semantic, tag, variables, children)
        element = CoreElement(tag, Dict{String,String}(), "", collect(children))
        constraint = CoreConstraint(nothing, semantic, (; element))
        return Instance(; type = "NCSP", variables, constraints = [constraint])
    end
    function lower(model)
        references = Set{String}()
        prepared = XCSP3._polynomial_model(model; max_variables=4, max_rows=128, references)
        return XCSP3._polynomial_smtlib(prepared), references
    end

    x = declare("x", "[0,1]")
    a = declare("a", "[1/4,1/4]")
    b = declare("b", "[3/4,3/4]")
    k = IntegerVariable("k", [(1, 2)])
    counted = leaf("list", "x x b")
    values = leaf("values", "a a b")
    threshold = leaf("condition", "(eq,k)")
    distinct = leaf("list", "a a b x")
    order = leaf("list", "x a b")
    covered = Dict("covered" => "true")
    cases = (
        (:count, "count", AbstractVariable[x, a, b, k],
            (counted, values, threshold), (counted, values, leaf("condition", "(eq,a)")),
            ["x", "a", "b", "k"], "<values>a a b</values>"),
        (:nvalues, "nValues", AbstractVariable[a, b, x, k],
            (distinct, leaf("except", "0.25 1/4"), threshold), (distinct, leaf("except", ""), threshold),
            ["a", "b", "x", "k"], "<except>0.25 1/4</except>"),
        (:precedence, "precedence", [x, a, b],
            (order, leaf("values", "0.75 1/4"; attributes=covered)),
            (order, leaf("values", "0.75 3/4"; attributes=covered)),
            ["x", "a", "b"], "<values covered=\"true\">0.75 1/4</values>"),
    )
    for (semantic, tag, variables, children, malformed, expected_references, fragment) in cases
        source = authored(semantic, tag, variables, children)
        compiled, references = lower(source)
        @test references == Set(expected_references)
        xml = write_instance(source; preserve_structure=false)
        @test occursin(fragment, xml)
        @test lower(parse_instance(xml)) == (compiled, references)
        @test_throws ArgumentError lower(authored(semantic, tag, variables, malformed))
    end
end

@testitem "XCSP3 constructs real instantiation and dispersion from Julia declarations" tags=[:full, :generation] begin
    leaf(tag, text) = CoreElement(tag, Dict{String,String}(), text, CoreElement[])
    declare(name, domain) = GenericVariable(name, :real,
        CoreElement("var", Dict("id" => name, "type" => "real"), domain, CoreElement[]))
    function authored(semantic, variables, children)
        element = CoreElement(string(semantic), Dict{String,String}(), "", collect(children))
        constraint = CoreConstraint(nothing, semantic, (; element))
        return Instance(; type = "NCSP", variables, constraints = [constraint])
    end
    function lower(model)
        references = Set{String}()
        prepared = XCSP3._polynomial_model(model; max_variables=4, max_rows=128, references)
        return XCSP3._polynomial_smtlib(prepared), references
    end

    coordinates = [declare("x", "[0,1]"), declare("y", "[0,1]")]
    fixed_variables = [coordinates..., declare("z", "[0,1]")]
    dispersion_variables = [coordinates..., declare("s", "[1,1]"), declare("t", "[1/4,1/4]")]
    fixed_scope = leaf("list", "x y z")
    dispersion_scope = leaf("list", "x y")
    total = leaf("total", "s")
    condition = leaf("condition", "(ge,t)")
    cases = (
        (:instantiation, fixed_variables,
            (fixed_scope, leaf("values", "1/3x2 0.125")),
            (fixed_scope, leaf("values", "1/3x4")), DimensionMismatch,
            ["x", "y", "z"], "<values>1/3x2 0.125</values>"),
        (:spread, dispersion_variables,
            (dispersion_scope, total, condition),
            (leaf("list", "x"), total, condition), ArgumentError,
            ["x", "y", "s", "t"], "<total>s</total>"),
        (:deviation, dispersion_variables,
            (dispersion_scope, total, condition),
            (dispersion_scope, leaf("total", "1/2"), condition), ArgumentError,
            ["x", "y", "s", "t"], "<total>s</total>"),
    )
    for (semantic, variables, children, malformed, error_type, expected_references, fragment) in cases
        source = authored(semantic, variables, children)
        compiled, references = lower(source)
        @test references == Set(expected_references)
        xml = write_instance(source; preserve_structure=false)
        @test occursin(fragment, xml)
        @test lower(parse_instance(xml)) == (compiled, references)
        @test_throws error_type lower(authored(semantic, variables, malformed))
    end
end

@testitem "XCSP3 constructs real tables and integer-valued precedence from Julia declarations" tags=[:full, :generation] begin
    leaf(tag, text; attributes=Dict{String,String}()) = CoreElement(tag, attributes, text, CoreElement[])
    declare(name, domain) = GenericVariable(name, :real,
        leaf("var", domain; attributes=Dict("id" => name, "type" => "real")))
    function authored(semantic, variables, list, relation)
        element = CoreElement(string(semantic), Dict{String,String}(), "", [list, relation])
        constraint = CoreConstraint(nothing, semantic, (; element))
        return Instance(; type = "NCSP", variables, constraints = [constraint])
    end
    lower(model) = XCSP3._polynomial_smtlib(
        XCSP3._polynomial_model(model; max_variables=3, max_rows=128))

    variables = [declare(name, "[0,1]") for name in ("x", "y")]
    list = leaf("list", "x y")
    points = "(1/3,*)(0.75,1/4)"
    for relation in ("supports", "conflicts")
        source = authored(:extension, variables, list, leaf(relation, points))
        xml = write_instance(source; preserve_structure=false)
        @test occursin("<$relation>$points</$relation>", xml)
        replay = parse_instance(xml)
        @test lower(replay) == lower(source)
        for (x, y, matches) in ((1//3, 5//7, true), (3//4, 1//4, true), (3//4, 5//7, false))
            @test verify_real_solution(replay, Dict("x" => x, "y" => y)).feasible ==
                (matches == (relation == "supports"))
        end
        malformed = authored(:extension, variables, list, leaf(relation, "(1/3,*,1/4)"))
        @test_throws DimensionMismatch lower(malformed)
    end

    variables = [declare("x", "[-1,2]"), declare("y", "[1/2,1/2]"), declare("z", "[-1,-1]")]
    list = leaf("list", "x y z")
    covered = Dict("covered" => "true")
    precedence(values) = authored(:precedence, variables, list, leaf("values", values; attributes=covered))
    source = precedence("2 -1")
    xml = write_instance(source; preserve_structure=false)
    @test occursin("<values covered=\"true\">2 -1</values>", xml)
    @test lower(parse_instance(xml)) == lower(source)
    @test lower(precedence("-1 2")) != lower(source)
    @test_throws ArgumentError lower(precedence("2 2"))
end
