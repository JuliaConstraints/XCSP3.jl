module XCSP3

#SECTION - Imports
import DataStructures
import EzXML
import JSON
import Random
import TestItems: @testitem
import XZ_jll

include("model_interfaces.jl")

#SECTION - Exports
export AbstractObjective, ObjectiveType, MinimizeObjective, MaximizeObjective
export Expression, Sum, Minimum, Maximum, NValues, Lex
export AbstractConstraint, IntensionConstraint, ExtensionConstraint
export CoreConstraint, CoreElement, GenericConstraint, GenericVariable, GenericObjective
export XCSP3_CONSTRAINT_TAGS, XCSP3_META_CONSTRAINT_TAGS, is_xcsp3_constraint_tag
export XCSP3_FRAMEWORK_TYPES, XCSP3_VARIABLE_TYPES
export RegularConstraint, MDDConstraint
export Instance
export parse_constraints, parse_core_constraints, parse_instance, read_instance
export write_instance, generate_framework_instance
export variable_annotations, filtering_annotations, search_annotations
export bind_adhoc
export xml_to_json, json_to_xml, write_instance_json, parse_instance_json
export semantic_id, semantic_variant, semantic_version, validate_core_constraint, write_core_constraints
export cpe_bridge_families, register_cpe_bridges!
export satisfies_circuit, satisfies_extension, coverage_registry, coverage_entry
export prepare_language_constraint, satisfies_language_constraint
export IntegerSolution, DiscreteSolution, FuzzySolution, parse_solution, write_solution, validate_solution,
    solution_assignment, solution_output
export RealSolution, RealSolutionInterval
export verify_real_exponential_certificate
export verify_real_log_objective_certificate
export satisfies_instantiation
export objective_value, verify_solution
export AllDifferentHallProof, verify_all_different_infeasibility
export TableSupportRefutation, verify_table_infeasibility
export LanguageCutProof, verify_language_infeasibility
export AffineCongruenceProof, verify_sum_infeasibility
export IntegerDifferenceProof, verify_integer_difference_infeasibility
export ElementSupportRefutation, verify_element_infeasibility
export UnitClauseRefutation, verify_clause_infeasibility
export BooleanImplicationRefutation, verify_boolean_implication_infeasibility
export CountSupportRefutation, verify_count_infeasibility
export CardinalityCutRefutation, verify_cardinality_infeasibility
export CumulativeLoadRefutation, verify_cumulative_infeasibility
export NoOverlapPairRefutation, NoOverlapWindowRefutation, verify_no_overlap_infeasibility
export BinPackingCutRefutation, verify_bin_packing_infeasibility
export KnapsackWeightRefutation, KnapsackProfitRefutation, verify_knapsack_infeasibility
export CircuitRefutation, verify_circuit_infeasibility
export AllEqualDomainRefutation, verify_all_equal_infeasibility
export CoveredPrecedenceRefutation, verify_precedence_infeasibility
export ChannelSupportRefutation, verify_channel_infeasibility
export solve_integer, verify_integer_assignment, prepare_finite_integer_verifier, prepare_integer_relations
export solve_affine_integer, verify_affine_integer_solution
export verify_symbolic_solution, solve_symbolic
export verify_set_solution, solve_set
export GraphValue, verify_graph_solution, solve_graph
export verify_real_solution, solve_real
export AlgebraicReal, verify_polynomial_real_solution, solve_polynomial_real
export TemporalConflict, TemporalInfeasibilityProof, verify_temporal_infeasibility, verify_temporal_solution, solve_temporal
export RCC8Refutation, verify_rcc8_infeasibility, verify_rcc8_solution, solve_rcc8
export verify_weighted_solution, solve_weighted
export verify_fuzzy_solution, solve_fuzzy
export QuantifiedProof, QuantifiedNode, verify_quantified_proof, solve_quantified
export QuantifiedOptimum, solve_quantified_optimization, verify_quantified_optimum
export StochasticPolicy, SymbolicStochasticNode, solve_stochastic, verify_stochastic_policy
export StochasticInfeasibilityProof, verify_stochastic_infeasibility
export solve_distributed, verify_distributed_solution
export parse_expression, evaluate_expression, satisfies_intension
export satisfies_counting
export satisfies_scheduling
export satisfies_connection
export satisfies_channel, satisfies_precedence
export satisfies_packing
export satisfies_slide
export satisfies_comparison
export satisfies_sum

#SECTION - Includes
include("variable.jl")
include("objective.jl")
include("constraint.jl")
include("constraints/intension.jl")
include("constraints/extension.jl")
include("constraints/regular.jl")
include("constraints/mdd.jl")
include("constraints/core.jl")
include("constraints/circuit.jl")
include("constraints/successor_graph.jl")
include("constraints/extension_table.jl")
include("constraints/hybrid_table.jl")
include("constraints/language.jl")
include("constraints/grammar.jl")
include("constraints/expression.jl")
include("constraints/counting.jl")
include("constraints/sum_costs.jl")
include("constraints/scheduling.jl")
include("constraints/connection.jl")
include("constraints/relations.jl")
include("constraints/permutation.jl")
include("constraints/flow.jl")
include("constraints/packing.jl")
include("constraints/slide.jl")
include("constraints/seqbin.jl")
include("constraints/sequence.jl")
include("constraints/stretch.jl")
include("constraints/comparison.jl")
include("constraints/sum.jl")
include("constraints/logic.jl")
include("constraints/reification.jl")
include("instance.jl")
include("parser.jl")
include("instance_xml.jl")
include("instance_json.jl")
include("constraints/adhoc.jl")
include("solution.jl")
include("verify.jl")
include("integer_search.jl")
include("integer_relational_filter.jl")
include("integer_hall.jl")
include("integer_table_proof.jl")
include("integer_language_proof.jl")
include("integer_congruence_proof.jl")
include("integer_difference_proof.jl")
include("integer_element_proof.jl")
include("integer_clause_proof.jl")
include("integer_implication_proof.jl")
include("integer_count_proof.jl")
include("integer_flow_proof.jl")
include("integer_cardinality_proof.jl")
include("integer_cumulative_proof.jl")
include("integer_no_overlap_proof.jl")
include("integer_bin_packing_proof.jl")
include("integer_knapsack_proof.jl")
include("integer_circuit_proof.jl")
include("integer_equal_proof.jl")
include("integer_precedence_proof.jl")
include("integer_channel_proof.jl")
include("symbolic_search.jl")
include("set_search.jl")
include("set_intension.jl")
include("discrete_solution.jl")
include("graph_search.jl")
include("real_affine.jl")
include("real_search.jl")
include("real_solution.jl")
include("real_transcendental_interval.jl")
include("real_transcendental_objective.jl")
include("real_polynomial.jl")
include("real_multiobjective.jl")
include("temporal_search.jl")
include("rcc8_search.jl")
include("weighted_virtual_arc.jl")
include("weighted_search.jl")
include("fuzzy_search.jl")
include("integer_smt.jl")
include("quantified_search.jl")
include("quantified_optimization.jl")
include("stochastic_search.jl")
include("stochastic_proof.jl")
include("distributed_agents.jl")
include("coverage.jl")

#SECTION - Main function (optional)

end
