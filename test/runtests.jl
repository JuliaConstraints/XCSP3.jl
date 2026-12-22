using XCSP3
using Test
using Aqua
using JET
using TestItemRunner
import z3_jll
include("coverage_evidence.jl")

# Coverage diagnostics (Julia 1.13.5): a function header can have zero hits
# even when statements in its body run. Examples include _validate_clause,
# _write_clause!, _source_logical_children, _satisfies_clause, _unary_table_bounds
# and _smt_integer_slide_windows. Compare two runs
# from the same checkout, using a distinct absolute LCOV path for each:
# Pkg.test("XCSP3"; coverage=true, julia_args=["--code-coverage=/tmp/normal.info"])
# Pkg.test("XCSP3"; coverage=true, julia_args=["--inline=no", "--code-coverage=/tmp/noinline.info"])
# Match SF paths and DA line numbers. Missing DA entries are not zero hits.
# Keep the normal run as the baseline. The diagnostic run can emit extra
# counters and must not be used for performance or allocation benchmarks.
#
# Recheck these guards if the supported input language changes. No coverage
# exclusions are needed. Each registered core tag has a specific parser and
# validator, and retained XML is accepted before the generic fallback.
# _symbolic_counting_condition! receives only literals inside set(...).
# _xcsp_lex_pair! gets equal, nonempty rows and returns at the last pair.
# The integer SMT objective path handles every ObjectiveType.
# In _solve_real_branch, inconsistent input rows produce a false constant
# during projection before the final objective bounds are inspected.
# The failing check_pair callback in the row normalization test must never run.
results = @testset "XCSP3 complete suite" begin
    @test Base.get_extension(XCSP3, :XCSP3Z3Ext) !== nothing
    include("core_workloads.jl")
    include("core_validation.jl")
    include("xml_boundaries.jl")
    include("set_channels.jl")
    include("discrete_boundaries.jl")
    include("real_boundaries.jl")
    include("weighted_boundaries.jl")
    include("smt_boundaries.jl")
    include("proof_boundaries.jl")
    include("propagation_boundaries.jl")
    include("integer_boundaries.jl")
    include("z3_protocol.jl")
    include("cpe_semantic.jl")
    include("cpe_sets.jl")
    include("cpe_sets_core.jl")
    include("cpe_boundaries.jl")
    if !isnothing(Base.find_package("CBLS"))
        include("core_cpe.jl")
    end
    @testset "Core registry evidence" begin
        cases, passed = CoverageEvidence.replay_core()
        entries = coverage_registry().entries
        @test length(cases) == length(passed) == 106
        evidence = CoverageEvidence.evidence_report(entries, cases, passed)
        for case in cases
            form = only(case.forms)
            for op in (:read_xml, :generate, :validate, :write_xml, :verify_assignment, :expected_result)
                @test haskey(evidence.covered, (form..., :operation, op))
            end
            @test haskey(evidence.covered, (form..., :profile, :finite_integer_reference))
        end
        smt, verified = CoverageEvidence.replay_core(; z3=true)
        @test length(smt) == length(verified) == 84
        smt_report = CoverageEvidence.evidence_report(entries, smt, verified)
        for case in smt
            key = (only(case.forms)..., :profile, only(case.profiles))
            @test haskey(smt_report.covered, key)
            @test !haskey(evidence.covered, key)
        end
        # A registered witness alone must never pass the audit.
        @test isempty(CoverageEvidence.evidence_report(entries, cases, Set()).covered)
    end

    @testset "XCSP3.jl" begin
        @testset "XCSP3 3.2 constraint recognition" begin
            @test XCSP3.XCSP3_SPEC_VERSION == v"3.2"
            @test all(is_xcsp3_constraint_tag,
                ("flow", "maximumArg", "minimumArg", "adhoc", "ifThen", "ifThenElse", "xor", "iff"))
            @test is_xcsp3_constraint_tag("networkFlow")
            @test !is_xcsp3_constraint_tag("unknownConstraint")
        end
        @testset "Scalar lists and valued scopes" begin
            layouts = Dict()
            domains = Dict("x" => 0:1, "y" => 0:1)
            @test XCSP3._parsed_scalar_list(strip(" x y "), layouts) == ["x", "y"]
            @test XCSP3._parsed_scalar_list("", layouts) == String[]
            @test isnothing(XCSP3._parsed_scalar_list("x 42", layouts))
            @test XCSP3._valued_scope("y x", layouts, domains) == ["y", "x"]
            for text in ("", "x 42", "x z")
                @test_throws ArgumentError XCSP3._valued_scope(text, layouts, domains)
            end
        end
        @testset "Code quality (Aqua.jl)" begin
            Aqua.test_all(XCSP3)
        end
        @testset "Code linting (JET.jl)" begin
            if pkgversion(JET) < v"0.12"
                JET.test_package(XCSP3; target_defined_modules = true)
            else
                JET.test_package(XCSP3; target_modules = (XCSP3,))
            end
        end
        @testset "Colocated package tests" begin
            @run_package_tests
        end
        @testset "Registry evidence distinguishes operations and solver profiles" begin
            entries = coverage_registry().entries
            cases = CoverageEvidence.CASES
            native = (:reification, :set_intension_equivalent, :profile, :finite_set_membership)
            moi = (:reification, :set_intension_equivalent, :profile, :moi_bounded_table)
            expected = (:reification, :set_intension_equivalent, :operation, :expected_result)
            xml = (:reification, :set_intension_equivalent, :operation, :read_xml)
            graph_xml = (:solution, :omitted_or_wildcard_unused_graph, :operation, :read_xml)
            proof = (:all_different, :hall_refutation, :profile, :finite_integer_reference)
            empty_report = CoverageEvidence.evidence_report(entries, cases, Set())
            @test isempty(empty_report.covered)
            @test native in empty_report.unresolved
            @test proof in empty_report.unresolved
            @test graph_xml in empty_report.undeclared
            @test graph_xml ∉ empty_report.unresolved
            passed = Set(CoverageEvidence.case_id(case) for case in cases if basename(case.file) == "set_intension.jl")
            report = CoverageEvidence.evidence_report(entries, cases, passed)
            @test all(key -> haskey(report.covered, key), (native, expected, xml))
            @test moi in report.unresolved
            @test !haskey(report.covered, moi)
            @test_throws ArgumentError CoverageEvidence.evidence_report(entries, (cases..., first(cases)), passed)
            counting = only(case for case in cases if (:nvalues, :increasing) in case.forms)
            repeat_case = merge(counting, (; test="Independent replay"))
            repeated = (counting, repeat_case)
            repeated_report = CoverageEvidence.evidence_report(entries, repeated, Set(map(CoverageEvidence.case_id, repeated)))
            repeated_key = (:nvalues, :increasing, :operation, :read_xml)
            @test length(repeated_report.covered[repeated_key]) == 2
            @test length(repeated_report.covered) == 12
            wrong_case = merge(first(cases), (; profiles=(:unrecognized_backend,)))
            @test_throws ArgumentError CoverageEvidence.evidence_report(entries, (wrong_case,), passed)
        end
    end
end
counts = Test.get_test_counts(results)
@test counts.broken + counts.cumulative_broken == 0
