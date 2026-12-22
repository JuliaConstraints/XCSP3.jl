# Coverage and performance

Check support at the level of a particular variant and operation. Recognition
of an XML tag alone does not establish that a given solver or verifier
implements it. The registry associates entries with specification sections.

```@example inventory
using XCSP3
forms = filter(e -> e.family == :all_different && e.variant != :section,
    coverage_registry().entries)
@assert !isempty(forms)
[(e.variant, e.read_xml, e.write_xml, e.verify_assignment) for e in forms]
```

## Reproduce the checks

From the repository root, run the package tests with `Pkg.test()`.
The test target installs and loads `z3_jll` and fails on any skipped or
broken assertion. Normal installations keep Z3 optional. Run
`julia --startup-file=no .ci/without_z3.jl` to check the behavior of
integer and real certificate verification in a fresh environment without Z3.

The family fixtures check semantic identifiers, satisfiable assignments and
XML round trips. The evidence audit in `test/coverage_evidence.jl` tracks
individual variants against named tests and separates missing evidence from
undeclared operations. For the Core constraints in sections 4–6, it also
runs the same variant and certificate suites as the package tests. Each
variant must pass its own named checks. A successful finite integer search
provides no evidence for a JuMP, MOI or Z3 profile.

With Z3 installed, the audit runs 79 affine and 5 nonlinear integer witnesses.
For each witness it checks the prepared model, solves the instance and verifies
the assignment returned by Z3. The 106 finite integer witnesses and these 84
Z3 witnesses check the six operations and applicable native profiles.

Run `julia --startup-file=no .ci/projection.jl` to include MOI and JuMP.
For each of 133 formulation profiles per interface, the test fixes the
original variables and checks feasibility after projecting out auxiliaries.
It compares 7,704 assignments against the independent integer verifier.
The Core audit fails if any declared operation or profile lacks evidence.

See [XCSP3-core, sections 4–6](https://arxiv.org/pdf/2009.00514v4) for the
constraint inventory. The performance suite also measures stretch from
the full format separately.

The satisfiable cases check a supplied assignment and the answer returned
by the reference search. The proof cases verify the certificate, reject a
modified certificate and exhaust the small domains independently.

To measure a particular family, instantiate the performance environment
and choose a scenario from its catalog.

```sh
julia --project=perf -e 'using Pkg; Pkg.instantiate()'
julia --project=perf perf/run.jl all_different
```

Construction of the input and verification of the answer are outside the
timed call. The reader and writer allocate their returned objects. Compare
them separately from repeated verification on an existing instance.
