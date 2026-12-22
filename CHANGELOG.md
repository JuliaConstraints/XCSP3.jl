# Changelog

## 1.0.0

Keep parsing and verification independent of solver packages. Load MOI,
JuMP and CPE through optional extensions. Preserve integer violation costs
in mixed symbolic models.

Carry the XCSP3 semantic sets and the eight XCSP3 bridges inside
`XCSP3CPEExt` so the CPE builder and `XCSP3.register_cpe_bridges!` run on the
public ConstraintProgrammingExtensions 0.8.0 line from General. Expose
`XCSP3.semantic_variant`, `XCSP3.semantic_version` and
`XCSP3.cpe_bridge_families` as stable consumer entry points.

## 0.0.5

Add optional MathOptInterface, JuMP and ConstraintProgrammingExtensions
integrations. Prepare finite integer relations for native models and verify
core projections against the reference evaluator.

## 0.0.4

Compare and hash core elements structurally. Avoid formatting integer
arguments as strings when checking compact references. Add executable
Core witnesses, infeasibility certificates and allocation regression tests.

Reuse working storage for repeated integer checks. Prepared language
constraints now track deterministic paths directly and share no active
states between concurrent calls. Keep exact arithmetic for large inputs.
Close Z3's input stream after the last request to avoid a race at exit.

Run the Z3 checks in the package test environment and test missing-extension
errors separately. Link each Core variant to its own search or certificate
checks in the coverage report.
