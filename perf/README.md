# XCSP3 performance checks

Each family in sections 4–6 of the Core inventory has a small integer
instance and a feasible assignment. The suite also exercises stretch.
These are family smoke tests. They do not measure all variants or large models.

## Check the fixtures

From the repository root, use Julia 1.13.5 for the allocation baseline.

```sh
julia --project=. --threads=1 -e 'using Pkg; Pkg.instantiate(); using Test, XCSP3; include("test/core_workloads.jl"); include("test/core_variants.jl"); include("test/core_proofs.jl"); include("test/core_allocations.jl"); include("test/variant_allocations.jl")'
```

The checks require complete family coverage, match semantic identifiers and
verify the assignment before timing. XML round trips compare the expanded
model and recheck the witness. The allocation test measures three warmed
calls and checks the minimum against the recorded baseline with a margin of
25% or 1 KiB, whichever is larger. It excludes fixture setup and result checks.

## Run PerfChecker

```sh
julia --project=perf -e 'using Pkg; Pkg.instantiate()'
julia --project=perf perf/run.jl slide element_matrix
```

Omit the family arguments for the entire corpus. Each family runs XML
parsing, XML writing and assignment verification separately. BenchmarkTools,
Chairmarks and allocation profiling run in separate processes. Reports are
written below `perf/reports`. An unavailable collector or failed check
causes a nonzero exit. For comparisons use the same Julia version, dependency
resolution, hardware and thread count. Avoid concurrent measurement jobs.

## Size and density

Use `XCSP3_SCOPE=scaled julia --project=perf perf/run.jl` for the larger
instances. To compare only scheduling workloads, append `cumulative`.
The size labels refer to the main input, such as the number of tasks.
Compare the same operation at sizes 8 and 64 within a family. Extension,
regular, MDD and cumulative have separate sparse and dense inputs at
each size. Fixture construction and witness checks run outside timing.

## Repeated assignment checks

`XCSP3_SCOPE=prepared julia --project=perf perf/run.jl` measures two
predicates on the same small witnesses. Each `feasible` call checks the
domains and the constraints. Each `local_check` call checks the single
posted relation. Both reuse their prepared plan and integer assignment.
The small instances keep domain materialization within the verifier's
assignment budget. Use the scaled catalog for full solution verification
without domain enumeration.

## Variant workloads

Use the variant catalog to distinguish syntax and semantic variants within
a family. Each workload includes a complete assignment. The tests require
a one-to-one mapping from these cases to the non-proof entries of Core
sections 4–6 in the package registry. A witness is checked before and after
round-trip serialization.

```sh
XCSP3_SCOPE=variants XCSP3_COLLECTORS=benchmark,chairmark julia --project=perf perf/run.jl slide
```

Select `profile` or `wall_profile` to investigate CPU or elapsed time. Running
all collectors over all variants starts many worker processes. Narrow the
family and collector list for local development.

## Model construction projections

`XCSP3_SCOPE=projections` measures isolated model construction for the 266
(variant, profile) couples that the coverage registry qualifies for MOI and
JuMP execution profiles over the variant fixtures. Each scenario builds one
model with an explicit profile through `XCSP3.moi_model` (`moi_*` profiles)
or `XCSP3.jump_model` (`jump_*` profiles), mirroring
`test/core_projection.jl`. `XCSP3_SCOPE=cpe` measures the 90 variant cases
through `XCSP3.cpe_model`. Both scopes run a single `construct` operation
from `perf/projections.jl`.

The witness assignment is verified before timing in `prepare` and
revalidated after construction in `verify`, which also checks the recorded
profile, the decision variable names and, for CPE, the constraint count.
Parsing and witness checks stay outside the timed operation.

These scopes need the optional backends in the perf project: MathOptInterface
for `moi_*` profiles, JuMP with MathOptInterface for `jump_*` profiles, and
ConstraintProgrammingExtensions with MathOptInterface for `cpe`. The backends
load only in these scopes; the other catalogs never include
`perf/projections.jl`. When a backend package is absent from the worker
project, the affected scenarios report as unavailable and the run ends with
an explicit error listing them.

```sh
XCSP3_SCOPE=projections XCSP3_COLLECTORS=benchmark,chairmark julia --project=perf perf/run.jl slide
XCSP3_SCOPE=cpe julia --project=perf perf/run.jl circuit
```

Family arguments, collectors and sharding apply as for the other catalogs.
These two scopes also run in the scheduled pipeline alongside the original
catalogs.

## Infeasibility certificates

Use `XCSP3_SCOPE=proofs` for the separate certificate catalog. Preparation
requests a proof with zero enumerated assignments. Each measured operation
verifies the resulting certificate. The tests independently enumerate the
small domains and require the verifier to reject a corrupted certificate.

```sh
XCSP3_SCOPE=proofs julia --project=perf perf/run.jl circuit
```

## Baseline

`core_baseline.csv` contains 466 warmed operation medians collected on
Apple M2 Max, Julia 1.13.5, one thread, XCSP3 0.0.3, PerfChecker 1.2.0,
BenchmarkTools 1.7.0 and Chairmarks 1.3.1. Each backend used one evaluation
per sample, up to 50 samples and 0.5 seconds per operation. The in-process
checks used the PerfChecker backend hooks, with verification outside timing.
Other jobs were active on the host. Timing columns are indicative and are
not CI thresholds. The data cover five operations on 90 witness variants
and certificate verification on 16 refutation variants. Construction reuses parsed arguments and
copies the attributes into fresh constraint objects. Validation calls
`validate_core_constraint` on each object. This measures neither model generation
from scratch nor the full XML parser in those two operations.

The allocation check uses the higher byte count from the two backends plus
a margin to catch large changes. Recalibrate on a supported Julia version
only after reviewing the cause of the allocation change.

## Scheduled checks

A scheduled GitLab pipeline or a pipeline with `XCSP3_RUN_PERF=1` runs the
seven catalogs after the allocation checks. Twelve jobs share one resource
group so measurements run sequentially. Each job takes every twelfth
scenario from its starting index. Each scenario must return exactly one
qualified result per requested collector. The jobs retain reports for 14 days.

To rerun the first partition of the variant catalog locally, use
`XCSP3_SCOPE=variants XCSP3_SHARD_INDEX=1 XCSP3_SHARD_COUNT=12 julia --project=perf perf/run.jl`.
