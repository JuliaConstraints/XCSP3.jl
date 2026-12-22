# Optional model interfaces

XCSP3.jl reads, writes, validates and verifies instances without any
modeling package. Three optional extensions add model builders when their
packages are loaded. None of them installs or runs a solver: each one only
constructs a model that you can copy to an optimizer of your choice.

The examples on this page share one session and run in order.

## Activation

| Extension | Packages to load | Entry point |
| --- | --- | --- |
| `XCSP3MOIExt` | `MathOptInterface` | `XCSP3.moi_model` |
| `XCSP3JuMPExt` | `JuMP` (which loads `MathOptInterface`) | `XCSP3.jump_model` |
| `XCSP3CPEExt` | `ConstraintProgrammingExtensions` and `MathOptInterface` | `XCSP3.cpe_model` |

These packages are weak dependencies. Each entry point is declared by XCSP3
and receives its methods from the extension, so a session that does not load
the package sees no method and the call raises a `MethodError`:

```julia
# In a session where MathOptInterface is not loaded:
using XCSP3
Base.get_extension(XCSP3, :XCSP3MOIExt)  # nothing
# XCSP3.moi_model(instance) then raises:
# MethodError: no method matching moi_model(::Instance)
```

Loading an extension never changes parsing, writing or verification.

## MOI models

`XCSP3.moi_model(instance; profile = :auto, kwargs...)` lowers a finite
integer `CSP` or `COP` into a `MOI.Utilities.Model{Float64}` and returns a
named tuple with four fields:

- `model` — the MOI model, with no optimizer attached.
- `variables` — a `Dict{String,MOI.VariableIndex}` mapping each source
  variable name (arrays expand to one entry per cell) to a MOI variable that
  carries its original XCSP3 value.
- `profiles` — the formulations actually used, drawn from `:moi_affine`,
  `:moi_bounded_table`, `:moi_pair_tables`, `:moi_window_tables` and
  `:moi_layered_flow`.
- `scanned_tuples` — the number of table and flow candidates enumerated
  during the lowering.

```julia
using XCSP3, MathOptInterface

xml = """
<instance format="XCSP3" type="CSP">
  <variables>
    <var id="a">1..3</var>
    <var id="b">1..3</var>
  </variables>
  <constraints>
    <allDifferent>a b</allDifferent>
    <extension><list>a b</list><supports>(1,2) (2,3) (3,1)</supports></extension>
  </constraints>
</instance>
"""
instance = parse_instance(xml)

lowered = XCSP3.moi_model(instance)
@assert lowered.profiles == [:moi_affine, :moi_bounded_table]
@assert lowered.scanned_tuples == 3
@assert sort(collect(keys(lowered.variables))) == ["a", "b"]
```

Copy the model to an optimizer with `MOI.copy_to(optimizer, lowered.model)`.
The returned mapping sends each source index to its optimizer index, and
`MOI.get(optimizer, MOI.VariablePrimal(), mapping[lowered.variables[name]])`
reads back the original value of `name`.

### Profiles

The `profile` keyword selects the formulation. A forced profile that cannot
lower a constraint raises an `ArgumentError` instead of silently changing
representation.

| Profile | Lowers |
| --- | --- |
| `:auto` | chooses per constraint: `slide` windows (affine when possible, otherwise window tables), `regular` and `mdd` as layered flow, `extension` as bounded tables, affine forms when available, `noOverlap` as pair tables, then a bounded-table fallback |
| `:moi_affine` | affine forms only: sums, clauses, reification, comparisons, `allDifferent`, `allEqual`, `channel`, `circuit`, `count`, `nValues`, `cardinality`, `lex`, `ordered`, `element`, `precedence`, `binPacking`, `knapsack`, `cumulative`, `noOverlap`, extrema, and `slide` windows that all lower affinely |
| `:moi_bounded_table` | support and conflict tables for `extension`, and a bounded support table over the scope of any other constraint |
| `:moi_pair_tables` | `noOverlap` decomposed into one table per task pair |
| `:moi_window_tables` | each `slide` window as a table |
| `:moi_layered_flow` | `regular` and `mdd` as layered flow networks |

```julia
table_xml = """
<instance format="XCSP3" type="CSP">
  <variables><var id="a">1..3</var><var id="b">1..3</var></variables>
  <constraints><extension><list>a b</list><supports>(1,2) (2,3) (3,1)</supports></extension></constraints>
</instance>
"""
table_instance = parse_instance(table_xml)

@assert XCSP3.moi_model(table_instance; profile = :moi_bounded_table).profiles == [:moi_bounded_table]
refusal = try
    XCSP3.moi_model(table_instance; profile = :moi_affine)
    nothing
catch err
    err.msg
end
@assert refusal == "profile moi_affine cannot lower this XCSP3 constraint"
```

Under `:auto` the recorded `profiles` show what was actually built:

```julia
regular_xml = """
<instance format="XCSP3" type="CSP">
  <variables><var id="x0">0..1</var><var id="x1">0..1</var><var id="x2">0..1</var></variables>
  <constraints>
    <regular><list>x0 x1 x2</list><transitions>(s,0,s)(s,1,t)(t,0,s)(t,1,t)</transitions><start>s</start><final>t</final></regular>
  </constraints>
</instance>
"""
@assert XCSP3.moi_model(parse_instance(regular_xml)).profiles == [:moi_layered_flow]

slide_xml = """
<instance format="XCSP3" type="CSP">
  <variables><var id="x0">0..1</var><var id="x1">0..1</var><var id="x2">0..1</var><var id="x3">0..1</var></variables>
  <constraints><slide circular="true"><list>x0 x1 x2 x3</list><intension>ne(%0,%1)</intension></slide></constraints>
</instance>
"""
slide_instance = parse_instance(slide_xml)
@assert XCSP3.moi_model(slide_instance).profiles == [:moi_affine]
@assert XCSP3.moi_model(slide_instance; profile = :moi_window_tables).profiles == [:moi_window_tables]

nooverlap_xml = """
<instance format="XCSP3" type="CSP">
  <variables><var id="x0">0..1</var><var id="x1">0..1</var></variables>
  <constraints><noOverlap><origins>x0 x1</origins><lengths>1 1</lengths></noOverlap></constraints>
</instance>
"""
nooverlap_instance = parse_instance(nooverlap_xml)
@assert XCSP3.moi_model(nooverlap_instance).profiles == [:moi_affine]
@assert XCSP3.moi_model(nooverlap_instance; profile = :moi_pair_tables).profiles == [:moi_pair_tables]
```

For a `COP`, the objective must be scalar. `:auto` and `:moi_affine` lower it
affinely when possible; `:auto` and `:moi_bounded_table` otherwise fall back
to a ranked bounded table. `:moi_pair_tables`, `:moi_window_tables` and
`:moi_layered_flow` cannot lower an objective and raise an `ArgumentError`.
A `CSP` must not declare objectives.

### Budgets

All budget keywords accept integers and are validated at call time; unknown
keywords are refused.

| Keyword | Default | Accepted range |
| --- | --- | --- |
| `max_variables` | 10000 | positive |
| `max_domain_values` | 100000 | positive |
| `max_table_tuples` | 10000 | positive |
| `max_total_tuples` | 100000 | positive |
| `max_grammar_work` | 100000 | nonnegative |
| `max_bound_pairs` | 100000 | nonnegative |

Exhausting a table budget raises an `ArgumentError` carrying a
`moi_table_limit` code; `scanned_tuples` reports how much of the budget the
lowering consumed.

## JuMP models

`XCSP3.jump_model(instance; profile = :auto, kwargs...)` reuses the MOI
lowering and copies it into a `JuMP.Model` through `MOI.copy_to`, so
variables, constraints and objectives are remapped automatically. The model
carries two entries:

- `model[:decision_variables]` — a `Dict` from source variable names to
  `JuMP.VariableRef`.
- `model[:xcsp3_profiles]` — the formulations used, recorded with the
  `jump_` prefix.

`profile` accepts `:auto`, `:cpe`, or a `jump_` name that maps to the
matching `moi_` profile (`jump_affine` to `moi_affine`, `jump_bounded_table`
to `moi_bounded_table`, and so on). `profile = :cpe` requires
`ConstraintProgrammingExtensions` to be loaded and builds through
`XCSP3.cpe_model` instead, preserving global constraints. Remaining keywords
pass through to the underlying builder.

```julia
using JuMP

model = XCSP3.jump_model(table_instance; profile = :jump_bounded_table)
@assert model[:xcsp3_profiles] == [:jump_bounded_table]
@assert model[:decision_variables]["a"] isa JuMP.VariableRef
@assert sort(collect(keys(model[:decision_variables]))) == ["a", "b"]

using ConstraintProgrammingExtensions

cpe_jump = XCSP3.jump_model(table_instance; profile = :cpe)
@assert cpe_jump[:xcsp3_profiles] == [:cpe]
```

## CPE models

`XCSP3.cpe_model(instance; max_domain_values = 100_000)` keeps native global
constraints instead of decomposing them into rows. It returns a named tuple
with four fields:

- `model` — a `MOI.Utilities.UniversalFallback` wrapping a
  `MOI.Utilities.Model{Float64}`.
- `variables` — a `Dict` from expanded source names to `MOI.VariableIndex`.
  Each variable carries `MOI.Integer()` and a `CPE.Domain` set enumerated
  exactly from its declared finite domain, without floating-point conversion.
- `constraints` — one `MOI.ConstraintIndex` per source constraint, in source
  order. Each pairs a `MOI.VectorOfVariables` function over the constraint
  scope with an `XCSP3Core{family}` set carried by `XCSP3CPEExt`, or
  `XCSP3Cardinality` for `cardinality`. Inspect them through these returned
  indices. The carriers live in the extension itself, so the builder runs on
  the public ConstraintProgrammingExtensions 0.8.0 line from General.
- `profile` — `:cpe`.

## CPE bridges

`XCSP3CPEExt` also carries eight XCSP3 bridges — Instantiation, AllEqual,
AllDifferent, Slide, Cardinality, Distribute, Table and ShortTable — that lower
the carriers onto ConstraintProgrammingExtensions and MathOptInterface sets.
Loading the extension registers nothing: activation is always explicit through
`XCSP3.register_cpe_bridges!` on a bridged model that accepts
`MOI.Bridges.add_bridge`.

```julia
using MathOptInterface, ConstraintProgrammingExtensions
const MOI = MathOptInterface

model = MOI.Bridges.LazyBridgeOptimizer(MOI.Utilities.Model{Float64}())
XCSP3.register_cpe_bridges!(model)                    # all eight families
XCSP3.register_cpe_bridges!(model; families=:table)   # one family
XCSP3.register_cpe_bridges!(model; families=(:table, :short_table))
@assert XCSP3.cpe_bridge_families() == (:instantiation, :all_equal, :all_different,
    :slide, :cardinality, :distribute, :table, :short_table)
```

Consumers reach the carriers and their semantic identities through stable
entry points — `XCSP3.semantic_id`, `XCSP3.semantic_variant` and
`XCSP3.semantic_version` — instead of depending on extension load order.

`cpe_model` does not lower objectives and refuses instances that declare
them. `max_domain_values` bounds the total number of enumerated domain
values across all variables.

```julia
using MathOptInterface, ConstraintProgrammingExtensions
const MOI = MathOptInterface

built = XCSP3.cpe_model(instance)
@assert built.profile == :cpe
@assert length(built.constraints) == length(instance.constraints)
set = MOI.get(built.model, MOI.ConstraintSet(), first(built.constraints))
fun = MOI.get(built.model, MOI.ConstraintFunction(), first(built.constraints))
@assert fun isa MOI.VectorOfVariables
@assert MOI.dimension(set) == length(fun.variables)
```

## Limits

- Only integer `CSP` and `COP` instances are lowered. Temporal instances
  (`QSTR`, `TCSP`) and real, graph, set or symbolic variables are refused
  with an `ArgumentError`.
- Declared domains must be finite, or made finite by bounds implied by
  affine constraints. Domain values must be exactly representable as
  `Float64` (absolute value below 2^53), otherwise the lowering fails with a
  `moi_domain_range` error.
- A `COP` requires exactly one scalar objective; a `CSP` must not contain
  objectives; `cpe_model` refuses any objective.
- Table, domain, grammar and bound-pair budgets bound the lowering work and
  raise an `ArgumentError` when exhausted.
- The builders construct models; they do not solve them. No optimizer is
  required, attached or selected, and no conversion to another solver
  happens implicitly.
- The coverage registry declares further execution profiles for later
  milestones. `moi_model` validates `profile` against the list above and
  refuses the others with an `ArgumentError` while the extensions are being
  completed.

```julia
symbolic_xml = """
<instance format="XCSP3" type="CSP">
  <variables><var id="c1" type="symbolic">red blue</var><var id="c2" type="symbolic">red blue</var></variables>
  <constraints><allDifferent>c1 c2</allDifferent></constraints>
</instance>
"""
symbolic_refusal = try
    XCSP3.moi_model(parse_instance(symbolic_xml))
    nothing
catch err
    err.msg
end
@assert symbolic_refusal == "symbolic XCSP3 variables are not supported by moi_model"

cop_xml = """
<instance format="XCSP3" type="COP">
  <variables><var id="a">1..3</var><var id="b">1..3</var></variables>
  <constraints><allDifferent>a b</allDifferent></constraints>
  <objectives><minimize>add(a, b)</minimize></objectives>
</instance>
"""
cop_instance = parse_instance(cop_xml)
@assert XCSP3.moi_model(cop_instance).profiles == [:moi_affine]

cop_cpe_refusal = try
    XCSP3.cpe_model(cop_instance)
    nothing
catch err
    err.msg
end
@assert cop_cpe_refusal == "XCSP3.cpe_model does not lower objectives"

cop_profile_refusal = try
    XCSP3.moi_model(cop_instance; profile = :moi_pair_tables)
    nothing
catch err
    err.msg
end
@assert cop_profile_refusal == "profile moi_pair_tables cannot lower this XCSP3 constraint"

table_budget_refusal = try
    XCSP3.moi_model(table_instance; max_table_tuples = 1)
    nothing
catch err
    err.msg
end
@assert table_budget_refusal == "moi_table_limit: The support table exceeds its configured pattern budget."

cpe_budget_refusal = try
    XCSP3.cpe_model(instance; max_domain_values = 2)
    nothing
catch err
    err.msg
end
@assert cpe_budget_refusal == "CPE domain enumeration exceeds max_domain_values=2"
```

## Migration guide

**From native verification to a model builder.** Keep the same `Instance`
value: the optional builders read it without modifying it, and the native
readers, writers and verifiers are unchanged. Cross-check the builder
against the native reference before trusting a lowering: the variable keys
must match the prepared verifier, and each assignment must keep its native
verdict.

```julia
plan = XCSP3.prepare_finite_integer_verifier(instance; max_assignments = 100_000)
@assert Set(keys(lowered.variables)) == Set(plan.variables)
good = Dict("a" => 1, "b" => 2)
bad = Dict("a" => 1, "b" => 1)
@assert plan.feasible(good)
@assert !plan.feasible(bad)
```

After solving a copied model, project the result back through
`lowered.variables` (or `model[:decision_variables]` for JuMP) and check the
projected assignment with `verify_integer_assignment(instance, assignment)`.

**From MOI to JuMP.** Pass the same instance and budgets to
`XCSP3.jump_model`. Rename profiles from `moi_` to `jump_`; the recorded
formulations appear in `model[:xcsp3_profiles]` with the `jump_` prefix.
The copy uses `MOI.copy_to`, so indices are remapped for you.

**From decomposed tables to native globals.** Replace `moi_model` with
`cpe_model`, or call `jump_model(instance; profile = :cpe)`, to keep one
native set per source constraint. Move `COP` objectives back to the MOI or
JuMP path first, because the CPE builder does not lower objectives.

**When a profile refuses a constraint.** Retry with `profile = :auto` or
`profile = :moi_bounded_table`, then read `profiles` (or
`model[:xcsp3_profiles]`) and `scanned_tuples` to see what was built.
There are no aliases and no silent fallbacks: unknown profile names,
unsupported instance kinds and exhausted budgets all raise an
`ArgumentError` that names the cause.
