# Exchange a constraint model

XCSP3.jl reads and writes constraint models in XML. Start with two integers
and a single constraint requiring distinct values.

```@example pair
using XCSP3
xml = """
<instance format="XCSP3" type="CSP">
  <variables>
    <var id="a">1..3</var>
    <var id="b">1..3</var>
  </variables>
  <constraints><allDifferent>a b</allDifferent></constraints>
</instance>
"""
model = parse_instance(xml)
@assert semantic_id(only(model.constraints)) == :all_different
map(semantic_id, model.constraints)
```

Use `read_instance(path)` when the source is a file. Parse once if you intend
to check several assignments against the same model.

## Verify assignments

Pass a dictionary indexed by variable name. Compare a known valid assignment
and a counterexample so that dropping the constraint would fail the check.

```@example pair
good = Dict("a" => 1, "b" => 2)
bad = Dict("a" => 1, "b" => 1)
@assert verify_integer_assignment(model, good)
@assert !verify_integer_assignment(model, bad)
```

## Repeat the check

For small finite integer instances, prepare a verifier once. Set the
enumeration limit to match the size of the problem you are willing to process.
This example has nine possible assignments.

```@example pair
checker = prepare_finite_integer_verifier(model; max_assignments = 9)
@assert checker.feasible(good)
@assert !checker.feasible(bad)
```

Preparation expands each finite domain into a vector of integer values.
The assignment budget bounds the product of domain sizes. Reuse the
checker for candidates of the same instance. Change values in your own
assignment dictionary between calls. Leave it unchanged during a check.

```@example pair
candidate = copy(good)
@assert checker.feasible(candidate)
merge!(candidate, bad)
@assert !checker.feasible(candidate)
merge!(candidate, good)
@assert checker.feasible(candidate)
```

The first check in a task can initialize working storage. Larger inputs
can grow it. The allocation tests cover repeated checks of machine-integer
witnesses for 29 families. Arbitrary-precision arithmetic, complex expressions
and some structural variants can still allocate. Parsing XML and constructing
a solution are separate costs.

For a single regular constraint or MDD, call `prepare_language_constraint`
once. Pass the resulting plan to `satisfies_language_constraint` for each
assignment. Deterministic automata track one current state. A branching
automaton creates two sets of active states on first use and reuses them
for subsequent checks. Concurrent calls can use the same plan safely.
Overlapping calls may allocate additional sets.

## Write and reload

The default writer retains structural information where available. To
exchange an expanded representation, set `preserve_structure = false`.

```@example pair
for preserve in (true, false)
    encoded = write_instance(model; preserve_structure = preserve)
    decoded = parse_instance(encoded)
    @assert verify_integer_assignment(decoded, good)
    @assert !verify_integer_assignment(decoded, bad)
end
println(write_instance(model))
```

## Optional model interfaces

Loading `MathOptInterface`, `JuMP` or `ConstraintProgrammingExtensions`
adds the optional builders `XCSP3.moi_model`, `XCSP3.jump_model` and
`XCSP3.cpe_model`. They construct models without a solver and leave parsing
and verification unchanged. See [Optional model interfaces](extensions.md)
for activation, profiles, budgets, limits and a migration guide.
