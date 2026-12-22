# XCSP3

[![Build Status](https://github.com/JuliaConstraints/XCSP3.jl/actions/workflows/CI.yml/badge.svg?branch=main)](https://github.com/JuliaConstraints/XCSP3.jl/actions/workflows/CI.yml?query=branch%3Amain)
[![Coverage](https://codecov.io/gh/JuliaConstraints/XCSP3.jl/branch/main/graph/badge.svg)](https://codecov.io/gh/JuliaConstraints/XCSP3.jl)
[![Aqua](https://raw.githubusercontent.com/JuliaTesting/Aqua.jl/master/badge.svg)](https://github.com/JuliaTesting/Aqua.jl)

## Audit registry evidence

Run `julia --project=<test-environment> test/coverage_evidence.jl` from the
repository root in an environment with XCSP3 and TestItemRunner. The command
replays the named evidence tests and writes a TSV report to standard output.
The report lists each declared operation and execution profile separately
with its normative section and, when verified, the test file and name.
`unresolved` means the audit lacks an executed test for the claim.
`undeclared` marks an operation the registry does not advertise.
Use `--require-complete` to fail when any declared claim is unresolved.
When the test environment includes `z3_jll`, the audit loads it and replays
the native SMT evidence tests. Without it, claims that depend on those tests
stay unresolved unless another test supplies evidence.

## Read solver advice

`variable_annotations(instance)` returns the ordered decision and output
scopes, variable and value ordering rules, and the optional last-conflict size.
The search reads decision and heuristic advice independently of the output scope.
In finite integer search, a positive `lc` gives recently failed variables
priority after backtracking. The testing set is bounded by `lc`. Constraints
whose variables are all assigned can reject a branch before reaching a leaf.
The same finite integer search accepts `wdeg` and `dom/wdeg`. A failing
constraint gains weight, and each unassigned variable's weighted degree
sums the weights of its constraints with another unassigned variable.
Numeric variable criteria can be combined as ratios, for example
`deg/dom+lexico` or `dom/ddeg/deg`. Consecutive divisions apply from left to
right, a zero denominator gives positive infinity, and `+` introduces a
tie-breaker. Ratios of integer scores use exact rational arithmetic.
Variable order can use online `activity` and `impact`. Activity tracks
domain reductions during propagation. Impact keeps a mean residual
search-space ratio per tried value. These modes use forward checking
when the model omits a global search consistency.
The `conflicts` value rule ranks candidate values using violations of
ground constraints and incompatible values of the single remaining
neighbor of a constraint. Ties follow ascending value order.
Finite integer search honors constraint-specific and default `FC` and
`AC` filtering annotations. A forward-checking delay bounds the number
of unassigned variables strictly, with a default of two. The solver
restores the parent domains on backtracking.
The `boundsD` and `boundsZ` modes filter endpoints. Supports must use
current domain values for `boundsD` and integer values in the current
domain hulls for `boundsZ`. Both preserve holes in the selected domain.
For supported affine formulas, `boundsR` projects their real relaxation
onto each free variable and retains the supported integer endpoints.
Projection uses the solver's bound-pair budget and deadline. Formulas
outside this affine profile use the regular source constraint checks.
The finite integer profile applies global `FC`, `BC`, `AC`, and `SAC` through
`prepro` and `search`. Global `BC` uses domain-valued endpoint supports.
Constraint filtering rules override the ordinary search default. `SAC`
tests single assignments against arc consistency on the full network.
The integer profile also applies `FPWC` to the source relations and
`PC` to their binary projections, including missing pairs. The root
relations from preprocessing remain available during search.
`max_relation_work` bounds enumeration, storage and join work.
`CDC` removes unsupported pairs from existing relations using
singleton probes followed by generalized arc consistency.
For finite WCSPs with unary and binary scopes, `FDAC` shifts costs between
tables to tighten the lower bound. `EDAC` also requires each variable to
have a zero-cost value with full support in every incident table. `VAC` traces
contradictions in the zero-cost network and transfers exact rational amounts.
Gains below `1/10000` end VAC filtering with the accumulated bound. In `search`,
the selected consistency check is repeated under branch assignments. Dense
cost tables are bounded by `max_table_entries`.
The exact source search remains available for wider scopes or tables beyond
this budget.
With `search branching="2-way"`, each decision partitions the domain
into assignment and refutation branches. Refutation excludes the selected
value and reselects a variable after filtering. The default is `d-way`.
The `luby` and `geometric` restart schedules count newly encountered
conflicts. They retain the incumbent and explored regions, so returning
to the root does not repeat the proof work or reset the assignment budget.
Compact array references expand in order. Empty heuristic scopes apply to the
remaining variables. Static value orders retain exact integer priorities.
`filtering_annotations(instance)` and `search_annotations(instance)` expose
the filtering, consistency, branching and restart advice.
[XCSP3 3.2, chapter 12](https://arxiv.org/pdf/1611.03398v5#page=211)

## Exchange and verify results

Pass the source instance to `parse_solution` to recover symbolic values and
finite sets of integers or symbols as a `DiscreteSolution`. The reader expands
array selectors, uses each declaration to interpret its value and validates set
membership bounds. `write_solution` writes explicit variable names and a stable
order for set members. `verify_solution` checks discrete witnesses against
the source constraints and compares an integer objective cost when present.
Symbolic and set witnesses may omit unused variables with nonempty domains.
Use `verify_solution` with `require_optimality=true` to check a discrete
optimum claim within the specified assignment and time budgets. The same
bounded proof is available for source assignments through
`verify_symbolic_solution` and `verify_set_solution`.
Symbolic, set and graph optimality proofs use a single representative of each
omitted variable domain after checking that the variable is unused.

For a real instance, `parse_solution` returns a `RealSolution` with
exact points or `RealSolutionInterval` values. The reader and writer preserve
open bounds and exact rational endpoints. Verification checks a point against
the source model. For an enclosure, it finds a rational source-feasible point
inside the reported box and checks whether a point there realizes the reported
cost. The result distinguishes an exhausted search budget from an infeasible
box. Supported non-affine models use the optional `z3_jll` polynomial profile
and can return an exact algebraic witness for a box with rational endpoints.
The XML cost is a scalar rational. Set `require_optimality=true` to verify
an optimum claim against the original model, including points outside the
reported enclosure. The verifier preserves a checked witness if the global
proof reaches a resource limit.

`parse_solution(xml; instance)` checks integer assignments against the declared
domains, including unbounded intervals, sparse arrays and their aliases.
`verify_solution(instance, result)` checks the supported constraints and compares
the reported cost with the exact source objective. An optimum can be proved by
enumeration if declared domains or bounds implied by affine constraints give a
finite search space. The enumeration can refute a claim before exhausting
that space, within `optimality_budget` assignments and `time_limit_sec`.
The proof fixes unused variables to their reported values, even when their
declared domains are unbounded.
If no finite search space can be established, the optimum status is `:unverified`.
For a scalar integer COP, load `z3_jll` and set `smt_optimality=true` to
verify an XML optimum claim on supported finite or infinite domains.
`max_steps` and `time_limit_sec` bound the improvement query. Any better
assignment returned by Z3 is checked against the source model.
For an integer WCSP, the XML result requires a cost. Verification recomputes the
offset and soft costs, enforces hard constraints and the exclusive upper bound,
and accepts omissions and wildcards for unused variables. With a positive
`optimality_budget`, a matching witness at the declared lower bound proves an
optimum immediately. Otherwise a finite search checks for a cheaper assignment
within `time_limit_sec`, which also covers affine bound projection.
With `z3_jll` loaded, `smt_optimality=true` selects a strict cost-improvement
query for a supported WCSP, including on infinite domains. A counterexample
is checked in the source model before it refutes the claim. The SMT proof
uses `max_steps` and `time_limit_sec` as its budgets.
For an integer FCSP, `parse_solution(xml; instance)` reads a `FuzzySolution`.
Its XML `cost` records the exact minimum membership degree, using a decimal
or a rational literal. The writer uses an integer or a reduced fraction.
`verify_solution` recomputes the degree in the source model. It can verify
an optimum claim by finite enumeration or with the optional SMT profile.
Both searches observe `time_limit_sec`.
`verify_weighted_solution` and `verify_fuzzy_solution` check projected
dictionaries directly and can certify their reported cost or degree with
`require_optimality=true` within the specified budgets.
`verify_integer_assignment(instance, assignment)` checks an integer dictionary
and accepts objective vectors. Unused variables with nonempty domains may be
omitted or assigned `nothing`.
Plain scalar `allDifferent` constraints can yield a Hall certificate before
assignment enumeration. `verify_all_different_infeasibility` checks the
deficient subset directly against the source domains.
Unconditional positive integer tables can certify that every support is
excluded. `verify_table_infeasibility` checks the blocking variable for each
row, including all its occurrences in a repeated scope.
For integer `regular` and `mdd` constraints, `verify_language_infeasibility`
checks a cut that excludes every domain-compatible accepting path.
For affine integer sum equalities, `verify_sum_infeasibility` checks
congruence certificates even when source domains are unbounded.
`verify_integer_difference_infeasibility` checks negative cycles in integer
difference bounds, including strict bounds rounded inward.
`verify_element_infeasibility` checks why each cell of an integer list or
matrix `element` equality is excluded by its indices or matching value.
These structural refutations also cover predicates whose reification
controller has a fixed domain that requires the predicate to hold.
A conflict table can yield a refutation when its reification requires
a matching row.
`verify_clause_infeasibility` replays unit propagation from the source
clauses and Boolean domains until a clause has no true literal.
`verify_boolean_implication_infeasibility` checks both directions of an
implication cycle between a literal and its negation.
`verify_count_infeasibility` checks that the reachable totals of a scalar
count with fixed values cannot satisfy its condition. Repeated variables
contribute together.
`verify_cardinality_infeasibility` checks a cut whose capacity cannot meet
the occurrence demand of a closed scalar cardinality constraint.
`verify_cumulative_infeasibility` checks a time when compulsory tasks with
nonnegative heights exceed the declared resource capacity.
`verify_no_overlap_infeasibility` checks inseparable task pairs and windows
too short for the selected minimum-duration task prefixes.
`verify_bin_packing_infeasibility` checks a capacity cut for indexed
`binPacking` with nonnegative sizes and source bin domains.
`verify_knapsack_infeasibility` checks a mandatory weight overload or an
exact fractional upper bound below the required profit.
`verify_circuit_infeasibility` checks a forced directed cycle contradicted by
an outside node that must be active or by the required cycle size.
`verify_all_equal_infeasibility` checks whether scalar positions that cannot
take exception values have an empty common domain.
`verify_precedence_infeasibility` checks whether a covered integer precedence
has any domain-compatible subsequence with the required order.
A `sumCosts` constraint may price literals over an unbounded domain using a
default cost. Cost matrices require finite domains.
Implicit `precedence` compares the observed prefix with the ordered union
of the source domains. A domain union with no least value has no nonempty
finite prefix. Unary cost and membership tables accept unbounded intervals
in the CSP/COP, WCSP and FCSP witness verifiers.

`solve_integer(instance)` uses finite bounds implied by unconditional affine
constraints when a declared domain is unbounded. The search intersects those
bounds with the source domain and checks each assignment against the original
constraints and domains. When interval propagation leaves an endpoint open,
the solver projects the affine relaxation using exact rational arithmetic and
rounds the projected endpoints inward to integers. `max_bound_pairs` limits
this projection. The solver reports `:resource_limit` when that budget runs
out and `:time_limit` when the time limit interrupts bound preparation.
Exhaustive search requires a finite enclosure.
The exact integer reference uses static variable and value orders from XCSP3
annotations in CSP, COP, WCSP, FCSP and the integer distributed simulator.
It also supports ascending and descending lexical variable order, domain
cardinality, and numeric value order, including default heuristic groups.
Static value advice tries listed in-domain values first, then visits the
rest of the domain. Descending numeric order walks interval unions directly.
Random variable order shuffles its group using the solve's `seed`. Random
value order walks a seeded permutation of domain ranks using a random start
and coprime stride. It stores one cumulative rank bound per interval.
Static degree counts each source constraint involving a variable once after
group expansion. The exact reference also supports the exact `dom/deg`
ratio and ties composed with `+` among its static variable criteria.
Dynamic degree counts constraints that still connect at least two free
variables at each depth. The reference supports `ddeg`, `dom/ddeg`, and
Brélaz ordering with `min dom+ddeg`. Prepared singleton domains are fixed
from the start. The exhaustive reference keeps domains fixed during traversal.
Variables named by `<decision>` occupy the outer levels of the finite search.
These orders affect which witness appears under a search limit and preserve
exhaustive proofs.
Use `solution_output(instance, assignment)` to present the ordered variables
selected by an XCSP3 `<output>` annotation. It checks integer, symbolic, set
and graph values against their source domains. The projected set and graph
values are independent copies.

With `z3_jll` loaded, `solve_affine_integer(instance)` supports affine
integer satisfaction and scalar, lexicographic or Pareto optimization with
finite or infinite interval unions. It checks each witness and cost in the
original instance. It certifies each lexicographic priority before fixing its
value and uses quantified queries for unbounded objectives and Pareto witnesses.
For WCSP, this profile minimizes the implicit global cost with integer cost
functions, weighted tables, fixed penalties and soft conjunctions. It includes
the declared lower offset, enforces the exclusive upper bound, and checks each
total with the weighted source verifier. `max_table_entries` limits preparation
of the WCSP tables.
The profile supports the `var` and `dec` violation measures for `allDifferent`,
the `var` measure for `permutation`, and violated-window counts for `slide`,
as WCSP terms or explicit cost predicates.
Soft `cardinality` supports the `var` and `val` measures, with open and closed
lists, occurrence intervals or variables, and an admissibility check for costs
with incompatible bounds.
Soft `regular` computes the minimum substitutions (`var`) or edit distance
(`edit`) to a word accepted by the automaton. The profile preserves undefined
costs when the applicable edit operations cannot reach an accepting state.
For FCSP, integer SMT maximizes the least membership degree and returns an
exact rational. It supports unary interval and tuple tables and membership
expressions made of rational constants, integer variables, conditionals,
arithmetic, min and max, and squares. The common-scale optimizer accepts
finitely valued divisors. Signed remainder also accepts divisors of infinite range.
Division also accepts proportional affine operands or the same compiled
term on both sides. The result is fixed wherever the divisor is nonzero.
Comparisons in predicates can use quotients with infinite-range divisors,
including arithmetic compositions, conditionals and extrema. Exact cross products
compare the ratios after normalizing denominator signs. A nonzero divisor
is required on each evaluated branch.
Rational roots and nonnegative rational powers accept bases of infinite
range. The common-scale profile evaluates negative powers over finitely
valued bases. The fractional profile accepts constant negative powers over
unbounded bases. It also accepts roots and rational powers of quotients with
variable denominators with constant or finitely valued degrees and exponents.
Even roots are nonnegative, and the defining integer equality excludes
irrational results. Finite control choices use the table budget and retain
their source predicates. A conditional can have a finite
range even when its predicate references an infinite domain. Supported
arithmetic combines finite ranges while preserving source correlations
in the SMT predicates. A signed remainder with a finitely valued divisor
can also serve as a finite-range operand with an infinite-range dividend.
The remainder candidates use the rational lattice of the dividend and the
absolute magnitude of each divisor. An extremum bounded on both sides uses
its proven interval and its rational lattice even if an operand is
unbounded. This includes products whose factor signs give a one-sided
bound. Enumerated alternatives use
`max_table_entries`.
The rational verifier checks
the source degree, and conditional expressions require defined operations
along the evaluated branch.
The SMT profile also compiles integer extension and hybrid tables, including
infinite interval cells, and applies supported templates in `slide` and
`seqbin` to their original variable scopes.
It also supports Boolean clauses and affine global comparisons, including
matrix distinctness, tuple ordering and scalar distance conditions.
Scalar `count` and `nValues`, and list or matrix `cardinality`, operate
directly on the source values. The shared deadline also applies during
constraint encoding.
The profile handles `noOverlap` and `cumulative` for integer tasks,
`binPacking` and `knapsack`, affine minima and maxima with argument ranks,
integer `element` selection from lists and matrices, `channel`, and
explicit or implicit `precedence`. Implicit precedence uses the ordered
union of the declared integer domains, including within sliding windows.
Integer `regular`, `mdd` and `circuit` also preserve their language and
reachability semantics under logical composition and reification.
Specialized objectives support weighted affine operands for `sum`,
`minimum`, `maximum`, `nValues`, and `lex`. A `lex` objective retains
its tuple in the result. In a Pareto combination, that tuple is compared
lexicographically as one objective. For lexicographic optimization, the
result reports how many scalar proof steps completed when it contains a
specialized `lex` objective.
Integer terms can use `abs`, `dist`, `min`, `max`, and conditional
expressions. Conditions can refer to variables declared over `0..1` or a
subset of it. The integer operators `div` and `mod` use truncation toward
zero and the corresponding signed remainder. A variable divisor may be affine
over finite or infinite integer domains when the declared domains certify that
it cannot equal zero. These cases use nonlinear integer SMT and return
certified results only when the backend proves the required queries.
Nonlinear integer multiplication, squares and powers are also supported.
An affine exponent must be provably nonnegative and bounded by the
32-bit exponent range on the declared domains. Variable exponents use
the bits of the exponent to select factors by repeated squaring.
The integer SMT profile compares finite lists, sets and multisets of
values drawn from finite or infinite integer domains. It preserves set
membership, multiplicity, tuple order and collection exceptions for the
applicable lifted comparison and `nValues` forms. Restricted
`allDifferent` supports convexity and shifted symmetric permutations.
`balance` compares the frequencies of values that actually occur, and
`deviation` uses absolute deviations from the mean scaled by the list
length. `spread` uses the sum of squared pairwise differences and selects
Z3's nonlinear integer logic. A proof is reported only when the solver
certifies the corresponding query within its limits.
`sumCosts` uses declared domain order for cost matrices and supports
literal costs, shared value costs, and defaults for infinite domains.
`flow` supports signed flows, capacities, and exact balances and costs.
Variable arc weights use the nonlinear integer logic.
`permutation` preserves multiplicity and supports mapped positions,
including shifted indices. `sequence` checks overlapping windows and
`stretch` checks maximal run lengths and directed transitions.
`path`, `tree`, `nPaths`, `nTrees`, and `nCircuits` operate on
integer successor lists, including shifted node indices. The counted forms
honor the declared policy for isolated self-loops.
The SMT `grammar` profile uses a symbolic chart for context-free
productions, including recursive rules and empty productions. For general
productions it enumerates the words of the required length by rewriting,
within `max_grammar_work`. If that traversal is incomplete, the SMT
result reports the limit and carries no feasibility or optimality claim.
Explicit soft cost conditions support unary intervals, finite tuple groups,
integer cost expressions, fixed violation penalties, and counts of failed
conjuncts. Unary cost intervals may have infinite endpoints. Their fallbacks
and reification flags use the same semantics as the source verifier.
`verify_affine_integer_solution` also checks a supplied optimum over the
original declarations when called with `require_optimality=true`.
For FCSP, this function checks the witness directly against the source. On
expressions with a variable rational denominator, it can certify a supplied
degree by ruling out strictly better legal assignments at that exact threshold,
even when the optimization profile cannot use a shared integer scale.
For supported fractional degrees without a shared scale, `solve_affine_integer`
also searches for a witness. It asks for strict improvements until it proves
optimality or reaches a resource limit. It interleaves midpoint probes to
tighten the search interval. An interrupted search can return a certified
`objective_bound` above `objective_value`. Check `optimality_proven` when
using an incumbent, including when a supremum exists but no assignment attains it.

## Generate specialized instances

`generate_framework_instance` accepts Julia variables and constraints with a
structured framework section. The reference profiles validate
quantifier prefixes for QCSP(+) and QCOP(+), stages for SCSP and SCOP, and
agent declarations for DisCSP and DisWCSP. The returned instance can be written
as XCSP3 XML or JSON. The order of the entries in the section is preserved.
For supported integer DisCSP and DisWCSP models, `solve_affine_integer`
validates the topology before using Z3 with finite or infinite domains. It
checks the resulting assignment through the directed routes and returns the
projected agent states. `verify_distributed_solution` can check these states
and their source cost without Z3. Variables unused by all factors may be
omitted from both the global witness and their owners' states. Native
optimality proofs search only the variables used by the factors.
QCSP certificates use one representative for each nonempty domain unused by
the restrictions and goal. The checker recomputes that projection from the
source instance. Pass `project_unused=false` to enumerate all domain values.
QCOP applies this projection to existential variables unused by constraints
and preferences. Universal tuples retain their multiplicity in aggregates.
Stochastic policy search projects unused decision domains. Observation
branches retain their probabilities and can still select different decisions.
With `certify_infeasibility=true`, `solve_stochastic` retains probability upper
covers at every decision and observation history.
`verify_stochastic_infeasibility` checks these covers against the source
events and thresholds.
For infeasible QSTR and TCSP models, `solve_temporal` returns a certificate
of contradictory branch prefixes. `verify_temporal_infeasibility` checks
the exact cycles and their coverage of all source alternatives.
For inconsistent RCC8 models, `verify_rcc8_infeasibility` checks the
composition revisions and complete atomic splits certified by `solve_rcc8`.

```julia
using XCSP3
using XCSP3: IntegerVariable

quantifier(tag, name) = CoreElement(tag, Dict{String,String}(), name, CoreElement[])
prefix = CoreElement("quantification", Dict{String,String}(), "",
    [quantifier("forall", "x"), quantifier("exists", "y")])
model = generate_framework_instance("QCSP", prefix;
    variables = [IntegerVariable("x", [0, 1]), IntegerVariable("y", [0, 1])],
    constraints = [IntensionConstraint("match", "eq(x,y)")])
solve_quantified(model; time_limit_sec = 60).truth  # true
```

## Restricted integer constraints

An integer `allDifferent` list supports `symmetric`,
`symmetric irreflexive`, and `convex` restrictions. A symmetric list maps
positions to positions and uses `startIndex` to set the first index
(default zero). An irreflexive list disallows fixed points. A convex list
requires the distinct values to form a consecutive interval.

The `increasing` restriction on `nValues` and `cardinality` requires
nondecreasing values, including when repeated values are allowed by the
count. The `allDifferent` restriction on a `sumCosts` list requires each
occurrence to have a distinct value while retaining its position-dependent
cost. A `sumCosts` set instead counts the cost of each observed value once.

The finite native solver verifies these rules directly. The MOI and JuMP
profiles use bounded support tables, subject to both the per-table and
total tuple budgets. Import the full XCSP3 instance to use these profiles.

In integer `CSP` and `COP`, a supported top-level soft constraint with a final
`<cost>` element is enforced as a hard condition. The finite verifier evaluates
fixed violation costs, integer expressions and valued tuple tables. A bare
variable in `<cost>` requires equality to the computed cost. An explicit
integer expression can return a signed value. A standalone cost function
belongs to `WCSP`, with its implicit objective.

`reifiedBy`, `hreifiedFrom`, and `hreifiedTo` link a declared 0/1 variable
to the truth of the explicit `<cost>` condition. Integer logical operators
and soft `and` can use these explicit conditions as child predicates.
In finite integer instances, a `slide` or `seqbin` template can also use an
explicit cost as a predicate. Its numbered arguments can bind the cost operand
or the reification control. Each window uses the domains of its own variables.
In an integer WCSP or distributed profile, the resulting predicate is a
feasibility test. It contributes zero to the objective on feasible assignments.
Finite integer quantified profiles use explicit cost conditions as goal
predicates or block restrictions. Stochastic profiles apply global or local
probability thresholds to the truth of the explicit condition, including reification.
Mixed symbolic and integer models support explicit costs for fixed penalties
on supported symbolic predicates and for soft `and` over mixed predicates.
[XCSP3 3.2, §10.3](https://arxiv.org/pdf/1611.03398v5#page=183)

Soft `and` counts violated immediate children. A nested conjunction or
slide is evaluated as one child's truth value. Soft `slide` counts the
violated windows of its template, taking its offset and circular mode into
account. Both accept an explicit `<cost>` condition or an implicit WCSP
cost. [XCSP3 3.2, §§9.4.1–9.4.2](https://arxiv.org/pdf/1611.03398v5#page=171)

For a plain integer `allDifferent` list, the `var` measure counts one
change for each occurrence beyond the first occurrence of a value. The
`dec` measure counts equal pairs. For three equal values the costs are
two and three respectively. A trailing `<cost>` binds or constrains the
measure. In `WCSP` the form without `<cost>` contributes directly to the
implicit objective. [XCSP3 3.2, §9.4.3](https://arxiv.org/pdf/1611.03398v5#page=173)

For integer `cardinality`, `var` counts the fewest substitutions of list
entries given the evaluated occurrence bounds and tracked values. If those
bounds cannot be met, no finite `var` cost exists. `val` sums the deficits
and excesses in the declared counts. A closed list also charges for entries
outside the tracked values. The occurrence bounds can be integer literals,
intervals, or variable values. [XCSP3 3.2, §9.4.4](https://arxiv.org/pdf/1611.03398v5#page=173)

For integer `regular`, `var` measures Hamming distance to an accepted word
of the same length. `edit` allows unit substitutions, insertions and deletions.
Both support nondeterministic automata. A missing accepting path yields no
finite cost. The prepared automaton uses the same budget as valued tables.
For `permutation` without a mapping, `var` counts the minimum substitutions
needed to make the two lists have the same multiplicities. The second list's
optional `startIndex` preserves its XML metadata. [XCSP3 3.2, §§9.4.5–9.4.6](https://arxiv.org/pdf/1611.03398v5#page=174)

## Compare and count integer collections

Use repeated `list`, `set`, or `mset` children in `nValues` to count
tuples, sets, or multisets formed by the assigned integers. Tuple identity
includes order. Set identity ignores order and duplicates. Multiset
identity ignores order and retains multiplicities. An optional `except`
uses the same identity rule to exclude collections from the count.

`allEqual` and `allDifferent` use the same collection identities. With
`except`, they compare only the remaining collections. These forms can
be written from typed arguments and verified through the finite native
profile or bounded MOI and JuMP support tables.

`allDistant` uses Hamming distance for tuples, the minimum absolute
distance for sets, and the sum of multiplicity differences for
multisets. The condition applies to each pair. For integer sets,
`case="disjoint"` and `case="overlapping"` write as equivalent explicit
conditions in normalized XML.

`ordered` accepts repeated `set` or `mset` groups with an inclusion
operator. `subset` and `supset` are strict. `subseq` and `supseq` allow
equality. Multiset rows have equal widths, so weak inclusion requires
equal multiplicities and strict inclusion is infeasible.

## Sum and count set variables

`sum` with an `index` set adds the coefficients at indices present in
that set. `coeffs startIndex` defines the first index and defaults to zero.
Indices outside the coefficient list contribute zero.

`count` with a list of set variables counts each position once if its
assigned set equals any target. Supply a list of set variables or a list of
set literals. `set()` denotes an empty target. The native verifier checks
the decoded sets against the original sum or count.

`<minimize>card(s)</minimize>` and `<maximize>card(s)</maximize>` optimize
the cardinality of a declared integer or symbolic set variable. The native
profile also supports affine objectives combining cardinalities
and integer variables using `add`, `sub`, `neg` and multiplication by
integer literals. The operand of `card` may also combine set variables
of one element type with `union`, `inter`, `diff` or `sdiff`.
Direct `min(s)` and `max(s)` objectives require a
nonempty integer set. These profiles derive the cost from the source
assignment. Use `verify_set_solution` with
`objective_value` to check a reported cost and `require_optimality=true`
to verify optimality within a finite proof budget. A projected witness can
omit unused set and integer variables with nonempty domains or give them
the value `nothing` in Julia or `*` in a result document. `verify_solution`
checks the cost reported in the result document.

## Select and order set variables

`element` selects an equal set from a list. Its target may be a
set variable or literal. An optional integer `index` identifies the
selected occurrence using the list's `startIndex` (default zero).

`precedence` on integer set variables orders the first occurrences
of the listed values. Each value that occurs requires the preceding
value to first occur in an earlier set. `covered="true"` requires all
listed values to occur. This follows XCSP3 3.2 Semantics 66.

`ordered` with `order="bnd"` compares the maximum of each integer set
with the minimum of the next set using `lt`, `le`, `ge`, or `gt`.
This implementation requires every set in the list to be nonempty so the
extrema in XCSP3 3.2 Semantics 56 are defined.

`ordered` with `order="ind"` compares the increasing sequences of each
pair of adjacent integer sets lexicographically. The empty set precedes
every nonempty set. When one sequence is a proper prefix of another, the
shorter sequence comes first.
With several `list` children, it compares adjacent lists lexicographically
using this order on their sets. A proper prefix precedes the longer list.

`channel` can express inverse membership between two integer set lists,
between integer assignments and their sets of indices, or between a
Boolean list and one set of indices. Each `list` can specify its own
`startIndex` (default zero). Membership outside the opposite index
range is forbidden. Integer assignments must name a set in that range.

## Intension on set variables

Set expressions support cardinality, extrema, membership, equality,
inclusion, disjointness, set algebra, and integer hull and convexity.
They can combine integer set operations with exact integer arithmetic.
Symbolic sets support equality, inclusion, disjointness, cardinality,
and set algebra.
Logical meta-constraints can combine supported set predicates and integer
constraints. Partition predicates use affine membership equalities. Other
set predicates in a logical form use bounded truth tables over their
referenced operands.
The finite exact profile supports full and half reification
of `partition` through the same membership equalities.

The verifier evaluates expressions on the original sets. The finite
execution profiles generate bounded tables over the referenced integer
variables and optional set members. The domain value limit also bounds
the size of a materialized integer hull. The extrema of an empty set
are undefined, and the hull of an empty set is empty.

## Optional model interfaces

For finite integer models, load MathOptInterface to use `XCSP3.moi_model`
or JuMP to use `XCSP3.jump_model`. For integer satisfaction problems, load
ConstraintProgrammingExtensions to use `XCSP3.cpe_model`; the extension carries
the XCSP3 sets and eight bridges, registered explicitly with
`XCSP3.register_cpe_bridges!`. Each builder returns a model without running an
optimizer. Set variables are supported
by native verification and are outside the scope of these builders.

See [Optional interfaces](docs/src/extensions.md) for executable examples,
profile selection, domain budgets and the mapping of decision variables.
