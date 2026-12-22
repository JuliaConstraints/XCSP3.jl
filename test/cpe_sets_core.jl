using Test, XCSP3, ConstraintProgrammingExtensions, MathOptInterface
const CPE = ConstraintProgrammingExtensions
const MOI = MathOptInterface
const MOIB = MOI.Bridges
const MOIU = MOI.Utilities
const XCSP3CPE = Base.get_extension(XCSP3, :XCSP3CPEExt)

@testset "XCSP3 structural argument contract" begin
    P, V, E, C = XCSP3CPE.XCSP3Position, XCSP3CPE.XCSP3Positions, XCSP3CPE.XCSP3Expression, XCSP3CPE.XCSP3Condition
    for indices in ([1,2], reshape(1:4,2,2))
        original = copy(indices)
        descriptor = V(indices)
        @test size(descriptor.indices) == size(indices)
        @test descriptor == copy(descriptor)
        indices isa Array && (indices[1] = 9)
        @test descriptor.indices == original
    end
    @test_throws ArgumentError P(0)
    @test_throws ArgumentError V([0,1])
    @test_throws ArgumentError E(:abs,1,2)
    @test_throws ArgumentError E(:eval,1)
    @test_throws ArgumentError XCSP3CPE.XCSP3Core{:unknown}(1)
    @test_throws ArgumentError XCSP3CPE.XCSP3Element(1; list = V([1]), value = 1, condition = C(:eq,1))
    @test_throws DimensionMismatch XCSP3CPE.XCSP3Minimum(1; list = V([1]), condition = C(:eq,P(2)))
    for nested in ([MOI.VariableIndex(1)], (; hidden = [MOI.VariableIndex(1)]), Dict(:bad => MOI.VariableIndex(1)))
        @test_throws ArgumentError XCSP3CPE.XCSP3Intension(1; expression = nested)
    end
    set = XCSP3CPE.XCSP3Intension(1; expression = E(:gt,P(1),2))
    @test MOI.dimension(set) == 1
    @test copy(set) == set
    @test XCSP3.semantic_id(set) == :intension
    @test XCSP3.semantic_variant(set) == :xcsp3
end
@testset "XCSP3 positional instantiation bridge preserves repeated variable roles" begin
    backend = MOIU.Model{Float64}()
    model = MOIB.LazyBridgeOptimizer(backend)
    CPE.Bridges.add_all_set_bridges(model, Float64); XCSP3.register_cpe_bridges!(model, Float64)
    x, y = MOI.add_variables(model, 2)
    targets = XCSP3CPE.XCSP3Instantiation(2; list=XCSP3CPE.XCSP3Positions([2, 1, 2]), values=[3, 5, 4])
    index = MOI.add_constraint(model, MOI.VectorOfVariables([x, y]), targets)
    F, S = MOI.ScalarAffineFunction{Float64}, MOI.EqualTo{Float64}
    constraints = MOI.get(backend, MOI.ListOfConstraintIndices{F,S}())
    @test length(constraints) == 3
    @test [only(MOI.get(backend, MOI.ConstraintFunction(), ci).terms).variable for ci in constraints] == [y, x, y]
    @test [MOI.get(backend, MOI.ConstraintSet(), ci).value for ci in constraints] == [3, 5, 4]
    MOI.delete(model, index)
    @test isempty(MOI.get(backend, MOI.ListOfConstraintIndices{F,S}()))

    affine = MOIU.vectorize([F([MOI.ScalarAffineTerm(2.0, x)], 1.0), F([MOI.ScalarAffineTerm(1.0, y)], 0.0)])
    fixed = XCSP3CPE.XCSP3Instantiation(2; list=XCSP3CPE.XCSP3Positions([1]), values=(7,))
    MOI.add_constraint(model, affine, fixed)
    ci = only(MOI.get(backend, MOI.ListOfConstraintIndices{F,S}()))
    @test MOI.get(backend, MOI.ConstraintSet(), ci) == MOI.EqualTo(6.0)
    @test MOI.get(backend, MOI.ConstraintFunction(), ci).terms == [MOI.ScalarAffineTerm(2.0, x)]

    malformed = XCSP3CPE.XCSP3Instantiation(2; list=XCSP3CPE.XCSP3Positions([1, 2]), values=[8])
    @test_throws DimensionMismatch MOI.add_constraint(model, MOI.VectorOfVariables([x, y]), malformed)
    inexact = XCSP3CPE.XCSP3Instantiation(2; list=XCSP3CPE.XCSP3Positions([1, 2]), values=[1, Int64(2)^53 + 1])
    @test_throws ArgumentError MOI.add_constraint(model, MOI.VectorOfVariables([x, y]), inexact)
    shifted = MOIU.vectorize([F([MOI.ScalarAffineTerm(1.0, x)], -2.0^53)])
    unit_target = XCSP3CPE.XCSP3Instantiation(1; list=XCSP3CPE.XCSP3Positions([1]), values=[1])
    @test_throws ArgumentError MOI.add_constraint(model, shifted, unit_target)
    @test MOI.get(backend, MOI.NumberOfConstraints{F,S}()) == 1
end
@testset "XCSP3 positional comparisons project lists and matrix axes" begin
    backend = MOIU.UniversalFallback(MOIU.Model{Float64}())
    equal = MOIB.Constraint.SingleBridgeOptimizer{XCSP3CPE.XCSP3AllEqualBridge{Float64}}(backend)
    vars = MOI.add_variables(equal, 5)
    list = XCSP3CPE.XCSP3Positions([3, 1, 3])
    index = MOI.add_constraint(equal, MOI.VectorOfVariables(vars), XCSP3CPE.XCSP3AllEqual(5; list))
    F = MOI.VectorOfVariables
    projected = only(MOI.get(backend, MOI.ListOfConstraintIndices{F,CPE.AllEqual}()))
    @test MOI.get(backend, MOI.ConstraintFunction(), projected).variables == vars[[3, 1, 3]]
    @test MOI.get(backend, MOI.ConstraintSet(), projected) == CPE.AllEqual(3)
    MOI.delete(equal, index)
    @test !MOI.is_valid(backend, projected)

    different = MOIB.Constraint.SingleBridgeOptimizer{XCSP3CPE.XCSP3AllDifferentBridge{Float64}}(backend)
    A = MOI.VectorAffineFunction{Float64}
    affine = A(MOI.VectorOfVariables(vars))
    matrix = XCSP3CPE.XCSP3Positions([3 2 4; 1 4 5])
    index = MOI.add_constraint(different, affine, XCSP3CPE.XCSP3AllDifferentLists(5; matrix))
    projected_matrix = MOI.get(backend, MOI.ListOfConstraintIndices{A,MOI.AllDifferent}())
    @test length(projected_matrix) == 5
    @test [MOI.get(backend, MOI.ConstraintSet(), ci).dimension for ci in projected_matrix] == [3, 3, 2, 2, 2]
    @test [[term.scalar_term.variable for term in MOI.get(backend, MOI.ConstraintFunction(), ci).terms]
        for ci in projected_matrix] == [vars[p] for p in ([3, 2, 4], [1, 4, 5], [3, 1], [2, 4], [4, 5])]
    MOI.delete(different, index)
    @test isempty(MOI.get(backend, MOI.ListOfConstraintIndices{A,MOI.AllDifferent}()))

    exception = XCSP3CPE.XCSP3AllDifferentLists(5; list, except=[0])
    @test !MOI.supports_constraint(XCSP3CPE.XCSP3AllDifferentBridge{Float64}, F, typeof(exception))
end
@testset "XCSP3 slide lowers to positional template windows" begin
    backend = MOIU.UniversalFallback(MOIU.Model{Float64}())
    model = MOIB.Constraint.SingleBridgeOptimizer{XCSP3CPE.XCSP3SlideBridge{Float64}}(backend)
    vars = MOI.add_variables(model, 6)
    f = MOI.VectorOfVariables(vars)
    template = CPE.AllEqual(3)
    lists = (XCSP3CPE.XCSP3Positions([1, 2, 3, 4]), XCSP3CPE.XCSP3Positions([5, 6]))
    slide = XCSP3CPE.XCSP3Slide(6; lists, offsets=(2, 1), collects=(2, 1), template)
    index = MOI.add_constraint(model, f, slide)
    children() = MOI.get(backend, MOI.ListOfConstraintIndices{MOI.VectorOfVariables,CPE.AllEqual}())
    windows() = [MOI.get(backend, MOI.ConstraintFunction(), ci).variables for ci in children()]
    @test windows() == [vars[[1, 2, 5]], vars[[3, 4, 6]]]
    @test all(ci -> MOI.get(backend, MOI.ConstraintSet(), ci) == template, children())
    MOI.delete(model, index)
    @test isempty(children())

    circular = XCSP3CPE.XCSP3Slide(6; lists, offsets=(3, typemax(Int)),
        collects=(2, 1), circular=true, template)
    circular_index = MOI.add_constraint(model, f, circular)
    @test windows() == [vars[[1, 2, 5]], vars[[4, 1, 6]]]

    too_short = XCSP3CPE.XCSP3Slide(6; lists, offsets=(1, 1), collects=(2, 1), template)
    @test_throws DimensionMismatch MOI.add_constraint(model, f, too_short)
    wrong_arity = XCSP3CPE.XCSP3Slide(6; lists, offsets=(2, 1), collects=(1, 1), template)
    @test_throws DimensionMismatch MOI.add_constraint(model, f, wrong_arity)
    @test length(children()) == 2
    MOI.delete(model, circular_index)
    fixed = XCSP3CPE.XCSP3Positions([6])
    pinned = XCSP3CPE.XCSP3Slide(6; lists=(first(lists),), offsets=(2,), collects=(2,), fixed, template)
    index = MOI.add_constraint(model, f, pinned)
    @test windows() == [vars[[1, 2, 6]], vars[[3, 4, 6]]]
    MOI.delete(model, index)
    @test isempty(children())
end
@testset "XCSP3 cardinality lowers fixed values to counts and optional domains" begin
    backend = MOIU.UniversalFallback(MOIU.Model{Float64}())
    model = MOIB.Constraint.SingleBridgeOptimizer{XCSP3CPE.XCSP3CardinalityBridge{Float64}}(backend)
    vars = MOI.add_variables(model, 4)
    F, G = MOI.VectorAffineFunction{Float64}, MOI.ScalarAffineFunction{Float64}
    Count, Domain = CPE.Count{MOI.EqualTo{Float64}}, CPE.Domain{Float64}
    counts() = MOI.get(backend, MOI.ListOfConstraintIndices{F,Count}())
    domains() = MOI.get(backend, MOI.ListOfConstraintIndices{G,Domain}())
    values = XCSP3CPE.XCSP3Constants([3, 5])
    fixed = XCSP3CPE.XCSP3Cardinality(2; values, occurs=XCSP3CPE.XCSP3Constants([1, 0]))
    index = MOI.add_constraint(model, MOI.VectorOfVariables(vars[1:2]), fixed)
    @test [MOI.get(backend, MOI.ConstraintSet(), c).set.value for c in counts()] == [3, 5]
    @test [MOI.get(backend, MOI.ConstraintFunction(), c).constants for c in counts()] == [[1, 0, 0], [0, 0, 0]]
    @test isempty(domains())
    MOI.delete(model, index)
    @test isempty(counts())

    closed = XCSP3CPE.XCSP3Cardinality(2; values, occurs=XCSP3CPE.XCSP3Variables(2), closed=true)
    index = MOI.add_constraint(model, F(MOI.VectorOfVariables(vars)), closed)
    @test [[term.scalar_term.variable for term in MOI.get(backend, MOI.ConstraintFunction(), c).terms]
        for c in counts()] == [vars[[3, 1, 2]], vars[[4, 1, 2]]]
    @test [MOI.get(backend, MOI.ConstraintSet(), c).values for c in domains()] ==
        [Set([3.0, 5.0]), Set([3.0, 5.0])]
    MOI.delete(model, index)
    @test isempty(counts()) && isempty(domains())

    inexact = XCSP3CPE.XCSP3Cardinality(2; values=XCSP3CPE.XCSP3Constants([3, Int64(2)^53 + 1]), occurs=XCSP3CPE.XCSP3Constants([1, 0]))
    @test_throws ArgumentError MOI.add_constraint(model, MOI.VectorOfVariables(vars[1:2]), inexact)
    @test isempty(counts()) && isempty(domains())
    ranges = XCSP3CPE.XCSP3Cardinality(2; values, occurs=XCSP3CPE.XCSP3Constants(Any[0:1, 2:2]))
    @test MOI.supports_constraint(XCSP3CPE.XCSP3CardinalityBridge{Float64}, F, typeof(ranges))
    index = MOI.add_constraint(model, MOI.VectorOfVariables(vars[1:2]), ranges)
    B = MOI.Interval{Float64}
    bound = only(MOI.get(backend, MOI.ListOfConstraintIndices{MOI.VariableIndex,B}()))
    auxiliary = MOI.get(backend, MOI.ConstraintFunction(), bound)
    @test MOI.get(backend, MOI.ConstraintSet(), bound) == MOI.Interval(0.0, 1.0)
    @test [term.scalar_term.variable for term in MOI.get(backend, MOI.ConstraintFunction(), first(counts())).terms] ==
        [auxiliary, vars[1], vars[2]]
    @test MOI.get(backend, MOI.ConstraintFunction(), last(counts())).constants == [2.0, 0.0, 0.0]
    MOI.delete(model, index)
    @test !MOI.is_valid(backend, auxiliary) && !MOI.is_valid(backend, bound)
    @test isempty(counts()) && isempty(domains())
    inexact_range = (Int64(2)^53 + 1):(Int64(2)^53 + 2)
    malformed = XCSP3CPE.XCSP3Cardinality(2; values, occurs=XCSP3CPE.XCSP3Constants([0:1, inexact_range]))
    @test_throws ArgumentError MOI.add_constraint(model, MOI.VectorOfVariables(vars[1:2]), malformed)
    @test MOI.get(backend, MOI.NumberOfVariables()) == 4 && isempty(counts())
end
@testset "XCSP3 distribute repacks variable counts and preserves distinctness" begin
    backend = MOIU.UniversalFallback(MOIU.Model{Float64}())
    model = MOIB.Constraint.SingleBridgeOptimizer{XCSP3CPE.XCSP3DistributeBridge{Float64}}(backend)
    vars = MOI.add_variables(model, 6)
    F, G = MOI.VectorOfVariables, MOI.ScalarAffineFunction{Float64}
    GCC = CPE.GlobalCardinality{CPE.VARIABLE_COUNTED_VALUES,CPE.OPEN_COUNTED_VALUES,Float64}
    equalities() = MOI.get(backend, MOI.ListOfConstraintIndices{G,MOI.EqualTo{Float64}}())
    for closed in (false, true)
        input = vcat(vars[1:5], vars[5])
        set = XCSP3CPE.XCSP3Cardinality(2; values=XCSP3CPE.XCSP3Variables(2),
            occurs=XCSP3CPE.XCSP3Variables(2), closed)
        index = MOI.add_constraint(model, F(input), set)
        counts = only(MOI.get(backend, MOI.ListOfConstraintIndices{F,GCC}()))
        distinct = only(MOI.get(backend, MOI.ListOfConstraintIndices{F,MOI.AllDifferent}()))
        @test MOI.get(backend, MOI.ConstraintFunction(), counts).variables == input[[1, 2, 5, 6, 3, 4]]
        @test MOI.get(backend, MOI.ConstraintFunction(), distinct).variables == input[3:4]
        @test MOI.get(backend, MOI.ConstraintSet(), distinct) == MOI.AllDifferent(2)
        if closed
            closure = only(equalities())
            @test MOI.get(backend, MOI.ConstraintSet(), closure) == MOI.EqualTo(2.0)
            terms = MOI.get(backend, MOI.ConstraintFunction(), closure).terms
            @test all(term -> term.variable == vars[5], terms) && sum(term -> term.coefficient, terms) == 2.0
        else
            @test isempty(equalities())
        end
        MOI.delete(model, index)
        @test !MOI.is_valid(backend, counts) && !MOI.is_valid(backend, distinct) && isempty(equalities())
    end
end
@testset "XCSP3 constant supports lower to exact MOI tables" begin
    backend = MOIU.UniversalFallback(MOIU.Model{Float64}())
    model = MOIB.Constraint.SingleBridgeOptimizer{XCSP3CPE.XCSP3TableBridge{Float64}}(backend)
    vars = MOI.add_variables(model, 3)
    F, A, S = MOI.VectorOfVariables, MOI.VectorAffineFunction{Float64}, MOI.Table{Float64}
    list = XCSP3CPE.XCSP3Positions([3, 1, 3])
    tuples = [(4, -1, 4), (7, 2, 8)]
    set = XCSP3CPE.XCSP3Extension(3; list, tuples)
    index = MOI.add_constraint(model, F(vars), set)
    child = only(MOI.get(backend, MOI.ListOfConstraintIndices{F,S}()))
    @test MOI.get(backend, MOI.ConstraintFunction(), child).variables == vars[[3, 1]]
    @test MOI.get(backend, MOI.ConstraintSet(), child).table == [4.0 -1.0]
    MOI.delete(model, index)
    @test !MOI.is_valid(backend, child)

    empty_supports = XCSP3CPE.XCSP3Extension(3; list, tuples=Tuple{Int,Int,Int}[])
    index = MOI.add_constraint(model, A(F(vars)), empty_supports)
    child = only(MOI.get(backend, MOI.ListOfConstraintIndices{A,S}()))
    @test size(MOI.get(backend, MOI.ConstraintSet(), child).table) == (0, 2)
    MOI.delete(model, index)
    inexact = XCSP3CPE.XCSP3Extension(3; list, tuples=[(1, 2, Int64(2)^53 + 1)])
    malformed = XCSP3CPE.XCSP3Extension(3; list, tuples=[(1, 2)])
    @test_throws ArgumentError MOI.add_constraint(model, F(vars), inexact)
    @test_throws DimensionMismatch MOI.add_constraint(model, F(vars), malformed)
    @test isempty(MOI.get(backend, MOI.ListOfConstraintIndices{F,S}()))
    negative = XCSP3CPE.XCSP3Extension(3; list, tuples, positive=false)
    wildcard = XCSP3CPE.XCSP3Extension(3; list, tuples=[(1, XCSP3CPE.XCSP3Star(), 1)])
    @test !MOI.supports_constraint(XCSP3CPE.XCSP3TableBridge{Float64}, F, typeof(negative))
    @test !MOI.supports_constraint(XCSP3CPE.XCSP3TableBridge{Float64}, F, typeof(wildcard))
end

@testset "XCSP3 affine windows compose through the scalar AllEqual bridge" begin
    backend = MOIU.Model{Float64}()
    model = MOIB.LazyBridgeOptimizer(backend)
    CPE.Bridges.add_all_set_bridges(model, Float64); XCSP3.register_cpe_bridges!(model, Float64)
    x, y, z = MOI.add_variables(model, 3)
    F, S = MOI.ScalarAffineFunction{Float64}, MOI.EqualTo{Float64}
    affines = [F([MOI.ScalarAffineTerm(1.0, variable)], offset)
        for (variable, offset) in zip((x, y, z), (1.0, 3.0, -2.0))]
    template = XCSP3CPE.XCSP3AllEqual(2; list=XCSP3CPE.XCSP3Positions([1, 2]))
    slide = XCSP3CPE.XCSP3Slide(3; lists=(XCSP3CPE.XCSP3Positions([1, 2, 3]),),
        offsets=(1,), collects=(2,), template)
    index = MOI.add_constraint(model, MOIU.vectorize(affines), slide)
    equalities() = MOI.get(backend, MOI.ListOfConstraintIndices{F,S}())
    @test length(equalities()) == 2
    # Public CPE 0.8.0 keeps each offset in the function constant; the 0.8.1
    # reference (commit cbc0054) normalizes it into the set value through
    # MOIU.normalize_and_add_constraint. Both forms denote x - y == 2 and
    # y - z == -5; the 0.8.0 representation is asserted, not masked.
    @test [MOI.get(backend, MOI.ConstraintSet(), c).value for c in equalities()] == [0.0, 0.0]
    @test [MOI.get(backend, MOI.ConstraintFunction(), c).constant for c in equalities()] == [-2.0, 5.0]
    @test [MOI.get(backend, MOI.ConstraintFunction(), c).terms for c in equalities()] ==
        [[MOI.ScalarAffineTerm(1.0, x), MOI.ScalarAffineTerm(-1.0, y)],
         [MOI.ScalarAffineTerm(1.0, y), MOI.ScalarAffineTerm(-1.0, z)]]
    # MOI.delete for AllEqual2EqualToBridge is a CPE 0.8.1 addition (commit
    # cbc0054); on public 0.8.0 the scalar AllEqual chain cannot be deleted.
    # The limit is asserted here; deletion is validated directly on each XCSP3
    # bridge in the testset below.
    @test_throws MethodError MOI.delete(model, index)
end

@testset "XCSP3 short supports select one row without expanding domains" begin
    backend = MOIU.UniversalFallback(MOIU.Model{Float64}())
    model = MOIB.Constraint.SingleBridgeOptimizer{XCSP3CPE.XCSP3ShortTableBridge{Float64}}(backend)
    vars = MOI.add_variables(model, 2)
    list = XCSP3CPE.XCSP3Positions([2, 1, 2])
    star = XCSP3CPE.XCSP3Star()
    tuples = ((1, star, 2), (star, 3, 4))
    set = XCSP3CPE.XCSP3Extension(2; list, tuples)
    f = MOI.VectorAffineFunction{Float64}(MOI.VectorOfVariables(vars))
    f.constants[2] = 5.0
    index = MOI.add_constraint(model, f, set)
    indicator = MOI.Indicator{MOI.ACTIVATE_ON_ONE,MOI.EqualTo{Float64}}
    cells() = MOI.get(backend,
        MOI.ListOfConstraintIndices{MOI.VectorAffineFunction{Float64},indicator}())
    children = cells()
    @test length(children) == 2
    @test MOI.get(backend, MOI.NumberOfVariables()) == 3
    @test [MOI.get(backend, MOI.ConstraintSet(), c).set.value for c in children] == [3, 4]
    pairs = [MOI.get(backend, MOI.ConstraintFunction(), c) for c in children]
    @test [pair.constants[2] for pair in pairs] == [0, 5]
    @test [only(filter(term -> term.output_index == 2, pair.terms)).scalar_term.variable
        for pair in pairs] == vars[[1, 2]]
    MOI.delete(model, index)
    @test isempty(cells())
    @test MOI.get(backend, MOI.NumberOfVariables()) == 2

    for rows in ([(star, star, star)], Tuple{XCSP3CPE.XCSP3Star,Int,Int}[])
        index = MOI.add_constraint(model, f, XCSP3CPE.XCSP3Extension(2; list, tuples=rows))
        coverage = only(MOI.get(backend,
            MOI.ListOfConstraintIndices{MOI.ScalarAffineFunction{Float64},MOI.EqualTo{Float64}}()))
        @test length(MOI.get(backend, MOI.ConstraintFunction(), coverage).terms) == length(rows)
        @test MOI.get(backend, MOI.ConstraintSet(), coverage).value == 1
        @test isempty(cells())
        MOI.delete(model, index)
    end
    inexact = XCSP3CPE.XCSP3Extension(2; list, tuples=[(star, 1, Int64(2)^53 + 1)])
    @test_throws ArgumentError MOI.add_constraint(model, f, inexact)
    @test MOI.get(backend, MOI.NumberOfVariables()) == 2
end

@testset "XCSP3 conflicts exclude exactly the declared affine patterns" begin
    backend = MOIU.UniversalFallback(MOIU.Model{Float64}())
    model = MOIB.Constraint.SingleBridgeOptimizer{XCSP3CPE.XCSP3ShortTableBridge{Float64}}(backend)
    x, y = MOI.add_variables(model, 2)
    f = MOI.VectorAffineFunction{Float64}(MOI.VectorOfVariables([x, y]))
    f.constants[1] = 0.5
    list, star = XCSP3CPE.XCSP3Positions([1, 2, 1]), XCSP3CPE.XCSP3Star()
    rows = ((1, star, 1), (star, 2, 3), (3, star, 4))
    index = MOI.add_constraint(model, f, XCSP3CPE.XCSP3Extension(2; list, tuples=rows, positive=false))
    @test MOI.get(model, MOI.ConstraintFunction(), index) ≈ f
    difference = MOI.Indicator{MOI.ACTIVATE_ON_ONE,CPE.DifferentFrom{Float64}}
    cells = MOI.get(backend, MOI.ListOfConstraintIndices{typeof(f),difference}())
    sums = MOI.get(backend,
        MOI.ListOfConstraintIndices{MOI.ScalarAffineFunction{Float64},MOI.EqualTo{Float64}}())
    selectors = setdiff(MOI.get(backend, MOI.ListOfVariableIndices()), [x, y])
    @test length(selectors) == length(cells) == 3
    @test length(sums) == 2
    for xv in (0.5, nextfloat(0.5, 2), 2.5, 3.5), yv in (1, 2)
        exists = any(Iterators.product(fill((0.0, 1.0), length(selectors))...)) do bits
            assignment = Dict(x => xv, y => yv)
            merge!(assignment, Dict(zip(selectors, bits)))
            evaluate(c) = MOIU.eval_variables(v -> assignment[v],
                MOI.get(backend, MOI.ConstraintFunction(), c))
            all(c -> evaluate(c) == MOI.get(backend, MOI.ConstraintSet(), c).value, sums) &&
                all(cells) do c
                    selected, value = evaluate(c)
                    iszero(selected) || value != MOI.get(backend, MOI.ConstraintSet(), c).set.value
                end
        end
        @test exists == (xv + 0.5 != 1 && (yv != 2 || xv + 0.5 != 3))
    end
    MOI.delete(model, index)
    @test all(c -> !MOI.is_valid(backend, c), cells)
    @test all(c -> !MOI.is_valid(backend, c), sums)
    @test MOI.get(backend, MOI.ListOfVariableIndices()) == [x, y]

    for tuples in ((), ((star, star, star),))
        index = MOI.add_constraint(model, f, XCSP3CPE.XCSP3Extension(2; list, tuples, positive=false))
        sums = MOI.get(backend,
            MOI.ListOfConstraintIndices{MOI.ScalarAffineFunction{Float64},MOI.EqualTo{Float64}}())
        @test length(sums) == length(tuples)
        @test all(c -> isempty(MOI.get(backend, MOI.ConstraintFunction(), c).terms), sums)
        MOI.delete(model, index)
    end
    index = MOI.add_constraint(model, f,
        XCSP3CPE.XCSP3Extension(2; list, tuples=((star, 2, star),), positive=true))
    @test length(MOI.get(backend, MOI.ListOfConstraintIndices{typeof(f),
        MOI.Indicator{MOI.ACTIVATE_ON_ONE,MOI.EqualTo{Float64}}}())) == 1
    MOI.delete(model, index)

    variables = MOI.VectorOfVariables([x, y])
    index = MOI.add_constraint(model, variables,
        XCSP3CPE.XCSP3Extension(2; list, tuples=rows, positive=false))
    @test MOI.get(model, MOI.ConstraintFunction(), index).variables == [x, y]
    MOI.delete(model, index)
end

@testset "CPE 0.8.0 limits in the disequality indicator chain" begin
    for T in (Int, Float64)
        backend = MOIU.UniversalFallback(MOIU.Model{T}())
        model = CPE.Bridges.Indicator1DifferentFrom2PseudoMILP{T}(backend)
        selector, _ = MOI.add_constrained_variable(model, MOI.ZeroOne())
        x = MOI.add_variable(model)
        bad = T === Int ? MOI.VectorAffineFunction{T}(MOI.VectorOfVariables([selector, x])) :
            MOIU.operate(vcat, T, selector,
                MOI.ScalarAffineFunction([MOI.ScalarAffineTerm(one(T), x)], ldexp(one(T), 55)))
        F = MOI.Indicator{MOI.ACTIVATE_ON_ONE}
        # The 0.8.1 reference (commit cbc0054) rejects non-integer expressions
        # and inexact offsets with ArgumentError; public 0.8.0 accepts them.
        # The 0.8.0 behavior is asserted, not masked.
        bad_index = MOI.add_constraint(model, bad, F(CPE.DifferentFrom(one(T))))
        @test MOI.is_valid(model, bad_index)
        T === Int && MOI.add_constraint(model, x, MOI.Integer())
        f = MOI.VectorOfVariables([selector, x])
        index = MOI.add_constraint(model, f, F(CPE.DifferentFrom(one(T))))
        # 0.8.0 lowers through the absolute-value auxiliary path (4 variables);
        # the 0.8.1 integer unit-gap path uses 3.
        @test MOI.get(backend, MOI.NumberOfVariables()) == 4
        # MOI.delete for IndicatorDifferentFrom2PseudoMILPBridge is a CPE 0.8.1
        # addition (commit cbc0054); public 0.8.0 has no delete method.
        @test_throws MethodError MOI.delete(model, index)
    end
end

@testset "CPE 0.8.0 limits: split bridge absent, indicator and Count chains" begin
    # The split lowering of integer Indicator{DifferentFrom} constraints is a
    # CPE 0.8.1 addition (reference commit cbc0054).
    @test !isdefined(CPE.Bridges, :IndicatorIntegerDifferentFromSplitBridge)
    # CPE 0.8.0 AbsoluteValue2MILPBridge declares bare set types instead of
    # one-tuples in added_constrained_variable_types (fixed by commit cbc0054
    # in 0.8.1). Any LazyBridgeOptimizer graph search reaching that node fails.
    @test MOIB.added_constrained_variable_types(CPE.Bridges.AbsoluteValue2MILPBridge{Int}) ==
        [MOI.ZeroOne, MOI.GreaterThan{Int}]
    backend = MOIU.Model{Int}()
    model = MOIB.LazyBridgeOptimizer(backend)
    CPE.Bridges.add_all_set_bridges(model, Int)
    XCSP3.register_cpe_bridges!(model, Int)
    flag = MOI.add_variable(model)
    MOI.add_constraint(model, flag, MOI.ZeroOne())
    x = MOI.add_variable(model)
    MOI.add_constraint(model, x, MOI.Integer())
    # Lowering Indicator{DifferentFrom} through CPE's own pseudo-MILP bridge
    # reaches the malformed AbsoluteValue node; the 0.8.0 graph search failure
    # is asserted. Negative short tables are validated directly through
    # XCSP3ShortTableBridge with indicator-capable backends above.
    @test_throws MethodError MOI.add_constraint(model, MOI.VectorOfVariables([flag, x]),
        MOI.Indicator{MOI.ACTIVATE_ON_ONE}(CPE.DifferentFrom(3)))
end

@testset "CPE 0.8.0 limit: Count reification chain reaches the malformed node" begin
    backend = MOIU.Model{Float64}()
    model = MOIB.LazyBridgeOptimizer(backend)
    CPE.Bridges.add_all_set_bridges(model, Float64)
    XCSP3.register_cpe_bridges!(model, Float64)
    xs = MOI.add_variables(model, 3)
    card = XCSP3CPE.XCSP3Cardinality(3; values=XCSP3CPE.XCSP3Constants([1, 2]),
        occurs=XCSP3CPE.XCSP3Constants([1, 2]))
    # The cardinality bridge lowers to CPE.Count constraints (validated in the
    # cardinality testset with a Count-capable backend). Lowering those further
    # through CPE's own Count2ReificationBridge reaches the malformed 0.8.0
    # AbsoluteValue2MILPBridge node; the graph search failure is asserted.
    @test_throws MethodError MOI.add_constraint(model, MOI.VectorOfVariables(xs), card)
end

@testset "XCSP3 literal normalization keeps numeric and wildcard rows distinct" begin
    star = XCSP3CPE.XCSP3Star()
    list = XCSP3CPE.XCSP3Positions([1, 2])
    VoV = MOI.VectorOfVariables
    B = XCSP3CPE.XCSP3InstantiationBridge{Float64}

    wild = XCSP3CPE.XCSP3Instantiation(2; list, values=[1, star])
    @test typeof(wild.arguments.values) == Vector{Union{Real,XCSP3CPE.XCSP3Star}}
    @test wild.arguments.values[2] == star
    @test copy(wild) == wild
    @test MOI.supports_constraint(B, VoV, typeof(wild))
    @test MOI.supports_constraint(B, MOI.VectorAffineFunction{Float64}, typeof(wild))

    numeric = XCSP3CPE.XCSP3Instantiation(2; list, values=Any[1, 2])
    @test typeof(numeric.arguments.values) == Vector{Real}
    @test MOI.supports_constraint(B, VoV, typeof(numeric))

    tupled = XCSP3CPE.XCSP3Instantiation(2; list, values=(1, star))
    @test typeof(tupled.arguments.values) == Tuple{Int,XCSP3CPE.XCSP3Star}
    @test MOI.supports_constraint(B, VoV, typeof(tupled))

    invalid = XCSP3CPE.XCSP3Instantiation(2; list, values=Any[1, "a"])
    @test typeof(invalid.arguments.values) == Vector{Any}
    @test !MOI.supports_constraint(B, VoV, typeof(invalid))

    plain = XCSP3CPE.XCSP3Instantiation(2; list, values=[1, 2])
    @test typeof(plain.arguments.values) == Vector{Int}

    rows = XCSP3CPE.XCSP3Extension(2; list, tuples=[[1, star], [2, 3]])
    @test eltype(rows.arguments.tuples) == XCSP3CPE._XCSP3LiteralRow
    @test MOI.supports_constraint(XCSP3CPE.XCSP3ShortTableBridge{Float64}, VoV, typeof(rows))
    @test !MOI.supports_constraint(XCSP3CPE.XCSP3TableBridge{Float64}, VoV, typeof(rows))
    @test copy(rows) == rows

    numeric_rows = XCSP3CPE.XCSP3Extension(2; list, tuples=Any[Any[1, 2], Any[3, 4]])
    @test typeof(numeric_rows.arguments.tuples) == Vector{Vector{Real}}
    @test MOI.supports_constraint(XCSP3CPE.XCSP3TableBridge{Float64}, VoV, typeof(numeric_rows))

    untouched = XCSP3CPE.XCSP3Extension(2; list, tuples=((1, 2), (3, 4)))
    @test typeof(untouched.arguments.tuples) == Tuple{Tuple{Int,Int},Tuple{Int,Int}}

    bad_rows = XCSP3CPE.XCSP3Extension(2; list, tuples=Any[Any[1, "a"]])
    @test bad_rows.arguments.tuples[1] == Any[1, "a"]
    @test !MOI.supports_constraint(XCSP3CPE.XCSP3ShortTableBridge{Float64}, VoV, typeof(bad_rows))
    @test !MOI.supports_constraint(XCSP3CPE.XCSP3TableBridge{Float64}, VoV, typeof(bad_rows))

    @test_throws ArgumentError XCSP3CPE.XCSP3Extension(2; list, tuples=[(1, 2)], positive=1)
    @test_throws ArgumentError XCSP3CPE.XCSP3Extension(2; list, tuples=[(1, 2)], positive="yes")
    flagged = XCSP3CPE.XCSP3Extension(2; list, tuples=[(1, 2)], positive=false)
    @test flagged.arguments.positive == false
end

@testset "XCSP3 instantiation bridge skips wildcard values" begin
    backend = MOIU.Model{Float64}()
    model = MOIB.LazyBridgeOptimizer(backend)
    CPE.Bridges.add_all_set_bridges(model, Float64); XCSP3.register_cpe_bridges!(model, Float64)
    x, y = MOI.add_variables(model, 2)
    F, S = MOI.ScalarAffineFunction{Float64}, MOI.EqualTo{Float64}
    equalities() = MOI.get(backend, MOI.ListOfConstraintIndices{F,S}())
    star = XCSP3CPE.XCSP3Star()

    targets = XCSP3CPE.XCSP3Instantiation(2; list=XCSP3CPE.XCSP3Positions([2, 1, 2]), values=[3, star, 4])
    index = MOI.add_constraint(model, MOI.VectorOfVariables([x, y]), targets)
    @test length(equalities()) == 2
    @test [only(MOI.get(backend, MOI.ConstraintFunction(), ci).terms).variable for ci in equalities()] == [y, y]
    @test [MOI.get(backend, MOI.ConstraintSet(), ci).value for ci in equalities()] == [3, 4]
    MOI.delete(model, index)
    @test isempty(equalities())

    all_stars = XCSP3CPE.XCSP3Instantiation(2; list=XCSP3CPE.XCSP3Positions([1, 2]), values=[star, star])
    index = MOI.add_constraint(model, MOI.VectorOfVariables([x, y]), all_stars)
    @test isempty(equalities())
    MOI.delete(model, index)
    @test isempty(equalities())

    shifted = MOIU.vectorize([F([MOI.ScalarAffineTerm(1.0, x)], Inf), F([MOI.ScalarAffineTerm(1.0, y)], 1.0)])
    partial = XCSP3CPE.XCSP3Instantiation(2; list=XCSP3CPE.XCSP3Positions([1, 2]), values=[star, 2])
    index = MOI.add_constraint(model, shifted, partial)
    @test length(equalities()) == 1
    ci = only(equalities())
    @test MOI.get(backend, MOI.ConstraintSet(), ci) == MOI.EqualTo(1.0)
    @test MOI.get(backend, MOI.ConstraintFunction(), ci).terms == [MOI.ScalarAffineTerm(1.0, y)]
    MOI.delete(model, index)
    @test isempty(equalities())

    inexact = XCSP3CPE.XCSP3Instantiation(2; list=XCSP3CPE.XCSP3Positions([1, 2]), values=[star, Int64(2)^53 + 1])
    @test_throws ArgumentError MOI.add_constraint(model, MOI.VectorOfVariables([x, y]), inexact)
    @test isempty(equalities())

    malformed = XCSP3CPE.XCSP3Instantiation(2; list=XCSP3CPE.XCSP3Positions([1, 2]), values=[star])
    @test_throws DimensionMismatch MOI.add_constraint(model, MOI.VectorOfVariables([x, y]), malformed)
    @test isempty(equalities())
end

@testset "XCSP3 instantiation bridge skips wildcards with integer coefficients" begin
    backend = MOIU.Model{Int}()
    model = MOIB.LazyBridgeOptimizer(backend)
    CPE.Bridges.add_all_set_bridges(model, Int); XCSP3.register_cpe_bridges!(model, Int)
    x, y = MOI.add_variables(model, 2)
    F, S = MOI.ScalarAffineFunction{Int}, MOI.EqualTo{Int}
    star = XCSP3CPE.XCSP3Star()
    targets = XCSP3CPE.XCSP3Instantiation(2; list=XCSP3CPE.XCSP3Positions([2, 1]), values=[5, star])
    index = MOI.add_constraint(model, MOI.VectorOfVariables([x, y]), targets)
    constraints = MOI.get(backend, MOI.ListOfConstraintIndices{F,S}())
    @test length(constraints) == 1
    ci = only(constraints)
    @test MOI.get(backend, MOI.ConstraintSet(), ci) == MOI.EqualTo(5)
    @test only(MOI.get(backend, MOI.ConstraintFunction(), ci).terms).variable == y
    MOI.delete(model, index)
    @test isempty(MOI.get(backend, MOI.ListOfConstraintIndices{F,S}()))
end

@testset "XCSP3 extension lowers normalized vector rows through the matching bridge" begin
    star = XCSP3CPE.XCSP3Star()
    list = XCSP3CPE.XCSP3Positions([1, 2])
    VoV = MOI.VectorOfVariables
    indicator = MOI.Indicator{MOI.ACTIVATE_ON_ONE,MOI.EqualTo{Float64}}
    VAF = MOI.VectorAffineFunction{Float64}

    backend = MOIU.Model{Float64}()
    model = MOIB.LazyBridgeOptimizer(backend)
    CPE.Bridges.add_all_set_bridges(model, Float64); XCSP3.register_cpe_bridges!(model, Float64)
    x, y = MOI.add_variables(model, 2)

    supports = XCSP3CPE.XCSP3Extension(2; list, tuples=[[1, star], [2, 3]])
    index = MOI.add_constraint(model, VoV([x, y]), supports)
    cells() = MOI.get(backend, MOI.ListOfConstraintIndices{VAF,indicator}())
    @test length(cells()) == 3
    @test [MOI.get(backend, MOI.ConstraintSet(), c).set.value for c in cells()] == [1, 2, 3]
    @test MOI.get(backend, MOI.NumberOfVariables()) == 4
    MOI.delete(model, index)
    @test isempty(cells())
    @test MOI.get(backend, MOI.NumberOfVariables()) == 2

    numeric = XCSP3CPE.XCSP3Extension(2; list, tuples=Any[Any[1, 2], Any[3, 4]])
    index = MOI.add_constraint(model, VoV([x, y]), numeric)
    tables() = MOI.get(backend, MOI.ListOfConstraintIndices{VoV,MOI.Table{Float64}}())
    @test length(tables()) == 1
    @test MOI.get(backend, MOI.ConstraintSet(), only(tables())).table == [1.0 2.0; 3.0 4.0]
    @test isempty(cells())
    MOI.delete(model, index)
    @test isempty(tables())

    backend2 = MOIU.UniversalFallback(MOIU.Model{Float64}())
    model2 = MOIB.Constraint.SingleBridgeOptimizer{XCSP3CPE.XCSP3ShortTableBridge{Float64}}(backend2)
    x2, y2 = MOI.add_variables(model2, 2)
    f = VAF(VoV([x2, y2]))
    conflicts = XCSP3CPE.XCSP3Extension(2; list, tuples=[[1, star], [2, 3]], positive=false)
    index2 = MOI.add_constraint(model2, f, conflicts)
    difference = MOI.Indicator{MOI.ACTIVATE_ON_ONE,CPE.DifferentFrom{Float64}}
    diffs() = MOI.get(backend2, MOI.ListOfConstraintIndices{VAF,difference}())
    @test length(diffs()) == 3
    MOI.delete(model2, index2)
    @test isempty(diffs())
end

function _cpe_total_constraints(model)
    total = 0
    for (F, S) in MOI.get(model, MOI.ListOfConstraintTypesPresent())
        total += MOI.get(model, MOI.NumberOfConstraints{F,S}())
    end
    return total
end


@testset "XCSP3 bridges delete their own lowerings directly" begin
    for T in (Int, Float64)
        UF = () -> MOIU.UniversalFallback(MOIU.Model{T}())
        VOV = MOI.VectorOfVariables
        P = XCSP3CPE.XCSP3Positions

        backend = UF(); model = MOIB.Constraint.SingleBridgeOptimizer{XCSP3CPE.XCSP3InstantiationBridge{T}}(backend)
        vs = MOI.add_variables(model, 2)
        before = (MOI.get(backend, MOI.NumberOfVariables()), _cpe_total_constraints(backend))
        ci = MOI.add_constraint(model, VOV(vs),
            XCSP3CPE.XCSP3Instantiation(2; list=P([1, 2]), values=[3, 4]))
        @test MOI.is_valid(model, ci)
        MOI.delete(model, ci)
        @test !MOI.is_valid(model, ci)
        @test (MOI.get(backend, MOI.NumberOfVariables()), _cpe_total_constraints(backend)) == before

        backend = UF(); model = MOIB.Constraint.SingleBridgeOptimizer{XCSP3CPE.XCSP3AllEqualBridge{T}}(backend)
        vs = MOI.add_variables(model, 2)
        before = (MOI.get(backend, MOI.NumberOfVariables()), _cpe_total_constraints(backend))
        ci = MOI.add_constraint(model, VOV(vs), XCSP3CPE.XCSP3AllEqual(2; list=P([1, 2])))
        MOI.delete(model, ci)
        @test (MOI.get(backend, MOI.NumberOfVariables()), _cpe_total_constraints(backend)) == before

        backend = UF(); model = MOIB.Constraint.SingleBridgeOptimizer{XCSP3CPE.XCSP3AllDifferentBridge{T}}(backend)
        vs = MOI.add_variables(model, 2)
        before = (MOI.get(backend, MOI.NumberOfVariables()), _cpe_total_constraints(backend))
        ci = MOI.add_constraint(model, VOV(vs), XCSP3CPE.XCSP3AllDifferentLists(2; list=P([1, 2])))
        MOI.delete(model, ci)
        @test (MOI.get(backend, MOI.NumberOfVariables()), _cpe_total_constraints(backend)) == before

        backend = UF(); model = MOIB.Constraint.SingleBridgeOptimizer{XCSP3CPE.XCSP3SlideBridge{T}}(backend)
        vs = MOI.add_variables(model, 3)
        before = (MOI.get(backend, MOI.NumberOfVariables()), _cpe_total_constraints(backend))
        template = XCSP3CPE.XCSP3AllEqual(2; list=P([1, 2]))
        ci = MOI.add_constraint(model, VOV(vs), XCSP3CPE.XCSP3Slide(3;
            lists=(P([1, 2, 3]),), offsets=(1,), collects=(2,), template))
        MOI.delete(model, ci)
        @test (MOI.get(backend, MOI.NumberOfVariables()), _cpe_total_constraints(backend)) == before

        backend = UF(); model = MOIB.Constraint.SingleBridgeOptimizer{XCSP3CPE.XCSP3CardinalityBridge{T}}(backend)
        vs = MOI.add_variables(model, 2)
        before = (MOI.get(backend, MOI.NumberOfVariables()), _cpe_total_constraints(backend))
        ci = MOI.add_constraint(model, VOV(vs), XCSP3CPE.XCSP3Cardinality(2;
            values=XCSP3CPE.XCSP3Constants([1]), occurs=XCSP3CPE.XCSP3Constants([1])))
        MOI.delete(model, ci)
        @test (MOI.get(backend, MOI.NumberOfVariables()), _cpe_total_constraints(backend)) == before

        backend = UF(); model = MOIB.Constraint.SingleBridgeOptimizer{XCSP3CPE.XCSP3DistributeBridge{T}}(backend)
        vs = MOI.add_variables(model, 4)
        before = (MOI.get(backend, MOI.NumberOfVariables()), _cpe_total_constraints(backend))
        ci = MOI.add_constraint(model, VOV(vs), XCSP3CPE.XCSP3Cardinality(2;
            values=XCSP3CPE.XCSP3Variables(1), occurs=XCSP3CPE.XCSP3Variables(1)))
        MOI.delete(model, ci)
        @test (MOI.get(backend, MOI.NumberOfVariables()), _cpe_total_constraints(backend)) == before

        backend = UF(); model = MOIB.Constraint.SingleBridgeOptimizer{XCSP3CPE.XCSP3TableBridge{T}}(backend)
        vs = MOI.add_variables(model, 2)
        before = (MOI.get(backend, MOI.NumberOfVariables()), _cpe_total_constraints(backend))
        ci = MOI.add_constraint(model, VOV(vs), XCSP3CPE.XCSP3Extension(2;
            list=P([1, 2]), tuples=([1, 2], [3, 4])))
        MOI.delete(model, ci)
        @test (MOI.get(backend, MOI.NumberOfVariables()), _cpe_total_constraints(backend)) == before

        backend = UF(); model = MOIB.Constraint.SingleBridgeOptimizer{XCSP3CPE.XCSP3ShortTableBridge{T}}(backend)
        vs = MOI.add_variables(model, 2)
        before = (MOI.get(backend, MOI.NumberOfVariables()), _cpe_total_constraints(backend))
        star = XCSP3CPE.XCSP3Star()
        ci = MOI.add_constraint(model, VOV(vs), XCSP3CPE.XCSP3Extension(2;
            list=P([1, 2]), tuples=([1, star], [star, 4])))
        MOI.delete(model, ci)
        @test (MOI.get(backend, MOI.NumberOfVariables()), _cpe_total_constraints(backend)) == before
    end
end
