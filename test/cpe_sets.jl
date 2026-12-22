using Test, XCSP3, ConstraintProgrammingExtensions, MathOptInterface
const CPE = ConstraintProgrammingExtensions
const MOI = MathOptInterface
const MOIB = MOI.Bridges
const MOIU = MOI.Utilities
const XCSP3CPE = Base.get_extension(XCSP3, :XCSP3CPEExt)

@testset "provisional XCSP3 sets" begin
    all_different = XCSP3CPE.XCSP3AllDifferent(4; except = [0])
    @test MOI.dimension(all_different) == 4
    @test copy(all_different) == all_different
    @test XCSP3.semantic_id(all_different) == :all_different
    @test XCSP3.semantic_variant(all_different) == :xcsp3

    fixed_sum = XCSP3CPE.XCSP3Sum(3;
        coefficients = XCSP3CPE.XCSP3Constants([2, -1, 3]),
        condition = XCSP3CPE.XCSP3Condition(:le, 7),
    )
    @test MOI.dimension(fixed_sum) == 3
    @test copy(fixed_sum) == fixed_sum
    @test XCSP3.semantic_id(fixed_sum) == :sum

    variable_target = XCSP3CPE.XCSP3Sum(3;
        condition = XCSP3CPE.XCSP3Condition(:eq, XCSP3CPE.XCSP3Variable()),
    )
    @test MOI.dimension(variable_target) == 4

    variable_coefficients = XCSP3CPE.XCSP3Sum(3;
        coefficients = XCSP3CPE.XCSP3Variables(3),
        condition = XCSP3CPE.XCSP3Condition(:ge, XCSP3CPE.XCSP3Variable()),
    )
    @test MOI.dimension(variable_coefficients) == 7

    set_operand = XCSP3CPE.XCSP3Sum(2;
        condition = XCSP3CPE.XCSP3Condition(:in, Set([2, 4])),
    )
    @test MOI.dimension(set_operand) == 2
    @test copy(set_operand) == set_operand

    @test MOI.dimension(XCSP3CPE.XCSP3AllDifferent(1)) == 1
    @test MOI.dimension(XCSP3CPE.XCSP3Sum(1;
        condition = XCSP3CPE.XCSP3Condition(:eq, 0),
    )) == 1
    @test_throws ArgumentError XCSP3CPE.XCSP3AllDifferent(0)
    @test_throws DimensionMismatch XCSP3CPE.XCSP3Sum(3;
        coefficients = XCSP3CPE.XCSP3Constants([1, 2]),
        condition = XCSP3CPE.XCSP3Condition(:eq, 0),
    )
    @test_throws ArgumentError XCSP3CPE.XCSP3Condition(:in, 2)
    @test_throws ArgumentError XCSP3CPE.XCSP3Condition(:eq, XCSP3CPE.XCSP3Interval(1, 2))
    @test isempty(XCSP3CPE.XCSP3ValueSet(Set{Int}()).values)
    @test_throws ArgumentError XCSP3CPE.XCSP3Constant(MOI.VariableIndex(1))
    @test_throws ArgumentError XCSP3CPE.XCSP3Constants([MOI.VariableIndex(1)])
    @test_throws ArgumentError XCSP3CPE.XCSP3AllDifferent(
        2; except = [MOI.VariableIndex(1)])
end

@testset "XCSP3 counting layouts and ownership" begin
    condition = XCSP3CPE.XCSP3Condition(:eq, XCSP3CPE.XCSP3Variable())
    count = XCSP3CPE.XCSP3Count(3; values = XCSP3CPE.XCSP3Variables(2), condition)
    nvalues = XCSP3CPE.XCSP3NValues(1; except = [0], condition)
    cardinality = XCSP3CPE.XCSP3Cardinality(3;
        values = XCSP3CPE.XCSP3Variables(2), occurs = XCSP3CPE.XCSP3Variables(2))
    for (set, dimension, identity) in ((count, 6, :count), (nvalues, 2, :nvalues),
            (cardinality, 7, :cardinality))
        @test MOI.dimension(set) == dimension
        @test copy(set) == set
        @test XCSP3.semantic_id(set) == XCSP3.semantic_id(typeof(set)) == identity
        @test XCSP3.semantic_variant(set) == :xcsp3
    end
    @test !cardinality.closed
    @test cardinality == XCSP3CPE.XCSP3Cardinality(3;
        values = XCSP3CPE.XCSP3Variables(2), occurs = XCSP3CPE.XCSP3Variables(2), closed = false)
    closed_cardinality = XCSP3CPE.XCSP3Cardinality(3;
        values = XCSP3CPE.XCSP3Variables(2), occurs = XCSP3CPE.XCSP3Variables(2), closed = true)
    @test closed_cardinality.closed
    @test copy(closed_cardinality) == closed_cardinality
    @test closed_cardinality != cardinality
    @test CPE.GlobalCardinality(3, [1, 2]) isa
        CPE.GlobalCardinality{CPE.FIXED_COUNTED_VALUES, CPE.OPEN_COUNTED_VALUES}
    for n in (1, 3), variable_values in (false, true), variable_occurs in (false, true)
        set = XCSP3CPE.XCSP3Cardinality(n;
            values = variable_values ? XCSP3CPE.XCSP3Variables(2) : XCSP3CPE.XCSP3Constants([1, 2]),
            occurs = variable_occurs ? XCSP3CPE.XCSP3Variables(2) : XCSP3CPE.XCSP3Constants([0:1, 1:3]))
        @test MOI.dimension(set) == n + 2variable_values + 2variable_occurs
    end
    for set in (XCSP3CPE.XCSP3Count(1; values = XCSP3CPE.XCSP3Constants([1, 2]),
                    condition = XCSP3CPE.XCSP3Condition(:in, Set([0, 1]))),
            XCSP3CPE.XCSP3Cardinality(1; values = XCSP3CPE.XCSP3Constants([1, 2]),
                occurs = XCSP3CPE.XCSP3Constants(Any[1, 0:2])))
        duplicate = copy(set)
        @test duplicate == set
        duplicate.values.values[1] = 7
        @test set.values.values[1] == 1
    end
    duplicate = copy(nvalues)
    push!(duplicate.except, 2)
    @test nvalues.except == [0]
    for operand in (XCSP3CPE.XCSP3Constants([1]), XCSP3CPE.XCSP3Variables(1))
        @test_throws ArgumentError XCSP3CPE.XCSP3Condition(:eq, operand)
    end
    @test_throws ArgumentError XCSP3CPE.XCSP3Count(0; values = XCSP3CPE.XCSP3Constants([1]), condition)
    @test_throws ArgumentError XCSP3CPE.XCSP3NValues(0; condition)
    @test_throws ArgumentError XCSP3CPE.XCSP3NValues(1; except = [MOI.VariableIndex(1)], condition)
    @test_throws DimensionMismatch XCSP3CPE.XCSP3Cardinality(1;
        values = XCSP3CPE.XCSP3Constants([1]), occurs = XCSP3CPE.XCSP3Constants([1, 2]))
    for invalid in ([-1], [2:1], [0:2:4], [0.5])
        @test_throws ArgumentError XCSP3CPE.XCSP3Cardinality(1;
            values = XCSP3CPE.XCSP3Constants([1]), occurs = XCSP3CPE.XCSP3Constants(invalid))
    end
end
