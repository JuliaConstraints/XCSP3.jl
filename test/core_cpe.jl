using Test, XCSP3, ConstraintProgrammingExtensions, MathOptInterface, CBLS

const CPE = ConstraintProgrammingExtensions
const MOI = MathOptInterface

include(joinpath(@__DIR__, "..", "perf", "variant_cases.jl"))

@testset "XCSP3 CPE core variants" begin
    cases = variant_cases()
    @test length(cases) == 90
    for case in cases
        @testset "$(case.family)/$(case.variant)" begin
            instance = XCSP3.parse_instance(case.xml)
            constraint = only(instance.constraints)
            built = XCSP3.cpe_model(instance)
            @test built.profile === :cpe
            @test built.model isa MOI.Utilities.UniversalFallback
            @test built.variables isa Dict{String,MOI.VariableIndex}
            @test Set(keys(built.variables)) == Set(keys(case.assignment))
            @test all(index -> index isa MOI.VariableIndex, values(built.variables))
            @test length(built.constraints) == 1

            index = only(built.constraints)
            set = MOI.get(built.model, MOI.ConstraintSet(), index)
            function_ = MOI.get(built.model, MOI.ConstraintFunction(), index)
            @test set isa Union{CPE.XCSP3Core,CPE.XCSP3Cardinality}
            @test CPE.semantic_id(set) == constraint.semantic
            @test function_ isa MOI.VectorOfVariables
            @test length(function_.variables) == MOI.dimension(set)

            target = CBLS.Optimizer()
            mapping = MOI.copy_to(target, built.model)
            @test MOI.is_valid(target, mapping[index])
            names = Dict(index => name for (name, index) in built.variables)
            witness = [case.assignment[names[variable]] for variable in function_.variables]
            implicit_precedence = set isa CPE.XCSP3Core{:precedence} &&
                !haskey(set.arguments, :values)
            if implicit_precedence
                for variable in MOI.get(built.model, MOI.ListOfVariableIndices())
                    value = case.assignment[names[variable]]
                    MOI.add_constraint(target, mapping[variable], MOI.EqualTo(Float64(value)))
                end
                MOI.set(target, MOI.Silent(), true)
                MOI.set(target, MOI.NumberOfThreads(), 1)
                MOI.optimize!(target)
                @test MOI.get(target, MOI.ResultCount()) == 1
            else
                @test iszero(CBLS._xcsp3_evaluator(set)(witness))
            end
        end
    end
end

# Coverage diagnostics: the header of _cpe_comparison_arguments! records
# hits with --inline=no on Julia 1.13.5. See test/runtests.jl.
include("cpe_boundaries.jl")

# Exercise the joint extension in environments that supply JuMP as well.
if !isnothing(Base.find_package("JuMP"))
    import JuMP
    @testset "JuMP with the CPE profile" begin
        instance = parse_instance("""<instance format="XCSP3" type="CSP">
            <variables><var id="x">0..1</var><var id="y">0..1</var></variables>
            <constraints><allDifferent>x y</allDifferent></constraints></instance>""")
        model = XCSP3.jump_model(instance; profile=:cpe)
        @test model[:xcsp3_profiles] == [:cpe]
        @test Set(keys(model[:decision_variables])) == Set(["x", "y"])
        @test all(v -> JuMP.owner_model(v) === model, values(model[:decision_variables]))
    end
end
