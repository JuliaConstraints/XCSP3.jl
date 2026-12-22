module XCSP3CPEExt

import XCSP3
import ConstraintProgrammingExtensions as CPE
import MathOptInterface as MOI

const MOIU = MOI.Utilities

include("cpe/arguments.jl")
include("cpe/core.jl")

function _cpe_domain_values(domain)
    values = XCSP3.DomainInteger[]
    for entry in domain
        if entry isa Tuple
            for value in first(entry):last(entry)
                push!(values, value)
            end
        else
            push!(values, entry)
        end
    end
    return values
end

"""
    XCSP3.cpe_model(instance; max_domain_values=100000)

Build a `MOI.Utilities.UniversalFallback` model with native CPE sets. The
returned `variables` maps expanded XCSP3 names to MOI indices and `constraints`
contains one constraint index per source constraint. Finite integer domains are
enumerated without floating-point conversion and share `max_domain_values`.
"""
function XCSP3.cpe_model(instance::XCSP3.Instance; max_domain_values::Integer=100_000)
    max_domain_values >= 0 || throw(ArgumentError("max_domain_values must be nonnegative"))
    (!isnothing(instance.objectives) && !isempty(instance.objectives)) &&
        throw(ArgumentError("XCSP3.cpe_model does not lower objectives"))
    layouts = XCSP3._solution_array_layouts(instance)
    names, domains = XCSP3._integer_model_domains(
        XCSP3.Domain, instance, layouts, typemax(Int))
    model = MOIU.UniversalFallback(MOIU.Model{Float64}())
    variables = Dict{String,MOI.VariableIndex}()
    remaining = big(max_domain_values)
    for name in names
        domain = domains[name]
        count = big(0)
        for entry in domain
            count += XCSP3._domain_cardinality(entry)
        end
        count <= remaining || throw(ArgumentError(
            "CPE domain enumeration exceeds max_domain_values=$max_domain_values"))
        remaining -= count
        index = MOI.add_variable(model)
        variables[name] = index
        MOI.add_constraint(model, index, MOI.Integer())
        MOI.add_constraint(model, index, CPE.Domain(Set(_cpe_domain_values(domain))))
    end
    constraints = MOI.ConstraintIndex[]
    for constraint in instance.constraints
        push!(constraints, _cpe_add_constraint!(model, variables, constraint))
    end
    return (; model, variables, constraints, profile=:cpe)
end

end
