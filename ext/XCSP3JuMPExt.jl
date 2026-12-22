module XCSP3JuMPExt

import XCSP3
import JuMP
import MathOptInterface as MOI

function XCSP3.jump_model(instance::XCSP3.Instance; profile::Symbol=:auto, kwargs...)
    if profile === :cpe
        isnothing(Base.get_extension(XCSP3, :XCSP3CPEExt)) &&
            throw(ArgumentError("load ConstraintProgrammingExtensions to use profile=:cpe"))
        source = XCSP3.cpe_model(instance; kwargs...)
    else
        profile === :auto || startswith(String(profile), "jump_") ||
            throw(ArgumentError("expected :auto, :cpe or a JuMP profile"))
        target = Symbol(replace(String(profile), r"^jump_" => "moi_"))
        source = XCSP3.moi_model(instance; profile=target, kwargs...)
    end
    model = JuMP.Model()
    mapping = MOI.copy_to(JuMP.backend(model), source.model)
    model[:decision_variables] = Dict(name => JuMP.VariableRef(model, mapping[index])
        for (name, index) in source.variables)
    model[:xcsp3_profiles] = profile === :cpe ? [:cpe] :
        [Symbol(replace(String(p), r"^moi_" => "jump_")) for p in source.profiles]
    return model
end

end
