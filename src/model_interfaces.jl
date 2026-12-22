"""
    XCSP3.moi_model(instance; profile=:auto, kwargs...)

Build a MathOptInterface model without running an optimizer. Load
MathOptInterface to enable this method. The returned named tuple exposes
the model and a dictionary mapping source names to decision variables.
"""
function moi_model end

"""
    XCSP3.cpe_model(instance; kwargs...)

Build a native constraint model using ConstraintProgrammingExtensions.
Load ConstraintProgrammingExtensions to enable this method.
"""
function cpe_model end

"""
    XCSP3.jump_model(instance; profile=:auto, kwargs...)

Build a JuMP model without running an optimizer. Access source variables
with `model[:decision_variables]`. Select `profile=:cpe` to preserve global
constraints when ConstraintProgrammingExtensions is loaded.
"""
function jump_model end
