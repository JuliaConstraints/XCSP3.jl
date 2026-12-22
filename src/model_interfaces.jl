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

"""
    XCSP3.semantic_variant(value)
    XCSP3.semantic_variant(::Type)

Variant within the canonical semantic family identified by `XCSP3.semantic_id`.
Methods for MOI constraint sets are available when ConstraintProgrammingExtensions
and MathOptInterface are loaded.
"""
function semantic_variant end

"""
    XCSP3.semantic_version(value)
    XCSP3.semantic_version(::Type)

Version of the stable semantic-identity contract.
"""
function semantic_version end

"""
    XCSP3.cpe_bridge_families()

Return the bridge families that `XCSP3.register_cpe_bridges!` can register.
Load ConstraintProgrammingExtensions and MathOptInterface to enable this method.
"""
function cpe_bridge_families end

"""
    XCSP3.register_cpe_bridges!(model, ::Type{T}=Float64; families=:all)

Explicitly register XCSP3 bridges on a bridged MOI model that accepts
`MOI.Bridges.add_bridge`. Loading the extension registers nothing implicitly.
`families` is `:all`, one family symbol, or a collection of symbols drawn from
`XCSP3.cpe_bridge_families()`. Load ConstraintProgrammingExtensions and
MathOptInterface to enable this method.
"""
function register_cpe_bridges! end
