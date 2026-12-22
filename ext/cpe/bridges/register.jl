"""
    XCSP3CPEExt.CPE_BRIDGE_FAMILIES

Bridge families that `XCSP3.register_cpe_bridges!` registers, in registration
order. Loading this extension registers nothing: activation is always explicit.
"""
const CPE_BRIDGE_FAMILIES = (:instantiation, :all_equal, :all_different, :slide,
    :cardinality, :distribute, :table, :short_table)

function _cpe_bridge_type(family::Symbol, ::Type{T}) where {T}
    family === :instantiation && return XCSP3InstantiationBridge{T}
    family === :all_equal && return XCSP3AllEqualBridge{T}
    family === :all_different && return XCSP3AllDifferentBridge{T}
    family === :slide && return XCSP3SlideBridge{T}
    family === :cardinality && return XCSP3CardinalityBridge{T}
    family === :distribute && return XCSP3DistributeBridge{T}
    family === :table && return XCSP3TableBridge{T}
    family === :short_table && return XCSP3ShortTableBridge{T}
    throw(ArgumentError(
        "unknown XCSP3 CPE bridge family: $family; expected one of $CPE_BRIDGE_FAMILIES"))
end

function XCSP3.cpe_bridge_families()
    return CPE_BRIDGE_FAMILIES
end

function XCSP3.register_cpe_bridges!(model, ::Type{T}=Float64; families=:all) where {T}
    selected = families === :all ? CPE_BRIDGE_FAMILIES :
               families isa Symbol ? (families,) : Tuple(families)
    for family in selected
        MOIB.add_bridge(model, _cpe_bridge_type(family, T))
    end
    return model
end
