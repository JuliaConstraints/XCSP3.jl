using XCSP3, Test
import z3_jll

include("core_workloads.jl")
include("core_validation.jl")
include("xml_boundaries.jl")
include("set_channels.jl")
include("discrete_boundaries.jl")
include("real_boundaries.jl")
include("weighted_boundaries.jl")
include("smt_boundaries.jl")
include("proof_boundaries.jl")
include("propagation_boundaries.jl")
include("integer_boundaries.jl")
include("z3_protocol.jl")
include("cpe_semantic.jl")
include("cpe_sets.jl")
include("cpe_sets_core.jl")
include("cpe_boundaries.jl")
if !isnothing(Base.find_package("CBLS"))
    include("core_cpe.jl")
end
