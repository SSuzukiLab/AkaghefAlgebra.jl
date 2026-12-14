using Test
using HopfDiagramAsCode
using JSON3
using LinearAlgebra
using OrderedCollections

@testset "HopfDiagramAsCode" begin
    include("test_identifiers.jl")
    include("test_tensor_ir.jl")
    include("test_typed_ir.jl")
    include("test_area2_dual_basis.jl")
    include("test_area2_tangles.jl")
    include("test_area2_drinfeld_u.jl")
    include("test_area3_heisenberg.jl")
    include("test_axioms.jl")
    include("test_open_boundary.jl")
    include("test_leg_order.jl")
    include("test_rigid_ports.jl")
    include("test_alg_ir.jl")
    include("test_diagram_rewrite.jl")
    include("test_proof_kernel.jl")
    include("test_layout.jl")
    include("test_renderers.jl")
    include("test_serialization.jl")
    include("test_catlab.jl")
end
