using Test
using HopfDiagramAsCode
using JSON3
using LinearAlgebra
using OrderedCollections

const test_root = normpath(joinpath(@__DIR__, "..", "test"))
@testset "Area2 W1b focused" begin
    include(joinpath(test_root, "test_area2_tangles.jl"))
    include(joinpath(test_root, "test_area2_drinfeld_u.jl"))
end
