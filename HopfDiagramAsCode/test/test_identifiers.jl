@testset "edge-end identifiers" begin
    @test edge_end_string(from_end(:w1)) == "w1.from"
    @test edge_end_string(to_end(:w1)) == "w1.to"
    @test parse_edge_end("w1.from") == from_end(:w1)
    @test parse_edge_end("w1.to") == to_end(:w1)
    @test_throws ArgumentError parse_edge_end("w1.out1")
    @test vertex_owner(:m) != boundary_owner(:m)
end
