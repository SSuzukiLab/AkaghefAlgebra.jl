@testset "Catlab ACSet projection" begin
    diagram = delta_multiplicativity_equation().rhs.diagram
    projection = to_catlab(diagram)
    @test isempty(validate_catlab_projection(diagram, projection))
    @test length(projection.owner_part) == length(diagram.vertices) + 1
    @test length(projection.edge_part) == length(diagram.edges)
    @test length(projection.end_part) == 2 * length(diagram.edges)
end
