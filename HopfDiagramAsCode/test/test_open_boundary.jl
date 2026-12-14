@testset "open boundary convention" begin
    eq = delta_multiplicativity_equation()
    for doc in (eq.lhs, eq.rhs)
        diagram = doc.diagram
        order = boundary_leg_order(diagram)
        @test input_edges(order) == [:x, :y]
        @test output_edges(order) == [:a, :b]
        @test boundary_flow_pattern(diagram) ==
              [:input, :input, :output, :output]
        @test first(boundary(diagram).cyclic_incidence) == from_end(:x)
    end

    geometry = layout_diagram(
        eq.rhs.diagram,
        LayoutConfig(boundary_mode=:cyclic_circle),
    )
    cycle = boundary(eq.rhs.diagram).cyclic_incidence
    first_point = geometry.boundary_points[first(cycle)]
    @test first_point.x == minimum(geometry.boundary_points[ref].x for ref in cycle)
    @test cyclically_equal(
        cycle, geometric_boundary_cycle(eq.rhs.diagram, geometry))
    @test isempty(validate_geometry(eq.rhs.diagram, geometry))
end
