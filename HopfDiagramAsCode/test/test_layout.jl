@testset "deterministic mechanical layout" begin
    suite = full_hopf_axioms()
    for eq in values(suite.equations), doc in (eq.lhs, eq.rhs)
        geometry1 = layout_diagram(doc.diagram)
        geometry2 = layout_diagram(doc.diagram)
        @test geometry1.vertex_centers == geometry2.vertex_centers
        @test geometry1.boundary_points == geometry2.boundary_points
        @test geometry1.edge_end_points == geometry2.edge_end_points
        @test isempty(validate_geometry(doc.diagram, geometry1))
    end

    hg5 = delta_multiplicativity_equation().rhs.diagram
    geometry = layout_diagram(hg5)
    for v in values(hg5.vertices)
        @test cyclically_equal(
            v.cyclic_incidence,
            geometric_cyclic_incidence(hg5, geometry, v.id),
        )
    end
end
