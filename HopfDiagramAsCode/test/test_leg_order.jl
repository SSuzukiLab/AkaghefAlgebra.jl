@testset "leg order from direction plus cyclic incidence" begin
    eq = delta_multiplicativity_equation()
    rhs = eq.rhs.diagram

    dx = local_leg_order(rhs, :dx)
    ma = local_leg_order(rhs, :ma)
    @test input_edges(dx) == [:x]
    @test output_edges(dx) == [:x1, :x2]
    @test input_edges(ma) == [:x1, :y1]
    @test output_edges(ma) == [:a]

    registry = standard_hopf_registry()
    register!(registry, OperatorSpec(:W, 0, 2))
    ambiguous = new_diagram(:ambiguous; registry=registry)
    add_vertex!(ambiguous, :w, :W)
    add_edge!(ambiguous, :a, vertex_owner(:w), boundary_owner())
    add_edge!(ambiguous, :b, vertex_owner(:w), boundary_owner())
    set_cyclic_incidence!(ambiguous, :w, [from_end(:a), from_end(:b)])
    set_boundary_cycle!(ambiguous, :outer, [to_end(:b), to_end(:a)])
    @test_throws AmbiguousLegOrderError local_leg_order(ambiguous, :w)
    @test any(d -> d.code === :ambiguous_leg_order,
              validate_diagram(ambiguous))
end
