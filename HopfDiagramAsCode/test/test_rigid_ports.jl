@testset "explicit ordered ports support rigid cups and caps" begin
    registry = rigid_hopf_registry()
    diagram = new_diagram(:right_snake; registry=registry)
    add_vertex!(diagram, :cup, :CupRight)
    add_vertex!(diagram, :cap, :CapRight)
    add_edge!(diagram, :source, boundary_owner(), vertex_owner(:cap))
    add_edge!(diagram, :bend, vertex_owner(:cup), vertex_owner(:cap))
    add_edge!(diagram, :target, vertex_owner(:cup), boundary_owner())
    set_cyclic_incidence!(diagram, :cup, [from_end(:bend), from_end(:target)])
    set_cyclic_incidence!(diagram, :cap, [to_end(:source), to_end(:bend)])
    set_boundary_cycle!(diagram, :outer, [from_end(:source), to_end(:target)])
    set_port_order!(diagram, :cup; outputs=[from_end(:bend), from_end(:target)])
    set_port_order!(diagram, :cap; inputs=[to_end(:source), to_end(:bend)])

    @test isempty(filter(d -> d.severity === :error, validate_diagram(diagram)))
    @test output_edges(local_leg_order(diagram, :cup)) == [:bend, :target]
    @test input_edges(local_leg_order(diagram, :cap)) == [:source, :bend]

    mktempdir() do dir
        path = joinpath(dir, "right-snake.toml")
        save_toml(path, document(diagram))
        loaded = load_toml(path)
        @test output_edges(local_leg_order(loaded.diagram, :cup)) == [:bend, :target]
        @test input_edges(local_leg_order(loaded.diagram, :cap)) == [:source, :bend]
    end

    missing = clone_diagram(diagram)
    delete!(vertex(missing, :cup).metadata, "output_port_order")
    @test any(d -> d.code === :ambiguous_leg_order, validate_diagram(missing))

    registry22 = rigid_hopf_registry()
    register!(registry22, OperatorSpec(:Mixed, 2, 2; leg_order_policy=:explicit_ports))
    mixed = new_diagram(:mixed; registry=registry22)
    add_vertex!(mixed, :x, :Mixed)
    for edge_id in (:i1, :i2)
        add_edge!(mixed, edge_id, boundary_owner(), vertex_owner(:x))
    end
    for edge_id in (:o1, :o2)
        add_edge!(mixed, edge_id, vertex_owner(:x), boundary_owner())
    end
    set_cyclic_incidence!(mixed, :x,
        [to_end(:i1), to_end(:i2), from_end(:o2), from_end(:o1)])
    set_boundary_cycle!(mixed, :outer,
        [from_end(:i1), from_end(:i2), to_end(:o2), to_end(:o1)])
    set_port_order!(mixed, :x;
        inputs=[to_end(:i2), to_end(:i1)],
        outputs=[from_end(:o1), from_end(:o2)])
    @test input_edges(local_leg_order(mixed, :x)) == [:i2, :i1]
    @test output_edges(local_leg_order(mixed, :x)) == [:o1, :o2]
end
