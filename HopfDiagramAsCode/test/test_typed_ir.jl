@testset "typed wire objects" begin
    registry = OperatorRegistry()
    register!(registry, OperatorSpec(:Action, 2, 1;
        input_objects=[:D, :V], output_objects=[:V],
        leg_order_policy=:explicit_ports))

    action = generator_diagram(:Action; registry=registry)
    @test diagram_boundary_objects(action) == ([:D, :V], [:V])
    @test isempty(validate_diagram(action))

    mistyped = clone_diagram(action)
    mistyped.edges[:i2] = DirectedEdge(:i2, boundary_owner(), vertex_owner(:v);
        object=:Vstar)
    @test any(d -> d.code === :operator_object_mismatch,
              validate_diagram(mistyped))

    @test_throws ArgumentError compose_diagrams(
        identity_diagram([:V]), identity_diagram([:Vstar]))

    v_identity = identity_diagram([:V])
    vstar_identity = identity_diagram([:Vstar])
    @test isempty(find_matches(v_identity, vstar_identity))
    @test !diagram_isomorphic(v_identity, vstar_identity)
    @test diagram_equivalence_hash(v_identity) !=
          diagram_equivalence_hash(vstar_identity)

    tensor = tensor_diagrams(identity_diagram([:U]), identity_diagram([:A]),
                             identity_diagram([:D]), identity_diagram([:V]),
                             identity_diagram([:Vstar]))
    @test diagram_boundary_objects(tensor) ==
        ([:U, :A, :D, :V, :Vstar], [:U, :A, :D, :V, :Vstar])

    mktempdir() do directory
        path = joinpath(directory, "typed.toml")
        save_toml(path, document(action))
        loaded = load_toml(path).diagram
        @test diagram_boundary_objects(loaded) == ([:D, :V], [:V])
        @test operator_spec(loaded.registry, :Action).input_objects == [:D, :V]
    end

    proof_registry = ProofRuleRegistry()
    @test_throws RuleRegistrationError register_assumption!(proof_registry,
        :bad_typed_rule, identity_diagram([:V]), identity_diagram([:Vstar]))
end
