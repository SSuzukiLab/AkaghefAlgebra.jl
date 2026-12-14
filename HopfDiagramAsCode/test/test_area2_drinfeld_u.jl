using Test
using HopfDiagramAsCode
include("../src/area2_drinfeld_u.jl")

@testset "Area2 double antipode and its stated inverse" begin
    H = HopfDiagramAsCode
    registry = area2_bead_registry()
    equations = area2_bead_definition_suite().equations
    for side in (:right, :left)
        id = Symbol(:double_inverse_antipode_D_, side)
        rule = registry.rules[id]
        proof = rule.certificate
        @test rule.kind === :derived
        @test diagram_isomorphic(rule.lhs, equations[id].lhs.diagram)
        @test diagram_isomorphic(rule.rhs, equations[id].rhs.diagram)
        @test replay_certificate(proof, registry).valid
        @test Set(proof.declared_assumptions) == Set([:bijective_antipode])
        @test all(registry.rules[base].kind !== :unproved for base in
            certificate_foundation(proof, registry))
        coordinate = registry.rules[Symbol(:double_inverse_antipode_coordinate_, side)]
        @test replay_certificate(coordinate.certificate, registry).valid
        @test count(v -> v.operator === :Cross_UA, values(coordinate.lhs.vertices)) == 2
        @test isempty(coordinate.rhs.vertices)
        undeclared = ProofCertificate(proof.theorem, proof.initial,
            proof.expected_final, (), proof.steps)
        @test replay_certificate(undeclared, registry).reason === :undeclared_assumption
    end

    # The convention-sensitive S^-1 in Cross_UA must be checked by symbolic
    # replay, including when the mutant still has a valid typed signature.
    mutant = deepcopy(registry)
    body = mutant.rules[:double_cross_relation].rhs
    only(v for v in values(body.vertices) if v.operator === :Sinv).operator = :S
    @test isempty(validate_diagram(body))
    for side in (:right, :left)
        id = Symbol(:double_inverse_antipode_D_, side)
        failure = replay_certificate(registry.rules[id].certificate, mutant)
        @test !failure.valid
        @test failure.reason === :after_hash_mismatch
    end
    # Also rebuild from the mutated definition: rejection must not rely only
    # on a saved proof's hashes. The opposite-antipode contraction is missing.
    reconstruction = try
        H._area2_double_inverse_coordinate_certificates!(mutant)
        nothing
    catch err
        err
    end
    @test reconstruction isa ErrorException
    @test occursin("inverse_opposite_antipode_left", sprint(showerror, reconstruction))
end

@testset "Area2 Drinfeld u coordinate bridge" begin
    registry, proof = area2_drinfeld_u_from_r_certificate()
    @test length(proof.steps) == 7
    @test registry.rules[:drinfeld_u_from_R].kind === :derived
    @test HopfDiagramAsCode.replay_certificate(proof, registry).valid
end

@testset "Area2 right inverse exploratory prefix" begin
    registry, builder = area2_drinfeld_right_inverse_probe()
    @test length(builder.steps) == 10
    @test all(isempty(HopfDiagramAsCode.validate_diagram(state))
              for state in builder.states)
    @test HopfDiagramAsCode.replay_certificate(
        HopfDiagramAsCode.certificate(builder), registry).reason ===
        :endpoint_mismatch
end

@testset "Area2 double antipode square on embeddings" begin
    registry, proofs = area2_drinfeld_antipode_square_embeddings()
    @test all(p -> length(p.steps) == 2, values(proofs))
    @test all(p -> HopfDiagramAsCode.replay_certificate(p, registry).valid,
              values(proofs))
end

@testset "Area2 Drinfeld inverse candidate coordinate bridge" begin
    registry, embeddings = area2_drinfeld_inverse_antipode_embedding_certificates()
    @test all(p -> HopfDiagramAsCode.replay_certificate(p, registry).valid,
              values(embeddings))
    registry, proof = area2_drinfeld_u_inverse_coordinate_certificate(
        registry=registry)
    @test length(proof.steps) == 7
    @test HopfDiagramAsCode.replay_certificate(proof, registry).valid
    @test registry.rules[:drinfeld_u_inverse_coordinate].kind === :derived
end

@testset "Area2 double antipodes reverse embedded products" begin
    registry, proofs = area2_drinfeld_antiproduct_generator_certificates()
    @test length(proofs) == 4
    @test all(proof -> length(proof.steps) == 6, values(proofs))
    @test all(proof -> replay_certificate(proof, registry).valid,
        values(proofs))
    @test all(id -> registry.rules[id].kind === :derived, keys(proofs))
    registry, mixed = area2_drinfeld_mixed_antiproduct_certificates(
        registry=registry)
    @test length(mixed) == 2
    @test all(proof -> length(proof.steps) == 3, values(mixed))
    @test all(proof -> replay_certificate(proof, registry).valid,
        values(mixed))
    normal = registry.rules[:double_embed_normal_product_AU]
    @test normal.kind === :derived
    @test replay_certificate(normal.certificate, registry).valid
end

@testset "Area2 double unit on normal coordinates" begin
    registry, proofs = area2_drinfeld_unit_coordinate_certificates()
    @test Set(keys(proofs)) == Set((:double_unit_coordinate_left,
                                   :double_unit_coordinate_right))
    @test all(proof -> replay_certificate(proof, registry).valid,
              values(proofs))
    @test all(id -> registry.rules[id].kind === :derived, keys(proofs))
end
