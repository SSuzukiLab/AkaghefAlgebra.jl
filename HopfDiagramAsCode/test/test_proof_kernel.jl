@testset "phase-1 proof kernel and calibrations" begin
    registry, proofs = phase1_calibration_certificates()
    expected_steps = Dict(
        :antipode_unit => 4,
        :counit_antipode => 4,
        :antipode_anti_multiplicative => 17,
        :antipode_anti_comultiplicative => 17,
        :antipode_squared_cocommutative => 11,
    )
    @test Set(keys(proofs)) == Set(keys(expected_steps))
    for (name, proof) in proofs
        result = replay_certificate(proof, registry)
        @test result.valid
        @test result.reason === :replayed
        @test length(proof.steps) == expected_steps[name]
        @test all(step -> registry.rules[step.rule_id].kind in
            (:base, :assumption, :derived), proof.steps)
        @test diagram_isomorphic(last(result.states), proof.expected_final)

        roundtrip = certificate_from_json(certificate_json(proof))
        @test replay_certificate(roundtrip, registry).valid
    end
    @test proofs[:antipode_squared_cocommutative].declared_assumptions ==
        (:cocommutative,)
    @test isempty(proofs[:antipode_anti_multiplicative].declared_assumptions)
    @test registry.rules[:associativity].kind === :base
    @test registry.rules[:antipode_unit].kind === :derived
    @test registry.rules[:cocommutative].kind === :assumption
    @test registry.rules[:antipode_unit].certificate isa ProofCertificate

    for name in (:associativity, :antipode_unit,
                 :antipode_anti_multiplicative,
                 :antipode_anti_comultiplicative)
        checks = registry.numeric_checks[name]
        @test Set(check.provider for check in checks) ==
            Set((:C2_group_basis, :sweedler_h4_basis))
        @test all(check -> check.applicable && check.holds, checks)
    end
    s2_checks = registry.numeric_checks[:antipode_squared_cocommutative]
    @test any(check -> check.provider === :C2_group_basis &&
                       check.applicable && check.holds, s2_checks)
    @test any(check -> check.provider === :sweedler_h4_basis &&
                       !check.applicable, s2_checks)

    # A false S=id rule passes the C2 fixture but must fail on non-involutive H4.
    @test_throws RuleRegistrationError check_rule_registration(registry,
        :bad_antipode_is_identity, generator_diagram(:S), identity_diagram(1))

    base = proofs[:antipode_unit]
    first_step = first(base.steps)
    wrong_rule_step = ProofStep(:not_registered, first_step.direction,
        first_step.location, first_step.before_hash, first_step.after_hash)
    wrong_rule = ProofCertificate(:broken_wrong_rule, base.initial,
        base.expected_final, base.declared_assumptions,
        vcat([wrong_rule_step], base.steps[2:end]))
    @test replay_certificate(wrong_rule, registry).reason === :unknown_rule

    bad_edges = copy(first_step.location.edge_map)
    bad_edges[first(keys(bad_edges))] = :not_an_edge
    wrong_location_match = DiagramMatch(copy(first_step.location.vertex_map),
        bad_edges, copy(first_step.location.interface_map))
    wrong_location_step = ProofStep(first_step.rule_id, first_step.direction,
        wrong_location_match, first_step.before_hash, first_step.after_hash)
    wrong_location = ProofCertificate(:broken_wrong_location, base.initial,
        base.expected_final, base.declared_assumptions,
        vcat([wrong_location_step], base.steps[2:end]))
    @test replay_certificate(wrong_location, registry).reason === :wrong_location

    wrong_interface_match = DiagramMatch(copy(first_step.location.vertex_map),
        copy(first_step.location.edge_map), InterfaceBinding[])
    wrong_interface_step = ProofStep(first_step.rule_id, first_step.direction,
        wrong_interface_match, first_step.before_hash, first_step.after_hash)
    wrong_interface = ProofCertificate(:broken_wrong_interface, base.initial,
        base.expected_final, base.declared_assumptions,
        vcat([wrong_interface_step], base.steps[2:end]))
    @test replay_certificate(wrong_interface, registry).reason === :wrong_interface

    malformed_step = ProofStep(first_step.rule_id, first_step.direction,
        first_step.location, first_step.before_hash, "forged-result")
    malformed = ProofCertificate(:broken_malformed_result, base.initial,
        base.expected_final, base.declared_assumptions,
        vcat([malformed_step], base.steps[2:end]))
    @test replay_certificate(malformed, registry).reason === :after_hash_mismatch

    s2 = proofs[:antipode_squared_cocommutative]
    undeclared = ProofCertificate(:broken_undeclared_assumption, s2.initial,
        s2.expected_final, (), s2.steps)
    @test replay_certificate(undeclared, registry).reason === :undeclared_assumption

    mktempdir() do directory
        paths = write_proof_artifacts(directory, base, registry)
        @test isfile(paths.svg)
        @test isfile(paths.tex)
        @test isfile(paths.certificate)
        @test isfile(paths.components)
        @test occursin("arrow-highlight", read(first(paths.states), String))
        @test occursin("antipode\\_unit", read(paths.tex, String))
        @test replay_certificate(load_certificate_json(paths.certificate), registry).valid
    end
end

# Keep the negative suite on the ordinary test entrypoint as well as runnable
# independently without the positive suite's numerical diagnostics.
include("test_kernel_adversarial.jl")
