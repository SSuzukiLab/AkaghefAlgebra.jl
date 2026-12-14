@testset "Area2 typed Kassel catalog" begin
    relations = area2_kassel_relations()
    expected = Set(["2.1a", "2.1b", "2.2a", "2.2b", "2.3+", "2.3-",
        "2.4+", "2.4-", "2.5", "2.6+", "2.6-", "2.7+", "2.7-",
        "2.8+", "2.8-", "quarter-turn", "identity", "interchange"])
    @test Set(keys(relations)) == expected
    for relation in values(relations)
        @test isempty(validate_diagram(relation.lhs))
        @test isempty(validate_diagram(relation.rhs))
        @test diagram_boundary_objects(relation.lhs) ==
              diagram_boundary_objects(relation.rhs)
    end

    # The correspondence with the external Kassel source is checked by the
    # research repository's drivers, which own that source.
    @test bytes2hex(HopfDiagramAsCode.sha256(read(HopfDiagramAsCode.QUARTER_TURN_SOURCE))) ==
        "5eff17f9ae5fcbf5ffa4d759a47e7b63b7c3812e6414b0a9635c81668bfeaefb"

    quarter = relations["quarter-turn"]
    @test diagram_boundary_objects(quarter.lhs) == ([:V, :Vstar], [:Vstar, :V])
    @test any(v -> v.operator === :Coev_UA, values(quarter.lhs.vertices))
    @test any(v -> v.operator === :Action_V, values(quarter.lhs.vertices))
    @test any(v -> v.operator === :Action_Vstar, values(quarter.lhs.vertices))

    wrong = clone_diagram(quarter.lhs)
    first_input = first(first(diagram_boundary_edges(wrong)))
    input_edge = wrong.edges[first_input]
    wrong.edges[first_input] = DirectedEdge(first_input, input_edge.from,
        input_edge.to; object=:U, metadata=input_edge.metadata)
    @test any(d -> d.code === :operator_object_mismatch, validate_diagram(wrong))

    proof_registry, proofs = area2_isotopy_certificates()
    @test Set(keys(proofs)) ==
        Set(("2.1a", "2.1b", "2.2a", "2.2b", "identity", "interchange"))
    @test all(proof -> replay_certificate(proof, proof_registry).valid,
              values(proofs))
    foundations = Dict(
        "2.1a" => Set([:left_dual_triangle_V]),
        "2.1b" => Set([:pivotal_CupRight_V, :pivotal_CapRight_V,
            :left_dual_triangle_V, :module_V_associativity,
            :pivotal_kappa_inverse_left, :module_V_unit]),
        "2.2a" => Set([:pivotal_CupRight_V, :pivotal_CapRight_V,
            :left_dual_triangle_Vstar, :module_V_associativity,
            :pivotal_kappa_inverse_right, :module_V_unit]),
        "2.2b" => Set([:left_dual_triangle_Vstar]))
    for (key, id) in (("2.1a", :snake_left_V), ("2.1b", :snake_right_V),
                      ("2.2a", :snake_right_Vstar), ("2.2b", :snake_left_Vstar))
        relation = relations[key]
        rule = proof_registry.rules[id]
        @test rule.kind === :derived
        @test diagram_isomorphic(rule.lhs, relation.lhs)
        @test diagram_isomorphic(rule.rhs, relation.rhs)
        @test proofs[key].metadata["evidence_status"] == "proved/agent"
        @test certificate_foundation(proofs[key], proof_registry) == foundations[key]
        @test all(proof_registry.rules[base].kind !== :unproved for base in
            certificate_foundation(proofs[key], proof_registry))
    end
    for key in ("2.1b", "2.2a")
        proof = proofs[key]
        @test length(proof.steps) == 6
        @test length(proof.declared_assumptions) == 1
        undeclared = ProofCertificate(proof.theorem, proof.initial,
            proof.expected_final, (), proof.steps)
        @test replay_certificate(undeclared, proof_registry).reason === :undeclared_assumption
    end
    # The former Vstar = V* plus unused summand loophole is closed by a
    # triangle on Vstar. Both Vstar proofs actually need that primitive.
    incomplete = deepcopy(proof_registry)
    delete!(incomplete.rules, :left_dual_triangle_Vstar)
    for key in ("2.2a", "2.2b")
        @test !replay_certificate(proofs[key], incomplete).valid
    end
    # Reconstruct against a well-typed wrong pivotal definition, without
    # relying on stored hashes: K in place of K^-1 has no inverse contraction.
    mutant = deepcopy(proof_registry)
    body = mutant.rules[:pivotal_CupRight_V].rhs
    only(v for v in values(body.vertices) if v.operator === :KappaInv_D).operator = :Kappa_D
    @test isempty(validate_diagram(body))
    for key in ("2.1b", "2.2a")
        proof = proofs[key]
        @test !replay_certificate(proof, mutant).valid
        builder = ProofBuilder(:wrong_pivotal_snake, proof.initial,
            proof.expected_final; assumptions=proof.declared_assumptions)
        failure = try
            for step in proof.steps
                HopfDiagramAsCode._area2_apply_first!(builder, mutant, step.rule_id)
            end
            nothing
        catch err
            err
        end
        @test failure isa ErrorException
        @test occursin("pivotal_kappa_inverse", sprint(showerror, failure))
    end
    @test isempty(proofs["interchange"].steps)
end

@testset "Area2 conservative module duality definitions" begin
    H = HopfDiagramAsCode
    registry, _ = area2_isotopy_certificates()
    fresh = area2_bead_registry()
    for (id, (lhs, rhs)) in H._area2_module_duality_definitions()
        @test H.definition_violation(fresh, lhs, rhs) === nothing
        register_declared_equation!(fresh, id, lhs, rhs; role=:definition)
        @test registry.rules[id].kind === :definition
        @test H.definition_violation(fresh, lhs, rhs) !== nothing
    end
    proof = registry.rules[:dual_action_Vstar_evaluation].certificate
    @test replay_certificate(proof, registry).valid
    @test certificate_foundation(proof, registry) ==
        Set([:transpose_Action_Vstar, :left_dual_triangle_V])
    # S^-1 would define the other dual. It must fail the actual transpose
    # pairing, even when reconstructed with fresh hashes and well-typed wires.
    mutant = deepcopy(registry)
    body = mutant.rules[:transpose_Action_Vstar].rhs
    only(v for v in values(body.vertices) if v.operator === :Antipode_D).operator = :AntipodeInv_D
    @test isempty(validate_diagram(body))
    @test !replay_certificate(proof, mutant).valid
    builder = ProofBuilder(proof.theorem, proof.initial, proof.expected_final)
    H._area2_apply_first!(builder, mutant, :transpose_Action_Vstar)
    H._area2_apply_first!(builder, mutant, :left_dual_triangle_V)
    @test replay_certificate(certificate(builder), mutant).reason === :endpoint_mismatch
end

@testset "Area2 universal bead relation certificates" begin
    relations = area2_kassel_relations()
    registry, rii = area2_rii_certificates()
    @test Set(keys(rii)) == Set(("2.4+", "2.4-"))
    for key in ("2.4+", "2.4-")
        proof = rii[key]
        @test length(proof.steps) == 7
        @test replay_certificate(proof, registry).valid
        program = deepcopy(relations[key].source_program)
        crossing = findfirst(step -> step.kind === :crossing, program.steps)
        old = program.steps[crossing]
        program.steps[crossing] = RTSliceStep(old.kind, old.position,
            old.sign === :positive ? :negative : :positive, old.turn, old.lower)
        altered = universal_tangle_value(program)
        forged = ProofCertificate(:fault_sign_flip, altered.beads,
            proof.expected_final, proof.declared_assumptions, proof.steps)
        @test !replay_certificate(forged, registry).valid
    end

    registry, riii = area2_riii_certificate(registry=registry)
    @test replay_certificate(riii, registry).valid
    @test riii.metadata["source_certificate"] == "double_YBE"
    program = deepcopy(relations["2.5"].source_program)
    crossing = findfirst(step -> step.kind === :crossing, program.steps)
    old = program.steps[crossing]
    program.steps[crossing] = RTSliceStep(old.kind, old.position,
        :negative, old.turn, old.lower)
    altered = universal_tangle_value(program)
    forged = ProofCertificate(:fault_riii_sign, altered.beads,
        riii.expected_final, riii.declared_assumptions, riii.steps)
    @test !replay_certificate(forged, registry).valid

    pivotal_registry, snakes = area2_pivotal_snake_certificates()
    @test Set(keys(area2_pivotal_assumption_suite())) == Set((
        :pivotal_kappa_inverse_right, :pivotal_kappa_inverse_left,
        :pivotal_kappa_grouplike, :pivotal_kappa_counit,
        :pivotal_kappa_square_inner))
    @test all(pivotal_registry.rules[id].kind === :assumption for id in
        keys(area2_pivotal_assumption_suite()))
    for key in ("2.1b", "2.2a")
        proof = snakes[key]
        @test length(proof.steps) == 1
        @test replay_certificate(proof, pivotal_registry).valid
        altered = clone_diagram(proof.initial)
        first(v for v in values(altered.vertices)
            if v.operator === :Kappa_D).operator = :Eta_D
        forged = ProofCertificate(:fault_kappa_removed, altered,
            proof.expected_final, proof.declared_assumptions, proof.steps)
        @test !replay_certificate(forged, pivotal_registry).valid
    end
end

@testset "Area2 double coalgebra definitions" begin
    suite = area2_bead_definition_suite()
    ids = (:double_coproduct_bead, :double_counit_bead,
        :double_coproduct_embed_U, :double_coproduct_embed_A,
        :double_counit_embed_U, :double_counit_embed_A,
        :double_inverse_antipode_D_right,
        :double_inverse_antipode_D_left)
    @test all(id -> haskey(suite.equations, id), ids)
    @test all(id -> isempty(validate_equation(suite.equations[id])), ids)
    checks = area2_bead_registration_checks()
    @test all(row -> row.holds, checks)
    @test Set(row.rule for row in checks if row.rule in ids) == Set(ids)
    registry = area2_bead_registry()
    @test all(id -> registry.rules[id].kind === :derived, ids)
end

@testset "Area2 universal bead construction" begin
    identity_pair = RTProgram([:up, :up], RTSliceStep[])
    virtual_pair = RTProgram([:up, :up], [
        RTSliceStep(:virtual_crossing, 1, :none, :none, (:up, :up))])
    id_value = universal_tangle_value(identity_pair)
    virtual_value = universal_tangle_value(virtual_pair)
    @test id_value.connectivity != virtual_value.connectivity
    @test diagram_isomorphic(id_value.beads, virtual_value.beads)
    @test diagram_boundary_objects(id_value.beads) ==
        (Symbol[], [:D, :D])

    relations = area2_kassel_relations()
    for relation in values(relations)
        lhs = universal_tangle_value(relation.source_program)
        rhs = universal_tangle_value(relation.target_program)
        @test lhs.connectivity == rhs.connectivity
        @test isempty(validate_diagram(lhs.beads))
        @test isempty(validate_diagram(rhs.beads))
        @test diagram_boundary_objects(lhs.beads) ==
              diagram_boundary_objects(rhs.beads)
    end

    positive = universal_tangle_value(RTProgram([:down, :down], [
        RTSliceStep(:crossing, 1, :positive, :none, (:down, :down))]))
    negative = universal_tangle_value(RTProgram([:down, :down], [
        RTSliceStep(:crossing, 1, :negative, :none, (:down, :down))]))
    @test count(v -> v.operator === :S, values(positive.beads.vertices)) == 0
    @test count(v -> v.operator === :S, values(negative.beads.vertices)) == 1
    @test count(v -> v.operator === :TurnTransport_D, values(positive.beads.vertices)) == 0
    upward = universal_tangle_value(RTProgram([:up, :down], [
        RTSliceStep(:crossing, 1, :positive, :none, (:up, :down))]))
    @test count(v -> v.operator === :TurnTransport_D, values(upward.beads.vertices)) == 1
    right_cup = universal_tangle_value(RTProgram(Symbol[], [
        RTSliceStep(:cup, 1, :none, :right, ())]))
    @test any(v -> v.operator === :Kappa_D, values(right_cup.beads.vertices))
    left_cup = universal_tangle_value(RTProgram(Symbol[], [
        RTSliceStep(:cup, 1, :none, :left, ())]))
    @test all(v -> v.operator !== :Kappa_D, values(left_cup.beads.vertices))
    closed_circle = RTProgram(Symbol[], [
        RTSliceStep(:cup, 1, :none, :left, ()),
        RTSliceStep(:cap, 1, :none, :right, ())])
    @test_throws ArgumentError universal_tangle_value(closed_circle)

    definitions = area2_bead_definition_suite()
    @test isempty(validate_axiom_suite(definitions))
    @test Set(keys(definitions.equations)) == Set((:double_embed_U_bead,
        :double_embed_A_bead, :double_unit_bead,
        :double_product_bead, :double_antipode_bead,
        :double_inverse_antipode_bead, :double_inverse_antipode_D_left,
        :double_inverse_antipode_D_right, :double_coproduct_bead,
        :double_counit_bead, :double_coproduct_embed_U,
        :double_coproduct_embed_A, :double_counit_embed_U,
        :double_counit_embed_A, :turn_transport_bead))
    checks = area2_bead_registration_checks()
    @test length(checks) == 3 * length(definitions.equations)
    @test all(check -> check.holds, checks)
    @test Set(check.provider for check in checks) ==
        Set((:C2_group_basis, :sweedler_h4_basis, :S3_group_basis))
    bead_registry = area2_bead_registry()
    @test all(bead_registry.rules[id].kind === :derived for id in (
        :double_product_bead, :double_antipode_bead,
        :double_inverse_antipode_bead, :double_coproduct_bead,
        :double_counit_bead, :double_coproduct_embed_U,
        :double_coproduct_embed_A, :double_counit_embed_U,
        :double_counit_embed_A))
    @test all(bead_registry.rules[id].kind === :definition for id in (
        :double_embed_U_bead, :double_embed_A_bead,
        :double_unit_bead, :turn_transport_bead))
    universal_registry, universal_proofs =
        area2_universal_structural_certificates(registry=bead_registry)
    @test Set(keys(universal_proofs)) ==
        Set(("2.1a", "2.2b", "identity", "interchange"))
    @test all(proof -> isempty(proof.steps) &&
        replay_certificate(proof, universal_registry).valid,
        values(universal_proofs))
    @test diagram_boundary_objects(double_drinfeld_u_inverse()) ==
        (Symbol[], [:D])
    pivotal_targets = double_drinfeld_pivotal_targets()
    @test Set(keys(pivotal_targets)) == Set((:u_inverse_left,
        :u_inverse_right, :double_antipode_square_inner))
    @test all(eq -> isempty(validate_equation(eq)), values(pivotal_targets))
    pivotal_checks = area2_pivotal_numeric_checks()
    @test all(x -> x.u_coordinates && x.inverse_left && x.inverse_right &&
        x.antipode_square_inner, pivotal_checks)
    h4 = only(x for x in pivotal_checks if x.provider === :sweedler_h4_basis)
    @test h4.R_distinct_from_Rinv
    @test h4.S_distinct_from_Sinv

    wrong_turn_rhs = generator_diagram(:AntipodeInv_D;
        registry=area2_tangle_registry())
    mutated_definitions = AxiomSuite(:mutated_bead_definitions,
        [eq.name === :turn_transport_bead ?
            DiagramEquation(eq.name, eq.lhs, document(wrong_turn_rhs);
                category=:double_structure_definition, formula="",
                source="deliberate S_D/S_D inverse mutation") : eq
            for eq in values(definitions.equations)])
    bad_checks = area2_bead_registration_checks(
        suite=mutated_definitions,
        providers=AbstractHopfAlgProvider[sweedler_h4_provider()])
    @test !only(x for x in bad_checks if x.rule === :turn_transport_bead).holds

    sound = universal_proofs["2.1a"]
    altered_initial = clone_diagram(sound.initial)
    only(values(altered_initial.vertices)).operator = :Kappa_D
    forged = ProofCertificate(:forged_universal_snake, altered_initial,
        sound.expected_final, (), ProofStep[])
    @test !replay_certificate(forged, universal_registry).valid

    upward_program = RTProgram([:up, :down], [
        RTSliceStep(:crossing, 1, :positive, :none, (:up, :down))])
    wrong_turn = clone_diagram(upward.beads)
    only(v for v in values(wrong_turn.vertices)
        if v.operator === :TurnTransport_D).operator = :AntipodeInv_D
    @test check_universal_bead_placement(upward_program,
        UniversalTangleValue(upward.connectivity, wrong_turn)).reason ===
        :bead_placement_mismatch

    right_cup_program = RTProgram(Symbol[], [
        RTSliceStep(:cup, 1, :none, :right, ())])
    no_pivot = clone_diagram(right_cup.beads)
    only(v for v in values(no_pivot.vertices)
        if v.operator === :Kappa_D).operator = :Eta_D
    @test check_universal_bead_placement(right_cup_program,
        UniversalTangleValue(right_cup.connectivity, no_pivot)).reason ===
        :bead_placement_mismatch

    positive_program = RTProgram([:down, :down], [
        RTSliceStep(:crossing, 1, :positive, :none, (:down, :down))])
    @test check_universal_bead_placement(positive_program, negative).reason ===
        :bead_placement_mismatch
end
