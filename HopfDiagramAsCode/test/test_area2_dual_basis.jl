@testset "Area2 dual-basis reduction" begin
    suite = dual_basis_axiom_suite()
    @test length(suite.equations) == 5
    @test isempty(validate_axiom_suite(suite))
    @test all(eq -> isempty(eq.formula), values(suite.equations))
    pairing = dual_pairing_axiom_suite()
    @test length(pairing.equations) == 7
    @test isempty(validate_axiom_suite(pairing))
    @test pairing.metadata["product_A_leg_order"] == "(f,x_1),(g,x_2)"
    @test pairing.metadata["product_U_leg_order"] == "(f_1,x),(f_2,y)"
    inverse_definitions = inverse_antipode_definition_suite()
    @test length(inverse_definitions.equations) == 4
    @test isempty(validate_axiom_suite(inverse_definitions))
    dual_hopf_definitions = dual_hopf_definition_suite()
    @test length(dual_hopf_definitions.equations) == 12
    @test isempty(validate_axiom_suite(dual_hopf_definitions))

    registry, proofs = area2_universal_certificates()
    @test Set(keys(proofs)) == Set((:R_delta_left, :R_delta_right,
        :R_antipode_transpose, :R_inverse_left, :R_inverse_right,
        :R_antipode_invariant))
    @test length(proofs[:R_inverse_left].steps) == 3
    @test length(proofs[:R_inverse_right].steps) == 3
    @test length(proofs[:R_antipode_invariant].steps) == 2
    @test all(proof -> replay_certificate(proof, registry).valid, values(proofs))
    @test proofs[:R_antipode_invariant].declared_assumptions ==
        (:bijective_antipode,)
    @test all(registry.rules[id].kind ===
              (occursin("_U_", String(id)) ? :axiom : :derived) &&
              registry.rules[id].required_assumptions == (:bijective_antipode,)
              for id in keys(inverse_definitions.equations))

    debt_equations = Dict{Symbol,DiagramEquation}()
    for suite in (suite, pairing, inverse_definitions, dual_hopf_definitions)
        merge!(debt_equations, suite.equations)
    end
    debt_ids = (:dual_delta_product, :dual_product_delta, :dual_antipode,
        :dual_counit_unit_A, :dual_counit_unit_U,
        :pair_unit_A, :pair_unit_U, :pair_product_A, :pair_product_U,
        :pair_antipode, :inverse_antipode_A_right,
        :inverse_antipode_A_left, :left_unit_A, :right_unit_A,
        :delta_unit_A, :left_counit_A, :right_counit_A, :epsilon_unit_A,
        :associativity_A, :coassociativity_A,
        :delta_multiplicativity_A, :epsilon_multiplicativity_A,
        :left_antipode_A, :right_antipode_A)
    @test length(debt_ids) == 24
    for id in debt_ids
        rule = registry.rules[id]
        eq = debt_equations[id]
        @test rule.kind === :derived
        @test diagram_isomorphic(rule.lhs, eq.lhs.diagram)
        @test diagram_isomorphic(rule.rhs, eq.rhs.diagram)
        @test replay_certificate(rule.certificate, registry).valid
        @test all(registry.rules[parent].kind !== :unproved for parent in
                  HopfDiagramAsCode.certificate_foundation(rule.certificate,
                                                            registry))
    end

    s3 = symmetric_group_algebra_provider()
    @test basis_dimension(s3) == 6
    @test isempty(validate_provider(s3))
    @test all(values(verify_axiom_suite(full_hopf_axioms(), s3)))
    s3_m = structure_tensor(s3, :M).data
    @test any(s3_m[i, j, :] != s3_m[j, i, :]
              for i in 1:6 for j in 1:6)

    reports = area2_registration_checks()
    @test length(reports) == 87
    @test all(report -> report.holds, reports)
    @test Set(report.provider for report in reports) ==
        Set((:C2_group_basis, :sweedler_h4_basis, :S3_group_basis))
    @test all(count(report -> report.rule == id && report.holds, reports) == 3
              for id in keys(inverse_definitions.equations))
    @test all(count(report -> report.rule == id && report.holds, reports) == 3
              for id in keys(dual_hopf_definitions.equations))

    cross_registry, cross_proofs = area2_cross_unit_certificates()
    @test Set(keys(cross_proofs)) == Set((:counit_sinv, :sinv_unit,
        :counit_sinv_A, :sinv_unit_A,
        :inverse_opposite_antipode_left, :inverse_opposite_antipode_right,
        :inverse_opposite_antipode_left_A, :inverse_opposite_antipode_right_A,
        :pair_inverse_antipode, :cross_unit_U, :cross_unit_A))
    @test all(proof -> proof.declared_assumptions == (:bijective_antipode,) &&
              replay_certificate(proof, cross_registry).valid,
              values(cross_proofs))
    @test length(cross_proofs[:cross_unit_U].steps) == 8
    @test length(cross_proofs[:cross_unit_A].steps) == 8
    _, reductions = area2_quasitriangular_unit_reductions(registry=cross_registry)
    @test length(reductions) == 4
    @test all(proof -> replay_certificate(proof, cross_registry).valid,
              values(reductions))
    @test !diagram_isomorphic(
        reductions[:R_delta_U_lhs_unit_reduction].expected_final,
        reductions[:R_delta_U_rhs_unit_reduction].expected_final)
    _, u_quasi = area2_quasitriangular_u_certificate(
        registry=cross_registry, units=reductions)
    @test length(u_quasi.steps) == 20
    @test u_quasi.declared_assumptions == (:bijective_antipode,)
    @test replay_certificate(u_quasi, cross_registry).valid
    @test diagram_isomorphic(u_quasi.initial,
        double_quasitriangular_equation(:U).rhs.diagram)
    @test diagram_isomorphic(u_quasi.expected_final,
        double_quasitriangular_equation(:U).lhs.diagram)
    u_roundtrip = certificate_from_json(certificate_json(u_quasi))
    @test length(u_roundtrip.metadata["creative_steps"]) == 2
    @test replay_certificate(u_roundtrip, cross_registry).valid
    @test cross_registry.rules[:antipode_anti_multiplicative_A].kind === :derived
    @test area2_quasitriangular_gap_witness(part=:A).genuine_inverse.passes
    _, a_quasi = area2_quasitriangular_a_certificate(
        registry=cross_registry, units=reductions)
    @test length(a_quasi.steps) == 21
    @test a_quasi.declared_assumptions == (:bijective_antipode,)
    @test replay_certificate(a_quasi, cross_registry).valid
    @test diagram_isomorphic(a_quasi.initial,
        double_quasitriangular_equation(:A).lhs.diagram)
    @test diagram_isomorphic(a_quasi.expected_final,
        double_quasitriangular_equation(:A).rhs.diagram)
    @test length(a_quasi.metadata["creative_steps"]) == 2

    undeclared = cross_proofs[:cross_unit_U]
    undeclared = ProofCertificate(:cross_unit_undeclared, undeclared.initial,
        undeclared.expected_final, (), undeclared.steps)
    @test replay_certificate(undeclared, cross_registry).reason ===
        :undeclared_assumption

    cross = drinfeld_cross_equation()
    mutated_rhs = clone_diagram(cross.rhs.diagram)
    sinv_vertex = only(v.id for v in values(mutated_rhs.vertices)
                       if v.operator === :Sinv)
    mutated_rhs.vertices[sinv_vertex].operator = :S
    mutated = DiagramEquation(:double_cross_relation, cross.lhs,
        document(mutated_rhs); category=:drinfeld_double, formula="",
        source="deliberate S/Sinv mutation")
    mutation_reports = area2_registration_checks(
        suite=AxiomSuite(:empty, DiagramEquation[]),
        pairing_suite=AxiomSuite(:empty_pairing, DiagramEquation[]), cross=mutated)
    @test any(report -> report.provider === :sweedler_h4_basis && !report.holds,
              mutation_reports)

    gap = area2_quasitriangular_gap_witness()
    @test gap.provider === :sweedler_h4_basis
    @test gap.genuine_inverse.passes
    @test !gap.unconstrained_sinv_as_s.passes
    @test gap.unconstrained_sinv_as_s.first_basis == 3
    @test gap.unconstrained_sinv_as_s.differing_coefficients == 4

    left = normalize_double_word([:U, :A, :U, :A]; strategy=:leftmost)
    right = normalize_double_word([:U, :A, :U, :A]; strategy=:rightmost)
    @test left.terminated && right.terminated
    @test left.normal == right.normal == [:A, :A, :U, :U]
    @test left.final_measure == right.final_measure == 0
    @test all(step.measure < count(i < j && step.before[i] === :U &&
                                  step.before[j] === :A
                                  for i in eachindex(step.before)
                                  for j in eachindex(step.before))
              for step in left.trace)

    @test diagram_boundary_objects(double_normal_product()) ==
        ([:A, :U, :A, :U], [:A, :U])
    @test diagram_boundary_objects(double_normal_R()) ==
        (Symbol[], [:A, :U, :A, :U])
    for part in (:U, :A)
        target = double_quasitriangular_equation(part)
        @test isempty(validate_equation(target))
        @test diagram_boundary_objects(target.lhs.diagram) ==
            ([part], [:A, :U, :A, :U])
        @test length(target.lhs.diagram.vertices) > 0
        @test length(target.rhs.diagram.vertices) > 0
    end
    @test any(rule -> double_pairing_weight(rule.lhs) !=
                      double_pairing_weight(rule.rhs), values(registry.rules))
    for part in (:U, :A)
        prerequisite = double_cross_unit_equation(part)
        @test isempty(validate_equation(prerequisite))
        @test double_pairing_weight(prerequisite.lhs.diagram) == 2
        @test double_pairing_weight(prerequisite.rhs.diagram) == 0
    end

    broken = deepcopy(proofs[:R_inverse_left])
    first_step = first(broken.steps)
    forged = ProofStep(first_step.rule_id, first_step.direction,
        first_step.location, first_step.before_hash, "broken")
    broken = ProofCertificate(:broken_area2, broken.initial,
        broken.expected_final, broken.declared_assumptions,
        vcat([forged], broken.steps[2:end]))
    @test replay_certificate(broken, registry).reason === :after_hash_mismatch

    ybe_registry, ybe = double_ybe_certificate()
    @test length(ybe.steps) == 62
    @test ybe.declared_assumptions == (:bijective_antipode,)
    @test replay_certificate(ybe, ybe_registry).valid
    @test ybe_registry.rules[:double_YBE].kind === :derived
    @test diagram_isomorphic(ybe.initial, double_ybe_equation().rhs.diagram)
    @test diagram_isomorphic(ybe.expected_final, double_ybe_equation().lhs.diagram)
    @test length(ybe.metadata["creative_steps"]) == 2

    u = double_drinfeld_u()
    @test isempty(validate_diagram(u))
    @test diagram_boundary_objects(u) == (Symbol[], [:A, :U])
    for part in (:U, :A)
        @test isempty(validate_equation(double_drinfeld_intertwining_equation(part)))
    end
    _, inverse_cup = double_inverse_antipode_transpose_certificate(
        registry=cross_registry)
    @test length(inverse_cup.steps) == 3
    @test replay_certificate(inverse_cup, cross_registry).valid
    _, inverse_product = inverse_antipode_anti_multiplicative_certificate(
        registry=cross_registry)
    @test length(inverse_product.steps) == 4
    @test replay_certificate(inverse_product, cross_registry).valid
end
