using Test, HopfDiagramAsCode

# Area3Relative is a standalone module and is imported read-only here.
if !isdefined(Main, :Area3Heisenberg)
    Core.eval(Main, :(const Area3Heisenberg = HopfDiagramAsCode.Area3Heisenberg))
end
include("../src/area3_relative.jl")
const HD = HopfDiagramAsCode
const HDR = Area3Relative

@testset "white/black Heisenberg coproduct" begin
    setup = heisenberg_doubling_registry(HDR)
    rules = setup.registry
    @test rules.rules[:doubling_white_balance].kind === :quotient_relation
    @test all(rules.rules[id].kind === :definition for id in
        (:DoublingWhiteLeft_definition, :DoublingWhiteRight_definition,
         :DoublingBlackLeft_definition, :DoublingBlackRight_definition))
    @test all(replay_certificate(rules.rules[id].certificate, rules).valid for id in
        (:doubling_white_right_identification,
         :doubling_white_left_identification))
    @test isempty(unproved_rules(rules))

    for proof in (HD.heisenberg_U_generator_coproduct_certificate!(rules, HDR),
                  HD.heisenberg_W_factorization_certificate!(rules, HDR))
        @test replay_certificate(proof, rules).valid
        @test isempty(proof.declared_assumptions)
        @test :heisenberg_pentagon ∉ certificate_foundation(proof, rules)
    end

    result = heisenberg_takeuchi_certificate!(HDR, setup)
    @test result.coproduct isa TakeuchiCoproduct
    @test result.coproduct.codomain === setup.takeuchi
    @test replay_certificate(result.certificate, rules).valid
    @test :relative_balancing in result.foundation
    @test :bijective_antipode in result.assumptions
    @test all(id -> rules.rules[id].kind !== :unproved, result.foundation)

    left, right = takeuchi_condition(setup.takeuchi,
        generator_diagram(:Delta_Hreg; registry=setup.wire.operators))
    @test diagram_isomorphic(result.certificate.initial, left)
    @test diagram_isomorphic(result.certificate.expected_final, right)

    doubled = HD.heisenberg_W_doubling_certificate!(HDR, setup)
    @test replay_certificate(doubled.raw, rules).valid
    @test replay_certificate(doubled.white, rules).valid
    @test isempty(doubled.assumptions)
    @test any(step.rule_id === :dual_delta_product for step in doubled.raw.steps)
    @test :transpose_Delta_A in doubled.foundation
    @test :heisenberg_pentagon ∉ doubled.foundation
    counit = HD.heisenberg_counit_definition!(HDR, setup)
    equations = HD.heisenberg_bialgebroid_equations(HDR, setup,
        result.coproduct; counit=counit)
    @test rules.rules[:doubling_counit_definition].kind === :definition
    @test all(diagram_boundary_objects(eq[1]) == diagram_boundary_objects(eq[2])
              for eq in values(equations))
    counital = HD.heisenberg_counit_certificates!(HDR, setup,
        result.coproduct)
    @test replay_certificate(counital.left, rules).valid
    @test replay_certificate(counital.right, rules).valid
    @test isempty(counital.left.declared_assumptions)
    @test :bijective_antipode in counital.right.declared_assumptions
    unital = HD.heisenberg_unit_coproduct_certificate!(HDR, setup,
        result.coproduct)
    @test replay_certificate(unital.certificate, rules).valid
    @test isempty(unital.certificate.declared_assumptions)
    multiplicative = HD.heisenberg_multiplicativity_certificate!(HDR,
        setup, result.coproduct)
    @test replay_certificate(multiplicative.certificate, rules).valid
    @test isempty(multiplicative.certificate.declared_assumptions)
    @test :heisenberg_pentagon ∉ multiplicative.foundation
    inner = HD.heisenberg_inner_coproduct_definitions!(HDR, setup)
    @test rules.rules[:doubling_W_inverse_definition].kind === :definition
    @test rules.rules[:doubling_inner_delta_definition].kind === :definition
    @test diagram_isomorphic(rules.rules[:doubling_inner_delta_definition].rhs,
                             inner.body)
    inverses = HD.heisenberg_W_inverse_certificates!(HDR, setup)
    @test all(replay_certificate(proof, rules).valid for proof in values(inverses))
    @test all(isempty(proof.declared_assumptions) for proof in values(inverses))
    algebra = HD.heisenberg_inner_algebra_certificate!(HDR, setup)
    @test replay_certificate(algebra.certificate, rules).valid
    @test isempty(algebra.certificate.declared_assumptions)
    @test :heisenberg_pentagon ∉ algebra.foundation
    inner_unit = HD.heisenberg_inner_unit_certificate!(HDR, setup)
    @test replay_certificate(inner_unit.certificate, rules).valid
    @test isempty(inner_unit.certificate.declared_assumptions)
    source_coproduct = HD.heisenberg_inner_source_certificate!(HDR, setup)
    @test replay_certificate(source_coproduct.certificate, rules).valid
    @test isempty(source_coproduct.certificate.declared_assumptions)
    inner_W = HD.heisenberg_inner_W_certificate!(HDR, setup)
    @test replay_certificate(inner_W.certificate, rules).valid
    @test :heisenberg_pentagon ∉ inner_W.foundation
    pentagon_from_inner = HD.heisenberg_pentagon_from_inner_certificate!(HDR,
        setup)
    @test replay_certificate(pentagon_from_inner.certificate, rules).valid
    compact = HD.heisenberg_compact_pentagon_certificate!(HDR, setup)
    @test replay_certificate(compact.certificate, rules).valid
    @test :doubling_inner_W_law ∉ compact.foundation
    inner_from_pentagon = HD.heisenberg_inner_from_pentagon_certificate!(HDR,
        setup)
    @test replay_certificate(inner_from_pentagon.certificate, rules).valid
    @test :doubling_inner_source_coproduct ∉
          inner_from_pentagon.foundation
    pentagon = HD.heisenberg_W_pentagon_certificate!(HDR, setup)
    @test replay_certificate(pentagon.certificate, rules).valid
    @test isempty(pentagon.certificate.declared_assumptions)
    for generator in (:source, :U)
        expansion = HD.heisenberg_inner_generator_expansion_certificate!(HDR,
            setup; generator=generator)
        @test replay_certificate(expansion.certificate, rules).valid
        @test :heisenberg_pentagon ∉ expansion.foundation
    end
    inner_U = HD.heisenberg_inner_U_certificate!(HDR, setup)
    @test replay_certificate(inner_U.certificate, rules).valid
    @test :heisenberg_pentagon ∉ inner_U.foundation
    @test isempty(unproved_rules(rules))
end
