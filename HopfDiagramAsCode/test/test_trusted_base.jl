using HopfDiagramAsCode, Test, JSON3, SHA
const H = HopfDiagramAsCode
const Area3Heisenberg = H.Area3Heisenberg
include("../src/area3_relative.jl")
include("../src/area3_closure.jl")
include("../src/area3_beads.jl")

# Asserted identities that are neither primitive nor conservative. Paying one
# off (deriving it under the same id) must shrink these lists; adding one must
# be a visible edit here.
# The A = U* side is derived from U, the duality snakes and transpose
# definitions; the Area3 quotient coordinates are quotient definitions with
# replayed well-definedness.
const AREA2_A_SIDE_DEBT = Set{Symbol}()
const AREA2_BEAD_DEBT = Set{Symbol}()
# The only additional primitives make V a D-module and Vstar its left dual.
# Both right snakes are derived from the conservative pivotal cup/cap.
const AREA2_ISOTOPY_DEBT = Set{Symbol}()
const AREA2_ISOTOPY_PRIMITIVE = Set([:module_V_unit, :module_V_associativity,
    :left_dual_triangle_V, :left_dual_triangle_Vstar])
const AREA3_DEBT = Set{Symbol}()
const AREA3_CLOSURE_PRIMITIVE = Set([:right_integral_U,
    :frobenius_copairing_left, :frobenius_copairing_right])

const PRIMITIVE = Set([:associativity, :left_unit, :right_unit, :coassociativity,
    :left_counit, :right_counit, :delta_multiplicativity, :left_antipode,
    :right_antipode, :delta_unit, :epsilon_multiplicativity, :epsilon_unit,
    :snake_UA_U, :snake_UA_A, :inverse_antipode_U_right, :inverse_antipode_U_left])

primitive_ids(registry) = Set(r.id for r in H.trusted_base(registry)
                              if r.kind in (:base, :axiom))

@testset "trusted base: primitive axioms and pinned debt" begin
    area2 = H.area2_dual_basis_registry()
    @test primitive_ids(area2) == PRIMITIVE
    @test Set(H.unproved_rules(area2)) == AREA2_A_SIDE_DEBT

    bead2 = H.area2_bead_registry()
    @test primitive_ids(bead2) == PRIMITIVE
    @test Set(H.unproved_rules(bead2)) == union(AREA2_A_SIDE_DEBT, AREA2_BEAD_DEBT)

    isotopy = first(H.area2_isotopy_certificates())
    @test Set(H.unproved_rules(isotopy)) == AREA2_ISOTOPY_DEBT
    @test primitive_ids(isotopy) == union(PRIMITIVE, AREA2_ISOTOPY_PRIMITIVE)

    area3, _, _ = Area3Beads.rule_registry()
    @test primitive_ids(area3) == PRIMITIVE
    @test Set(H.unproved_rules(area3)) == union(AREA2_A_SIDE_DEBT, AREA3_DEBT)
    @test Set(r.id for r in H.trusted_base(area3) if r.kind === :quotient_relation) ==
          Set([:relative_balancing, :relative_balancing3_12, :relative_balancing3_23])
    @test Set(r.id for r in H.trusted_base(area3) if r.kind === :assumption) ==
          Set([:involutory_U, :nakayama_trivial])
    @test Set(r.id for r in H.trusted_base(area3) if r.kind === :quotient_definition) ==
          Set([:relative_coordinate2, :relative_coordinate3])

    # The pentagon core now rests on primitive axioms and definitions only.
    foundation = H.certificate_foundation(area3.rules[:bead_pentagon_core].certificate, area3)
    @test isempty(filter(id -> area3.rules[id].kind === :unproved, foundation))
    @test all(id -> area3.rules[id].kind in (:base, :axiom, :definition,
        :type_isomorphism, :quotient_relation, :quotient_definition, :assumption),
        foundation)

    # KA3b: choosing an integral and its inverse Frobenius pairing adds
    # exactly these three primitives; adjoints and Nakayama are consequences.
    closure = deepcopy(area3)
    Area3Closure.register_frobenius_primitives!(closure)
    @test primitive_ids(closure) == union(PRIMITIVE, AREA3_CLOSURE_PRIMITIVE)
    @test Set(H.unproved_rules(closure)) == union(AREA2_A_SIDE_DEBT, AREA3_DEBT)
    @test all(id -> closure.rules[id].kind === :axiom, AREA3_CLOSURE_PRIMITIVE)
    @test all(id -> isempty(closure.rules[id].required_assumptions), AREA3_CLOSURE_PRIMITIVE)
    @test all(id -> occursin("Larson-Sweedler", closure.rules[id].lhs.metadata["source"]) &&
        occursin("10.2.2", closure.rules[id].lhs.metadata["source"]), AREA3_CLOSURE_PRIMITIVE)
    @test Set(r.id for r in H.trusted_base(closure) if r.kind === :assumption) ==
          Set([:involutory_U, :nakayama_trivial])
    # KA4 admits only conservative definitions and one checked Pi2 definition.
    Area3Closure.relative_duality_certificates!(Area3Beads,closure)
    @test primitive_ids(closure) == union(PRIMITIVE, AREA3_CLOSURE_PRIMITIVE)
    @test isempty(H.unproved_rules(closure))
    @test Set(r.id for r in H.trusted_base(closure) if r.kind === :quotient_relation) ==
          Set([:relative_balancing, :relative_balancing3_12, :relative_balancing3_23])
    @test Set(r.id for r in H.trusted_base(closure) if r.kind === :quotient_definition) ==
          Set([:relative_coordinate2, :relative_coordinate3, :closure_Hreg_evaluation])
    @test Set(r.id for r in H.trusted_base(closure) if r.kind === :assumption) ==
          Set([:involutory_U, :nakayama_trivial])
end

@testset "trusted base: kind checks reject dishonest registrations" begin
    registry = ProofRuleRegistry(providers=AbstractHopfAlgProvider[])
    register_hopf_axioms!(registry)
    ops = H.standard_hopf_registry()
    m = H.generator_diagram(:M; registry=ops)
    s = H.generator_diagram(:S; registry=ops)
    idu = H.identity_diagram([:U])

    # M already occurs in the Hopf axioms: calling it a definition is refused.
    fake = H.ProofRule(:fake_def, m, H.compose_diagrams(H.permutation_diagram([2, 1];
            objects=[:U, :U]), m), :definition, (),
        H._rule_fingerprint(:fake_def, m, m, :definition, ()), nothing)
    @test_throws H.RuleRegistrationError H._insert_checked_rule!(registry, fake;
        reject_numeric_failure=false)
    @test H.definition_violation(registry, m, m) !== nothing

    # :auto files the same assertion as debt instead of trusting it.
    H.register_declared_equation!(registry, :commutative_M, m,
        H.compose_diagrams(H.permutation_diagram([2, 1]; objects=[:U, :U]), m))
    @test registry.rules[:commutative_M].kind === :unproved
    @test :commutative_M in H.unproved_rules(registry)

    # A derived rule must carry a certificate; an unknown kind is refused.
    bare = H.ProofRule(:bare_derived, s, s, :derived, (),
        H._rule_fingerprint(:bare_derived, s, s, :derived, ()), nothing)
    @test_throws H.RuleRegistrationError H._insert_checked_rule!(registry, bare)
    odd = H.ProofRule(:odd, s, s, :lemma, (),
        H._rule_fingerprint(:odd, s, s, :lemma, ()), nothing)
    @test_throws H.RuleRegistrationError H._insert_checked_rule!(registry, odd)

    # A theorem proved with the debt rule reports it as its foundation.
    lhs = m
    rhs = H.compose_diagrams(H.permutation_diagram([2, 1]; objects=[:U, :U]), m)
    builder = ProofBuilder(:uses_debt, lhs, rhs)
    H.apply_rule_to_target!(builder, registry, :commutative_M, :forward, rhs)
    proof = certificate(builder)
    @test replay_certificate(proof, registry).valid
    @test H.certificate_foundation(proof, registry) == Set([:commutative_M])
end
