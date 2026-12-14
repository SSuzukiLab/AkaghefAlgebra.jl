using Test, HopfDiagramAsCode

const BM = HopfDiagramAsCode

function bimodule_fixture()
    ops = OperatorRegistry()
    for (name, inputs, outputs) in (
            (:s, [:A], [:B]), (:t, [:A], [:B]),
            (:m, [:B, :B], [:B]), (:DeltaB, [:B], [:B, :B]),
            (:PiB, [:B, :B], [:Q]))
        register!(ops, OperatorSpec(name, length(inputs), length(outputs);
            input_objects=inputs, output_objects=outputs,
            leg_order_policy=:explicit_ports))
    end
    rules = ProofRuleRegistry(providers=AbstractHopfAlgProvider[])
    wire = TotalAlgebraWire(:A, :B, :s, :t, :m, ops)
    return rules, wire
end

g(w, op) = generator_diagram(op; registry=w.operators)
id(object) = identity_diagram([object])
comp(ds...) = compose_diagrams(ds...)
tensor(ds...) = tensor_diagrams(ds...)

@testset "Takeuchi codomain requires a replayed predicate" begin
    # A syntactic fixture with a left projection product. It tests the
    # certificate gate only; no bialgebroid algebra law is asserted.
    rules, original_wire = bimodule_fixture()
    ops = original_wire.operators
    register!(ops, OperatorSpec(:DropB, 1, 0;
        input_objects=[:B], output_objects=Symbol[],
        leg_order_policy=:explicit_ports))
    wire = TotalAlgebraWire(:A, :B, :s, :s, :m, ops)
    register_declared_equation!(rules, :m_projection, g(wire, :m),
        tensor(id(:B), g(wire, :DropB)); role=:definition)
    white = register_bimodule_actions!(rules, wire, White;
        left=:WL2, right=:WR2)
    black = register_bimodule_actions!(rules, wire, Black;
        left=:BL2, right=:BR2)
    quotient = register_white_balanced_tensor!(rules, white, :PiB, :Q)
    space = TakeuchiSubspace(quotient, black)
    lhs, rhs = takeuchi_condition(space, g(wire, :DeltaB))

    # Expand the right side to identify the common normal form.
    rb = ProofBuilder(:right_normal, rhs, rhs)
    apply_rule!(rb, rules, :BR2_definition, :forward,
        only(find_matches(rules.rules[:BR2_definition].lhs, rb.current)))
    right_after_action = rb.current
    apply_rule!(rb, rules, :m_projection, :forward,
        only(find_matches(rules.rules[:m_projection].lhs, rb.current)))

    builder = ProofBuilder(:takeuchi_projection_fixture, lhs, rhs)
    apply_rule!(builder, rules, :BL2_definition, :forward,
        only(find_matches(rules.rules[:BL2_definition].lhs, builder.current)))
    apply_rule!(builder, rules, :m_projection, :forward,
        only(find_matches(rules.rules[:m_projection].lhs, builder.current)))
    @test diagram_isomorphic(builder.current, rb.current)
    apply_rule_to_target!(builder, rules, :m_projection, :reverse,
        right_after_action)
    apply_rule_to_target!(builder, rules, :BR2_definition, :reverse, rhs)
    proof = certificate(builder)
    @test replay_certificate(proof, rules).valid
    typed = certify_takeuchi_coproduct(rules, space, :DeltaB, proof)
    @test typed isa TakeuchiCoproduct
    @test typed.codomain === space
    @test isempty(unproved_rules(rules))
end

@testset "typed white and black bimodules" begin
    rules, wire = bimodule_fixture()
    # The 2026-09-28 error: (b,r) ↦ b t(r) substituted for t(r)b.
    black_for_white = comp(tensor(id(:B), g(wire, :t)), g(wire, :m))
    error = try
        register_bimodule_actions!(rules, wire, White;
            left=:WL, right=:WR, right_body=black_for_white)
        nothing
    catch e
        e
    end
    @test error isa RuleRegistrationError
    @test error.reason === :bimodule_colour_mismatch
    @test isempty(rules.rules)
    @test !has_operator(wire.operators, :WR)

    white = register_bimodule_actions!(rules, wire, White;
        left=:WL, right=:WR)
    black = register_bimodule_actions!(rules, wire, Black;
        left=:BL, right=:BR)
    @test white isa TypedBimodule{White}
    @test black isa TypedBimodule{Black}
    @test all(rules.rules[id].kind === :definition for id in
        (:WL_definition, :WR_definition, :BL_definition, :BR_definition))
    @test isempty(unproved_rules(rules))
    @test diagram_isomorphic(rules.rules[:WR_definition].rhs,
        comp(tensor(id(:B), g(wire, :t)),
             permutation_diagram([2, 1]; objects=[:B, :B]), g(wire, :m)))
    @test diagram_isomorphic(rules.rules[:BL_definition].rhs,
        comp(tensor(g(wire, :t), id(:B)),
             permutation_diagram([2, 1]; objects=[:B, :B]), g(wire, :m)))

    wrong_lhs = comp(permutation_diagram([2, 1, 3];
                     objects=[:B, :A, :B]),
                     tensor(g(wire, :BL), id(:B)))
    white_lhs, white_rhs = white_balancing_representatives(white)
    @test diagram_boundary_objects(white_lhs) ==
        ([:B, :A, :B], [:B, :B])
    @test_throws MethodError white_balancing_representatives(black)
    @test_throws RuleRegistrationError check_white_balancing(
        rules, white, wrong_lhs, white_rhs)
    @test_throws RuleRegistrationError register_white_balanced_tensor!(
        rules, white, :PiB, :Q; raw_lhs=wrong_lhs)
    @test !haskey(rules.rules, :PiB_white_balance)
    quotient = register_white_balanced_tensor!(rules, white, :PiB, :Q)
    @test quotient isa WhiteBalancedTensor
    @test rules.rules[quotient.relation].kind === :quotient_relation
    @test diagram_isomorphic(rules.rules[quotient.relation].certificate.raw_lhs,
        white_lhs)
    @test diagram_isomorphic(rules.rules[quotient.relation].certificate.raw_rhs,
        white_rhs)
    @test_throws MethodError register_white_balanced_tensor!(
        rules, black, :PiB, :Q)

    space = TakeuchiSubspace(quotient, black)
    @test_throws MethodError TakeuchiSubspace(quotient, white)
    lhs, rhs = takeuchi_condition(space, g(wire, :DeltaB))
    @test diagram_boundary_objects(lhs) == ([:A, :B], [:Q])
    @test diagram_boundary_objects(rhs) == ([:A, :B], [:Q])
    @test !diagram_isomorphic(lhs, rhs)
    forged = ProofCertificate(:forged_takeuchi, lhs, rhs, (), ProofStep[])
    @test !replay_certificate(forged, rules).valid
    @test_throws RuleRegistrationError certify_takeuchi_coproduct(
        rules, space, :DeltaB, forged)
    wrong_predicate = comp(tensor(id(:A), g(wire, :DeltaB)),
        tensor(g(wire, :WL), id(:B)), g(wire, :PiB))
    wrong_error = try
        certify_takeuchi_coproduct(rules, space, :DeltaB, forged;
            predicate_lhs=wrong_predicate)
        nothing
    catch e
        e
    end
    @test wrong_error isa RuleRegistrationError
    @test wrong_error.reason === :bimodule_colour_mismatch

    # Even if a caller mutates a stored definition after registration, the
    # ambient and codomain check revalidates its defining formula.
    original = rules.rules[:BR_definition]
    rules.rules[:BR_definition] = BM.ProofRule(original.id, original.lhs,
        rules.rules[:WR_definition].rhs, original.kind,
        original.required_assumptions, original.fingerprint, original.certificate)
    @test_throws RuleRegistrationError certify_takeuchi_coproduct(
        rules, space, :DeltaB, forged)
end
