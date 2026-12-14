"""White/black Area 3 coproduct obligations.

`relative` is the read-only Area3Relative module supplied by the caller. The
registry below stops before its coordinate quotient definitions: the typed
white balancing relation must be registered while Pi2 is still a fresh
coequalizer projection. No Area 3 source file is changed.
"""

function heisenberg_doubling_registry(relative)
    registry, _, _ = relative.A3.rule_registry()
    needs_inverse(name) = name in (:relative_gamma_R, :relative_target_L,
        :relative_antipode_H, :relative_antipode_H_inverse,
        :relative_target_Hreg, :relative_antipode_Hreg,
        :relative_balancing, :relative_balancing3_12,
        :relative_balancing3_23) ? (:bijective_antipode,) : ()
    for eq in relative.pack_equations()
        register_declared_equation!(registry, eq.name, eq.lhs.diagram,
            eq.rhs.diagram; role=:type_isomorphism)
    end
    for eq in relative.structure_definition_equations()
        register_declared_equation!(registry, eq.name, eq.lhs.diagram,
            eq.rhs.diagram; assumptions=needs_inverse(eq.name), role=:definition)
    end
    left, right = relative.balancing_representatives()
    for (name, projection, raw_left, raw_right) in (
            (:relative_balancing, :Pi2, left, right),
            (:relative_balancing3_12, :Pi3,
                tensor_diagrams(left, identity_diagram([:Hreg])),
                tensor_diagrams(right, identity_diagram([:Hreg]))),
            (:relative_balancing3_23, :Pi3,
                tensor_diagrams(identity_diagram([:Hreg]), left),
                tensor_diagrams(identity_diagram([:Hreg]), right)))
        register_quotient_relation!(registry, name, projection, raw_left,
            raw_right; assumptions=needs_inverse(name))
    end
    relative.cross_compatibility_certificates!(registry)
    relative.normal_product_associativity_certificate!(registry)
    relative.associative_Hreg_certificate!(registry)
    relative.target_antiproduct_certificate!(registry)

    operators = relative.relative_registry()
    wire = TotalAlgebraWire(:A, :Hreg, :Source_Hreg, :Target_Hreg,
        :Mu_Hreg, operators)
    white = register_bimodule_actions!(registry, wire, White;
        left=:DoublingWhiteLeft, right=:DoublingWhiteRight)
    black = register_bimodule_actions!(registry, wire, Black;
        left=:DoublingBlackLeft, right=:DoublingBlackRight)
    ambient = register_white_balanced_tensor!(registry, white,
        :Pi2, :Hreg2; relation=:doubling_white_balance)
    heisenberg_white_balance_identifications!(registry, white, relative)
    return (registry=registry, wire=wire,
            takeuchi=TakeuchiSubspace(ambient, black))
end

function _doubling_apply_first!(builder::ProofBuilder,
                                registry::ProofRuleRegistry,
                                id::Symbol, direction::Symbol=:forward)
    rule = registry.rules[id]
    pattern = direction === :forward ? rule.lhs : rule.rhs
    matches = find_matches(pattern, builder.current)
    isempty(matches) && error("no $(id)/$(direction) occurrence")
    apply_rule!(builder, registry, id, direction, first(matches))
end

"""Replay the identification of typed white actions with the old raw Pi2 pair."""
function heisenberg_white_balance_identifications!(registry::ProofRuleRegistry,
                                                    white::TypedBimodule{White},
                                                    relative)
    typed = white_balancing_representatives(white)
    old = relative.balancing_representatives()
    proofs = ProofCertificate[]
    for (id, initial, expected, definition) in (
            (:doubling_white_right_identification, typed[1], old[1],
             white.right.definition),
            (:doubling_white_left_identification, typed[2], old[2],
             white.left.definition))
        builder = ProofBuilder(id, initial, expected)
        _doubling_apply_first!(builder, registry, definition)
        proof = certificate(builder)
        replay = replay_certificate(proof, registry)
        replay.valid || error("$(id): $(replay.reason) $(replay.message)")
        register_derived_rule!(registry, id, initial, expected, proof)
        push!(proofs, proof)
    end
    return proofs
end

"""Kernel-replayed Delta_Hreg(j(u)) = j(u₍₁₎) ⊗ j(u₍₂₎)."""
function heisenberg_U_generator_coproduct_certificate!(registry::ProofRuleRegistry,
                                                        relative)
    j = relative.U_generator_Hreg()
    initial = compose_diagrams(j, relative.gen(:Delta_Hreg))
    expected = compose_diagrams(relative.gen(:Delta),
        tensor_diagrams(j, j))
    builder = ProofBuilder(:doubling_U_generator_coproduct,
        initial, expected)
    _doubling_apply_first!(builder, registry, :relative_coproduct_Hreg)
    _doubling_apply_first!(builder, registry, :relative_pack_unpack_Hreg)
    proof = certificate(builder)
    replay = replay_certificate(proof, registry)
    replay.valid || error("U generator coproduct: $(replay.reason) $(replay.message)")
    register_derived_rule!(registry, proof.theorem, initial, expected, proof)
    return proof
end

"""Kernel-replayed identification W_Hreg = (j ⊗ s)(canonical dual cup)."""
function heisenberg_W_factorization_certificate!(registry::ProofRuleRegistry,
                                                  relative)
    cup = relative.gen(:Coev_UA)
    j = relative.U_generator_Hreg()
    source = relative.gen(:Source_Hreg)
    initial = relative.gen(:W_Hreg)
    expected = compose_diagrams(cup, tensor_diagrams(j, source))
    builder = ProofBuilder(:doubling_W_factorization, initial, expected)
    _doubling_apply_first!(builder, registry, :relative_W_Hreg)
    right = ProofBuilder(:doubling_W_source_expansion, expected, expected)
    _doubling_apply_first!(right, registry, :relative_source_Hreg)
    _doubling_apply_first!(right, registry, :relative_source_L)
    relative._join_relative!(builder, right, registry)
    proof = certificate(builder)
    replay = replay_certificate(proof, registry)
    replay.valid || error("W factorization: $(replay.reason) $(replay.message)")
    register_derived_rule!(registry, proof.theorem, initial, expected, proof)
    return proof
end

function _doubling_specialized_unit_rule!(registry::ProofRuleRegistry,
                                          id::Symbol,
                                          initial::TensorDiagram,
                                          expected::TensorDiagram)
    builder = ProofBuilder(id, initial, expected;
        assumptions=[:bijective_antipode])
    unit = registry.rules[:relative_right_unit_Hreg]
    while !isempty(find_matches(unit.lhs, builder.current))
        _doubling_apply_first!(builder, registry, unit.id)
    end
    proof = certificate(builder)
    replay = replay_certificate(proof, registry)
    replay.valid || error("$(id) failed: $(replay.reason) $(replay.message)")
    register_derived_rule!(registry, id, initial, expected, proof)
    return proof
end

"""Specialize diagonal-action descent at two regular units.

The resulting equality is exactly the black Takeuchi predicate of Delta_Hreg
in the white-balanced Pi2 quotient. It uses the existing diagonal descent
certificate, two regular right-unit rules, and conservative action definitions.
"""
function heisenberg_takeuchi_certificate!(relative,
                                          setup=heisenberg_doubling_registry(relative))
    registry, wire, space = setup.registry, setup.wire, setup.takeuchi
    haskey(registry.rules, :relative_right_unit_Hreg) ||
        relative.regular_unit_certificates!(registry)
    haskey(registry.rules, :relative_diagonal_action_descent) ||
        relative.diagonal_action_descent_certificate!(registry)
    unit = compose_diagrams(
        tensor_diagrams(relative.gen(:Eta_A), relative.gen(:Eta)),
        relative.pack_Hreg())
    prefix = compose_diagrams(
        permutation_diagram([2, 1]; objects=[:A, :Hreg]),
        tensor_diagrams(identity_diagram([:Hreg]), unit,
            identity_diagram([:A]), unit))
    descent = relative.diagonal_action_descent_equation()
    specialized_left = compose_diagrams(prefix, descent.lhs.diagram)
    specialized_right = compose_diagrams(prefix, descent.rhs.diagram)
    lhs, rhs = takeuchi_condition(space,
        generator_diagram(:Delta_Hreg; registry=wire.operators))

    left_action = ProofBuilder(:doubling_left_action, lhs, lhs;
        assumptions=[:bijective_antipode])
    _doubling_apply_first!(left_action, registry,
        space.black.left.definition)
    right_action = ProofBuilder(:doubling_right_action, rhs, rhs;
        assumptions=[:bijective_antipode])
    _doubling_apply_first!(right_action, registry,
        space.black.right.definition)

    _doubling_specialized_unit_rule!(registry, :doubling_takeuchi_left_units,
        specialized_left, left_action.current)
    _doubling_specialized_unit_rule!(registry, :doubling_takeuchi_right_units,
        specialized_right, right_action.current)

    builder = ProofBuilder(:doubling_delta_takeuchi, lhs, rhs;
        assumptions=[:bijective_antipode])
    _doubling_apply_first!(builder, registry, space.black.left.definition)
    _doubling_apply_first!(builder, registry,
        :doubling_takeuchi_left_units, :reverse)
    apply_rule_to_target!(builder, registry,
        :relative_diagonal_action_descent, :forward, specialized_right)
    _doubling_apply_first!(builder, registry,
        :doubling_takeuchi_right_units)
    _doubling_apply_first!(builder, registry,
        space.black.right.definition, :reverse)
    proof = certificate(builder)
    replay = replay_certificate(proof, registry)
    replay.valid || error("Takeuchi: $(replay.reason) $(replay.message)")
    typed = certify_takeuchi_coproduct(registry, space, :Delta_Hreg, proof)
    return (coproduct=typed, certificate=proof,
            foundation=certificate_foundation(proof, registry),
            assumptions=proof.declared_assumptions)
end

"""Define ε_H(a♯u)=a ε_U(u) without introducing a counit axiom."""
function heisenberg_counit_definition!(relative,
                                       setup=heisenberg_doubling_registry(relative))
    operators, registry = setup.wire.operators, setup.registry
    name = :DoublingEpsilon_Hreg
    has_operator(operators, name) && throw(ArgumentError("operator $(name) already exists"))
    register!(operators, OperatorSpec(name, 1, 1;
        input_objects=[:Hreg], output_objects=[:A],
        leg_order_policy=:explicit_ports))
    counit = generator_diagram(name; registry=operators)
    body = compose_diagrams(relative.unpack_Hreg(),
        tensor_diagrams(identity_diagram([:A]), relative.gen(:Epsilon)))
    register_declared_equation!(registry, :doubling_counit_definition,
        counit, body; role=:definition)
    return counit
end

"""Targets for the black-Takeuchi Δ_H and its white-balanced equations.

These diagrams are obligations until replayed certificates are supplied.
The product on the black Takeuchi subspace is represented by componentwise
Hreg multiplication followed by the white Pi2 quotient projection.
"""
function heisenberg_bialgebroid_equations(relative, setup,
                                          coproduct::TakeuchiCoproduct;
                                          counit=generator_diagram(
                                              :DoublingEpsilon_Hreg;
                                              registry=setup.wire.operators))
    coproduct.codomain === setup.takeuchi || throw(ArgumentError(
        "multiplicativity requires this registry's black Takeuchi codomain"))
    coproduct.operator === :Delta_Hreg || throw(ArgumentError(
        "multiplicativity requires the certified Delta_Hreg operator"))
    mu = relative.gen(:Mu_Hreg)
    delta = relative.gen(:Delta_Hreg)
    pi = relative.gen(setup.takeuchi.ambient.projection)
    unit = _doubling_Hreg_unit(relative)
    ident = identity_diagram([:Hreg])
    white = setup.takeuchi.ambient.module_
    lhs_mul = compose_diagrams(mu, delta, pi)
    rhs_mul = compose_diagrams(tensor_diagrams(delta, delta),
        permutation_diagram([1, 3, 2, 4]; objects=fill(:Hreg, 4)),
        tensor_diagrams(mu, mu), pi)
    lhs_unit = compose_diagrams(unit, delta, pi)
    rhs_unit = compose_diagrams(tensor_diagrams(unit, unit), pi)
    lhs_left = compose_diagrams(delta,
        tensor_diagrams(counit, ident),
        generator_diagram(white.left.operator; registry=setup.wire.operators))
    lhs_right = compose_diagrams(delta,
        tensor_diagrams(ident, counit),
        generator_diagram(white.right.operator; registry=setup.wire.operators))
    return (multiplicative=(lhs_mul, rhs_mul),
            unital=(lhs_unit, rhs_unit),
            left_counital=(lhs_left, ident),
            right_counital=(lhs_right, ident))
end

"""Replay both white-action counit laws for the black-Takeuchi Δ_H."""
function heisenberg_counit_certificates!(relative, setup,
                                          coproduct::TakeuchiCoproduct)
    registry = setup.registry
    counit = haskey(registry.rules, :doubling_counit_definition) ?
        registry.rules[:doubling_counit_definition].lhs :
        heisenberg_counit_definition!(relative, setup)
    eqs = heisenberg_bialgebroid_equations(relative, setup, coproduct;
        counit=counit)

    left = ProofBuilder(:doubling_left_counital,
        eqs.left_counital...)
    for id in (:DoublingWhiteLeft_definition,
               :relative_coproduct_Hreg, :doubling_counit_definition,
               :relative_pack_unpack_Hreg, :left_counit,
               :relative_source_Hreg, :relative_source_L,
               :relative_multiply_Hreg, :relative_pack_unpack_Hreg,
               :heisenberg_cross_unit_U, :relative_pack_unpack_Hreg,
               :right_unit_A, :left_unit, :relative_unpack_pack_Hreg)
        _doubling_apply_first!(left, registry, id)
    end
    left_proof = certificate(left)
    replay = replay_certificate(left_proof, registry)
    replay.valid || error("left counit: $(replay.reason) $(replay.message)")
    register_derived_rule!(registry, left_proof.theorem,
        eqs.left_counital..., left_proof)

    haskey(registry.rules, :relative_gamma_unit) ||
        relative.antipode_U_generator_certificates!(registry)
    haskey(registry.rules, :relative_left_unit_Hreg) ||
        relative.regular_unit_certificates!(registry)
    eta = relative.gen(:Eta_A)
    target_unit_lhs = compose_diagrams(eta,
        relative.gen(:Target_Hreg))
    target_unit_rhs = _doubling_Hreg_unit(relative)
    target_unit = ProofBuilder(:doubling_target_unit,
        target_unit_lhs, target_unit_rhs;
        assumptions=[:bijective_antipode])
    for id in (:relative_target_Hreg, :relative_target_L,
               :relative_gamma_unit)
        _doubling_apply_first!(target_unit, registry, id)
    end
    target_unit_proof = certificate(target_unit)
    replay = replay_certificate(target_unit_proof, registry)
    replay.valid || error("target unit: $(replay.reason) $(replay.message)")
    register_derived_rule!(registry, target_unit_proof.theorem,
        target_unit_lhs, target_unit_rhs, target_unit_proof)

    right = ProofBuilder(:doubling_right_counital,
        eqs.right_counital...; assumptions=[:bijective_antipode])
    for id in (:DoublingWhiteRight_definition,
               :relative_coproduct_Hreg, :doubling_counit_definition,
               :relative_pack_unpack_Hreg, :right_counit,
               :doubling_target_unit, :relative_unpack_pack_Hreg,
               :relative_left_unit_Hreg)
        _doubling_apply_first!(right, registry, id)
    end
    right_proof = certificate(right)
    replay = replay_certificate(right_proof, registry)
    replay.valid || error("right counit: $(replay.reason) $(replay.message)")
    register_derived_rule!(registry, right_proof.theorem,
        eqs.right_counital..., right_proof)
    return (left=left_proof, right=right_proof,
            target_unit=target_unit_proof,
            left_foundation=certificate_foundation(left_proof, registry),
            right_foundation=certificate_foundation(right_proof, registry))
end

"""Replay Δ_H(1)=1⊗_A1 in the white quotient."""
function heisenberg_unit_coproduct_certificate!(relative, setup,
                                                 coproduct::TakeuchiCoproduct)
    registry = setup.registry
    eq = heisenberg_bialgebroid_equations(relative, setup, coproduct;
        counit=haskey(registry.rules, :doubling_counit_definition) ?
            registry.rules[:doubling_counit_definition].lhs :
            heisenberg_counit_definition!(relative, setup)).unital
    builder = ProofBuilder(:doubling_coproduct_unit, eq...)
    for id in (:relative_coproduct_Hreg,
               :relative_pack_unpack_Hreg, :delta_unit)
        _doubling_apply_first!(builder, registry, id)
    end
    proof = certificate(builder)
    replay = replay_certificate(proof, registry)
    replay.valid || error("coproduct unit: $(replay.reason) $(replay.message)")
    register_derived_rule!(registry, proof.theorem, eq..., proof)
    return (certificate=proof,
            foundation=certificate_foundation(proof, registry))
end

"""Replay multiplicativity of black-Takeuchi Δ_H in the white quotient."""
function heisenberg_multiplicativity_certificate!(relative, setup,
                                                  coproduct::TakeuchiCoproduct)
    registry = setup.registry
    eq = heisenberg_bialgebroid_equations(relative, setup, coproduct;
        counit=haskey(registry.rules, :doubling_counit_definition) ?
            registry.rules[:doubling_counit_definition].lhs :
            heisenberg_counit_definition!(relative, setup)).multiplicative
    left = ProofBuilder(:doubling_coproduct_multiplicative, eq...)
    right = ProofBuilder(:doubling_coproduct_product_reduction, eq[2], eq[2])
    for id in (:relative_multiply_Hreg, :relative_coproduct_Hreg,
               :relative_pack_unpack_Hreg, :delta_multiplicativity,
               :heisenberg_cross)
        _doubling_apply_first!(left, registry, id)
    end
    for id in (:relative_coproduct_Hreg, :relative_coproduct_Hreg,
               :relative_multiply_Hreg, :relative_multiply_Hreg,
               :relative_pack_unpack_Hreg, :relative_pack_unpack_Hreg,
               :relative_pack_unpack_Hreg, :relative_pack_unpack_Hreg,
               :heisenberg_cross_unit_U, :left_unit_A,
               :heisenberg_cross, :coassociativity)
        _doubling_apply_first!(right, registry, id)
    end
    relative._join_relative!(left, right, registry)
    proof = certificate(left)
    replay = replay_certificate(proof, registry)
    replay.valid || error("coproduct multiplicativity: $(replay.reason) $(replay.message)")
    register_derived_rule!(registry, proof.theorem, eq..., proof)
    return (certificate=proof,
            foundation=certificate_foundation(proof, registry))
end

_doubling_Hreg_unit(relative) = compose_diagrams(
    tensor_diagrams(relative.gen(:Eta_A), relative.gen(:Eta)),
    relative.pack_Hreg())

function _doubling_W_placement(relative, pair::Tuple{Int,Int})
    w = relative.gen(:W_Hreg)
    one = _doubling_Hreg_unit(relative)
    pair === (1, 3) && return compose_diagrams(
        tensor_diagrams(w, one),
        permutation_diagram([1, 3, 2]; objects=fill(:Hreg, 3)))
    pair === (2, 3) && return tensor_diagrams(one, w)
    pair === (1, 2) && return tensor_diagrams(w, one)
    throw(ArgumentError("W placement must be 12, 13, or 23"))
end

function _doubling_triple_product(relative)
    mu = relative.gen(:Mu_Hreg)
    compose_diagrams(
        permutation_diagram([1, 4, 2, 5, 3, 6];
            objects=fill(:Hreg, 6)),
        tensor_diagrams(mu, mu, mu))
end

function _doubling_W_word(relative, places)
    result = _doubling_W_placement(relative, first(places))
    for place in Iterators.drop(places, 1)
        result = compose_diagrams(tensor_diagrams(result,
            _doubling_W_placement(relative, place)),
            _doubling_triple_product(relative))
    end
    return result
end

"""Replay the packed A3 pentagon on three ordinary Hreg output legs."""
function heisenberg_W_pentagon_certificate!(relative, setup)
    registry = setup.registry
    haskey(registry.rules, :heisenberg_pentagon) ||
        relative.A3.pentagon_certificate!(registry)
    pack3 = tensor_diagrams(relative.pack_Hreg(),
        relative.pack_Hreg(), relative.pack_Hreg())
    left_word = compose_diagrams(
        relative.A3.W_word([(1, 2), (1, 3), (2, 3)]), pack3)
    right_word = compose_diagrams(
        relative.A3.W_word([(2, 3), (1, 2)]), pack3)
    right = ProofBuilder(:doubling_packed_W_pentagon,
        right_word, left_word)
    _doubling_apply_first!(right, registry, :heisenberg_pentagon)
    proof = certificate(right)
    replay = replay_certificate(proof, registry)
    replay.valid || error("Hreg W pentagon: $(replay.reason) $(replay.message)")
    register_derived_rule!(registry, proof.theorem,
        right_word, left_word, proof)
    return (certificate=proof,
            foundation=certificate_foundation(proof, registry))
end

"""Raw and white-projected forms of (Delta_H ⊗ id)(W) = W₁₃ W₂₃."""
function heisenberg_W_doubling_equations(relative)
    w = relative.gen(:W_Hreg)
    delta = relative.gen(:Delta_Hreg)
    raw_lhs = compose_diagrams(w,
        tensor_diagrams(delta, identity_diagram([:Hreg])))
    raw_rhs = compose_diagrams(
        tensor_diagrams(_doubling_W_placement(relative, (1, 3)),
                        _doubling_W_placement(relative, (2, 3))),
        _doubling_triple_product(relative))
    projected = tensor_diagrams(relative.gen(:Pi2),
        identity_diagram([:Hreg]))
    return (raw_lhs=raw_lhs, raw_rhs=raw_rhs,
            lhs=compose_diagrams(raw_lhs, projected),
            rhs=compose_diagrams(raw_rhs, projected))
end

"""Prove W doubling before white projection, then transport through Pi2.

The sole nonstructural coefficient rewrite is dual_delta_product. In
particular the Heisenberg pentagon is neither registered nor used here.
"""
function heisenberg_W_doubling_certificate!(relative,
                                            setup=heisenberg_doubling_registry(relative))
    registry = setup.registry
    haskey(registry.rules, :doubling_U_generator_coproduct) ||
        heisenberg_U_generator_coproduct_certificate!(registry, relative)
    haskey(registry.rules, :doubling_W_factorization) ||
        heisenberg_W_factorization_certificate!(registry, relative)
    haskey(registry.rules, :relative_right_unit_Hreg) ||
        relative.regular_unit_certificates!(registry)
    haskey(registry.rules, :relative_source_product_Hreg) ||
        relative.source_product_certificate!(registry)
    eq = heisenberg_W_doubling_equations(relative)
    left = ProofBuilder(:doubling_W_raw, eq.raw_lhs, eq.raw_rhs)
    _doubling_apply_first!(left, registry, :doubling_W_factorization)
    _doubling_apply_first!(left, registry, :doubling_U_generator_coproduct)
    _doubling_apply_first!(left, registry, :dual_delta_product)

    right = ProofBuilder(:doubling_W_rhs_reduction,
        eq.raw_rhs, eq.raw_rhs)
    for _ in 1:2
        _doubling_apply_first!(right, registry, :doubling_W_factorization)
    end
    _doubling_apply_first!(right, registry, :relative_right_unit_Hreg)
    _doubling_apply_first!(right, registry, :relative_left_unit_Hreg)
    _doubling_apply_first!(right, registry, :relative_source_product_Hreg)
    relative._join_relative!(left, right, registry)
    raw = certificate(left)
    replay = replay_certificate(raw, registry)
    replay.valid || error("raw W doubling: $(replay.reason) $(replay.message)")
    register_derived_rule!(registry, raw.theorem, eq.raw_lhs, eq.raw_rhs, raw)

    projected = ProofBuilder(:doubling_W_white_quotient, eq.lhs, eq.rhs)
    _doubling_apply_first!(projected, registry, raw.theorem)
    proof = certificate(projected)
    replay = replay_certificate(proof, registry)
    replay.valid || error("white W doubling: $(replay.reason) $(replay.message)")
    register_derived_rule!(registry, proof.theorem, eq.lhs, eq.rhs, proof)
    return (raw=raw, white=proof,
            foundation=certificate_foundation(proof, registry),
            assumptions=proof.declared_assumptions)
end

function _doubling_pairwise_three_product(relative)
    mu = relative.gen(:Mu_Hreg)
    compose_diagrams(
        permutation_diagram([1, 3, 5, 2, 4, 6]; objects=fill(:Hreg, 6)),
        tensor_diagrams(mu, identity_diagram([:Hreg]),
                        mu, identity_diagram([:Hreg])),
        tensor_diagrams(mu, mu))
end

function _doubling_pair_product(relative, left, right)
    mu = relative.gen(:Mu_Hreg)
    compose_diagrams(tensor_diagrams(left, right),
        permutation_diagram([1, 3, 2, 4]; objects=fill(:Hreg, 4)),
        tensor_diagrams(mu, mu))
end

"""Lift both replayed dual-basis inverse identities to ordinary Hreg⊗Hreg."""
function heisenberg_W_inverse_certificates!(relative, setup)
    registry = setup.registry
    haskey(registry.rules, :doubling_W_inverse_definition) ||
        heisenberg_inner_coproduct_definitions!(relative, setup)
    if !haskey(registry.rules, :W_inverse_left)
        _, area2 = area2_universal_certificates()
        relative.A3.inverse_certificates!(registry, area2)
    end
    w = relative.gen(:W_Hreg)
    inverse = generator_diagram(:DoublingWinv_Hreg;
        registry=setup.wire.operators)
    unit = tensor_diagrams(_doubling_Hreg_unit(relative),
                           _doubling_Hreg_unit(relative))
    proofs = Dict{Symbol,ProofCertificate}()
    for (name, lhs, old) in (
            (:doubling_W_inverse_left,
                _doubling_pair_product(relative, inverse, w), :W_inverse_left),
            (:doubling_W_inverse_right,
                _doubling_pair_product(relative, w, inverse), :W_inverse_right))
        builder = ProofBuilder(name, lhs, unit)
        for id in (:doubling_W_inverse_definition, :relative_W_Hreg,
                   :relative_multiply_Hreg, :relative_pack_unpack_Hreg)
            while !isempty(find_matches(registry.rules[id].lhs,
                                        builder.current))
                _doubling_apply_first!(builder, registry, id)
            end
        end
        _doubling_apply_first!(builder, registry, old)
        proof = certificate(builder)
        replay = replay_certificate(proof, registry)
        replay.valid || error("$(name): $(replay.reason) $(replay.message)")
        register_derived_rule!(registry, name, lhs, unit, proof)
        proofs[name] = proof
    end
    return proofs
end

function _doubling_apply_nth!(builder, registry, id, direction, index)
    rule = registry.rules[id]
    pattern = direction === :forward ? rule.lhs : rule.rhs
    matches = find_matches(pattern, builder.current)
    length(matches) >= index || error("no $(id)/$(direction) match $(index)")
    apply_rule!(builder, registry, id, direction, matches[index])
end

"""Conjugation by the replayed invertible W is an ordinary-tensor algebra map."""
function heisenberg_inner_algebra_certificate!(relative, setup)
    registry = setup.registry
    haskey(registry.rules, :doubling_W_inverse_left) ||
        heisenberg_W_inverse_certificates!(relative, setup)
    inner = generator_diagram(:DoublingInnerDelta_Hreg;
        registry=setup.wire.operators)
    mu = relative.gen(:Mu_Hreg)
    lhs = compose_diagrams(mu, inner)
    rhs = compose_diagrams(tensor_diagrams(inner, inner),
        permutation_diagram([1, 3, 2, 4]; objects=fill(:Hreg, 4)),
        tensor_diagrams(mu, mu))
    left = ProofBuilder(:doubling_inner_algebra_map, lhs, rhs)
    right = ProofBuilder(:doubling_inner_algebra_reduction, rhs, rhs)
    _doubling_apply_first!(left, registry, :doubling_inner_delta_definition)
    for _ in 1:2
        _doubling_apply_first!(right, registry,
            :doubling_inner_delta_definition)
    end
    for _ in 1:2
        _doubling_apply_first!(right, registry,
            :relative_right_unit_Hreg)
    end
    for (direction, index) in ((:forward, 2), (:forward, 2),
                                (:forward, 2), (:reverse, 1),
                                (:reverse, 3))
        _doubling_apply_nth!(right, registry, :associative_Hreg,
            direction, index)
    end
    _doubling_apply_first!(right, registry, :doubling_W_inverse_left)
    for _ in 1:2
        _doubling_apply_first!(right, registry,
            :relative_left_unit_Hreg)
    end
    _doubling_apply_first!(left, registry, :relative_right_unit_Hreg)
    for (direction, index) in ((:reverse, 1), (:forward, 2))
        _doubling_apply_nth!(left, registry, :associative_Hreg,
            direction, index)
    end
    relative._join_relative!(left, right, registry)
    proof = certificate(left)
    replay = replay_certificate(proof, registry)
    replay.valid || error("inner algebra map: $(replay.reason) $(replay.message)")
    register_derived_rule!(registry, proof.theorem, lhs, rhs, proof)
    return (certificate=proof,
            foundation=certificate_foundation(proof, registry))
end

"""Replay δ(1)=1⊗1; together with multiplication, δ is unital algebraic."""
function heisenberg_inner_unit_certificate!(relative, setup)
    registry = setup.registry
    haskey(registry.rules, :doubling_W_inverse_right) ||
        heisenberg_W_inverse_certificates!(relative, setup)
    unit = _doubling_Hreg_unit(relative)
    inner = generator_diagram(:DoublingInnerDelta_Hreg;
        registry=setup.wire.operators)
    lhs = compose_diagrams(unit, inner)
    rhs = tensor_diagrams(unit, unit)
    builder = ProofBuilder(:doubling_inner_unit, lhs, rhs)
    _doubling_apply_first!(builder, registry,
        :doubling_inner_delta_definition)
    for _ in 1:2
        _doubling_apply_first!(builder, registry,
            :relative_right_unit_Hreg)
    end
    _doubling_apply_first!(builder, registry,
        :doubling_W_inverse_right)
    proof = certificate(builder)
    replay = replay_certificate(proof, registry)
    replay.valid || error("inner unit: $(replay.reason) $(replay.message)")
    register_derived_rule!(registry, proof.theorem, lhs, rhs, proof)
    return (certificate=proof,
            foundation=certificate_foundation(proof, registry))
end

"""Register W⁻¹ and δ(y)=W(y⊗1)W⁻¹ as conservative definitions.

The target is an ordinary Hreg⊗Hreg pair. This definition asserts neither a
white-balanced codomain nor a black Takeuchi condition for δ.
"""
function heisenberg_inner_coproduct_definitions!(relative,
                                                 setup=heisenberg_doubling_registry(relative))
    registry, operators = setup.registry, setup.wire.operators
    for name in (:DoublingWinv_Hreg, :DoublingInnerDelta_Hreg)
        has_operator(operators, name) && throw(ArgumentError("operator $(name) already exists"))
    end
    register!(operators, OperatorSpec(:DoublingWinv_Hreg, 0, 2;
        input_objects=Symbol[], output_objects=[:Hreg, :Hreg],
        leg_order_policy=:explicit_ports))
    inverse = generator_diagram(:DoublingWinv_Hreg; registry=operators)
    inverse_body = compose_diagrams(relative.A3.W_inverse_candidate(),
        relative.pack_pair())
    register_declared_equation!(registry, :doubling_W_inverse_definition,
        inverse, inverse_body; role=:definition)

    register!(operators, OperatorSpec(:DoublingInnerDelta_Hreg, 1, 2;
        input_objects=[:Hreg], output_objects=[:Hreg, :Hreg],
        leg_order_policy=:explicit_ports))
    inner = generator_diagram(:DoublingInnerDelta_Hreg; registry=operators)
    body = compose_diagrams(
        tensor_diagrams(relative.gen(:W_Hreg), identity_diagram([:Hreg]),
                        _doubling_Hreg_unit(relative), inverse),
        _doubling_pairwise_three_product(relative))
    register_declared_equation!(registry, :doubling_inner_delta_definition,
        inner, body; role=:definition)
    return (operator=:DoublingInnerDelta_Hreg,
            inverse=:DoublingWinv_Hreg, body=body, inverse_body=inverse_body)
end

"""Lift the canonical antipodal dual cup to W⁻¹ on Hreg⊗Hreg."""
function heisenberg_W_inverse_factorization_certificate!(registry::ProofRuleRegistry,
                                                          relative)
    cup = relative.gen(:Coev_UA)
    antipodal_cup = compose_diagrams(cup,
        tensor_diagrams(relative.gen(:S), identity_diagram([:A])))
    source = relative.gen(:Source_Hreg)
    j = relative.U_generator_Hreg()
    initial = registry.rules[:doubling_W_inverse_definition].lhs
    expected = compose_diagrams(antipodal_cup,
        tensor_diagrams(j, source))
    builder = ProofBuilder(:doubling_W_inverse_factorization,
        initial, expected)
    _doubling_apply_first!(builder, registry, :doubling_W_inverse_definition)
    right = ProofBuilder(:doubling_W_inverse_source_expansion,
        expected, expected)
    _doubling_apply_first!(right, registry, :relative_source_Hreg)
    _doubling_apply_first!(right, registry, :relative_source_L)
    relative._join_relative!(builder, right, registry)
    proof = certificate(builder)
    replay = replay_certificate(proof, registry)
    replay.valid || error("W inverse factorization: $(replay.reason) $(replay.message)")
    register_derived_rule!(registry, proof.theorem, initial, expected, proof)
    return proof
end

"""Expand δ on s(A) or j(U) into the two explicit dual cups.

For j(u), the resulting ordinary-tensor formula is
Σᵢⱼ j(eᵢ) j(u) j(S(eⱼ)) ⊗ s(fⁱ) s(fʲ). The displayed diagram retains the
regular unit in its middle pair until a separate unit certificate removes it.
For s(a), the corresponding first factor is j(eᵢ) s(a) j(S(eⱼ)).
"""
function heisenberg_inner_generator_expansion_certificate!(relative, setup;
                                                            generator::Symbol)
    generator in (:source, :U) || throw(ArgumentError(
        "generator must be :source or :U"))
    registry, operators = setup.registry, setup.wire.operators
    haskey(registry.rules, :doubling_inner_delta_definition) ||
        heisenberg_inner_coproduct_definitions!(relative, setup)
    haskey(registry.rules, :doubling_W_factorization) ||
        heisenberg_W_factorization_certificate!(registry, relative)
    haskey(registry.rules, :doubling_W_inverse_factorization) ||
        heisenberg_W_inverse_factorization_certificate!(registry, relative)
    embed = generator === :source ? relative.gen(:Source_Hreg) :
        relative.U_generator_Hreg()
    inner = generator_diagram(:DoublingInnerDelta_Hreg; registry=operators)
    initial = compose_diagrams(embed, inner)
    expected = compose_diagrams(
        tensor_diagrams(registry.rules[:doubling_W_factorization].rhs,
            embed, _doubling_Hreg_unit(relative),
            registry.rules[:doubling_W_inverse_factorization].rhs),
        _doubling_pairwise_three_product(relative))
    id = generator === :source ? :doubling_inner_on_source_expanded :
        :doubling_inner_on_U_expanded
    builder = ProofBuilder(id, initial, expected)
    for rule in (:doubling_inner_delta_definition,
                 :doubling_W_factorization,
                 :doubling_W_inverse_factorization)
        _doubling_apply_first!(builder, registry, rule)
    end
    proof = certificate(builder)
    replay = replay_certificate(proof, registry)
    replay.valid || error("$(id): $(replay.reason) $(replay.message)")
    register_derived_rule!(registry, id, initial, expected, proof)
    return (certificate=proof,
            foundation=certificate_foundation(proof, registry),
            assumptions=proof.declared_assumptions)
end

"""Replay δ(j(u))=Σᵢⱼ j(eᵢ)j(u)j(S(eⱼ))⊗s(fⁱ)s(fʲ).

The target is the explicit two-cup diagram obtained after deleting the
regular unit. No claim that δ(j(u)) equals the bialgebroid Δ_H(j(u)) is made.
"""
function heisenberg_inner_U_certificate!(relative, setup)
    registry = setup.registry
    haskey(registry.rules, :doubling_inner_on_U_expanded) ||
        heisenberg_inner_generator_expansion_certificate!(relative,
            setup; generator=:U)
    expanded = registry.rules[:doubling_inner_on_U_expanded]
    builder = ProofBuilder(:doubling_inner_on_U_formula,
        expanded.lhs, expanded.rhs)
    _doubling_apply_first!(builder, registry,
        :doubling_inner_on_U_expanded)
    _doubling_apply_first!(builder, registry,
        :relative_right_unit_Hreg)
    builder.expected_final = clone_diagram(builder.current)
    proof = certificate(builder)
    replay = replay_certificate(proof, registry)
    replay.valid || error("inner U formula: $(replay.reason) $(replay.message)")
    register_derived_rule!(registry, proof.theorem,
        proof.initial, proof.expected_final, proof)
    return (certificate=proof, formula=proof.expected_final,
            foundation=certificate_foundation(proof, registry))
end

"""Replay δ(s(a))=(s⊗s)Δ_A(a) in the ordinary tensor product."""
function heisenberg_inner_source_certificate!(relative, setup)
    registry = setup.registry
    haskey(registry.rules, :doubling_inner_delta_definition) ||
        heisenberg_inner_coproduct_definitions!(relative, setup)
    haskey(registry.rules, :doubling_W_factorization) ||
        heisenberg_W_factorization_certificate!(registry, relative)
    haskey(registry.rules, :doubling_W_inverse_factorization) ||
        heisenberg_W_inverse_factorization_certificate!(registry, relative)
    source = relative.gen(:Source_Hreg)
    inner = generator_diagram(:DoublingInnerDelta_Hreg;
        registry=setup.wire.operators)
    lhs = compose_diagrams(source, inner)
    rhs = compose_diagrams(relative.gen(:Delta_A),
        tensor_diagrams(source, source))
    left = ProofBuilder(:doubling_inner_source_coproduct, lhs, rhs)
    right = ProofBuilder(:doubling_inner_source_reduction, rhs, rhs)
    _doubling_apply_first!(left, registry, :doubling_inner_delta_definition)
    _doubling_apply_first!(left, registry, :relative_right_unit_Hreg)
    for id in (:doubling_W_factorization,
               :doubling_W_inverse_factorization,
               :relative_source_Hreg, :relative_multiply_Hreg,
               :relative_pack_unpack_Hreg, :relative_source_L)
        while !isempty(find_matches(registry.rules[id].lhs, left.current))
            _doubling_apply_first!(left, registry, id)
        end
    end
    for id in (:heisenberg_cross_unit_U, :heisenberg_cross_unit_A,
               :left_unit_A, :right_unit_A, :left_unit, :right_unit)
        _doubling_apply_first!(left, registry, id)
    end
    for (id, direction) in (
            (:heisenberg_cross, :forward),
            (:dual_delta_product, :forward),
            (:snake_UA_A, :forward),
            (:dual_antipode, :forward),
            (:dual_product_delta, :reverse),
            (:associativity_A, :forward),
            (:right_antipode_A, :forward),
            (:right_unit_A, :forward),
            (:dual_counit_unit_U, :forward))
        _doubling_apply_first!(left, registry, id, direction)
    end
    for id in (:relative_source_Hreg, :relative_source_L)
        while !isempty(find_matches(registry.rules[id].lhs, right.current))
            _doubling_apply_first!(right, registry, id)
        end
    end
    relative._join_relative!(left, right, registry)
    proof = certificate(left)
    replay = replay_certificate(proof, registry)
    replay.valid || error("inner source: $(replay.reason) $(replay.message)")
    register_derived_rule!(registry, proof.theorem, lhs, rhs, proof)
    return (certificate=proof,
            foundation=certificate_foundation(proof, registry))
end

"""Replay (id⊗δ)W=W₁₂W₁₃ from δ on s(A) and the dual cup."""
function heisenberg_inner_W_certificate!(relative, setup)
    registry = setup.registry
    haskey(registry.rules, :doubling_inner_source_coproduct) ||
        heisenberg_inner_source_certificate!(relative, setup)
    haskey(registry.rules, :doubling_W_factorization) ||
        heisenberg_W_factorization_certificate!(registry, relative)
    w = relative.gen(:W_Hreg)
    inner = generator_diagram(:DoublingInnerDelta_Hreg;
        registry=setup.wire.operators)
    lhs = compose_diagrams(w,
        tensor_diagrams(identity_diagram([:Hreg]), inner))
    rhs = compose_diagrams(
        tensor_diagrams(_doubling_W_placement(relative, (1, 2)),
                        _doubling_W_placement(relative, (1, 3))),
        _doubling_triple_product(relative))
    left = ProofBuilder(:doubling_inner_W_law, lhs, rhs)
    right = ProofBuilder(:doubling_inner_W_rhs_reduction, rhs, rhs)
    for id in (:doubling_W_factorization,
               :doubling_inner_source_coproduct,
               :dual_product_delta)
        _doubling_apply_first!(left, registry, id)
    end
    for _ in 1:2
        _doubling_apply_first!(right, registry,
            :doubling_W_factorization)
    end
    for id in (:relative_left_unit_Hreg, :relative_right_unit_Hreg,
               :relative_multiply_Hreg, :relative_pack_unpack_Hreg,
               :relative_pack_unpack_Hreg,
               :heisenberg_cross_unit_U, :left_unit_A)
        _doubling_apply_first!(right, registry, id)
    end
    relative._join_relative!(left, right, registry)
    proof = certificate(left)
    replay = replay_certificate(proof, registry)
    replay.valid || error("inner W law: $(replay.reason) $(replay.message)")
    register_derived_rule!(registry, proof.theorem, lhs, rhs, proof)
    return (certificate=proof,
            foundation=certificate_foundation(proof, registry))
end

function _doubling_rehome(diagram::TensorDiagram, setup)
    result = clone_diagram(diagram)
    result.registry = deepcopy(setup.wire.operators)
    return result
end

"""Replay W₁₂W₁₃W₂₃=W₂₃W₁₂ from the inner W law."""
function heisenberg_pentagon_from_inner_certificate!(relative, setup)
    registry = setup.registry
    haskey(registry.rules, :doubling_inner_W_law) ||
        heisenberg_inner_W_certificate!(relative, setup)
    haskey(registry.rules, :doubling_W_inverse_left) ||
        heisenberg_W_inverse_certificates!(relative, setup)
    lhs = _doubling_rehome(_doubling_W_word(relative,
        [(1, 2), (1, 3), (2, 3)]), setup)
    rhs = _doubling_rehome(_doubling_W_word(relative,
        [(2, 3), (1, 2)]), setup)
    left = ProofBuilder(:doubling_pentagon_from_inner_W, lhs, rhs)
    right = ProofBuilder(:doubling_pentagon_rhs_reduction, rhs, rhs)
    for (id, direction) in ((:doubling_inner_W_law, :reverse),
                            (:doubling_inner_delta_definition, :forward))
        _doubling_apply_first!(left, registry, id, direction)
    end
    for _ in 1:2
        _doubling_apply_first!(left, registry,
            :relative_right_unit_Hreg)
    end
    for _ in 1:2
        _doubling_apply_nth!(left, registry, :associative_Hreg,
            :forward, 2)
    end
    _doubling_apply_first!(left, registry, :doubling_W_inverse_left)
    for _ in 1:2
        _doubling_apply_first!(left, registry,
            :relative_right_unit_Hreg)
    end
    for id in (:relative_left_unit_Hreg, :relative_right_unit_Hreg)
        _doubling_apply_first!(right, registry, id)
    end
    relative._join_relative!(left, right, registry)
    proof = certificate(left)
    replay = replay_certificate(proof, registry)
    replay.valid || error("pentagon from inner W: $(replay.reason) $(replay.message)")
    register_derived_rule!(registry, proof.theorem, lhs, rhs, proof)
    return (certificate=proof,
            foundation=certificate_foundation(proof, registry))
end

"""Independent reduced Hreg pentagon from the four dual-basis core rewrites."""
function heisenberg_compact_pentagon_certificate!(relative, setup)
    registry = setup.registry
    haskey(registry.rules, :heisenberg_cross_unit_U) ||
        relative.A3.cross_unit_certificates!(registry)
    haskey(registry.rules, :relative_left_unit_Hreg) ||
        relative.regular_unit_certificates!(registry)
    raw_left = _doubling_rehome(_doubling_W_word(relative,
        [(1, 2), (1, 3), (2, 3)]), setup)
    raw_right = _doubling_rehome(_doubling_W_word(relative,
        [(2, 3), (1, 2)]), setup)
    left_reduction = ProofBuilder(:doubling_compact_left_reduction,
        raw_left, raw_left)
    right_reduction = ProofBuilder(:doubling_compact_right_reduction,
        raw_right, raw_right)
    for builder in (left_reduction, right_reduction)
        for id in (:relative_left_unit_Hreg, :relative_right_unit_Hreg)
            while !isempty(find_matches(registry.rules[id].lhs,
                                        builder.current))
                _doubling_apply_first!(builder, registry, id)
            end
        end
    end
    lhs = right_reduction.current
    rhs = left_reduction.current
    builder = ProofBuilder(:doubling_compact_pentagon, lhs, rhs)
    target = ProofBuilder(:doubling_compact_pentagon_left_reduction,
        rhs, rhs)
    for side in (builder, target)
        for id in (:relative_W_Hreg, :relative_multiply_Hreg,
                   :relative_pack_unpack_Hreg)
            while !isempty(find_matches(registry.rules[id].lhs,
                                        side.current))
                _doubling_apply_first!(side, registry, id)
            end
        end
        for _ in 1:50
            ids = (:heisenberg_cross_unit_U, :heisenberg_cross_unit_A,
                   :left_unit, :right_unit, :left_unit_A, :right_unit_A)
            index = findfirst(id -> !isempty(find_matches(
                registry.rules[id].lhs, side.current)), ids)
            index === nothing && break
            _doubling_apply_first!(side, registry, ids[index])
        end
    end
    for id in (:heisenberg_cross, :dual_product_delta,
               :dual_delta_product, :snake_UA_U)
        _doubling_apply_first!(builder, registry, id)
    end
    relative._join_relative!(builder, target, registry)
    proof = certificate(builder)
    replay = replay_certificate(proof, registry)
    replay.valid || error("compact pentagon: $(replay.reason) $(replay.message)")
    register_derived_rule!(registry, proof.theorem, lhs, rhs, proof)
    return (certificate=proof,
            foundation=certificate_foundation(proof, registry))
end

"""Replay the inner W law in the opposite direction via the pentagon."""
function heisenberg_inner_from_pentagon_certificate!(relative, setup)
    registry = setup.registry
    haskey(registry.rules, :doubling_inner_W_law) ||
        heisenberg_inner_W_certificate!(relative, setup)
    haskey(registry.rules, :doubling_compact_pentagon) ||
        heisenberg_compact_pentagon_certificate!(relative, setup)
    original = registry.rules[:doubling_inner_W_law]
    lhs, rhs = original.lhs, original.rhs
    left = ProofBuilder(:doubling_inner_from_pentagon, lhs, rhs)
    right = ProofBuilder(:doubling_inner_pentagon_rhs_reduction, rhs, rhs)
    for id in (:doubling_inner_delta_definition,
               :relative_right_unit_Hreg, :doubling_compact_pentagon)
        _doubling_apply_first!(left, registry, id)
    end
    for _ in 1:2
        _doubling_apply_nth!(left, registry, :associative_Hreg,
            :forward, 1)
    end
    _doubling_apply_first!(left, registry, :doubling_W_inverse_right)
    for _ in 1:2
        _doubling_apply_first!(left, registry,
            :relative_right_unit_Hreg)
    end
    for id in (:relative_left_unit_Hreg, :relative_right_unit_Hreg)
        _doubling_apply_first!(right, registry, id)
    end
    relative._join_relative!(left, right, registry)
    proof = certificate(left)
    replay = replay_certificate(proof, registry)
    replay.valid || error("inner W from pentagon: $(replay.reason) $(replay.message)")
    register_derived_rule!(registry, proof.theorem, lhs, rhs, proof)
    return (certificate=proof,
            foundation=certificate_foundation(proof, registry))
end

#= Corrected two-sided strand-doubling conjecture (not a registered rule).

At a positive up/up W vertex, the right incoming component carries W₁=j(U)
and its parallel daughter strands receive the two white-balanced outputs of
Δ_H: Hreg -> B_A×B ⊂ B⊗_A B; the black actions define Takeuchi, while the
white actions define ⊗_A. The left incoming component carries W₂=s(A) and
its daughters receive δ(W₂) in the ordinary Hreg⊗Hreg, with
δ(y)=W(y⊗1)W⁻¹. At a negative up/up W⁻¹ vertex, the right component
carries W⁻¹₁=j(S(eᵢ)) and the left carries W⁻¹₂=s(fⁱ). Their ordered
daughter words are W⁻¹₂₃W⁻¹₁₃ for the Δ_H side and W⁻¹₁₃W⁻¹₁₂ for
the δ side, respectively, by reversing the product order of the positive
words. These inverse local identities remain conjectural here.
For a diagram D with one specified oriented component c doubled, apply the
appropriate local map at every visit of c to a vertex, preserving the two
daughter orders. The conjectured equality J_W(D^(2))=D_c(J_W(D)) means
this portwise evaluation, not a uniform componentwise Δ_H.

At each turn, reverse the local port order and transport the relevant map
through the total antipode S_H. Conjecturally the transported maps are
(S_H⊗S_H) τ Δ_H S_H⁻¹ and (S_H⊗S_H) τ δ S_H⁻¹, respectively; the first
has the opposite/right bialgebroid codomain, with s and t exchanged and
the white and black action roles exchanged. This includes a cup/cap
coherence obligation and assumes S_H invertible. No turn compatibility is
registered here.

Refutation of the proposed uniform strand-doubling identity:

At a positive up/up vertex the incoming left component receives W₂=s(A),
while the incoming right receives W₁=j(U). Cabling the W₂ component creates
W₁₂W₁₃; applying the left-bialgebroid Δ_H to its original bead instead gives
(id⊗Δ_H)(W), with Δ_H(s(a))=s(a)⊗_A1 in the white-balanced quotient.

Already for U=k[C₂], A=k^{C₂}, the formula for γ_R gives t=s. Write the two
group elements as e,g and their dual functions as δ_e,δ_g. White balancing
therefore gives Π₂(s(δ_h)⊗s(δ_k))=δ_{h,k}Π₂(s(δ_h)⊗1). Hence the cabled
vertex projects to Σ_h j(h²)⊗Π₂(s(δ_h)⊗1)=1⊗Π₂(1⊗1), while applying Δ_H
to the W₂ bead gives Σ_h j(h)⊗Π₂(s(δ_h)⊗1). Their j(g) coefficients differ.
The discrepancy occurs before any turn. This finite algebra is used solely
as a countermodel to derivability of the uniform claim, not to certify any
of the positive identities above.
=#
