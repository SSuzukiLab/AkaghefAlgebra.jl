module Area3Kashaev

import HopfDiagramAsCode
const H = HopfDiagramAsCode
const A3 = Main.Area3Heisenberg

"""Kashaev's two factors use coordinate orders H=(A,U), Htilde=(U,A).

The U and A wires remain the same underlying vector spaces in both factors;
their factor positions and the two separate normal-product maps distinguish
the algebra structures. No new quotient or tensor object is asserted.
"""
function algebra_registry()
    registry = A3.algebra_registry()
    H.register!(registry, H.OperatorSpec(:Cross_T_AU, 2, 2;
        input_objects=[:A, :U], output_objects=[:U, :A],
        latex_label="\\widetilde\\chi", component_symbol="\\widetilde\\chi",
        leg_order_policy=:explicit_ports))
    return registry
end

gen(op::Symbol) = H.generator_diagram(op; registry=algebra_registry())
ident(objects::Symbol...) = H.identity_diagram(collect(objects))
perm(p, objects) = H.permutation_diagram(p; objects=objects)

"""Kas96 (3.1): f u = u₁ ⟨f₁,u₂⟩ f₂, in tilde normal order U,A.

The labels are Δ_A(f)=(f₁,f₂) and Δ_U(u)=(u₁,u₂).  The ordinary
dual products M_A and M_U are inherited; only this mixed straightening
is a new definition-kind rule of the declared tilde algebra.
"""
function tilde_cross_equation()
    expanded = H.tensor_diagrams(gen(:Delta_A), gen(:Delta))
    arranged = perm([1, 4, 3, 2], [:A, :A, :U, :U])
    rhs = H.compose_diagrams(expanded, arranged,
        H.tensor_diagrams(gen(:Eval_AU), ident(:U), ident(:A)))
    H.DiagramEquation(:kashaev_tilde_cross,
        H.document(gen(:Cross_T_AU)), H.document(rhs);
        category=:heisenberg_tilde_definition, formula="",
        source="Kas96 (3.1), ^kasnd-blk-0029")
end

"""Htilde multiplication on ordered U,A coordinates."""
function tilde_normal_product()
    H.compose_diagrams(
        H.tensor_diagrams(ident(:U), gen(:Cross_T_AU), ident(:A)),
        H.tensor_diagrams(gen(:M), gen(:M_A));
        id=:kashaev_tilde_normal_product)
end

"""Coefficient array for (3.1), used only to detect a bad registration."""
function tilde_cross_tensor(provider)
    d = H.basis_dimension(provider)
    du = H.structure_tensor(provider, :Delta).data
    mu = H.structure_tensor(provider, :M).data
    T = eltype(mu)
    result = zeros(T, d, d, d, d)
    for f in 1:d, u in 1:d, s in 1:d, g in 1:d, r in 1:d
        result[f, u, s, r] += du[u, s, g] * mu[g, r, f]
    end
    result
end

function tilde_registration_checks(; equation=tilde_cross_equation())
    providers = (H.cyclic_group_algebra_provider(2),
                 H.sweedler_h4_provider(), H.symmetric_group_algebra_provider())
    [(provider=H.basis_id(p),
      holds=tilde_cross_tensor(p) ==
            H._typed_numeric_value(equation.rhs.diagram, p)) for p in providers]
end

function rule_registry()
    registry, reused, heisenberg_checks = A3.rule_registry()
    eq = tilde_cross_equation()
    checks = tilde_registration_checks(equation=eq)
    all(c -> c.holds, checks) || error("tilded cross registration diagnostic failed")
    H._register_definition_equation!(registry, eq; assumptions=())
    return registry, reused, heisenberg_checks, checks
end

function _apply_first!(builder, registry, id::Symbol; direction=:forward)
    rule = registry.rules[id]
    pattern = direction === :forward ? rule.lhs : rule.rhs
    matches = H.find_matches(pattern, builder.current)
    isempty(matches) && error("no $id/$direction occurrence")
    H.apply_rule!(builder, registry, id, direction, first(matches))
end

"""Prove both unit reductions of the new mixed straightening map."""
function tilde_cross_unit_certificates!(registry)
    proofs = Dict{Symbol,H.ProofCertificate}()
    for side in (:U, :A)
        initial = side === :U ?
            H.compose_diagrams(H.tensor_diagrams(gen(:Eta_A), ident(:U)),
                               gen(:Cross_T_AU)) :
            H.compose_diagrams(H.tensor_diagrams(ident(:A), gen(:Eta)),
                               gen(:Cross_T_AU))
        final = side === :U ? H.tensor_diagrams(ident(:U), gen(:Eta_A)) :
                              H.tensor_diagrams(gen(:Eta), ident(:A))
        name = Symbol(:kashaev_tilde_cross_unit_, side)
        builder = H.ProofBuilder(name, initial, final)
        _apply_first!(builder, registry, :kashaev_tilde_cross)
        if side === :U
            _apply_first!(builder, registry, :delta_unit_A)
            _apply_first!(builder, registry, :pair_unit_A)
            _apply_first!(builder, registry, :right_counit)
        else
            _apply_first!(builder, registry, :delta_unit)
            _apply_first!(builder, registry, :pair_unit_U)
            _apply_first!(builder, registry, :left_counit_A)
        end
        proof = H.certificate(builder)
        replay = H.replay_certificate(proof, registry)
        replay.valid || error("$name: $(replay.reason) $(replay.message)")
        H.register_derived_rule!(registry, name, initial, final, proof)
        proofs[name] = proof
    end
    proofs
end

"""H tensor Htilde multiplication in A,U,U,A coordinates per factor."""
function tensor_double_product()
    shuffle = perm([1, 2, 5, 6, 3, 4, 7, 8],
        [:A, :U, :U, :A, :A, :U, :U, :A])
    H.compose_diagrams(shuffle,
        H.tensor_diagrams(A3.normal_product(), tilde_normal_product());
        id=:kashaev_H_tensor_Htilde_product)
end

"""Pointwise product in H_1 tensor Htilde_2 tensor H_3 tensor Htilde_4."""
function four_factor_product()
    shuffle = perm([1, 2, 9, 10, 3, 4, 11, 12,
                    5, 6, 13, 14, 7, 8, 15, 16],
                   vcat(FOUR_FACTOR_OBJECTS, FOUR_FACTOR_OBJECTS))
    H.compose_diagrams(shuffle,
        H.tensor_diagrams(A3.normal_product(), tilde_normal_product(),
                          A3.normal_product(), tilde_normal_product());
        id=:kashaev_four_factor_product)
end

"""Kas96 (3.3) E_lower = Δ_U(e), inserted in H tensor Htilde."""
function E_lower()
    H.compose_diagrams(gen(:Delta),
        H.tensor_diagrams(gen(:Eta_A), ident(:U), ident(:U), gen(:Eta_A));
        id=:kashaev_E_lower)
end

"""Kas96 (3.3) E_upper = Δ_A^op(f), inserted in H tensor Htilde.

The opposite dual coproduct is exactly the A^cop generator coproduct
used by the package's Kassel IX.4 double convention.
"""
function E_upper()
    H.compose_diagrams(gen(:Delta_A), perm([2, 1], [:A, :A]),
        H.tensor_diagrams(ident(:A), gen(:Eta), gen(:Eta), ident(:A));
        id=:kashaev_E_upper)
end

"""R=Σ E_lower(e_i) tensor E_upper(f^i), Kas96 before (3.5)."""
function embedded_R()
    H.compose_diagrams(gen(:Coev_UA),
        H.tensor_diagrams(E_lower(), E_upper()); id=:kashaev_embedded_R)
end

const FOUR_FACTOR_OBJECTS = [:A, :U, :U, :A, :A, :U, :U, :A]
const CANONICAL_LEGS = Dict(
    :Spp14 => (2, 8), :S13 => (2, 5),
    :Stilde24 => (3, 8), :Sp23 => (3, 5))

"""Kas96 (3.5)-(3.6): S'', S, Stilde, S' in four ordered factors."""
function canonical_placement(kind::Symbol)
    haskey(CANONICAL_LEGS, kind) || throw(ArgumentError("unknown canonical element"))
    first_leg, second_leg = CANONICAL_LEGS[kind]
    pieces = H.TensorDiagram[]
    positions = Int[]
    for k in 1:8
        if k == first_leg
            push!(pieces, gen(:Coev_UA))
            append!(positions, (first_leg, second_leg))
        elseif k != second_leg
            push!(pieces, gen(FOUR_FACTOR_OBJECTS[k] === :U ? :Eta : :Eta_A))
            push!(positions, k)
        end
    end
    unsorted = H.tensor_diagrams(pieces...)
    order = [findfirst(==(k), positions) for k in 1:8]
    H.compose_diagrams(unsorted,
        perm(order, [FOUR_FACTOR_OBJECTS[k] for k in positions]);
        id=Symbol(:kashaev_, kind))
end

function factorized_R()
    factors = (:Spp14, :S13, :Stilde24, :Sp23)
    result = canonical_placement(first(factors))
    for kind in factors[2:end]
        result = H.compose_diagrams(H.tensor_diagrams(result,
            canonical_placement(kind)), four_factor_product())
    end
    result.id = :kashaev_factorized_R
    result
end

function factorization_equation()
    H.DiagramEquation(:kashaev_R_factorization,
        H.document(factorized_R()), H.document(embedded_R());
        category=:kashaev_double, formula="",
        source="Kas96 (3.3), (3.5)-(3.6), ^kasnd-blk-0029")
end

"""Eliminate only explicit unit/cross-with-unit vertices in (3.5)."""
function factorization_unit_reduction(registry)
    initial = factorization_equation().lhs.diagram
    builder = H.ProofBuilder(:kashaev_factorization_unit_reduction,
                             initial, initial)
    ids = (:heisenberg_cross_unit_U, :heisenberg_cross_unit_A,
           :kashaev_tilde_cross_unit_U, :kashaev_tilde_cross_unit_A,
           :left_unit, :right_unit, :left_unit_A, :right_unit_A)
    for _ in 1:160
        selected = findfirst(id -> haskey(registry.rules, id) &&
            !isempty(H.find_matches(registry.rules[id].lhs, builder.current)), ids)
        selected === nothing && break
        _apply_first!(builder, registry, ids[selected])
    end
    builder.expected_final = H.clone_diagram(builder.current)
    proof = H.certificate(builder)
    H.replay_certificate(proof, registry).valid || error("unit reduction replay failed")
    proof
end

"""Expand the one cup through Δ_U and Δ_A^op, then compare with (3.5)."""
function factorization_core_certificate(registry, reduced_target)
    initial = embedded_R()
    builder = H.ProofBuilder(:kashaev_factorization_core,
                             initial, reduced_target)
    for id in (:dual_delta_product, :delta_multiplicativity_A,
               :dual_product_delta, :dual_product_delta)
        _apply_first!(builder, registry, id)
    end
    proof = H.with_certificate_metadata(H.certificate(builder);
        creative_steps=[Dict("step" => 2,
            "reason" => "use dual Hopf multiplicativity of Delta_A to expose two dual-product identities")])
    replay = H.replay_certificate(proof, registry)
    replay.valid || error("factorization core: $(replay.reason) $(replay.message)")
    proof
end

"""Replay (3.5), oriented from four canonical factors to embedded R."""
function factorization_certificate!(registry)
    haskey(registry.rules, :heisenberg_cross_unit_U) ||
        A3.cross_unit_certificates!(registry)
    haskey(registry.rules, :kashaev_tilde_cross_unit_U) ||
        tilde_cross_unit_certificates!(registry)
    units = factorization_unit_reduction(registry)
    core = factorization_core_certificate(registry, units.expected_final)
    builder = H.ProofBuilder(:kashaev_R_factorization,
                             factorized_R(), embedded_R())
    for step in units.steps
        H.apply_rule!(builder, registry, step.rule_id,
                      step.direction, step.location)
    end
    core_states = H.replay_certificate(core, registry).states
    for index in length(core.steps):-1:1
        step = core.steps[index]
        direction = step.direction === :forward ? :reverse : :forward
        A3._apply_to_target_first!(builder, registry, step.rule_id,
                                    direction, core_states[index])
    end
    proof = H.with_certificate_metadata(H.certificate(builder);
        orientation="Spp14 S13 Stilde24 Sp23 to embedded R",
        creative_steps=[Dict("step" => length(units.steps) + 3,
            "reason" => "reverse dual Hopf multiplicativity of Delta_A after contracting the two dual-product identities")])
    replay = H.replay_certificate(proof, registry)
    replay.valid || error("factorization: $(replay.reason) $(replay.message)")
    H.register_derived_rule!(registry, proof.theorem,
                             proof.initial, proof.expected_final, proof)
    return proof, core, units
end

function generator_product_equation(part::Symbol)
    part in (:U, :A) || throw(ArgumentError("part must be U or A"))
    embedding = part === :U ? E_lower() : E_upper()
    product = part === :U ? gen(:M) : gen(:M_A)
    lhs = H.compose_diagrams(H.tensor_diagrams(embedding, embedding),
                             tensor_double_product())
    rhs = H.compose_diagrams(product, embedding)
    H.DiagramEquation(Symbol(:kashaev_E_product_, part),
        H.document(lhs), H.document(rhs); category=:kashaev_double,
        formula="", source="Kas96 (3.3)-(3.4), ^kasnd-blk-0029")
end

function reduce_product_units(registry, part::Symbol)
    eq = generator_product_equation(part)
    builder = H.ProofBuilder(Symbol(:kashaev_E_product_, part, :_units),
                             eq.lhs.diagram, eq.lhs.diagram)
    ids = (:heisenberg_cross_unit_U, :heisenberg_cross_unit_A,
           :kashaev_tilde_cross_unit_U, :kashaev_tilde_cross_unit_A,
           :left_unit, :right_unit, :left_unit_A, :right_unit_A)
    for _ in 1:80
        selected = findfirst(id -> !isempty(H.find_matches(registry.rules[id].lhs,
                                                            builder.current)), ids)
        selected === nothing && break
        _apply_first!(builder, registry, ids[selected])
    end
    builder.expected_final = H.clone_diagram(builder.current)
    proof = H.certificate(builder)
    H.replay_certificate(proof, registry).valid || error("product units replay failed")
    proof
end

function generator_product_certificate!(registry, part::Symbol)
    haskey(registry.rules, :heisenberg_cross_unit_U) ||
        A3.cross_unit_certificates!(registry)
    haskey(registry.rules, :kashaev_tilde_cross_unit_U) ||
        tilde_cross_unit_certificates!(registry)
    eq = generator_product_equation(part)
    reduced = reduce_product_units(registry, part)
    builder = H.ProofBuilder(eq.name, eq.lhs.diagram, eq.rhs.diagram)
    for step in reduced.steps
        H.apply_rule!(builder, registry, step.rule_id,
                      step.direction, step.location)
    end
    id = part === :U ? :delta_multiplicativity :
                         :delta_multiplicativity_A
    _apply_first!(builder, registry, id; direction=:reverse)
    proof = H.certificate(builder)
    replay = H.replay_certificate(proof, registry)
    replay.valid || error("$(eq.name): $(replay.reason) $(replay.message)")
    H.register_derived_rule!(registry, eq.name,
                             eq.lhs.diagram, eq.rhs.diagram, proof)
    proof
end

"""Kas96 (3.4), coefficient-summed mixed relation on input U,A.

On the left, flip to A,U and apply the tilded cross coefficient map;
on the right, apply the H cross coefficient map. This is the
antipode-free presentation, before the explicit Kassel convention map.
"""
function mixed_equation()
    left_coefficients = H.compose_diagrams(perm([2, 1], [:U, :A]),
                                            gen(:Cross_T_AU))
    left = H.compose_diagrams(left_coefficients,
        H.tensor_diagrams(E_lower(), E_upper()), tensor_double_product())
    right = H.compose_diagrams(gen(:Cross_H_UA),
        H.tensor_diagrams(E_upper(), E_lower()), tensor_double_product())
    H.DiagramEquation(:kashaev_E_mixed,
        H.document(left), H.document(right); category=:kashaev_double,
        formula="", source="Kas96 (3.3)-(3.4), ^kasnd-blk-0029")
end

"""Explicit comparison target for Kas96 (3.4) and Kassel IX.4 (4.5).

Cross_H(u,f) = Cross_D(Cross_T(f,u)); the source-side U,A is flipped
before the tilded cross. This identity is not a definition rule.
"""
function convention_equation()
    lhs = H.compose_diagrams(perm([2, 1], [:U, :A]),
        gen(:Cross_T_AU), gen(:Cross_UA))
    rhs = gen(:Cross_H_UA)
    H.DiagramEquation(:kashaev_kassel_cross_comparison,
        H.document(lhs), H.document(rhs); category=:convention_comparison,
        formula="", source="Kas96 (2.2), (3.1), (3.4), ^kasnd-blk-0023, ^kasnd-blk-0029; Kassel IX.4 (4.5), ^kas95-sec-0881--0882")
end

"""Exact finite diagnostic of the convention map; never used as proof."""
function convention_numeric_checks()
    providers = (H.cyclic_group_algebra_provider(2),
                 H.sweedler_h4_provider(), H.symmetric_group_algebra_provider())
    [(provider=H.basis_id(p), holds=begin
        d = H.basis_dimension(p)
        t = tilde_cross_tensor(p)
        h = A3.cross_tensor(p)
        double = H._cross_tensor(p; inverse=true)
        all(sum(t[f, u, s, r] * double[s, r, a, v]
                for s in 1:d, r in 1:d) == h[u, f, a, v]
            for u in 1:d, f in 1:d, a in 1:d, v in 1:d)
    end) for p in providers]
end

function direct_kassel_E_equation()
    lhs = H.compose_diagrams(H.tensor_diagrams(E_lower(), E_upper()),
                             tensor_double_product())
    rhs = H.compose_diagrams(gen(:Cross_UA),
        H.tensor_diagrams(E_upper(), E_lower()), tensor_double_product())
    H.DiagramEquation(:kashaev_E_kassel_cross,
        H.document(lhs), H.document(rhs); category=:kashaev_double,
        formula="", source="Kassel IX.4 (4.5) after Kas96 (3.3), ^kas95-sec-0881--0882, ^kasnd-blk-0029")
end

"""Search only coproduct reassociations to expose a product/pairing rule."""
function convention_pairing_exposure(registry, initial;
        goals=(:pair_product_A, :pair_product_U),
        target_side=:rhs, max_states=100)
    nodes = Any[(diagram=initial, parent=0, step=nothing)]
    seen = Set([H.diagram_equivalence_hash(initial)])
    for head in 1:max_states
        head > length(nodes) && break
        state = nodes[head].diagram
        for id in goals
            pattern = target_side === :rhs ? registry.rules[id].rhs :
                                             registry.rules[id].lhs
            matches = H.find_matches(pattern, state)
            if !isempty(matches)
                path = Any[]
                cursor = head
                while nodes[cursor].parent != 0
                    push!(path, nodes[cursor].step)
                    cursor = nodes[cursor].parent
                end
                reverse!(path)
                return path, id, first(matches)
            end
        end
        for id in (:coassociativity, :coassociativity_A)
            rule = registry.rules[id]
            for (direction, lhs, rhs) in ((:forward, rule.lhs, rule.rhs),
                                          (:reverse, rule.rhs, rule.lhs))
                for match in H.find_matches(lhs, state)
                    next = H.rewrite_diagram(state, lhs, rhs, match)
                    hash = H.diagram_equivalence_hash(next)
                    hash in seen && continue
                    push!(seen, hash)
                    push!(nodes, (diagram=next, parent=head,
                                  step=(id, direction, match)))
                    length(nodes) <= max_states ||
                        error("convention exposure state limit")
                end
            end
        end
    end
    error("pairing product not exposed in $(length(nodes)) coproduct trees")
end

function convention_cancellation(registry)
    haskey(registry.rules, :inverse_opposite_antipode_left) || begin
        H._register_phase1_area2_lemmas!(registry)
        H._inverse_antipode_unit_counit_certificates!(registry)
        H._inverse_opposite_antipode_certificates!(registry)
    end
    eq = convention_equation()
    builder = H.ProofBuilder(:kashaev_kassel_cross_cancellation,
                             eq.lhs.diagram, eq.lhs.diagram;
                             assumptions=[:bijective_antipode])
    _apply_first!(builder, registry, :kashaev_tilde_cross)
    _apply_first!(builder, registry, :double_cross_relation)
    path, id, match = convention_pairing_exposure(registry, builder.current)
    for (rid, direction, location) in path
        H.apply_rule!(builder, registry, rid, direction, location)
    end
    H.apply_rule!(builder, registry, id, :reverse, match)
    path, id, match = convention_pairing_exposure(registry, builder.current;
        goals=(:inverse_opposite_antipode_left,
               :inverse_opposite_antipode_right), target_side=:lhs)
    for (rid, direction, location) in path
        H.apply_rule!(builder, registry, rid, direction, location)
    end
    H.apply_rule!(builder, registry, id, :forward, match)
    builder.expected_final = H.clone_diagram(builder.current)
    proof = H.certificate(builder)
    H.replay_certificate(proof, registry).valid || error("convention cancellation replay failed")
    proof
end

function convention_certificate!(registry)
    reduced = convention_cancellation(registry)
    eq = convention_equation()
    builder = H.ProofBuilder(eq.name, eq.lhs.diagram, eq.rhs.diagram;
                             assumptions=[:bijective_antipode])
    for step in reduced.steps
        H.apply_rule!(builder, registry, step.rule_id,
                      step.direction, step.location)
    end
    for id in (:pair_unit_U, :right_counit, :left_counit_A)
        _apply_first!(builder, registry, id)
    end
    _apply_first!(builder, registry, :heisenberg_cross; direction=:reverse)
    proof = H.with_certificate_metadata(H.certificate(builder);
        creative_steps=[
            Dict("step" => 3,
                 "reason" => "reassociate the A coproduct to expose pair_product_U"),
            Dict("steps" => [5, 6],
                 "reason" => "reassociate the U coproduct to expose the inverse-opposite antipode contraction")])
    replay = H.replay_certificate(proof, registry)
    replay.valid || error("convention map: $(replay.reason) $(replay.message)")
    H.register_derived_rule!(registry, eq.name,
                             eq.lhs.diagram, eq.rhs.diagram, proof)
    proof
end

"""Candidate inverse of the tilded mixed map, conditional on S_U^{-1}."""
function tilde_cross_inverse_candidate()
    expanded = H.tensor_diagrams(gen(:Delta), gen(:Delta_A))
    with_inverse = H.tensor_diagrams(ident(:U), gen(:Sinv),
                                     ident(:A), ident(:A))
    arranged = perm([3, 2, 4, 1], [:U, :U, :A, :A])
    H.compose_diagrams(expanded, with_inverse, arranged,
        H.tensor_diagrams(gen(:Eval_AU), ident(:A), ident(:U));
        id=:kashaev_tilde_cross_inverse_candidate)
end

function tilde_inverse_equation()
    lhs = H.compose_diagrams(tilde_cross_inverse_candidate(),
                             gen(:Cross_T_AU))
    rhs = ident(:U, :A)
    H.DiagramEquation(:kashaev_tilde_inverse_right,
        H.document(lhs), H.document(rhs);
        category=:heisenberg_tilde, formula="",
        source="Kas96 (3.1), (3.10), ^kasnd-blk-0029; antipode inverse consequence")
end

function tilde_inverse_certificate!(registry)
    haskey(registry.rules, :inverse_opposite_antipode_right) || begin
        H._register_phase1_area2_lemmas!(registry)
        H._inverse_antipode_unit_counit_certificates!(registry)
        H._inverse_opposite_antipode_certificates!(registry)
    end
    eq = tilde_inverse_equation()
    builder = H.ProofBuilder(eq.name, eq.lhs.diagram, eq.rhs.diagram;
                             assumptions=[:bijective_antipode])
    _apply_first!(builder, registry, :kashaev_tilde_cross)
    path, id, match = convention_pairing_exposure(registry, builder.current)
    for (rid, direction, location) in path
        H.apply_rule!(builder, registry, rid, direction, location)
    end
    H.apply_rule!(builder, registry, id, :reverse, match)
    path, id, match = convention_pairing_exposure(registry, builder.current;
        goals=(:inverse_opposite_antipode_left,
               :inverse_opposite_antipode_right), target_side=:lhs)
    for (rid, direction, location) in path
        H.apply_rule!(builder, registry, rid, direction, location)
    end
    H.apply_rule!(builder, registry, id, :forward, match)
    for id in (:pair_unit_U, :right_counit, :left_counit_A)
        _apply_first!(builder, registry, id)
    end
    proof = H.with_certificate_metadata(H.certificate(builder);
        creative_steps=[Dict("step" => 2,
            "reason" => "reassociate the A coproduct to combine the two pairings"),
            Dict("step" => 4,
            "reason" => "reassociate the U coproduct to expose the inverse-opposite antipode contraction")])
    replay = H.replay_certificate(proof, registry)
    replay.valid || error("tilde inverse: $(replay.reason) $(replay.message)")
    H.register_derived_rule!(registry, eq.name,
                             eq.lhs.diagram, eq.rhs.diagram, proof)
    proof
end

function direct_kassel_certificate!(registry)
    haskey(registry.rules, :kashaev_E_mixed) || mixed_certificate!(registry)
    haskey(registry.rules, :kashaev_kassel_cross_comparison) ||
        convention_certificate!(registry)
    haskey(registry.rules, :kashaev_tilde_inverse_right) ||
        tilde_inverse_certificate!(registry)
    eq = direct_kassel_E_equation()
    builder = H.ProofBuilder(eq.name, eq.lhs.diagram, eq.rhs.diagram;
                             assumptions=[:bijective_antipode])
    inserted = H.compose_diagrams(tilde_inverse_equation().lhs.diagram,
                                   eq.lhs.diagram)
    H.apply_rule_to_target!(builder, registry,
        :kashaev_tilde_inverse_right, :reverse, inserted)
    _apply_first!(builder, registry, :kashaev_E_mixed)
    _apply_first!(builder, registry, :kashaev_kassel_cross_comparison;
                  direction=:reverse)
    _apply_first!(builder, registry, :kashaev_tilde_inverse_right)
    proof = H.with_certificate_metadata(H.certificate(builder);
        creative_steps=[Dict("step" => 1,
            "reason" => "insert the proved inverse of the tilded coefficient map before the Kas96 mixed relation")])
    replay = H.replay_certificate(proof, registry)
    replay.valid || error("direct Kassel E relation: $(replay.reason) $(replay.message)")
    H.register_derived_rule!(registry, eq.name,
                             eq.lhs.diagram, eq.rhs.diagram, proof)
    proof
end

function mixed_unit_reduction(registry, side::Symbol)
    side in (:lhs, :rhs) || throw(ArgumentError("side must be lhs or rhs"))
    eq = mixed_equation()
    initial = side === :lhs ? eq.lhs.diagram : eq.rhs.diagram
    builder = H.ProofBuilder(Symbol(:kashaev_mixed_, side, :_units),
                             initial, initial)
    ids = (:heisenberg_cross_unit_U, :heisenberg_cross_unit_A,
           :kashaev_tilde_cross_unit_U, :kashaev_tilde_cross_unit_A,
           :left_unit, :right_unit, :left_unit_A, :right_unit_A)
    for _ in 1:100
        selected = findfirst(id -> !isempty(H.find_matches(registry.rules[id].lhs,
                                                            builder.current)), ids)
        selected === nothing && break
        _apply_first!(builder, registry, ids[selected])
    end
    builder.expected_final = H.clone_diagram(builder.current)
    proof = H.certificate(builder)
    H.replay_certificate(proof, registry).valid || error("mixed units replay failed")
    proof
end

function mixed_expansion(registry, reduced)
    builder = H.ProofBuilder(:kashaev_mixed_expansion,
                             reduced, reduced)
    _apply_first!(builder, registry, :heisenberg_cross)
    _apply_first!(builder, registry, :kashaev_tilde_cross)
    builder.expected_final = H.clone_diagram(builder.current)
    proof = H.certificate(builder)
    H.replay_certificate(proof, registry).valid || error("mixed expansion replay failed")
    proof
end

"""Finite search over coassociativity rotations; every found step is replayed."""
function mixed_coassoc_path(registry, initial, target; max_states=200)
    H.diagram_isomorphic(initial, target) && return Any[]
    nodes = Any[(diagram=initial, parent=0, step=nothing)]
    seen = Set([H.diagram_equivalence_hash(initial)])
    head = 1
    for head in 1:max_states
        head > length(nodes) && break
        state = nodes[head].diagram
        for id in (:coassociativity, :coassociativity_A)
            rule = registry.rules[id]
            for (direction, lhs, rhs) in ((:forward, rule.lhs, rule.rhs),
                                          (:reverse, rule.rhs, rule.lhs))
                for match in H.find_matches(lhs, state)
                    next = H.rewrite_diagram(state, lhs, rhs, match)
                    hash = H.diagram_equivalence_hash(next)
                    hash in seen && continue
                    push!(seen, hash)
                    push!(nodes, (diagram=next, parent=head,
                                  step=(id, direction, match)))
                    if H.diagram_isomorphic(next, target)
                        path = Any[]
                        cursor = length(nodes)
                        while nodes[cursor].parent != 0
                            push!(path, nodes[cursor].step)
                            cursor = nodes[cursor].parent
                        end
                        reverse!(path)
                        return path
                    end
                    length(nodes) <= max_states || error("coassoc search state limit")
                end
            end
        end
    end
    error("coassociativity alone did not align mixed expansions; explored $(length(nodes)) states")
end

"""Replay Kas96 (3.4) as an equality inside H tensor Htilde."""
function mixed_certificate!(registry)
    haskey(registry.rules, :heisenberg_cross_unit_U) ||
        A3.cross_unit_certificates!(registry)
    haskey(registry.rules, :kashaev_tilde_cross_unit_U) ||
        tilde_cross_unit_certificates!(registry)
    eq = mixed_equation()
    left_units = mixed_unit_reduction(registry, :lhs)
    right_units = mixed_unit_reduction(registry, :rhs)
    left_expansion = mixed_expansion(registry, left_units.expected_final)
    right_expansion = mixed_expansion(registry, right_units.expected_final)
    rotations = mixed_coassoc_path(registry, left_expansion.expected_final,
                                   right_expansion.expected_final)
    builder = H.ProofBuilder(eq.name, eq.lhs.diagram, eq.rhs.diagram)
    for proof in (left_units, left_expansion)
        for step in proof.steps
            H.apply_rule!(builder, registry, step.rule_id,
                          step.direction, step.location)
        end
    end
    for (id, direction, match) in rotations
        H.apply_rule!(builder, registry, id, direction, match)
    end
    for proof in (right_expansion, right_units)
        states = H.replay_certificate(proof, registry).states
        for index in length(proof.steps):-1:1
            step = proof.steps[index]
            direction = step.direction === :forward ? :reverse : :forward
            A3._apply_to_target_first!(builder, registry, step.rule_id,
                                        direction, states[index])
        end
    end
    proof = H.with_certificate_metadata(H.certificate(builder);
        creative_steps=[Dict("steps" => [length(left_units.steps) + 3,
                                          length(left_units.steps) + 4,
                                          length(left_units.steps) + 5,
                                          length(left_units.steps) + 6],
            "reason" => "align the two expanded coproduct trees by coassociativity of U and A")])
    replay = H.replay_certificate(proof, registry)
    replay.valid || error("mixed relation: $(replay.reason) $(replay.message)")
    H.register_derived_rule!(registry, eq.name,
                             eq.lhs.diagram, eq.rhs.diagram, proof)
    return proof, (left_units, left_expansion, rotations,
                   right_expansion, right_units)
end

"""The four cups, distinguished by the algebra type of each factor."""
const PENTAGON_CUPS = Dict(
    :S => (:H, :H), :T => (:T, :T),
    :P => (:T, :H), :Q => (:H, :T))

function canonical_placement(kind::Symbol, i::Int, j::Int, types::Vector{Symbol})
    haskey(PENTAGON_CUPS, kind) || throw(ArgumentError("unknown canonical cup"))
    1 <= i < j <= length(types) || throw(ArgumentError("cup legs out of order"))
    (types[i], types[j]) == PENTAGON_CUPS[kind] ||
        throw(ArgumentError("cup $kind incompatible with factor types"))
    objects = reduce(vcat, (t === :H ? [:A, :U] : [:U, :A] for t in types))
    first_leg = 2i - (types[i] === :H ? 0 : 1)
    second_leg = 2j - (types[j] === :H ? 1 : 0)
    pieces = H.TensorDiagram[]
    positions = Int[]
    for k in eachindex(objects)
        if k == first_leg
            push!(pieces, gen(:Coev_UA))
            append!(positions, (first_leg, second_leg))
        elseif k != second_leg
            push!(pieces, gen(objects[k] === :U ? :Eta : :Eta_A))
            push!(positions, k)
        end
    end
    H.compose_diagrams(H.tensor_diagrams(pieces...),
        perm([findfirst(==(k), positions) for k in eachindex(objects)],
             objects[positions]))
end

function factor_product(types::Vector{Symbol})
    n = length(types)
    objects = reduce(vcat, (t === :H ? [:A, :U] : [:U, :A] for t in types))
    order = reduce(vcat, ([2k-1, 2k, 2n+2k-1, 2n+2k] for k in 1:n))
    H.compose_diagrams(perm(order, vcat(objects, objects)),
        H.tensor_diagrams((t === :H ? A3.normal_product() :
                           tilde_normal_product() for t in types)...))
end

function canonical_word(types::Vector{Symbol}, word)
    result = canonical_placement(word[1]... , types)
    product = factor_product(types)
    for term in word[2:end]
        result = H.compose_diagrams(H.tensor_diagrams(result,
            canonical_placement(term..., types)), product)
    end
    result
end

"""Kas96 (1.2), (3.2), (3.8), in the printed order."""
const PENTAGON_WORDS = (
    (:kashaev_pentagon_S, [:H,:H,:H],
        [(:S,1,2),(:S,1,3),(:S,2,3)], [(:S,2,3),(:S,1,2)]),
    (:kashaev_pentagon_T, [:T,:T,:T],
        [(:T,1,2),(:T,2,3)], [(:T,2,3),(:T,1,3),(:T,1,2)]),
    (:kashaev_pentagon_P_S, [:T,:H,:H],
        [(:P,1,2),(:P,1,3),(:S,2,3)], [(:S,2,3),(:P,1,2)]),
    (:kashaev_pentagon_T_P, [:T,:T,:H],
        [(:T,1,2),(:P,2,3)], [(:P,2,3),(:P,1,3),(:T,1,2)]),
    (:kashaev_pentagon_S_Q, [:H,:H,:T],
        [(:S,1,2),(:Q,1,3),(:Q,2,3)], [(:Q,2,3),(:S,1,2)]),
    (:kashaev_pentagon_Q_T, [:H,:T,:T],
        [(:Q,1,2),(:T,2,3)], [(:T,2,3),(:Q,1,3),(:Q,1,2)]),
    (:kashaev_pentagon_P_T_Q, [:T,:H,:T],
        [(:P,1,2),(:T,1,3),(:Q,2,3)], [(:Q,2,3),(:P,1,2)]),
    (:kashaev_pentagon_Q_P, [:H,:T,:H],
        [(:Q,1,2),(:P,2,3)], [(:P,2,3),(:S,1,3),(:Q,1,2)]))

function pentagon_equation(index::Int)
    name, types, lhs, rhs = PENTAGON_WORDS[index]
    H.DiagramEquation(name,
        H.document(canonical_word(types, lhs)),
        H.document(canonical_word(types, rhs));
        category=:kashaev_pentagon, formula="",
        source="Kas96 (1.2), (3.2), (3.8), ^kasnd-blk-0029")
end

function pentagon_unit_reduction(registry, index::Int, side::Symbol)
    eq = pentagon_equation(index)
    initial = side === :lhs ? eq.lhs.diagram : eq.rhs.diagram
    builder = H.ProofBuilder(Symbol(eq.name, :_, side, :_units), initial, initial)
    ids = (:heisenberg_cross_unit_U, :heisenberg_cross_unit_A,
           :kashaev_tilde_cross_unit_U, :kashaev_tilde_cross_unit_A,
           :left_unit, :right_unit, :left_unit_A, :right_unit_A)
    for _ in 1:150
        selected = findfirst(id -> !isempty(H.find_matches(registry.rules[id].lhs,
                                                            builder.current)), ids)
        selected === nothing && break
        _apply_first!(builder, registry, ids[selected])
    end
    builder.expected_final = H.clone_diagram(builder.current)
    proof = H.certificate(builder)
    H.replay_certificate(proof, registry).valid || error("pentagon unit replay failed")
    proof
end

function pentagon_core_certificate(registry, index::Int)
    left = pentagon_unit_reduction(registry, index, :lhs)
    right = pentagon_unit_reduction(registry, index, :rhs)
    start = isodd(index) ? right.expected_final : left.expected_final
    goal = isodd(index) ? left.expected_final : right.expected_final
    builder = H.ProofBuilder(Symbol(:pentagon_core_, index), start, goal)
    ids = isodd(index) ?
        (:heisenberg_cross, :dual_product_delta,
         :dual_delta_product, :snake_UA_U) :
        (:kashaev_tilde_cross, :dual_product_delta,
         :dual_delta_product, :snake_UA_U)
    for id in ids
        matches = H.find_matches(registry.rules[id].lhs, builder.current)
        isempty(matches) && error("pentagon $index: no core match for $id")
        H.apply_rule!(builder, registry, id, :forward, first(matches))
    end
    proof = H.with_certificate_metadata(H.certificate(builder);
        creative_steps=[Dict("step" => 2,
            "reason" => "open the dual-basis product/coproduct pair after the factor-specific mixed crossing")])
    replay = H.replay_certificate(proof, registry)
    replay.valid || error("pentagon $index core: $(replay.reason) $(replay.message)")
    proof
end

"""Derive the seven new Kas96 pentagons; reuse the existing H pentagon for S."""
function pentagon_certificates!(registry)
    haskey(registry.rules, :heisenberg_cross_unit_U) ||
        A3.cross_unit_certificates!(registry)
    haskey(registry.rules, :kashaev_tilde_cross_unit_U) ||
        tilde_cross_unit_certificates!(registry)
    haskey(registry.rules, :heisenberg_pentagon) ||
        A3.pentagon_certificate!(registry)
    proofs = Dict{Symbol,H.ProofCertificate}()
    for index in eachindex(PENTAGON_WORDS)
        eq = pentagon_equation(index)
        builder = H.ProofBuilder(eq.name, eq.lhs.diagram, eq.rhs.diagram)
        if index == 1
            _apply_first!(builder, registry, :heisenberg_pentagon;
                          direction=:reverse)
            proof = H.certificate(builder)
        else
            left = pentagon_unit_reduction(registry, index, :lhs)
            right = pentagon_unit_reduction(registry, index, :rhs)
            core = pentagon_core_certificate(registry, index)
            start = isodd(index) ? right : left
            finish = isodd(index) ? left : right
            oriented = H.ProofBuilder(eq.name, start.initial, finish.initial)
            for step in start.steps
                H.apply_rule!(oriented, registry, step.rule_id,
                              step.direction, step.location)
            end
            for step in core.steps
                H.apply_rule!(oriented, registry, step.rule_id,
                              step.direction, step.location)
            end
            states = H.replay_certificate(finish, registry).states
            for k in length(finish.steps):-1:1
                step = finish.steps[k]
                direction = step.direction === :forward ? :reverse : :forward
                A3._apply_to_target_first!(oriented, registry, step.rule_id,
                                           direction, states[k])
            end
            oriented_proof = H.certificate(oriented)
            if isodd(index)
                states = H.replay_certificate(oriented_proof, registry).states
                for k in length(oriented_proof.steps):-1:1
                    step = oriented_proof.steps[k]
                    direction = step.direction === :forward ? :reverse : :forward
                    A3._apply_to_target_first!(builder, registry, step.rule_id,
                                               direction, states[k])
                end
            else
                for step in oriented_proof.steps
                    H.apply_rule!(builder, registry, step.rule_id,
                                  step.direction, step.location)
                end
            end
            proof = H.with_certificate_metadata(H.certificate(builder);
                creative_steps=[Dict("step" => 17,
                    "reason" => "open the dual-basis product/coproduct pair after the factor-specific mixed crossing")])
        end
        replay = H.replay_certificate(proof, registry)
        replay.valid || error("$(eq.name): $(replay.reason) $(replay.message)")
        H.register_derived_rule!(registry, eq.name,
                                 eq.lhs.diagram, eq.rhs.diagram, proof)
        proofs[eq.name] = proof
    end
    proofs
end

const YBE_FACTOR_TYPES = [:H, :T, :H, :T, :H, :T]

function R_word(a::Int, b::Int, c::Int, d::Int)
    [(:Q,a,d), (:S,a,c), (:T,b,d), (:P,b,c)]
end

function ybe_endpoints()
    r12 = R_word(1,2,3,4)
    r13 = R_word(1,2,5,6)
    r23 = R_word(3,4,5,6)
    return vcat(r12,r13,r23), vcat(r23,r13,r12)
end

"""A typed word certificate using precisely the eight proved pentagon rules.

Commutation is allowed only for canonical cups on disjoint tensor factors.
All other steps are contextual applications of a replayed diagram rule.
"""
const YBE_OPERATIONS = (
    (:commute,2), (:commute,4), (:commute,5), (:commute,8),
    (:pentagon,7,(2,3,6),6), (:commute,5),
    (:pentagon,5,(1,3,6),3), (:commute,2),
    (:pentagon,3,(2,3,5),6), (:commute,7),
    (:pentagon,1,(1,3,5),4), (:commute,3), (:commute,5),
    (:pentagon,2,(2,4,6),4), (:commute,8), (:commute,7),
    (:pentagon,4,(2,4,5),6), (:commute,1), (:commute,2),
    (:pentagon,6,(1,4,6),3), (:commute,6),
    (:pentagon,8,(1,4,5),5), (:commute,10), (:commute,7),
    (:commute,8), (:commute,4))

term_string(t) = string(t[1], t[2], t[3])
function _ybe_step(word, operation, registry; assumptions=())
    next = copy(word)
    if operation[1] === :commute
        p = operation[2]
        1 <= p < length(word) || error("commutation position out of range")
        x, y = word[p], word[p+1]
        isempty(intersect(Set((x[2],x[3])), Set((y[2],y[3])))) ||
            error("cups on intersecting factors cannot commute")
        next[p], next[p+1] = y, x
    elseif operation[1] === :pentagon
        _, index, triple, p = operation
        name, types, lhs, rhs = PENTAGON_WORDS[index]
        rule_name = haskey(registry.rules, name) ? name : Symbol(name, :_from_W)
        rule = registry.rules[rule_name]
        rule.kind === :derived || error("pentagon rule is not derived")
        rule.certificate isa H.ProofCertificate || error("missing diagram certificate")
        all(a -> a in assumptions, rule.required_assumptions) ||
            error("YBE pentagon requires an undeclared assumption")
        same_ordered_diagram(x,y) =
            H.semantic_dict(x) == H.semantic_dict(y) || H.diagram_isomorphic(x,y)
        same_ordered_diagram(rule.lhs, canonical_word(types, lhs)) ||
            error("pentagon rule left diagram disagrees with its word")
        same_ordered_diagram(rule.rhs, canonical_word(types, rhs)) ||
            error("pentagon rule right diagram disagrees with its word")
        # Registration already replayed this certificate. Check both diagram
        # endpoints here so the word proof uses exactly the registered relation.
        # A pentagon lives on three distinct legs; a repeated leg would
        # identify two tensor factors and is not a contextual embedding.
        length(triple) == 3 && allunique(triple) &&
            all(k -> 1 <= k <= length(YBE_FACTOR_TYPES), triple) ||
            error("pentagon triple must name three distinct legs")
        [YBE_FACTOR_TYPES[k] for k in triple] == types ||
            error("pentagon factor types disagree")
        lift(t) = (t[1], triple[t[2]], triple[t[3]])
        source = lift.(lhs)
        target = lift.(rhs)
        1 <= p <= length(word)-length(source)+1 ||
            error("pentagon position out of range")
        word[p:p+length(source)-1] == source ||
            error("pentagon pattern does not match word")
        next = vcat(word[1:p-1], target, word[p+length(source):end])
    else
        error("unknown YBE step kind")
    end
    next
end

function ybe_word_certificate(registry)
    initial, final = ybe_endpoints()
    current = initial
    steps = Any[]
    for operation in YBE_OPERATIONS
        next = _ybe_step(current, operation, registry)
        push!(steps, Dict("operation" => operation[1] === :commute ?
                Dict("kind"=>"commute", "position"=>operation[2]) :
                Dict("kind"=>"pentagon", "rule_index"=>operation[2],
                     "triple"=>collect(operation[3]), "position"=>operation[4]),
            "before"=>term_string.(current), "after"=>term_string.(next)))
        current = next
    end
    current == final || error("pentagon sequence does not reach YBE endpoint")
    Dict("schema"=>"pj260902-kashaev-ybe-word-proof/1",
         "initial"=>term_string.(initial), "final"=>term_string.(final),
         "steps"=>steps, "factor_types"=>String.(YBE_FACTOR_TYPES),
         "source"=>"Kas96 (3.5), (3.7)-(3.8), ^kasnd-blk-0029")
end

function replay_ybe_word_certificate(cert, registry; assumptions=())
    cert["schema"] == "pj260902-kashaev-ybe-word-proof/1" ||
        error("unsupported YBE word certificate")
    String.(YBE_FACTOR_TYPES) == String.(cert["factor_types"]) ||
        error("YBE factor types changed")
    initial, final = ybe_endpoints()
    term_string.(initial) == String.(cert["initial"]) ||
        error("YBE initial word changed")
    term_string.(final) == String.(cert["final"]) ||
        error("YBE final word changed")
    current = initial
    used = Set{Int}()
    for (number, step) in enumerate(cert["steps"])
        term_string.(current) == String.(step["before"]) ||
            error("YBE step $number before-word mismatch")
        op = step["operation"]
        operation = if op["kind"] == "commute"
            (:commute, Int(op["position"]))
        elseif op["kind"] == "pentagon"
            index = Int(op["rule_index"])
            push!(used, index)
            (:pentagon, index, Tuple(Int.(op["triple"])), Int(op["position"]))
        else
            error("YBE step $number has unknown operation")
        end
        current = _ybe_step(current, operation, registry;
                            assumptions=assumptions)
        term_string.(current) == String.(step["after"]) ||
            error("YBE step $number after-word mismatch")
    end
    current == final || error("YBE certificate misses final word")
    used == Set(1:8) || error("YBE certificate does not use all eight pentagons")
    true
end

const YBE_UNIT_RULES = (:heisenberg_cross_unit_U,
    :heisenberg_cross_unit_A, :kashaev_tilde_cross_unit_U,
    :kashaev_tilde_cross_unit_A, :left_unit, :right_unit,
    :left_unit_A, :right_unit_A)

"""Remove only structural units; optionally record every rewrite in a proof."""
function ybe_reduce_units(registry, diagram; builder=nothing)
    current = builder === nothing ? diagram : builder.current
    for _ in 1:300
        occurrence = nothing
        for id in YBE_UNIT_RULES
            matches = H.find_matches(registry.rules[id].lhs, current; limit=1)
            if !isempty(matches)
                occurrence = (id, first(matches))
                break
            end
        end
        occurrence === nothing && return current
        id, match = occurrence
        if builder === nothing
            current = H.rewrite_diagram(current, registry.rules[id].lhs,
                                        registry.rules[id].rhs, match)
        else
            H.apply_rule!(builder, registry, id, :forward, match)
            current = builder.current
        end
    end
    error("YBE structural-unit reduction exceeded 300 rewrites")
end

"""Find association rewrites surrounding exactly one contextual pentagon use."""
function ybe_contextual_path(registry, source, target, lhs, rhs;
                             max_states=10000, max_depth=12)
    moves = (:associativity, :associativity_A)
    nodes = Any[(diagram=source, used=false, parent=0,
                 step=nothing, depth=0)]
    seen = Set([(false, H.diagram_equivalence_hash(source))])
    target_hash = H.diagram_equivalence_hash(target)
    head = 1
    while head <= length(nodes) && length(nodes) <= max_states
        node = nodes[head]
        if node.used && H.diagram_equivalence_hash(node.diagram) == target_hash &&
           H.diagram_isomorphic(node.diagram, target)
            path = Any[]
            cursor = head
            while nodes[cursor].parent != 0
                push!(path, nodes[cursor].step)
                cursor = nodes[cursor].parent
            end
            reverse!(path)
            return path, length(nodes)
        end
        if node.depth < max_depth
            candidates = Any[]
            if !node.used
                push!(candidates, (:pentagon, :forward, lhs, rhs))
            end
            for id in moves
                rule = registry.rules[id]
                push!(candidates, (id, :forward, rule.lhs, rule.rhs))
                push!(candidates, (id, :reverse, rule.rhs, rule.lhs))
            end
            for id in YBE_UNIT_RULES
                rule = registry.rules[id]
                push!(candidates, (id, :forward, rule.lhs, rule.rhs))
            end
            for (id, direction, pattern, replacement) in candidates
                for match in H.find_matches(pattern, node.diagram)
                    next = H.rewrite_diagram(node.diagram, pattern,
                                             replacement, match)
                    used = node.used || id === :pentagon
                    key = (used, H.diagram_equivalence_hash(next))
                    key in seen && continue
                    push!(seen, key)
                    push!(nodes, (diagram=next, used=used, parent=head,
                        step=(id, direction, match), depth=node.depth+1))
                    length(nodes) > max_states && break
                end
                length(nodes) > max_states && break
            end
        end
        head += 1
    end
    op_counts(d) = Dict(String(op) => count(v -> v.operator === op,
        values(d.vertices)) for op in unique(v.operator for v in values(d.vertices)))
    error("contextual pentagon search exhausted $(length(nodes)) states " *
          "(head=$head, depth=$max_depth, pentagon_states=$(count(n -> n.used, nodes)), " *
          "source=$(length(source.vertices)) vertices $(op_counts(source)), " *
          "target=$(length(target.vertices)) vertices $(op_counts(target)), " *
          "pattern=$(op_counts(lhs)))")
end

"""A reduced pentagon is derived by restoring units, using its W-derived
diagram rule once, and removing units again. No word equality is registered.
"""
function ybe_reduced_pentagons!(registry; record! = p -> nothing)
    proofs = Dict{Symbol,H.ProofCertificate}()
    for (index, (name, _, _, _)) in enumerate(PENTAGON_WORDS)
        parent_id = Symbol(name, :_from_W)
        haskey(registry.rules, parent_id) || error("missing W-derived $parent_id")
        parent = registry.rules[parent_id]
        left = pentagon_unit_reduction(registry, index, :lhs)
        right = pentagon_unit_reduction(registry, index, :rhs)
        left_states = H.replay_certificate(left, registry).states
        right_states = H.replay_certificate(right, registry).states
        id = Symbol(name, :_from_W_reduced)
        builder = H.ProofBuilder(id, left.expected_final,
                                 right.expected_final;
                                 assumptions=collect(parent.required_assumptions))
        for k in length(left.steps):-1:1
            step = left.steps[k]
            direction = step.direction === :forward ? :reverse : :forward
            A3._apply_to_target_first!(builder, registry, step.rule_id,
                                       direction, left_states[k])
        end
        H.diagram_isomorphic(builder.current, parent.lhs) ||
            error("$id failed to restore the ordered pentagon input")
        A3._apply_to_target_first!(builder, registry, parent_id,
                                   :forward, parent.rhs)
        for k in eachindex(right.steps)
            step = right.steps[k]
            A3._apply_to_target_first!(builder, registry, step.rule_id,
                                       step.direction, right_states[k+1])
        end
        proof = H.certificate(builder)
        replay = H.replay_certificate(proof, registry)
        replay.valid || error("$id: $(replay.reason) $(replay.message)")
        H.register_derived_rule!(registry, id, proof.initial,
                                 proof.expected_final, proof)
        proofs[id] = proof
        record!(proof)
    end
    proofs
end

"""The two structural-unit bridges and the eight-pentagon diagram proof.

The central certificate uses only the kernel's rewrite rules. Disjoint-cup
interchanges are checked as ordered diagram isomorphisms at each word step.
"""
function ybe_diagram_certificates(registry; record! = p -> nothing,
                                  transition! = t -> nothing,
                                  checkpoint! = (p,n) -> nothing,
                                  bridges=nothing,
                                  max_states=10000, max_depth=12)
    initial_word, final_word = ybe_endpoints()
    raw_initial = canonical_word(YBE_FACTOR_TYPES, initial_word)
    raw_final = canonical_word(YBE_FACTOR_TYPES, final_word)
    if bridges === nothing
        left = H.ProofBuilder(:kashaev_ybe_initial_units,
                              raw_initial, raw_initial)
        ybe_reduce_units(registry, raw_initial; builder=left)
        left.expected_final = H.clone_diagram(left.current)
        left_proof = H.certificate(left)
        H.replay_certificate(left_proof, registry).valid ||
            error("YBE initial unit bridge did not replay")
        record!(left_proof)

        right = H.ProofBuilder(:kashaev_ybe_final_units,
                               raw_final, raw_final)
        ybe_reduce_units(registry, raw_final; builder=right)
        right.expected_final = H.clone_diagram(right.current)
        right_proof = H.certificate(right)
        H.replay_certificate(right_proof, registry).valid ||
            error("YBE final unit bridge did not replay")
        record!(right_proof)
    else
        left_proof, right_proof = bridges
        H.semantic_dict(raw_initial) == H.semantic_dict(left_proof.initial) ||
            error("saved initial bridge has the wrong ordered YBE input")
        H.semantic_dict(raw_final) == H.semantic_dict(right_proof.initial) ||
            error("saved final bridge has the wrong ordered YBE endpoint")
    end

    middle = H.ProofBuilder(:kashaev_ybe_from_W_diagram,
        left_proof.expected_final, right_proof.expected_final;
        assumptions=[:bijective_antipode])
    current_word = initial_word
    transitions = Any[]
    for (number, operation) in enumerate(YBE_OPERATIONS)
        next_word = _ybe_step(current_word, operation, registry;
                              assumptions=middle.declared_assumptions)
        target = ybe_reduce_units(registry,
            canonical_word(YBE_FACTOR_TYPES, next_word))
        if operation[1] === :commute
            H.diagram_isomorphic(middle.current, target) ||
                error("YBE disjoint-cup interchange $number is not an ordered diagram isomorphism")
            push!(transitions, Dict("word_step"=>number,
                "kind"=>"interchange", "kernel_steps"=>0))
        else
            id = Symbol(PENTAGON_WORDS[operation[2]][1], :_from_W_reduced)
            rule = registry.rules[id]
            path, searched = try
                ybe_contextual_path(registry, middle.current,
                    target, rule.lhs, rule.rhs;
                    max_states=max_states, max_depth=max_depth)
            catch error
                throw(ErrorException("YBE word step $number / $id: " *
                                     sprint(showerror, error)))
            end
            before = length(middle.steps)
            for (move, direction, match) in path
                H.apply_rule!(middle, registry,
                    move === :pentagon ? id : move, direction, match)
            end
            H.diagram_isomorphic(middle.current, target) ||
                error("YBE contextual pentagon $number missed its ordered endpoint")
            push!(transitions, Dict("word_step"=>number,
                "kind"=>"pentagon", "rule"=>String(id),
                "kernel_steps"=>length(middle.steps)-before,
                "searched_states"=>searched))
            prefix = H.ProofCertificate(Symbol(:kashaev_ybe_prefix_, number),
                H.clone_diagram(middle.initial), H.clone_diagram(middle.current),
                middle.declared_assumptions, copy(middle.steps))
            checkpoint!(prefix, number)
        end
        transition!(last(transitions))
        current_word = next_word
    end
    current_word == final_word || error("YBE word sequence misses final word")
    H.diagram_isomorphic(middle.current, right_proof.expected_final) ||
        error("YBE reduced endpoint differs in ordered legs")
    central = H.with_certificate_metadata(H.certificate(middle);
        transitions=transitions,
        creative_steps=[Dict("word_step"=>5,
            "reason"=>"reassociate factor products to expose the first mixed pentagon"),
            Dict("word_step"=>20,
            "reason"=>"route the remaining cups through the second R block")])
    replay = H.replay_certificate(central, registry)
    replay.valid || error("YBE diagram: $(replay.reason) $(replay.message)")
    record!(central)
    return (left_proof, central, right_proof)
end

"""Register only after replay; the callback persists each completed item."""
function _single_W_record!(registry, builder, record!; creative=Any[])
    proof = H.with_certificate_metadata(H.certificate(builder); creative_steps=creative)
    replay = H.replay_certificate(proof, registry)
    replay.valid || error("$(proof.theorem): $(replay.reason) $(replay.message)")
    H.register_derived_rule!(registry, proof.theorem,
        proof.initial, proof.expected_final, proof)
    record!(proof)
    proof
end

function _append_proof!(builder, registry, proof; reverse=false)
    states = H.replay_certificate(proof, registry).states
    indices = reverse ? (length(proof.steps):-1:1) : eachindex(proof.steps)
    for k in indices
        step = proof.steps[k]
        direction = reverse ? (step.direction === :forward ? :reverse : :forward) : step.direction
        target = states[reverse ? k : k+1]
        A3._apply_to_target_first!(builder, registry, step.rule_id, direction, target)
    end
end

"""The coordinate anti-map in BOTH directions: U uses S, A uses S_A^-1.

For T -> H this is precisely Kas96 (3.11). For H -> T the same formula
is another anti-map, NOT its inverse. The actual inverse uses S_U^-1,S_A.
No opaque operator, new definition rule, or partial transpose is introduced.
"""
function opposite_map(source::Symbol; inverse=false)
    source in (:H,:T) || throw(ArgumentError("expected H or T"))
    u, a = gen(inverse ? :Sinv : :S), gen(inverse ? :S_A : :Sinv_A)
    objects = source === :H ? [:A,:U] : [:U,:A]
    H.compose_diagrams(source === :H ? H.tensor_diagrams(a,u) : H.tensor_diagrams(u,a),
        perm([2,1], objects))
end

function opposite_product_equation(source::Symbol)
    target = source === :H ? :T : :H
    product(t) = t === :H ? A3.normal_product() : tilde_normal_product()
    objects = target === :H ? [:A,:U,:A,:U] : [:U,:A,:U,:A]
    lhs = H.compose_diagrams(product(source), opposite_map(source))
    rhs = H.compose_diagrams(H.tensor_diagrams(opposite_map(source),opposite_map(source)),
        perm([3,4,1,2],objects),product(target))
    H.DiagramEquation(Symbol(:kashaev_opposite_product_,source),
        H.document(lhs),H.document(rhs); category=:kashaev_opposite,
        formula="",source="Kas96 (3.11), ^kasnd-blk-0029; explicit coordinate anti-map")
end

function opposite_prerequisites!(registry; record! = p -> nothing)
    phase1 = H.phase1_registry()
    for id in (:antipode_unit,:counit_antipode,:antipode_anti_multiplicative,
               :antipode_anti_comultiplicative)
        p = phase1.rules[id].certificate
        H.register_derived_rule!(registry,id,p.initial,p.expected_final,p)
        record!(p)
        record!(H._register_A_phase1_lemma!(registry,phase1,id))
    end
    for p in values(H._inverse_antipode_unit_counit_certificates!(registry))
        record!(p)
    end
    # Invert S_A's proved product and coproduct identities by explicit cancellation.
    for coalgebra in (false,true)
        id = coalgebra ? :kashaev_sinv_A_anti_coproduct : :kashaev_sinv_A_anti_product
        lhs = coalgebra ? H.compose_diagrams(gen(:Sinv_A),gen(:Delta_A)) :
            H.compose_diagrams(gen(:M_A),gen(:Sinv_A))
        rhs = coalgebra ? H.compose_diagrams(gen(:Delta_A),
            H.tensor_diagrams(gen(:Sinv_A),gen(:Sinv_A)),perm([2,1],[:A,:A])) :
            H.compose_diagrams(H.tensor_diagrams(gen(:Sinv_A),gen(:Sinv_A)),
                perm([2,1],[:A,:A]),gen(:M_A))
        builder = H.ProofBuilder(id,rhs,lhs; assumptions=[:bijective_antipode])
        inserted = coalgebra ? H.compose_diagrams(gen(:Sinv_A),gen(:S_A),rhs) :
            H.compose_diagrams(rhs,gen(:S_A),gen(:Sinv_A))
        A3._apply_to_target_first!(builder,registry,
            coalgebra ? :inverse_antipode_A_left : :inverse_antipode_A_right,
            :reverse,inserted)
        _apply_first!(builder,registry,coalgebra ? :antipode_anti_comultiplicative_A :
            :antipode_anti_multiplicative_A)
        for _ in 1:2
            _apply_first!(builder,registry,coalgebra ? :inverse_antipode_A_right :
                :inverse_antipode_A_left)
        end
        _single_W_record!(registry,builder,record!; creative=[Dict("step"=>1,
            "reason"=>"insert the two-sided inverse of S_A around the proved antipode law")])
    end
    # Pairing and cup are preserved by the mutually dual S_U and S_A^-1.
    for cup in (false,true)
        initial = cup ? H.compose_diagrams(gen(:Coev_UA),
            H.tensor_diagrams(gen(:S),gen(:Sinv_A))) :
            H.compose_diagrams(H.tensor_diagrams(gen(:Sinv_A),gen(:S)),gen(:Eval_AU))
        final = gen(cup ? :Coev_UA : :Eval_AU)
        builder = H.ProofBuilder(cup ? :kashaev_opposite_cup : :kashaev_opposite_pair,
            initial,final; assumptions=[:bijective_antipode])
        _apply_first!(builder,registry,cup ? :dual_antipode : :pair_antipode;
            direction=cup ? :forward : :reverse)
        _apply_first!(builder,registry,cup ? :inverse_antipode_A_right : :inverse_antipode_A_left)
        _single_W_record!(registry,builder,record!)
    end
    for source in (:H,:T)
        eq = opposite_product_equation(source)
        # Expand the reversed target product first; the source expansion will be folded last.
        builder = H.ProofBuilder(eq.name,eq.rhs.diagram,eq.lhs.diagram;
            assumptions=[:bijective_antipode])
        _apply_first!(builder,registry,source === :H ? :kashaev_tilde_cross : :heisenberg_cross)
        _apply_first!(builder,registry,:antipode_anti_comultiplicative)
        _apply_first!(builder,registry,:kashaev_sinv_A_anti_coproduct;direction=:reverse)
        _apply_first!(builder,registry,:kashaev_opposite_pair)
        _apply_first!(builder,registry,:antipode_anti_multiplicative;direction=:reverse)
        _apply_first!(builder,registry,:kashaev_sinv_A_anti_product)
        _apply_first!(builder,registry,source === :H ? :heisenberg_cross : :kashaev_tilde_cross;
            direction=:reverse)
        _single_W_record!(registry,builder,record!;creative=[Dict("step"=>1,
            "reason"=>"expand the target cross and reverse both coproducts; inverse-dual antipodes cancel in the pairing")])
    end
end

"""Four odd-indexed pentagons share one reduced diagram up to output routing.

The bridge to W uses unit lemmas only. In particular it does not call any
of the former independently proved non-W pentagons or their four-step cores.
"""
function single_W_odd_certificates!(registry; record! = p -> nothing)
    for p in values(A3.cross_unit_certificates!(registry))
        record!(p)
    end
    for p in values(tilde_cross_unit_certificates!(registry))
        record!(p)
    end
    if !haskey(registry.rules,:heisenberg_pentagon)
        A3.pentagon_certificate!(registry)
    end
    record!(registry.rules[:heisenberg_pentagon].certificate)
    left = pentagon_unit_reduction(registry,1,:lhs)
    right = pentagon_unit_reduction(registry,1,:rhs)
    builder = H.ProofBuilder(:kashaev_single_W_reduced,left.expected_final,right.expected_final)
    _append_proof!(builder,registry,left;reverse=true)
    _apply_first!(builder,registry,:heisenberg_pentagon;direction=:reverse)
    _append_proof!(builder,registry,right)
    _single_W_record!(registry,builder,record!;creative=[Dict("step"=>length(left.steps)+1,
        "reason"=>"reinsert only structural units to expose exactly the W pentagon")])
    result = Dict{Int,H.ProofCertificate}()
    for index in (1,3,5,7)
        eq = pentagon_equation(index)
        left = pentagon_unit_reduction(registry,index,:lhs)
        right = pentagon_unit_reduction(registry,index,:rhs)
        builder = H.ProofBuilder(Symbol(eq.name,:_from_W),eq.lhs.diagram,eq.rhs.diagram)
        _append_proof!(builder,registry,left)
        A3._apply_to_target_first!(builder,registry,:kashaev_single_W_reduced,
            :forward,right.expected_final)
        _append_proof!(builder,registry,right;reverse=true)
        result[index] = _single_W_record!(registry,builder,record!;creative=[Dict(
            "step"=>length(left.steps)+1,"reason"=>"route the reduced W boundary to the chosen H/T coordinates; outer factors contain only one generator subalgebra")])
    end
    result
end

function _opposite_word_bridge(registry, source_index, side, target_reduced)
    eq = pentagon_equation(source_index)
    types = PENTAGON_WORDS[source_index][2]
    source = side === :lhs ? eq.lhs.diagram : eq.rhs.diagram
    initial = H.compose_diagrams(source,H.tensor_diagrams(opposite_map.(types)...))
    builder = H.ProofBuilder(Symbol(:kashaev_opposite_bridge_,source_index,:_,side),
        initial,target_reduced;assumptions=[:bijective_antipode])
    operations = [(:kashaev_opposite_product_H,:reverse),
        (:kashaev_opposite_product_T,:reverse),(:kashaev_opposite_cup,:forward),
        (:antipode_unit,:forward),(:sinv_unit_A,:forward),
        (:heisenberg_cross_unit_U,:forward),(:heisenberg_cross_unit_A,:forward),
        (:kashaev_tilde_cross_unit_U,:forward),(:kashaev_tilde_cross_unit_A,:forward),
        (:left_unit,:forward),(:right_unit,:forward),
        (:left_unit_A,:forward),(:right_unit_A,:forward)]
    for _ in 1:200
        selected = findfirst(operations) do (id,direction)
            rule = registry.rules[id]
            !isempty(H.find_matches(direction === :forward ? rule.lhs : rule.rhs,builder.current))
        end
        selected === nothing && break
        id,direction = operations[selected]
        _apply_first!(builder,registry,id;direction=direction)
    end
    proof = H.with_certificate_metadata(H.certificate(builder); creative_steps=[Dict(
        "step"=>1,"reason"=>"push the explicit anti-map through every product, reversing the word; cancel its two antipodes on each dual-basis cup")])
    replay = H.replay_certificate(proof,registry)
    replay.valid || error("$(proof.theorem): $(replay.reason) $(replay.message)")
    proof
end

"""Complement all H/T types and reverse all products; no partial mate needed."""
function single_W_even_certificates!(registry; record! = p -> nothing)
    result = Dict{Int,H.ProofCertificate}()
    for (source_index,index) in ((1,2),(3,6),(5,4),(7,8))
        eq = pentagon_equation(index)
        left = pentagon_unit_reduction(registry,index,:lhs)
        right = pentagon_unit_reduction(registry,index,:rhs)
        source_eq = pentagon_equation(source_index)
        # The anti-map reverses each word, so it exchanges the displayed sides.
        lb = _opposite_word_bridge(registry,source_index,:rhs,left.expected_final)
        rb = _opposite_word_bridge(registry,source_index,:lhs,right.expected_final)
        for p in (lb,rb)
            H.register_derived_rule!(registry,p.theorem,p.initial,p.expected_final,p)
            record!(p)
        end
        builder = H.ProofBuilder(Symbol(eq.name,:_from_W),eq.lhs.diagram,eq.rhs.diagram;
            assumptions=[:bijective_antipode])
        _append_proof!(builder,registry,left)
        A3._apply_to_target_first!(builder,registry,lb.theorem,:reverse,lb.initial)
        A3._apply_to_target_first!(builder,registry,Symbol(source_eq.name,:_from_W),
            :reverse,rb.initial)
        _apply_first!(builder,registry,rb.theorem)
        _append_proof!(builder,registry,right;reverse=true)
        result[index] = _single_W_record!(registry,builder,record!;creative=[Dict(
            "step"=>length(left.steps)+1,"reason"=>"identify the target with the reversed word under the explicit global anti-map; invoke the corresponding odd pentagon derived from W")])
    end
    result
end

"""Kas96 (3.11)-(3.12) entirely as algebra elements in H and H^op.

After the realization T -> H^op, the four cups are W, W (in Hop tensor
Hop), (S_U tensor id)W, and (id tensor S_A^-1)W. The last is the inverse
of W in H tensor Hop; it is not generally W^-1 in H tensor H.
"""
function opposite_canonical_certificates!(registry; record! = p -> nothing)
    for p in values(H._inverse_opposite_antipode_certificates!(registry))
        record!(p)
    end
    for source in (:H,:T), first_inverse in (false,true)
        target = source === :H ? :T : :H
        initial = H.compose_diagrams(opposite_map(source;inverse=first_inverse),
            opposite_map(target;inverse=!first_inverse))
        final = source === :H ? ident(:A,:U) : ident(:U,:A)
        builder = H.ProofBuilder(Symbol(:kashaev_opposite_inverse_,source,:_,first_inverse),
            initial,final;assumptions=[:bijective_antipode])
        _apply_first!(builder,registry,first_inverse ? :inverse_antipode_U_left : :inverse_antipode_U_right)
        _apply_first!(builder,registry,first_inverse ? :inverse_antipode_A_right : :inverse_antipode_A_left)
        _single_W_record!(registry,builder,record!)
        unit(t) = t === :H ? H.tensor_diagrams(gen(:Eta_A),gen(:Eta)) :
                              H.tensor_diagrams(gen(:Eta),gen(:Eta_A))
        builder = H.ProofBuilder(Symbol(:kashaev_opposite_unit_,source,:_,first_inverse),
            H.compose_diagrams(unit(source),opposite_map(source;inverse=first_inverse)),
            unit(target);assumptions=[:bijective_antipode])
        _apply_first!(builder,registry,first_inverse ? :sinv_unit : :antipode_unit)
        _apply_first!(builder,registry,first_inverse ? :antipode_unit_A : :sinv_unit_A)
        _single_W_record!(registry,builder,record!)
    end
    # The actual inverse H^op -> T is multiplicative because the replayed
    # anti-map T -> H has a replayed two-sided inverse. Make that inference
    # explicit as four diagram rewrites rather than a prose cancellation.
    g = opposite_map(:H;inverse=true)
    lhs = H.compose_diagrams(A3.normal_product(),g)
    rhs = H.compose_diagrams(H.tensor_diagrams(g,g),
        perm([3,4,1,2],[:U,:A,:U,:A]),tilde_normal_product())
    builder = H.ProofBuilder(:kashaev_opposite_inverse_product_H,rhs,lhs;
        assumptions=[:bijective_antipode])
    inserted = H.compose_diagrams(rhs,opposite_map(:T),g)
    A3._apply_to_target_first!(builder,registry,:kashaev_opposite_inverse_T_false,
        :reverse,inserted)
    _apply_first!(builder,registry,:kashaev_opposite_product_T;direction=:reverse)
    for _ in 1:2
        _apply_first!(builder,registry,:kashaev_opposite_inverse_H_true)
    end
    _single_W_record!(registry,builder,record!;creative=[Dict("step"=>1,
        "reason"=>"insert the proved two-sided inverse after the target product, then transport and cancel it on both inputs")])
    for kind in (:T,:P,:Q)
        types = collect(PENTAGON_CUPS[kind])
        maps = [t === :T ? opposite_map(:T) : ident(:A,:U) for t in types]
        initial = H.compose_diagrams(canonical_placement(kind,1,2,types),H.tensor_diagrams(maps...))
        cup = kind === :T ? gen(:Coev_UA) : H.compose_diagrams(gen(:Coev_UA),
            kind === :P ? H.tensor_diagrams(gen(:S),ident(:A)) :
                          H.tensor_diagrams(ident(:U),gen(:Sinv_A)))
        final = H.tensor_diagrams(gen(:Eta_A),cup,gen(:Eta))
        builder = H.ProofBuilder(Symbol(:kashaev_realized_canonical_,kind),initial,final;
            assumptions=[:bijective_antipode])
        for id in (:antipode_unit,:sinv_unit_A,:kashaev_opposite_cup)
            while !isempty(H.find_matches(registry.rules[id].lhs,builder.current))
                _apply_first!(builder,registry,id)
            end
        end
        _single_W_record!(registry,builder,record!;creative=kind === :T ? [Dict(
            "step"=>length(builder.steps),"reason"=>"cancel the antipodes on the two dual legs of the canonical cup")] : Any[])
    end
    # H tensor H^op uses ordinary H coordinates and explicitly reversed multiplication.
    product = H.compose_diagrams(perm([1,2,5,6,7,8,3,4],
        [:A,:U,:A,:U,:A,:U,:A,:U]),H.tensor_diagrams(A3.normal_product(),A3.normal_product()))
    q = H.tensor_diagrams(gen(:Eta_A),H.compose_diagrams(gen(:Coev_UA),
        H.tensor_diagrams(ident(:U),gen(:Sinv_A))),gen(:Eta))
    for left in (true,false)
        initial = H.compose_diagrams(H.tensor_diagrams(left ? q : A3.W(),left ? A3.W() : q),product)
        builder = H.ProofBuilder(Symbol(:kashaev_cross_inverse_,left ? :left : :right),
            initial,A3.unit();assumptions=[:bijective_antipode])
        A3._remove_structural_units!(builder,registry)
        _apply_first!(builder,registry,:dual_product_delta;direction=:reverse)
        _apply_first!(builder,registry,left ? :inverse_opposite_antipode_left_A : :inverse_opposite_antipode_right_A)
        _apply_first!(builder,registry,:dual_counit_unit_U)
        _single_W_record!(registry,builder,record!;creative=[Dict(
            "step"=>length(builder.steps)-2,"reason"=>"merge the U product into the dual A coproduct; the opposite A product contracts with S_A^-1")])
    end
end

end # module
