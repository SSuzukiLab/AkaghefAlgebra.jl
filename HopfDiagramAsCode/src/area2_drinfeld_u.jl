"""A replayed bridge from the canonical R definition of u to A⊗U coordinates.

This file deliberately adds no primitive equality. The full inverse and
innerness targets remain separate until their coordinate certificates replay.
"""
function _area2_inverse_anti_multiplicative_A!(registry)
    H = HopfDiagramAsCode
    haskey(registry.rules, :sinv_anti_multiplicative_A) &&
        return registry.rules[:sinv_anti_multiplicative_A].certificate
    r = H.area2_tangle_registry()
    gen(op) = H._area2_gen(r, op)
    swap = H._area2_perm([2, 1], [:A, :A])
    initial = H.compose_diagrams(
        H.tensor_diagrams(gen(:Sinv_A), gen(:Sinv_A)), swap, gen(:M_A))
    inserted = H.compose_diagrams(initial, gen(:S_A), gen(:Sinv_A))
    transposed = H.compose_diagrams(
        H.tensor_diagrams(gen(:Sinv_A), gen(:Sinv_A)), swap,
        H.tensor_diagrams(gen(:S_A), gen(:S_A)), swap,
        gen(:M_A), gen(:Sinv_A))
    final = H.compose_diagrams(gen(:M_A), gen(:Sinv_A))
    builder = H.ProofBuilder(:sinv_anti_multiplicative_A, initial, final;
        assumptions=[:bijective_antipode])
    H.apply_rule_to_target!(builder, registry, :inverse_antipode_A_right,
        :reverse, inserted)
    H.apply_rule_to_target!(builder, registry,
        :antipode_anti_multiplicative_A, :forward, transposed)
    for _ in 1:2
        H._area2_apply_first!(builder, registry, :inverse_antipode_A_left)
    end
    proof = H.with_certificate_metadata(H.certificate(builder);
        creative_steps=[Dict("step" => 1,
            "reason" => "insert S_A followed by its inverse on the product output")])
    H.replay_certificate(proof, registry).valid || error("A inverse antipode anti-product replay failed")
    H.register_derived_rule!(registry, proof.theorem, proof.initial,
        proof.expected_final, proof)
    return proof
end

"""Antipode anti-product on either embedded generator subalgebra.
The mixed-generator and unrestricted D laws need separate certificates.
"""
function area2_drinfeld_antiproduct_generator_certificates(; registry=nothing)
    H = HopfDiagramAsCode
    registry === nothing &&
        (registry = first(H.area2_antipode_embedding_certificates()))
    H.area2_embedding_algebra_certificates(registry=registry)
    H.area2_drinfeld_inverse_antipode_embedding_certificates(registry=registry)
    H.inverse_antipode_anti_multiplicative_certificate(registry=registry)
    _area2_inverse_anti_multiplicative_A!(registry)
    r = H.area2_tangle_registry()
    gen(op) = H._area2_gen(r, op)
    proofs = Dict{Symbol,H.ProofCertificate}()
    for (part, embed, inner, product, embedded_product, anti_law) in (
        (:U, :Embed_U, :S, :M, :double_embed_product_U,
            :antipode_anti_multiplicative),
        (:A, :Embed_A, :Sinv_A, :M_A, :double_embed_product_A,
            :sinv_anti_multiplicative_A))
        object = part
        for inverse in (false, true)
            d_anti = inverse ? :AntipodeInv_D : :Antipode_D
            inner_anti = inverse ? (part === :U ? :Sinv : :S_A) : inner
            embedding_law = Symbol(inverse ? :double_inverse_antipode_embed_ :
                :double_antipode_embed_, part)
            product_law = inverse ?
                (part === :U ? :sinv_anti_multiplicative :
                    :antipode_anti_multiplicative_A) : anti_law
            product_direction = product_law in
                (:sinv_anti_multiplicative, :sinv_anti_multiplicative_A) ?
                :reverse : :forward
            embedded = H.tensor_diagrams(gen(embed), gen(embed))
            initial = H.compose_diagrams(embedded, gen(:Mul_D), gen(d_anti))
            final = H.compose_diagrams(H._area2_perm([2, 1], [object, object]),
                H.tensor_diagrams(
                    H.compose_diagrams(gen(embed), gen(d_anti)),
                    H.compose_diagrams(gen(embed), gen(d_anti))), gen(:Mul_D))
            name = Symbol("double_", inverse ? "inverse_" : "",
                "antipode_antiproduct_embed_", part)
            builder = H.ProofBuilder(name, initial, final;
                assumptions=[:bijective_antipode])
            for (rule, direction) in ((embedded_product, :forward),
                                      (embedding_law, :forward),
                                      (product_law, product_direction),
                                      (embedded_product, :reverse),
                                      (embedding_law, :reverse),
                                      (embedding_law, :reverse))
                H._area2_apply_first!(builder, registry, rule, direction)
            end
            proof = H.certificate(builder)
            result = H.replay_certificate(proof, registry)
            result.valid || error("$name failed: $(result.reason) $(result.message)")
            H.register_derived_rule!(registry, name, initial, final, proof)
            proofs[name] = proof
        end
    end
    return registry, proofs
end

"""Replay i_A(a)i_U(x)=pack(a,x), the normal-order spanning product."""
function area2_drinfeld_normal_embedding_product_certificate(; registry=nothing)
    H = HopfDiagramAsCode
    registry === nothing &&
        (registry = H.area2_bead_registry(with_cross_units=true))
    r = H.area2_tangle_registry()
    gen(op) = H._area2_gen(r, op)
    initial = H.compose_diagrams(
        H.tensor_diagrams(gen(:Embed_A), gen(:Embed_U)), gen(:Mul_D))
    final = gen(:Pack_D)
    builder = H.ProofBuilder(:double_embed_normal_product_AU, initial, final;
        assumptions=[:bijective_antipode])
    for rule in (:double_embed_A_bead, :double_embed_U_bead,
                 :double_product_bead)
        H._area2_apply_first!(builder, registry, rule)
    end
    units = H._double_reduce_units(registry, :double_embed_normal_AU_units,
        builder.current)
    H._double_follow_proof!(builder, registry, units; fast=true)
    proof = H.certificate(builder)
    result = H.replay_certificate(proof, registry)
    result.valid || error("normal A,U embedding product: $(result.reason)")
    H.register_derived_rule!(registry, proof.theorem, initial, final, proof)
    return registry, proof
end

"""Replay the two D unit laws on A⊗U coordinates from the cross-unit laws."""
function area2_drinfeld_unit_coordinate_certificates(; registry=nothing)
    H = HopfDiagramAsCode
    registry === nothing &&
        (registry = H.area2_bead_registry(with_cross_units=true))
    r = H.area2_tangle_registry()
    gen(op) = H._area2_gen(r, op)
    proofs = Dict{Symbol,H.ProofCertificate}()
    for side in (:left, :right)
        factors = side === :left ?
            H.tensor_diagrams(gen(:Eta_D), gen(:Pack_D)) :
            H.tensor_diagrams(gen(:Pack_D), gen(:Eta_D))
        initial = H.compose_diagrams(factors, gen(:Mul_D))
        final = gen(:Pack_D)
        name = Symbol(:double_unit_coordinate_, side)
        builder = H.ProofBuilder(name, initial, final;
            assumptions=[:bijective_antipode])
        H._area2_apply_first!(builder, registry, :double_unit_bead)
        H._area2_apply_first!(builder, registry, :double_product_bead)
        units = H._double_reduce_units(registry, Symbol(name, :_reduction),
            builder.current)
        H._double_follow_proof!(builder, registry, units; fast=true)
        proof = H.certificate(builder)
        result = H.replay_certificate(proof, registry)
        result.valid || error("$name failed: $(result.reason) $(result.message)")
        H.register_derived_rule!(registry, name, initial, final, proof)
        proofs[name] = proof
    end
    return registry, proofs
end

"""Replay S_D or S_D⁻¹ anti-multiplicativity on i_A(a)i_U(x).
This is the mixed generator product already in A⊗U normal order.
"""
function area2_drinfeld_mixed_antiproduct_certificates(; registry=nothing)
    H = HopfDiagramAsCode
    registry === nothing &&
        (registry = first(area2_drinfeld_antiproduct_generator_certificates()))
    _, normal = area2_drinfeld_normal_embedding_product_certificate(
        registry=registry)
    r = H.area2_tangle_registry()
    gen(op) = H._area2_gen(r, op)
    proofs = Dict{Symbol,H.ProofCertificate}()
    for inverse in (false, true)
        d_anti = inverse ? :AntipodeInv_D : :Antipode_D
        definition = inverse ? :double_inverse_antipode_bead :
            :double_antipode_bead
        on_U = inverse ? :double_inverse_antipode_embed_U :
            :double_antipode_embed_U
        on_A = inverse ? :double_inverse_antipode_embed_A :
            :double_antipode_embed_A
        initial = H.compose_diagrams(normal.initial, gen(d_anti))
        final = H.compose_diagrams(H._area2_perm([2, 1], [:A, :U]),
            H.tensor_diagrams(
                H.compose_diagrams(gen(:Embed_U), gen(d_anti)),
                H.compose_diagrams(gen(:Embed_A), gen(d_anti))),
            gen(:Mul_D))
        target = H.ProofBuilder(Symbol(:double_, inverse ? :inverse_ : :forward_,
            :antiproduct_embed_AU), initial, final;
            assumptions=[:bijective_antipode])
        H._area2_apply_first!(target, registry, normal.theorem)
        H._area2_apply_first!(target, registry, definition)

        reduction_name = Symbol(:double_, inverse ? :inverse_ : :forward_,
            :antiproduct_AU_rhs_normal)
        rhs = H.ProofBuilder(reduction_name, final, target.current;
            assumptions=[:bijective_antipode])
        for rule in (on_U, on_A, :double_embed_U_bead,
                     :double_embed_A_bead, :double_product_bead)
            H._area2_apply_first!(rhs, registry, rule)
        end
        units = H._double_reduce_units(registry, Symbol(reduction_name, :_units),
            rhs.current)
        H._double_follow_proof!(rhs, registry, units; fast=true)
        rhs_proof = H.certificate(rhs)
        H.replay_certificate(rhs_proof, registry).valid ||
            error("$reduction_name did not reach the common coordinate word")
        H.register_derived_rule!(registry, reduction_name, final,
            target.current, rhs_proof)
        H._area2_apply_first!(target, registry, reduction_name, :reverse)
        proof = H.certificate(target)
        H.replay_certificate(proof, registry).valid ||
            error("$(proof.theorem) failed to replay")
        H.register_derived_rule!(registry, proof.theorem, initial, final, proof)
        proofs[proof.theorem] = proof
    end
    return registry, proofs
end

function area2_drinfeld_u_from_r_certificate(; registry=nothing)
    H = HopfDiagramAsCode
    registry === nothing &&
        (registry = first(H.area2_antipode_embedding_certificates()))
    r = H.area2_tangle_registry()
    gen(op) = H._area2_gen(r, op)
    canonical = H._rt_r_element(r)
    initial = H.compose_diagrams(canonical,
        H.tensor_diagrams(H.identity_diagram([:D]), gen(:Antipode_D)),
        H._area2_perm([2, 1], [:D, :D]), gen(:Mul_D))
    final = H.double_drinfeld_u_D()
    builder = H.ProofBuilder(:drinfeld_u_from_R, initial, final;
        assumptions=[:bijective_antipode])
    H._area2_apply_first!(builder, registry, :double_antipode_embed_A)
    H._area2_apply_first!(builder, registry, :double_embed_U_bead)
    H._area2_apply_first!(builder, registry, :double_embed_A_bead)
    H._area2_apply_first!(builder, registry, :double_product_bead)
    H._area2_apply_first!(builder, registry, :cross_unit_U)
    H._area2_apply_first!(builder, registry, :right_unit_A)
    H._area2_apply_first!(builder, registry, :left_unit)
    proof = H.with_certificate_metadata(H.certificate(builder);
        creative_steps=[Dict(
            "step" => 1,
            "reason" => "replace S_D on the A leg by the replayed embedding-antipode identity; then expand the D product and remove its two unit legs",
            "rules" => ["double_antipode_embed_A", "double_product_bead",
                        "cross_unit_U", "right_unit_A", "left_unit"]),
        ])
    replay = H.replay_certificate(proof, registry)
    replay.valid || error("u coordinate bridge failed: $(replay.reason) $(replay.message)")
    H.register_derived_rule!(registry, proof.theorem,
        proof.initial, proof.expected_final, proof)
    return registry, proof
end

"""Replay S_D² on each canonical embedding without asserting innerness."""
function area2_drinfeld_antipode_square_embeddings(; registry=nothing)
    H = HopfDiagramAsCode
    registry === nothing &&
        (registry = first(H.area2_antipode_embedding_certificates()))
    r = H.area2_tangle_registry()
    gen(op) = H._area2_gen(r, op)
    proofs = Dict{Symbol,H.ProofCertificate}()
    for (part, embedding, inner) in (
        (:U, :Embed_U, :S), (:A, :Embed_A, :Sinv_A))
        initial = H.compose_diagrams(gen(embedding),
            gen(:Antipode_D), gen(:Antipode_D))
        final = H.compose_diagrams(gen(inner), gen(inner), gen(embedding))
        builder = H.ProofBuilder(Symbol(:double_antipode_square_embed_, part),
            initial, final; assumptions=[:bijective_antipode])
        for _ in 1:2
            H._area2_apply_first!(builder, registry,
                Symbol(:double_antipode_embed_, part))
        end
        proof = H.certificate(builder)
        replay = H.replay_certificate(proof, registry)
        replay.valid || error("S_D square embedding $(part): $(replay.reason)")
        H.register_derived_rule!(registry, proof.theorem,
            proof.initial, proof.expected_final, proof)
        proofs[part] = proof
    end
    return registry, proofs
end

"""Derive S_D^{-1} on the two embeddings from its coordinate definition."""
function area2_drinfeld_inverse_antipode_embedding_certificates(; registry=nothing)
    H = HopfDiagramAsCode
    registry === nothing &&
        (registry = H.area2_bead_registry(with_cross_units=true))
    r = H.area2_tangle_registry()
    gen(op) = H._area2_gen(r, op)
    proofs = Dict{Symbol,H.ProofCertificate}()
    for (part, embedding, inner, unit_rule, cross_rule, embed_rule) in (
        (:U, :Embed_U, :Sinv, :antipode_unit_A, :cross_unit_U,
         :double_embed_U_bead),
        (:A, :Embed_A, :S_A, :sinv_unit, :cross_unit_A,
         :double_embed_A_bead))
        initial = H.compose_diagrams(gen(embedding), gen(:AntipodeInv_D))
        final = H.compose_diagrams(gen(inner), gen(embedding))
        builder = H.ProofBuilder(Symbol(:double_inverse_antipode_embed_, part),
            initial, final; assumptions=[:bijective_antipode])
        for rule in (embed_rule, :double_inverse_antipode_bead,
                     unit_rule, cross_rule)
            H._area2_apply_first!(builder, registry, rule)
        end
        H._area2_apply_first!(builder, registry, embed_rule, :reverse)
        proof = H.certificate(builder)
        replay = H.replay_certificate(proof, registry)
        replay.valid || error("inverse antipode embedding $(part): $(replay.reason)")
        H.register_derived_rule!(registry, proof.theorem,
            proof.initial, proof.expected_final, proof)
        proofs[part] = proof
    end
    return registry, proofs
end

"""Replay the Kassel inverse candidate into A⊗U normal coordinates."""
function area2_drinfeld_u_inverse_coordinate_certificate(; registry=nothing)
    H = HopfDiagramAsCode
    registry === nothing &&
        (registry = first(area2_drinfeld_inverse_antipode_embedding_certificates()))
    r = H.area2_tangle_registry()
    gen(op) = H._area2_gen(r, op)
    coev = gen(:Coev_UA)
    initial = H.double_drinfeld_u_inverse()
    coordinate = H.compose_diagrams(coev,
        H.tensor_diagrams(gen(:S), gen(:S_A)),
        H._area2_perm([2, 1], [:U, :A]), gen(:Pack_D))
    builder = H.ProofBuilder(:drinfeld_u_inverse_coordinate,
        initial, coordinate; assumptions=[:bijective_antipode])
    H._area2_apply_first!(builder, registry, :double_inverse_antipode_embed_A)
    H._area2_apply_first!(builder, registry, :double_embed_U_bead)
    H._area2_apply_first!(builder, registry, :double_embed_A_bead)
    H._area2_apply_first!(builder, registry, :double_product_bead)
    H._area2_apply_first!(builder, registry, :cross_unit_U)
    H._area2_apply_first!(builder, registry, :right_unit_A)
    H._area2_apply_first!(builder, registry, :left_unit)
    proof = H.with_certificate_metadata(H.certificate(builder);
        creative_steps=[Dict(
            "step" => 1,
            "reason" => "apply S_D^{-1} to the A leg of R^{-1}, then remove the crossed units in the D product")])
    replay = H.replay_certificate(proof, registry)
    replay.valid || error("inverse coordinate bridge: $(replay.reason) $(replay.message)")
    H.register_derived_rule!(registry, proof.theorem,
        proof.initial, proof.expected_final, proof)
    return registry, proof
end

"""Exploratory, replayable prefix for u*u_inverse_candidate; no theorem rule."""
function area2_drinfeld_right_inverse_probe(; registry=nothing)
    H = HopfDiagramAsCode
    registry === nothing &&
        (registry = first(area2_drinfeld_u_inverse_coordinate_certificate()))
    target = H.double_drinfeld_pivotal_targets()[:u_inverse_right]
    builder = H.ProofBuilder(:drinfeld_right_inverse_probe,
        target.lhs.diagram, target.rhs.diagram;
        assumptions=[:bijective_antipode])
    for id in (:drinfeld_u_inverse_coordinate, :double_product_bead,
               :double_cross_relation, :dual_antipode,
               :dual_delta_product, :pair_inverse_antipode,
               :snake_UA_A, :dual_delta_product, :snake_UA_A)
        H._area2_apply_first!(builder, registry, id)
    end
    H._area2_apply_first!(builder, registry, :dual_product_delta, :reverse)
    return registry, builder
end
