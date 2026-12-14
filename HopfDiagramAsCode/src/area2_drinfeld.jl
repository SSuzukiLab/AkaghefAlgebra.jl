"""Drinfeld element `u = Σ S_D(R₂) R₁` in Kassel's `A,U` normal order.

Since `R₁=i_U(e_i)` and `R₂=i_A(f^i)`, the defining antipode on the
`A^cop` generator gives `u=Σ S_A^{-1}(f^i) ⊗ e_i`. This construction uses
the named finite-dimensional bijective-antipode assumption because the
double's `A^cop` antipode is `S_A^{-1}`.
"""
function double_drinfeld_u()
    r = area2_algebra_registry()
    cup = _area2_gen(r, :Coev_UA)
    apply_inverse = tensor_diagrams(identity_diagram([:U]),
        _area2_gen(r, :Sinv_A))
    normal_order = _area2_perm([2, 1], [:U, :A])
    return compose_diagrams(cup, apply_inverse, normal_order;
        id=:double_drinfeld_u)
end

"""Kassel VIII.4 Proposition 4.1 (4.2):
`u⁻¹ = Σ S_D⁻¹(t̄_i) s̄_i` for `R⁻¹=Σ s̄_i⊗t̄_i`.
This is a typed candidate; invertibility is a separate proof target.
"""
function double_drinfeld_u_inverse()
    r = area2_tangle_registry()
    inverse_r = _rt_r_element(r; inverse=true)
    apply_inverse = tensor_diagrams(identity_diagram([:D]),
        _area2_gen(r, :AntipodeInv_D))
    swap = _area2_perm([2, 1], [:D, :D])
    return compose_diagrams(inverse_r, apply_inverse, swap,
        _area2_gen(r, :Mul_D); id=:double_drinfeld_u_inverse)
end

function double_drinfeld_u_D()
    r = area2_tangle_registry()
    return compose_diagrams(double_drinfeld_u(), _area2_gen(r, :Pack_D);
        id=:double_drinfeld_u_D)
end

"""Typed targets for `u u⁻¹=u⁻¹u=1` and `S_D²=Ad_u` (not assumed)."""
function double_drinfeld_pivotal_targets()
    r = area2_tangle_registry()
    gen(op) = _area2_gen(r, op)
    u = double_drinfeld_u_D()
    inverse = double_drinfeld_u_inverse()
    pairs = OrderedDict{Symbol,Tuple{TensorDiagram,TensorDiagram}}()
    pairs[:u_inverse_right] = (
        compose_diagrams(tensor_diagrams(u, inverse), gen(:Mul_D)),
        gen(:Eta_D))
    pairs[:u_inverse_left] = (
        compose_diagrams(tensor_diagrams(inverse, u), gen(:Mul_D)),
        gen(:Eta_D))
    pairs[:double_antipode_square_inner] = (
        compose_diagrams(gen(:Antipode_D), gen(:Antipode_D)),
        compose_diagrams(tensor_diagrams(u, identity_diagram([:D]), inverse),
            tensor_diagrams(gen(:Mul_D), identity_diagram([:D])),
            gen(:Mul_D)))
    return OrderedDict(id => DiagramEquation(id, document(lhs), document(rhs);
        category=:drinfeld_element, formula="",
        source="Kas95 Proposition VIII.4.1, (4.2)--(4.3), PDF p.189, printed p.180")
        for (id, (lhs, rhs)) in pairs)
end

function _double_normal_generator(part::Symbol; squared_antipode::Bool=false)
    r = area2_algebra_registry()
    if part === :U
        transformation = squared_antipode ?
            compose_diagrams(_area2_gen(r, :S), _area2_gen(r, :S)) :
            identity_diagram([:U])
        return tensor_diagrams(_area2_gen(r, :Eta_A), transformation)
    elseif part === :A
        transformation = squared_antipode ?
            compose_diagrams(_area2_gen(r, :Sinv_A), _area2_gen(r, :Sinv_A)) :
            identity_diagram([:A])
        return tensor_diagrams(transformation, _area2_gen(r, :Eta))
    end
    throw(ArgumentError("double generator must be :U or :A"))
end

"""Typed proof target `u x = S_D²(x) u` on each generator subalgebra."""
function double_drinfeld_intertwining_equation(part::Symbol)
    part in (:U, :A) || throw(ArgumentError("double generator must be :U or :A"))
    product = double_normal_product()
    u = double_drinfeld_u()
    ordinary = _double_normal_generator(part)
    squared = _double_normal_generator(part; squared_antipode=true)
    lhs = compose_diagrams(tensor_diagrams(u, ordinary), product;
        id=Symbol(:u_intertwining_, part, :_lhs))
    rhs = compose_diagrams(tensor_diagrams(squared, u), product;
        id=Symbol(:u_intertwining_, part, :_rhs))
    return DiagramEquation(Symbol(:u_intertwining_, part),
        document(lhs), document(rhs); category=:drinfeld_element,
        formula="", source="Kassel VIII.4, innerness proof target")
end

"""Transpose the inverse antipode across the canonical coevaluation."""
function double_inverse_antipode_transpose_certificate(; registry=nothing)
    if registry === nothing
        registry, _ = area2_cross_unit_certificates()
    end
    r = area2_algebra_registry()
    gen(op) = _area2_gen(r, op)
    cup = gen(:Coev_UA)
    idu, ida = identity_diagram([:U]), identity_diagram([:A])
    initial = compose_diagrams(cup, tensor_diagrams(idu, gen(:Sinv_A)))
    inserted = compose_diagrams(cup, tensor_diagrams(
        compose_diagrams(gen(:S), gen(:Sinv)), gen(:Sinv_A)))
    transposed = compose_diagrams(cup, tensor_diagrams(gen(:Sinv),
        compose_diagrams(gen(:S_A), gen(:Sinv_A))))
    final = compose_diagrams(cup, tensor_diagrams(gen(:Sinv), ida))
    builder = ProofBuilder(:dual_inverse_antipode, initial, final;
        assumptions=[:bijective_antipode])
    apply_rule_to_target!(builder, registry, :inverse_antipode_U_right,
                          :reverse, inserted)
    apply_rule_to_target!(builder, registry, :dual_antipode,
                          :forward, transposed)
    apply_rule_to_target!(builder, registry, :inverse_antipode_A_right,
                          :forward, final)
    proof = with_certificate_metadata(certificate(builder);
        creative_steps=[Dict("step" => 1,
            "reason" => "insert S_U followed by its inverse before transposing the canonical coevaluation")])
    replay_certificate(proof, registry).valid || error(
        "inverse-antipode coevaluation transpose failed to replay")
    register_derived_rule!(registry, proof.theorem,
                           proof.initial, proof.expected_final, proof)
    return registry, proof
end

"""Derive anti-multiplicativity of `S_U^{-1}` from the proved `S_U` law."""
function inverse_antipode_anti_multiplicative_certificate(; registry=nothing)
    if registry === nothing
        registry, _ = area2_cross_unit_certificates()
    end
    r = area2_algebra_registry()
    gen(op) = _area2_gen(r, op)
    swap = _area2_perm([2, 1], [:U, :U])
    initial = compose_diagrams(tensor_diagrams(gen(:Sinv), gen(:Sinv)),
        swap, gen(:M))
    inserted = compose_diagrams(initial, gen(:S), gen(:Sinv))
    transposed = compose_diagrams(
        tensor_diagrams(gen(:Sinv), gen(:Sinv)), swap,
        tensor_diagrams(gen(:S), gen(:S)), swap, gen(:M), gen(:Sinv))
    final = compose_diagrams(gen(:M), gen(:Sinv))
    builder = ProofBuilder(:sinv_anti_multiplicative, initial, final;
        assumptions=[:bijective_antipode])
    apply_rule_to_target!(builder, registry, :inverse_antipode_U_right,
                          :reverse, inserted)
    apply_rule_to_target!(builder, registry, :antipode_anti_multiplicative,
                          :forward, transposed)
    for _ in 1:2
        _area2_apply_first!(builder, registry, :inverse_antipode_U_left)
    end
    proof = with_certificate_metadata(certificate(builder);
        creative_steps=[Dict("step" => 1,
            "reason" => "insert S_U followed by its inverse on the product output")])
    replay_certificate(proof, registry).valid || error(
        "inverse-antipode anti-multiplicativity failed to replay")
    register_derived_rule!(registry, proof.theorem,
                           proof.initial, proof.expected_final, proof)
    return registry, proof
end
