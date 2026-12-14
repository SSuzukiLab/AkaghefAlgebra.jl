"""Intrinsic symmetry of the WHITE relative tensor product of H_reg.

The proof producers take the read-only Area3Relative and Area3Closure modules
as arguments. No comparison functor or Fock transport defines the maps here.
BLACK Takeuchi is used only for the diagonal H action; its predicate has to be
certified separately before that action is used.
"""

_rs_gen(relative, op) = relative.gen(op)
_rs_id(xs...) = identity_diagram(Symbol[xs...])
_rs_tensor(ds...) = tensor_diagrams(ds...)
_rs_compose(ds...) = compose_diagrams(ds...)
_rs_perm(p, xs) = permutation_diagram(p; objects=xs)

"""Raw c(h tensor k) = sum_ij s(f^i f^j) P_j k tensor P_i h.

Closure_P is the registered operator P_u=sum_j f^j sharp S_U^-1(e_j)u.
The single shared pair of dual cups preserves the written i,j order.
"""
function relative_symmetry_raw(relative,closure)
    raw = _rs_compose(
        _rs_tensor(_rs_id(:Hreg,:Hreg),closure.gen(:Coev_UA),
            closure.gen(:Coev_UA)),
        _rs_perm([4,6,5,2,3,1],[:Hreg,:Hreg,:U,:A,:U,:A]),
        _rs_tensor(closure.gen(:M_A),closure.gen(:Closure_P),
            _rs_id(:Hreg),closure.gen(:Closure_P),_rs_id(:Hreg)),
        _rs_tensor(relative.gen(:Source_Hreg),_rs_id(:Hreg,:Hreg,:Hreg,:Hreg)),
        _rs_tensor(relative.gen(:Mu_Hreg),_rs_id(:Hreg),relative.gen(:Mu_Hreg)),
        _rs_tensor(relative.gen(:Mu_Hreg),_rs_id(:Hreg)))
    diagram_isomorphic(raw,closure.relative_symmetry_raw(relative)) ||
        error("explicit c formula differs from the read-only closure registry")
    return raw
end

function _rs_keep!(rules, builder)
    proof = certificate(builder)
    any(id -> rules.rules[id].kind === :unproved,
        certificate_foundation(proof, rules)) && error("unproved symmetry dependency")
    register_derived_rule!(rules, proof.theorem, proof.initial,
        proof.expected_final, proof)
    return proof
end

function _rs_first!(builder, rules, id; direction=:forward)
    rule = rules.rules[id]
    pattern = direction === :forward ? rule.lhs : rule.rhs
    matches = find_matches(pattern, builder.current)
    isempty(matches) && error("missing $(id)/$(direction) occurrence")
    apply_rule!(builder, rules, id, direction, first(matches))
end

function _rs_builder(id, lhs, rhs; assumptions=[:bijective_antipode])
    ProofBuilder(id, lhs, rhs; assumptions)
end

"""Lift tau(s(a))=t(a) from the theta-coordinate certificate to Hreg.

This is the nu=id specialization. The general-nu formula awaits NA2 and is
deliberately not registered as a rule here.
"""
function relative_antipode_source_Hreg_certificate!(rules,relative)
    lhs = _rs_compose(_rs_gen(relative,:Source_Hreg),
        _rs_gen(relative,:Antipode_Hreg))
    rhs = _rs_gen(relative,:Target_Hreg)
    b = _rs_builder(:symmetry_antipode_source_Hreg,lhs,rhs;
        assumptions=[:bijective_antipode,:involutory_U,:nakayama_trivial])
    for id in (:relative_source_Hreg,:relative_antipode_Hreg,
               :relative_pack_unpack_Hreg,:relative_source_L,
               :relative_antipode_H,:relative_antipode_source_coordinates)
        _rs_first!(b,rules,id)
    end
    red = _rs_builder(:symmetry_antipode_source_Hreg_rhs,rhs,rhs;
        assumptions=[:bijective_antipode,:involutory_U,:nakayama_trivial])
    for id in (:relative_target_Hreg,:relative_target_L)
        _rs_first!(red,rules,id)
    end
    diagram_isomorphic(b.current,red.current) ||
        error("packed source-antipode reductions disagree")
    for i in length(red.steps):-1:1
        step = red.steps[i]
        relative.A3._apply_to_target_first!(b,rules,step.rule_id,
            :reverse,red.states[i])
    end
    _rs_keep!(rules,b)
end

"""The untyped WHITE-to-BLACK formula, derived in the nu=id scope."""
function relative_antipode_colour_raw_certificate!(rules,relative)
    s,t,m,tau = (_rs_gen(relative,id) for id in
        (:Source_Hreg,:Target_Hreg,:Mu_Hreg,:Antipode_Hreg))
    lhs = _rs_compose(_rs_tensor(s,t,_rs_id(:Hreg)),
        _rs_tensor(m,_rs_id(:Hreg)),m,tau)
    rhs = _rs_compose(_rs_perm([3,1,2],[:A,:A,:Hreg]),
        _rs_tensor(tau,_rs_id(:A),_rs_id(:A)),
        _rs_tensor(_rs_id(:Hreg),t,s),
        _rs_tensor(m,_rs_id(:Hreg)),m)
    b = _rs_builder(:symmetry_white_black_raw,lhs,rhs;
        assumptions=[:bijective_antipode,:involutory_U,:nakayama_trivial])
    for (id,dir) in ((:relative_antipode_antimultiplicative,:forward),
                     (:relative_antipode_antimultiplicative,:forward),
                     (:relative_antipode_target,:forward),
                     (:symmetry_antipode_source_Hreg,:forward),
                     (:relative_source_target_commute,:reverse),
                     (:associative_Hreg,:reverse))
        _rs_first!(b,rules,id;direction=dir)
    end
    _rs_keep!(rules,b)
end

"""The typed nu=id statement tau(white(r,h,r'))=black(r,tau(h),r')."""
function relative_antipode_colour_certificate!(rules, relative, white::TypedBimodule{White},
                                                black::TypedBimodule{Black}; twisted=false)
    twisted && throw(ArgumentError("general-nu WHITE to BLACK requires the pending NA2 proof"))
    _check_bimodule(rules, white)
    _check_bimodule(rules, black)
    white.wire === black.wire || throw(ArgumentError("different total-algebra wires"))
    wire = white.wire
    tau = _rs_gen(relative, :Antipode_Hreg)
    lhs = _rs_compose(_rs_perm([3,2,1],[:A,:A,:Hreg]),
        _rs_tensor(generator_diagram(white.right.operator;registry=wire.operators),_rs_id(:A)),
        _rs_perm([2,1],[:Hreg,:A]),
        generator_diagram(white.left.operator;registry=wire.operators),tau)
    rhs = _rs_compose(_rs_perm([3,1,2],[:A,:A,:Hreg]),
        _rs_tensor(tau,_rs_id(:A),_rs_id(:A)),_rs_perm([2,1,3],[:Hreg,:A,:A]),
        _rs_tensor(generator_diagram(black.left.operator;registry=wire.operators),_rs_id(:A)),
        generator_diagram(black.right.operator;registry=wire.operators))
    b = _rs_builder(:symmetry_white_black,lhs,rhs;
        assumptions=[:bijective_antipode,:involutory_U,:nakayama_trivial])
    for def in (white.left.definition,white.right.definition)
        _rs_first!(b,rules,def)
    end
    _rs_first!(b,rules,:associative_Hreg;direction=:reverse)
    _rs_first!(b,rules,:symmetry_white_black_raw)
    for def in (black.left.definition,black.right.definition)
        _rs_first!(b,rules,def;direction=:reverse)
    end
    return _rs_keep!(rules,b)
end

"""The coefficient map Theta(h,k;x,y)=rho(h)x rho(k)y, in A-product order."""
function relative_symmetry_coefficient2(relative, closure)
    _rs_compose(_rs_perm([1,3,2,4],[:Hreg,:Hreg,:A,:A]),
        _rs_tensor(closure.gen(:Closure_Act),closure.gen(:Closure_Act)),
        closure.gen(:M_A))
end

function _rs_observe2(d, relative, closure)
    _rs_compose(_rs_tensor(d,_rs_id(:A,:A)),
        relative_symmetry_coefficient2(relative,closure))
end

function _rs_recover2(d, relative, closure)
    inputs,outputs = diagram_boundary_objects(d)
    outputs == [:A] && inputs[end-1:end] == [:A,:A] ||
        throw(ArgumentError("two-coefficient arity"))
    raw = inputs[1:end-2]
    n = length(raw)
    _rs_compose(_rs_tensor(_rs_id(raw...),closure.gen(:Coev_UA),closure.gen(:Coev_UA)),
        _rs_perm(vcat(collect(1:n),[n+2,n+4,n+1,n+3]),vcat(raw,[:U,:A,:U,:A])),
        _rs_tensor(d,_rs_id(:U,:U)),
        _rs_tensor(closure.gen(:Closure_I),closure.gen(:Closure_P)),
        relative.projection2())
end

function relative_symmetry_reconstruction_certificate!(rules, relative, closure)
    lhs = _rs_recover2(relative_symmetry_coefficient2(relative,closure),relative,closure)
    b = _rs_builder(:symmetry_two_output_reconstruction,lhs,relative.projection2())
    closure.apply_first!(b,rules,:closure_Hreg_I_tensor;direction=:reverse)
    for _ in 1:2
        closure.apply_first!(b,rules,:closure_Hreg_matrix_coordinates;direction=:reverse)
    end
    for _ in 1:2
        closure.apply_first!(b,rules,:closure_Hreg_matrix_reconstruction)
    end
    _rs_keep!(rules,b)
end

function _rs_extensional2!(rules,relative,closure,id,lhs,rhs,coefficient_proof)
    b = _rs_builder(id,_rs_compose(lhs,relative.projection2()),
        _rs_compose(rhs,relative.projection2()))
    closure.apply_target!(b,rules,:symmetry_two_output_reconstruction,:reverse,
        _rs_recover2(_rs_observe2(lhs,relative,closure),relative,closure))
    closure.apply_first!(b,rules,coefficient_proof.theorem)
    closure.apply_target!(b,rules,:symmetry_two_output_reconstruction,:forward,
        b.expected_final)
    _rs_keep!(rules,b)
end

"""Prove that the explicit c formula respects the WHITE Pi2 balancing."""
function relative_symmetry_balancing_certificates!(rules,relative,closure)
    raw = relative_symmetry_raw(relative,closure)
    left,right = relative.balancing_representatives()
    lhs,rhs = _rs_compose(left,raw),_rs_compose(right,raw)
    l = _rs_builder(:symmetry_balancing_coefficients,
        _rs_observe2(lhs,relative,closure),_rs_observe2(rhs,relative,closure))
    rr = _rs_builder(:symmetry_balancing_rhs,
        _rs_observe2(rhs,relative,closure),_rs_observe2(rhs,relative,closure))
    for b in (l,rr)
        closure.apply_first!(b,rules,:closure_Hreg_symmetry_coefficients)
        closure.apply_first!(b,rules,:closure_Hreg_action_product)
    end
    closure.apply_first!(l,rules,:closure_Hreg_target_action)
    closure.apply_first!(rr,rules,:closure_Hreg_source_action)
    closure.apply_first!(l,rules,:associativity_A)
    closure.join_reductions(l,rr,rules)
    paired = _rs_keep!(rules,l)
    return (coefficient=paired, white=_rs_extensional2!(rules,relative,closure,
        :symmetry_balancing,lhs,rhs,paired))
end

"""Identify the old Pi2 relation with the typed WHITE actions by replay."""
function relative_symmetry_white_identifications!(rules,relative,
                                                  white::TypedBimodule{White})
    _check_bimodule(rules,white)
    typed = white_balancing_representatives(white)
    old = relative.balancing_representatives()
    proofs = ProofCertificate[]
    for (id,initial,expected,definition) in (
        (:symmetry_white_right_identification,typed[1],old[1],white.right.definition),
        (:symmetry_white_left_identification,typed[2],old[2],white.left.definition))
        b = _rs_builder(id,initial,expected;assumptions=Symbol[])
        _rs_first!(b,rules,definition)
        push!(proofs,_rs_keep!(rules,b))
    end
    return proofs
end

"""Define c on Pi2 only after replaying its typed WHITE balancing witness."""
function register_relative_symmetry!(rules,relative,closure,
                                    well_definedness::ProofCertificate,
                                    white::TypedBimodule{White};
                                    operator=:Relative_Symmetry)
    _check_bimodule(rules,white)
    typed = white_balancing_representatives(white)
    old = relative.balancing_representatives()
    for (id,raw_typed,raw_old) in (
        (:symmetry_white_right_identification,typed[1],old[1]),
        (:symmetry_white_left_identification,typed[2],old[2]))
        haskey(rules.rules,id) && rules.rules[id].kind===:derived ||
            throw(ArgumentError("missing typed WHITE balancing witness $id"))
        witness = rules.rules[id].certificate
        diagram_isomorphic(witness.initial,raw_typed) &&
            diagram_isomorphic(witness.expected_final,raw_old) ||
            throw(ArgumentError("WHITE witness $id belongs to different actions"))
        relative_symmetry_foundation(rules,witness)
    end
    relation = rules.rules[:relative_balancing]
    relation.kind===:quotient_relation && relation.certificate.projection===:Pi2 ||
        throw(ArgumentError("Pi2 is not the WHITE quotient"))
    diagram_isomorphic(relation.certificate.raw_lhs,old[1]) &&
        diagram_isomorphic(relation.certificate.raw_rhs,old[2]) ||
        throw(ArgumentError("Pi2 balancing order differs from WHITE"))
    spec = OperatorSpec(operator,1,1;input_objects=[:Hreg2],
        output_objects=[:Hreg2],leg_order_policy=:explicit_ports)
    has_operator(closure.REGISTRY,operator) || register!(closure.REGISTRY,spec)
    body = _rs_compose(relative_symmetry_raw(relative,closure),relative.projection2())
    has_operator(body.registry,operator) || register!(body.registry,spec)
    register_quotient_definition!(rules,Symbol(operator,:_definition),:Pi2,
        operator,body,[well_definedness];assumptions=(:bijective_antipode,))
end

function relative_symmetry_diagonal_certificate!(rules,relative,closure)
    lhs = _rs_observe2(relative.diagonal_left_action_representative(),relative,closure)
    rhs = _rs_compose(_rs_tensor(_rs_id(:Hreg),
        relative_symmetry_coefficient2(relative,closure)),closure.gen(:Closure_Act))
    l = _rs_builder(:symmetry_diagonal_coefficients,lhs,rhs)
    rr = _rs_builder(:symmetry_diagonal_rhs,rhs,rhs)
    for b in (l,rr)
        closure.closure_expand!(b,rules,(:closure_Hreg_action_product,
            :closure_Hreg_action,:relative_coproduct_Hreg,
            :relative_pack_unpack_Hreg))
        closure.structural_units!(b,rules)
    end
    closure.apply_first!(rr,rules,:delta_multiplicativity_A)
    closure.apply_first!(rr,rules,:pair_product_A)
    closure.apply_first!(l,rules,:associativity_A)
    closure.join_reductions(l,rr,rules)
    _rs_keep!(rules,l)
end

function _rs_black_gate!(rules,relative,coproduct::TakeuchiCoproduct,typed_rules)
    coproduct.operator === :Delta_Hreg ||
        throw(ArgumentError("relative symmetry requires Delta_Hreg"))
    space = coproduct.codomain
    (space.ambient.module_.wire.base,space.ambient.module_.wire.total,
        space.ambient.quotient) == (:A,:Hreg,:Hreg2) ||
        throw(ArgumentError("BLACK Takeuchi must sit inside WHITE Hreg2"))
    _check_takeuchi_space(typed_rules,space)
    replay_certificate(coproduct.certificate,typed_rules).valid ||
        throw(ArgumentError("BLACK Takeuchi certificate does not replay"))
    for id in (:relative_coproduct_Hreg,:relative_source_Hreg,
               :relative_target_Hreg)
        local_rule = get(rules.rules,id,nothing)
        typed_rule = get(typed_rules.rules,id,nothing)
        local_rule !== nothing && typed_rule !== nothing &&
            diagram_isomorphic(local_rule.lhs,typed_rule.lhs) &&
            diagram_isomorphic(local_rule.rhs,typed_rule.rhs) ||
            throw(ArgumentError("typed BLACK setup has a different $id"))
    end
    descent = get(rules.rules,:relative_diagonal_action_descent,nothing)
    expected = relative.diagonal_action_descent_equation()
    descent !== nothing && descent.kind===:derived &&
        diagram_isomorphic(descent.lhs,expected.lhs.diagram) &&
        diagram_isomorphic(descent.rhs,expected.rhs.diagram) &&
        replay_certificate(descent.certificate,rules).valid ||
        throw(ArgumentError("BLACK diagonal action has not descended to WHITE Pi2"))
    return nothing
end

function relative_symmetry_linearity_certificates!(rules,relative,closure,
                                                   coproduct::TakeuchiCoproduct,
                                                   typed_rules)
    _rs_black_gate!(rules,relative,coproduct,typed_rules)
    raw = relative_symmetry_raw(relative,closure)
    diag = relative.diagonal_left_action_representative()
    lhs = _rs_compose(diag,raw)
    rhs = _rs_compose(_rs_tensor(_rs_id(:Hreg),raw),diag)
    l = _rs_builder(:symmetry_linearity_coefficients,
        _rs_observe2(lhs,relative,closure),_rs_observe2(rhs,relative,closure))
    rr = _rs_builder(:symmetry_linearity_rhs,
        _rs_observe2(rhs,relative,closure),_rs_observe2(rhs,relative,closure))
    closure.apply_first!(l,rules,:closure_Hreg_symmetry_coefficients)
    closure.apply_first!(l,rules,:symmetry_diagonal_coefficients)
    closure.apply_first!(rr,rules,:symmetry_diagonal_coefficients)
    closure.apply_first!(rr,rules,:closure_Hreg_symmetry_coefficients)
    closure.join_reductions(l,rr,rules)
    paired = _rs_keep!(rules,l)
    return (coefficient=paired,white=_rs_extensional2!(rules,relative,closure,
        :symmetry_linearity,lhs,rhs,paired))
end

function relative_symmetry_square_certificates!(rules,relative,closure)
    raw = relative_symmetry_raw(relative,closure)
    lhs = _rs_compose(raw,raw)
    rhs = _rs_id(:Hreg,:Hreg)
    b = _rs_builder(:symmetry_square_coefficients,
        _rs_observe2(lhs,relative,closure),_rs_observe2(rhs,relative,closure))
    for _ in 1:2
        closure.apply_first!(b,rules,:closure_Hreg_symmetry_coefficients)
    end
    paired = _rs_keep!(rules,b)
    return (coefficient=paired,white=_rs_extensional2!(rules,relative,closure,
        :symmetry_square,lhs,rhs,paired))
end

function _rs_right_actions2(relative)
    _rs_compose(_rs_perm([1,3,2,4],fill(:Hreg,4)),
        _rs_tensor(_rs_id(:Hreg),_rs_gen(relative,:Antipode_Hreg),
            _rs_id(:Hreg),_rs_gen(relative,:Antipode_Hreg)),
        _rs_tensor(_rs_gen(relative,:Mu_Hreg),_rs_gen(relative,:Mu_Hreg)))
end

function _rs_expand_coupon!(builder,rules,closure)
    rule = rules.rules[:closure_Hreg_action_product]
    vertex = only(v.id for v in values(rule.lhs.vertices) if v.operator===:Mu_Hreg)
    matches = filter(find_matches(rule.lhs,builder.current)) do match
        product = match.vertex_map[vertex]
        edge = builder.current.edges[local_leg_order(builder.current,product).inputs[2].edge]
        edge.from.kind===VertexOwner &&
            builder.current.vertices[edge.from.id].operator===:Antipode_Hreg
    end
    isempty(matches) && error("right coupon action occurrence missing")
    apply_rule!(builder,rules,rule.id,:forward,first(matches))
end

"""Naturality for R_{tau(a)} and R_{tau(b)} with free a,b.

Since tau is bijective under the declared bijective_antipode hypothesis, these
are every right multiplication R_x and R_y; no finite basis is sampled.
"""
function relative_symmetry_naturality_certificates!(rules,relative,closure)
    raw = relative_symmetry_raw(relative,closure)
    lhs = _rs_compose(_rs_right_actions2(relative),raw)
    rhs = _rs_compose(_rs_tensor(raw,_rs_id(:Hreg,:Hreg)),
        _rs_perm([1,2,4,3],fill(:Hreg,4)),_rs_right_actions2(relative))
    l = _rs_builder(:symmetry_coupon_naturality_coefficients,
        _rs_observe2(lhs,relative,closure),_rs_observe2(rhs,relative,closure))
    rr = _rs_builder(:symmetry_coupon_naturality_rhs,
        _rs_observe2(rhs,relative,closure),_rs_observe2(rhs,relative,closure))
    closure.apply_first!(l,rules,:closure_Hreg_symmetry_coefficients)
    for b in (l,rr), _ in 1:2
        _rs_expand_coupon!(b,rules,closure)
    end
    closure.apply_first!(rr,rules,:closure_Hreg_symmetry_coefficients)
    closure.join_reductions(l,rr,rules)
    paired = _rs_keep!(rules,l)
    return (coefficient=paired,white=_rs_extensional2!(rules,relative,closure,
        :symmetry_coupon_naturality,lhs,rhs,paired))
end

"""Replay tau^2=id on Hreg, using the existing bead-coordinate turn proof.

This supplies surjectivity of tau for interpreting coupon naturality as a
statement about every right multiplication. No NA2 rule is imported.
"""
function relative_antipode_involution_certificate!(rules,relative,closure,beads)
    haskey(rules.rules,:relative_antipode_U_generator) ||
        relative.antipode_U_generator_certificates!(rules)
    for eq in beads.definition_equations()
        eq.name in (:bead_pack_unpack,:bead_unpack_pack) || continue
        haskey(rules.rules,eq.name) || register_declared_equation!(rules,
            eq.name,eq.lhs.diagram,eq.rhs.diagram;role=:type_isomorphism)
    end
    haskey(rules.rules,:bead_antipode) ||
        beads.packed_operation_certificates!(rules)
    haskey(rules.rules,:bead_turn_involution) ||
        beads.turn_involution_certificate(rules)
    tau = _rs_gen(relative,:Antipode_Hreg)
    b = _rs_builder(:symmetry_total_antipode_square,
        _rs_compose(tau,tau),_rs_id(:Hreg);
        assumptions=[:bijective_antipode,:involutory_U,:nakayama_trivial])
    closure.closure_expand!(b,rules,(:relative_antipode_Hreg,
        :relative_pack_unpack_Hreg,:relative_antipode_H))
    closure.apply_first!(b,rules,:bead_turn_involution)
    closure.apply_first!(b,rules,:relative_unpack_pack_Hreg)
    _rs_keep!(rules,b)
end

"""Naturality for arbitrary R_a and R_b on the WHITE quotient.

Insert tau^2=id on each free coupon input, apply the replayed naturality
for R_{tau(a)}, then cancel tau^2. This step needs the minimal-scope
involution; the R_{tau(a)} certificate itself needs only bijective antipode.
"""
function relative_symmetry_all_right_naturality_certificate!(rules,relative,closure)
    for id in (:symmetry_total_antipode_square,:symmetry_coupon_naturality)
        rule = get(rules.rules,id,nothing)
        rule !== nothing && rule.kind===:derived ||
            throw(ArgumentError("missing replayed right-coupon prerequisite $id"))
        relative_symmetry_foundation(rules,rule.certificate)
    end
    tau,m = (_rs_gen(relative,id) for id in (:Antipode_Hreg,:Mu_Hreg))
    unit = _rs_id(:Hreg)
    c = relative_symmetry_raw(relative,closure)
    q = relative.projection2()
    perm = _rs_perm([1,3,2,4],fill(:Hreg,4))
    square = _rs_compose(tau,tau)
    act(a,b) = _rs_compose(perm,
        _rs_tensor(unit,a ? square : unit,unit,b ? square : unit),
        _rs_tensor(m,m))
    up(a,b) = _rs_compose(act(a,b),c,q)
    down(a,b) = _rs_compose(_rs_tensor(c,unit,unit),
        _rs_perm([1,2,4,3],fill(:Hreg,4)),act(a,b),q)
    pre = _rs_tensor(unit,unit,tau,tau)
    tau_up = _rs_compose(pre,_rs_right_actions2(relative),c,q)
    tau_down = _rs_compose(pre,_rs_tensor(c,unit,unit),
        _rs_perm([1,2,4,3],fill(:Hreg,4)),_rs_right_actions2(relative),q)
    diagram_isomorphic(up(true,true),tau_up) &&
        diagram_isomorphic(down(true,true),tau_down) ||
        error("tau coupon substitution has inconsistent leg order")
    b = _rs_builder(:symmetry_coupon_naturality_all,
        up(false,false),down(false,false);
        assumptions=[:bijective_antipode,:involutory_U,:nakayama_trivial])
    for target in (up(true,false),up(true,true))
        apply_rule_to_target!(b,rules,:symmetry_total_antipode_square,:reverse,target)
    end
    apply_rule_to_target!(b,rules,:symmetry_coupon_naturality,:forward,tau_down)
    for target in (down(true,false),down(false,false))
        apply_rule_to_target!(b,rules,:symmetry_total_antipode_square,:forward,target)
    end
    _rs_keep!(rules,b)
end

"""Audit exactly which assumptions each intrinsic certificate actually uses."""
function relative_symmetry_foundation(rules, proof)
    replay = replay_certificate(proof,rules)
    replay.valid || error("symmetry replay failed: $(replay.reason)")
    foundation = certificate_foundation(proof,rules)
    any(id->rules.rules[id].kind===:unproved,foundation) &&
        error("symmetry has asserted proof debt")
    return (assumptions=proof.declared_assumptions,foundation=foundation)
end

"""The inverse W coupon also commutes with the BLACK diagonal left action.
Its proof is the same two associativity moves as the positive D2 coupon.
"""
function relative_inverse_D2_linearity_certificate!(rules,relative)
    inverse = relative.D2_inverse_representative()
    action = relative.diagonal_left_action_representative()
    lhs = _rs_compose(action,inverse,relative.projection2())
    rhs = _rs_compose(_rs_tensor(_rs_id(:Hreg),inverse),action,
        relative.projection2())
    b = _rs_builder(:symmetry_D2_inverse_diagonal_linearity,lhs,rhs)
    for _ in 1:2
        _rs_first!(b,rules,:associative_Hreg)
    end
    _rs_keep!(rules,b)
end

"""Register D2(W) or D2(W^-1) on the WHITE quotient after descent."""
function register_relative_D2!(rules,relative;inverse=false)
    operator = inverse ? :Relative_D2_Inverse : :Relative_D2
    id = Symbol(operator,:_definition)
    raw = inverse ? relative.D2_inverse_representative() : relative.D2_representative()
    descent = inverse ? :relative_D2_inverse_descent : :relative_D2_descent
    spec = OperatorSpec(operator,1,1;input_objects=[:Hreg2],
        output_objects=[:Hreg2],leg_order_policy=:explicit_ports)
    body = _rs_compose(raw,relative.projection2())
    has_operator(body.registry,operator) || register!(body.registry,spec)
    register_quotient_definition!(rules,id,:Pi2,operator,body,
        [rules.rules[descent].certificate];assumptions=(:bijective_antipode,))
end

"""Positive X is D2(W) after c; W7 negative X is c after D2(W^-1).

Both squares are proved on representatives after the WHITE projection. The
BLACK Takeuchi predicate for Delta_H is a prerequisite on the caller's
registry; no new diagonal-action axiom is inserted here.
"""
function relative_vertex_linearity_certificate!(rules,relative,closure,
                                                coproduct::TakeuchiCoproduct,
                                                typed_rules;sign=:positive)
    _rs_black_gate!(rules,relative,coproduct,typed_rules)
    _rs_vertex_linearity_core!(rules,relative,closure;sign)
end

function _rs_vertex_linearity_core!(rules,relative,closure;sign=:positive)
    sign in (:positive,:negative) || throw(ArgumentError("vertex sign"))
    raw_c = relative_symmetry_raw(relative,closure)
    raw_d = sign===:positive ? relative.D2_representative() :
        relative.D2_inverse_representative()
    raw = sign===:positive ? _rs_compose(raw_c,raw_d) :
        _rs_compose(raw_d,raw_c)
    action = relative.diagonal_left_action_representative()
    # A reverse quotient-definition rewrite inserts its atomic operator into
    # the host. Each composed diagram carries its own operator registry.
    for registry in (action.registry,raw_c.registry,raw_d.registry)
        for operator in (:Relative_Symmetry,:Relative_D2,:Relative_D2_Inverse)
            has_operator(registry,operator) || register!(registry,
                OperatorSpec(operator,1,1;input_objects=[:Hreg2],
                    output_objects=[:Hreg2],leg_order_policy=:explicit_ports))
        end
    end
    lhs = _rs_compose(action,raw,relative.projection2())
    rhs = _rs_compose(_rs_tensor(_rs_id(:Hreg),raw),action,
        relative.projection2())
    id = sign===:positive ? :symmetry_positive_vertex_linearity :
        :symmetry_negative_vertex_linearity
    b = _rs_builder(id,lhs,rhs)
    if sign===:positive
        _rs_first!(b,rules,:Relative_D2_definition;direction=:reverse)
        _rs_first!(b,rules,:symmetry_linearity)
        _rs_first!(b,rules,:Relative_D2_definition)
        _rs_first!(b,rules,:relative_D2_diagonal_linearity)
    else
        _rs_first!(b,rules,:Relative_Symmetry_definition;direction=:reverse)
        _rs_first!(b,rules,:symmetry_D2_inverse_diagonal_linearity)
        _rs_first!(b,rules,:Relative_Symmetry_definition)
        _rs_first!(b,rules,:symmetry_linearity)
    end
    _rs_keep!(rules,b)
end

"""Literal W7 port routing before WHITE projection.

For an all-up negative crossing W7 sends W^-1 factor 1 to the left strand
and factor 2 to the right, then applies c. The all-up positive crossing
sends the W factors in the opposite order; coupon naturality relates that
physical representative to D2(W) after c.
"""
function relative_W7_vertex_raw(relative,closure,beads;
                                lower=(:up,:up),sign=:positive)
    data = closure.physical_vertex_data(beads;lower,sign)
    legs = data.lower_position_to_W_factor
    w = _rs_compose(sign===:negative ?
        beads.A3.W_inverse_candidate() : beads.A3.W(),relative.pack_pair())
    _rs_compose(_rs_tensor(_rs_id(:Hreg,:Hreg),w),
        _rs_perm([1,2+legs[1],2,2+legs[2]],fill(:Hreg,4)),
        _rs_tensor(_rs_id(:Hreg),relative.gen(:Antipode_Hreg),
            _rs_id(:Hreg),relative.gen(:Antipode_Hreg)),
        _rs_tensor(relative.gen(:Mu_Hreg),relative.gen(:Mu_Hreg)),
        relative_symmetry_raw(relative,closure))
end

"""Replay the W7 physical-port representative against the chosen X sign.

Positive uses one free-coupon naturality step, preserving the shared W cup;
negative is a literal ordered diagram isomorphism. Both endpoints are after
the WHITE Pi2 projection. No numeric provider decides the equality.
"""
function relative_W7_alignment_certificate!(rules,relative,closure,beads;
                                            sign=:positive)
    sign in (:positive,:negative) || throw(ArgumentError("vertex sign"))
    c = relative_symmetry_raw(relative,closure)
    physical = _rs_compose(relative_W7_vertex_raw(relative,closure,beads;
        lower=(:up,:up),sign),relative.projection2())
    standard = sign===:positive ?
        _rs_compose(c,relative.D2_representative(),relative.projection2()) :
        _rs_compose(relative.D2_inverse_representative(),c,relative.projection2())
    id = sign===:positive ? :symmetry_W7_positive_alignment :
        :symmetry_W7_negative_alignment
    b = _rs_builder(id,physical,standard)
    if sign===:positive
        _rs_first!(b,rules,:symmetry_coupon_naturality)
        _rs_first!(b,rules,:relative_W_Hreg;direction=:reverse)
    end
    _rs_keep!(rules,b)
end

"""The downward physical strand is the relative dual of H_reg.

It is realized on the same Hreg wire using the existing Frobenius evaluation
and coevaluation. A bead crossing a turn is transposed by tau=S_H; the two
Fock mates, Hreg evaluation mate, and WHITE-to-BLACK theorem pin that convention. Thus
the up/down symmetry has the same raw c as the up/up symmetry, with the
downward leg interpreted through these replayed duality maps. This is the
self-dual Hreg realization, without a separate downward wire type.
"""
struct RelativeDownwardDual
    up::Symbol
    down::Symbol
    action::Symbol
    turn::Symbol
    colour_swap::Symbol
    evaluation::Symbol
    coevaluation::Symbol
    mixed_symmetry::Symbol
    linearity::ProofCertificate
    witnesses::Vector{ProofCertificate}
end

function certify_relative_downward_dual(rules;
                                        colour_swap=:symmetry_white_black,
                                        mixed_linearity=:symmetry_linearity)
    symmetry = get(rules.rules,:Relative_Symmetry_definition,nothing)
    symmetry !== nothing && symmetry.kind===:quotient_definition ||
        throw(ArgumentError("downward symmetry lacks its WHITE quotient definition"))
    needed = (:closure_Hreg_evaluation_linearity,
        :closure_Hreg_coevaluation_linearity,
        :closure_Hreg_triangle_left,:closure_Hreg_triangle_right,
        :closure_Hreg_evaluation_mate,
        :closure_antipode_cap_mate,:closure_antipode_cup_mate,
        colour_swap,mixed_linearity)
    witnesses = ProofCertificate[]
    for id in needed
        rule = get(rules.rules,id,nothing)
        rule !== nothing && rule.kind===:derived ||
            throw(ArgumentError("missing downward dual witness $id"))
        proof = rule.certificate
        relative_symmetry_foundation(rules,proof)
        push!(witnesses,proof)
    end
    base = rules.rules[mixed_linearity].certificate
    b = _rs_builder(:symmetry_up_down_linearity,base.initial,
        base.expected_final;assumptions=collect(base.declared_assumptions))
    _rs_first!(b,rules,mixed_linearity)
    mixed = _rs_keep!(rules,b)
    return RelativeDownwardDual(:Hreg,:Hreg,:Mu_Hreg,:Antipode_Hreg,
        colour_swap,:Closure_Ev,:Closure_Coev,
        :Relative_Symmetry,mixed,witnesses)
end
