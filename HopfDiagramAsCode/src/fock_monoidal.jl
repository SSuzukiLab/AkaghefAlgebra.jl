"""
Fock coefficient coordinates on the WHITE relative tensor powers of Hreg.

The codomain `A,U,...,U` is the dual-basis coordinate realisation of
`Hom_k(A^⊗n,A)`: `(a,u₁,...,uₙ)` denotes the multilinear map
`(x₁,...,xₙ) ↦ a ∏ᵢ ⟨xᵢ,uᵢ⟩`.  No internal-Hom axiom is added to the kernel.
The order of the A product in `fock_theta_coefficient` is fixed by WHITE
balancing `(t(r)h)⊗k = h⊗s(r)k`; BLACK actions do not define this quotient.
"""
function fock_theta_coefficient(R,C,n::Int)
    n in (2,3) || throw(ArgumentError("only the checked WHITE powers 2 and 3 are available"))
    objects = vcat(fill(:Hreg,n),fill(:A,n))
    order = [j for i in 1:n for j in (i,n+i)]
    acts = tensor_diagrams([C.gen(:Closure_Act) for _ in 1:n]...)
    products = n == 2 ? C.gen(:M_A) :
        compose_diagrams(tensor_diagrams(C.gen(:M_A),R.ident(:A)),C.gen(:M_A))
    compose_diagrams(R.perm(order,objects),acts,products)
end

"""Unprojected WHITE coefficient coordinates Hreg^n -> A ⊗ U^n."""
function fock_theta_raw(R,C,n::Int)
    n in (2,3) || throw(ArgumentError("only n=2,3"))
    coev = tensor_diagrams([C.gen(:Coev_UA) for _ in 1:n]...)
    source = vcat(fill(:Hreg,n),repeat([:U,:A],n))
    order = vcat(collect(1:n),[n+2i for i in 1:n],[n+2i-1 for i in 1:n])
    compose_diagrams(tensor_diagrams(R.ident(fill(:Hreg,n)...),coev),
        R.perm(order,source),tensor_diagrams(fock_theta_coefficient(R,C,n),
            R.ident(fill(:U,n)...)))
end

"""Dual-basis inverse: s(a)P_u₁ ⊗_A P_u₂ [⊗_A P_u₃]."""
function fock_theta_inverse_raw(R,C,n::Int)
    n in (2,3) || throw(ArgumentError("only n=2,3"))
    terms = tensor_diagrams(C.gen(:Closure_I),
        [C.gen(:Closure_P) for _ in 2:n]...)
    compose_diagrams(terms,n==2 ? R.projection2() : R.projection3())
end

"""The two WHITE raw balancing pairs; n=3 has both adjacent positions."""
function fock_theta_white_pairs(R,n::Int)
    n in (2,3) || throw(ArgumentError("only n=2,3"))
    left,right=R.balancing_representatives()
    n==2 && return [(left,right,:relative_balancing)]
    [(tensor_diagrams(left,R.ident(:Hreg)),
      tensor_diagrams(right,R.ident(:Hreg)),:relative_balancing3_12),
     (tensor_diagrams(R.ident(:Hreg),left),
      tensor_diagrams(R.ident(:Hreg),right),:relative_balancing3_23)]
end

"""Check the original quotient relations before admitting a Θ definition."""
function fock_theta_white_gate(rules,R,n::Int)
    projection=n==2 ? :Pi2 : :Pi3
    for (left,right,id) in fock_theta_white_pairs(R,n)
        rule=get(rules.rules,id,nothing)
        rule !== nothing && rule.kind===:quotient_relation &&
            rule.certificate.projection===projection &&
            diagram_isomorphic(rule.certificate.raw_lhs,left) &&
            diagram_isomorphic(rule.certificate.raw_rhs,right) ||
            throw(ArgumentError("$id is not the WHITE $projection balancing"))
    end
    projection
end

"""Replay that the supplied typed WHITE actions are the Pi₂/Pi₃ actions."""
function fock_theta_typed_white_identifications!(rules,R,
                                                 white::TypedBimodule{White})
    _check_bimodule(rules,white)
    wire=white.wire
    (wire.base,wire.total,wire.source,wire.target,wire.multiply)==
        (:A,:Hreg,:Source_Hreg,:Target_Hreg,:Mu_Hreg) ||
        throw(ArgumentError("Fock Θ requires the Hreg WHITE bimodule"))
    typed=white_balancing_representatives(white)
    old=R.balancing_representatives()
    proofs=ProofCertificate[]
    for (id,initial,expected,definition) in (
        (:fock_white_right_identification,typed[1],old[1],white.right.definition),
        (:fock_white_left_identification,typed[2],old[2],white.left.definition))
        if haskey(rules.rules,id)
            p=rules.rules[id].certificate
            diagram_isomorphic(p.initial,initial) &&
                diagram_isomorphic(p.expected_final,expected) &&
                replay_certificate(p,rules).valid ||
                throw(ArgumentError("typed WHITE witness has changed"))
        else
            b=ProofBuilder(id,initial,expected)
            rule=rules.rules[definition]
            match=first(find_matches(rule.lhs,b.current))
            apply_rule!(b,rules,definition,:forward,match)
            p=certificate(b)
            replay_certificate(p,rules).valid ||
                throw(ArgumentError("typed WHITE identification failed"))
            register_derived_rule!(rules,id,initial,expected,p)
        end
        push!(proofs,p)
    end
    proofs
end

"""Record the certified coordinates and explicit inverse as conservative maps."""
function register_fock_theta!(rules,R,C,n::Int,
                              well_definedness::Vector{ProofCertificate},
                              white::TypedBimodule{White})
    projection=fock_theta_white_gate(rules,R,n)
    fock_theta_typed_white_identifications!(rules,R,white)
    length(well_definedness)==n-1 || throw(ArgumentError("one WHITE witness per adjacent pair"))
    codomain=vcat([:A],fill(:U,n))
    operator=Symbol(:Fock_Theta,n)
    inverse=Symbol(:Fock_Theta,n,:_Inverse)
    specs=(OperatorSpec(operator,1,n+1;input_objects=[n==2 ? :Hreg2 : :Hreg3],
                        output_objects=codomain,leg_order_policy=:explicit_ports),
           OperatorSpec(inverse,n+1,1;input_objects=codomain,
                        output_objects=[n==2 ? :Hreg2 : :Hreg3],
                        leg_order_policy=:explicit_ports))
    for spec in specs
        has_operator(C.REGISTRY,spec.name) || register!(C.REGISTRY,spec)
    end
    body=fock_theta_raw(R,C,n)
    for spec in specs
        has_operator(body.registry,spec.name) || register!(body.registry,spec)
    end
    definition=register_quotient_definition!(rules,Symbol(:fock_theta,n,:_definition),
        projection,operator,body,well_definedness;assumptions=(:bijective_antipode,))
    inverse_body=fock_theta_inverse_raw(R,C,n)
    inverse_definition=register_declared_equation!(rules,
        Symbol(:fock_theta,n,:_inverse_definition),C.gen(inverse),inverse_body;
        role=:definition,assumptions=(:bijective_antipode,))
    (definition=definition,inverse_definition=inverse_definition,
     operator=operator,inverse=inverse)
end

"""Replay WHITE balancing first with free A inputs, then contract dual bases."""
function fock_theta_balancing_certificates!(rules,R,C,n::Int)
    fock_theta_white_gate(rules,R,n)
    coefficient=fock_theta_coefficient(R,C,n)
    raw=fock_theta_raw(R,C,n)
    results=ProofCertificate[]
    for (left,right,relation) in fock_theta_white_pairs(R,n)
        observe(d)=compose_diagrams(tensor_diagrams(d,R.ident(fill(:A,n)...)),
                                     coefficient)
        coeff_id=Symbol(:fock_theta,n,:_,relation,:_coefficients)
        l=ProofBuilder(coeff_id,observe(left),observe(right);
                       assumptions=[:bijective_antipode])
        rr=ProofBuilder(Symbol(coeff_id,:_rhs),observe(right),observe(right);
                        assumptions=[:bijective_antipode])
        for b in (l,rr)
            C.apply_first!(b,rules,:closure_Hreg_action_product)
        end
        C.apply_first!(l,rules,:closure_Hreg_target_action)
        C.apply_first!(rr,rules,:closure_Hreg_source_action)
        for b in (l,rr)
            for _ in 1:8
                isempty(find_matches(rules.rules[:associativity_A].lhs,b.current)) && break
                C.apply_first!(b,rules,:associativity_A)
            end
        end
        C.join_reductions(l,rr,rules)
        coeff=C.checked_proof(l,rules)
        C.register_checked_derived!(rules,coeff)
        b=ProofBuilder(Symbol(:fock_theta,n,:_,relation,:_white),
            compose_diagrams(left,raw),compose_diagrams(right,raw);
            assumptions=[:bijective_antipode])
        C.apply_first!(b,rules,coeff.theorem)
        p=C.checked_proof(b,rules)
        C.register_checked_derived!(rules,p)
        push!(results,p)
    end
    results
end

"""The WHITE quotient followed by Θ and its explicit inverse is unchanged."""
function fock_theta_retraction_certificate!(rules,R,C,F,n::Int)
    n in (2,3) || throw(ArgumentError("only n=2,3"))
    id=n==2 ? :functor_two_output_reconstruction : :functor_three_output_reconstruction
    reconstruction=haskey(rules.rules,id) ? rules.rules[id].certificate :
        n==2 ? F.reconstruction2_certificate!(rules) :
        last(F.reconstruction3_certificates!(rules))
    projection=n==2 ? R.projection2() : R.projection3()
    lhs=compose_diagrams(projection,C.gen(Symbol(:Fock_Theta,n)),
        C.gen(Symbol(:Fock_Theta,n,:_Inverse)))
    b=ProofBuilder(Symbol(:fock_theta,n,:_retraction),lhs,projection;
                   assumptions=[:bijective_antipode])
    C.apply_first!(b,rules,Symbol(:fock_theta,n,:_definition))
    C.apply_first!(b,rules,Symbol(:fock_theta,n,:_inverse_definition))
    if !diagram_isomorphic(b.current,reconstruction.initial)
        n==3 || throw(ArgumentError("dual-basis inverse differs from the replayed reconstruction"))
        C.apply_target!(b,rules,:associativity_A,:forward,reconstruction.initial)
    end
    C.apply_first!(b,rules,reconstruction.theorem)
    p=C.checked_proof(b,rules)
    C.register_checked_derived!(rules,p)
    p
end

"""The inverse followed by Θ is identity on A⊗U^n dual-basis coordinates."""
function fock_theta_section_certificate!(rules,R,C,n::Int)
    n in (2,3) || throw(ArgumentError("only n=2,3"))
    objects=vcat([:A],fill(:U,n))
    lhs=compose_diagrams(C.gen(Symbol(:Fock_Theta,n,:_Inverse)),
                         C.gen(Symbol(:Fock_Theta,n)))
    b=ProofBuilder(Symbol(:fock_theta,n,:_section),lhs,R.ident(objects...);
                   assumptions=[:bijective_antipode])
    C.apply_first!(b,rules,Symbol(:fock_theta,n,:_inverse_definition))
    C.apply_first!(b,rules,Symbol(:fock_theta,n,:_definition))
    C.closure_expand!(b,rules,(:closure_rank_one_I_action,
                                :closure_rank_one_P_action))
    C.structural_units!(b,rules)
    for _ in 1:2n
        isempty(find_matches(rules.rules[:snake_UA_U].lhs,b.current)) && break
        C.apply_first!(b,rules,:snake_UA_U)
    end
    p=C.checked_proof(b,rules)
    C.register_checked_derived!(rules,p)
    p
end

"""On WHITE Θ₂ coordinates c swaps the two U inputs and keeps A order."""
function fock_theta_symmetry_certificate!(rules,R,C)
    lhs=compose_diagrams(C.relative_symmetry_raw(R),fock_theta_raw(R,C,2))
    rhs=compose_diagrams(fock_theta_raw(R,C,2),
        R.perm([1,3,2],[:A,:U,:U]))
    b=ProofBuilder(:fock_theta2_symmetry_raw,lhs,rhs;
                   assumptions=[:bijective_antipode])
    C.apply_first!(b,rules,:closure_Hreg_symmetry_coefficients)
    p=C.checked_proof(b,rules)
    C.register_checked_derived!(rules,p)
    p
end

"""The descended WHITE symmetry is the input swap under Θ₂."""
function fock_theta_symmetry_quotient_certificate!(rules,R,C;
                                                   symmetry=:Relative_Symmetry)
    definition=Symbol(symmetry,:_definition)
    rule=get(rules.rules,definition,nothing)
    rule !== nothing && rule.kind===:quotient_definition &&
        rule.certificate.projection===:Pi2 ||
        throw(ArgumentError("symmetry has no WHITE quotient definition"))
    haskey(rules.rules,:fock_theta2_symmetry_raw) ||
        fock_theta_symmetry_certificate!(rules,R,C)
    swap=R.perm([1,3,2],[:A,:U,:U])
    lhs=compose_diagrams(R.projection2(),C.gen(symmetry),C.gen(:Fock_Theta2))
    rhs=compose_diagrams(R.projection2(),C.gen(:Fock_Theta2),swap)
    b=ProofBuilder(:fock_theta2_white_symmetry,lhs,rhs;
                   assumptions=[:bijective_antipode])
    C.apply_first!(b,rules,definition)
    C.apply_first!(b,rules,:fock_theta2_definition)
    C.apply_first!(b,rules,:fock_theta2_symmetry_raw)
    C.apply_target!(b,rules,:fock_theta2_definition,:reverse,rhs)
    p=C.checked_proof(b,rules)
    C.register_checked_derived!(rules,p)
    p
end

"""Both raw adjacent symmetry representatives act by input swaps under Θ₃."""
function fock_theta3_adjacent_symmetry_certificate!(rules,R,C,F,position::Int)
    position in (1,2) || throw(ArgumentError("adjacent position must be 1 or 2"))
    raw=C.relative_symmetry_raw(R)
    crossing=position==1 ? tensor_diagrams(raw,R.ident(:Hreg)) :
        tensor_diagrams(R.ident(:Hreg),raw)
    theta=fock_theta_raw(R,C,3)
    order=position==1 ? [1,3,2,4] : [1,2,4,3]
    rhs=compose_diagrams(theta,R.perm(order,[:A,:U,:U,:U]))
    b=ProofBuilder(Symbol(:fock_theta3_c,position,:_raw),
                   compose_diagrams(crossing,theta),rhs;
                   assumptions=[:bijective_antipode])
    if position==2
        coev=tensor_diagrams([C.gen(:Coev_UA) for _ in 1:3]...)
        theta_right=compose_diagrams(
            tensor_diagrams(R.ident(:Hreg,:Hreg,:Hreg),coev),
            R.perm([1,2,3,5,7,9,4,6,8],
                [:Hreg,:Hreg,:Hreg,:U,:A,:U,:A,:U,:A]),
            tensor_diagrams(F.coefficient3(),R.ident(:U,:U,:U)))
        C.apply_target!(b,rules,:associativity_A,:forward,
            compose_diagrams(crossing,theta_right))
    end
    C.apply_first!(b,rules,:closure_Hreg_symmetry_coefficients)
    position==2 && C.apply_target!(b,rules,:associativity_A,:reverse,rhs)
    p=C.checked_proof(b,rules)
    C.register_checked_derived!(rules,p)
    p
end

"""BLACK Takeuchi diagonal action becomes action on Θ₂'s A output."""
function fock_theta_diagonal_certificate!(rules,R,C,F)
    id=:functor_diagonal_coefficients
    proof=haskey(rules.rules,id) ? rules.rules[id].certificate :
        F.diagonal_coefficient_certificate!(rules)
    lhs=compose_diagrams(R.diagonal_left_action_representative(),
                         fock_theta_raw(R,C,2))
    rhs=compose_diagrams(tensor_diagrams(R.ident(:Hreg),fock_theta_raw(R,C,2)),
        tensor_diagrams(C.gen(:Closure_Act),R.ident(:U,:U)))
    b=ProofBuilder(:fock_theta2_black_diagonal_raw,lhs,rhs;
                   assumptions=[:bijective_antipode])
    C.apply_first!(b,rules,proof.theorem)
    p=C.checked_proof(b,rules)
    C.register_checked_derived!(rules,p)
    p
end

"""Θ₂ intertwines the descended BLACK Takeuchi H-action with A output."""
function fock_theta_black_action_certificate!(rules,R,C,coproduct::TakeuchiCoproduct,
                                               typed_rules)
    _rs_black_gate!(rules,R,coproduct,typed_rules)
    haskey(rules.rules,:fock_theta2_black_diagonal_raw) ||
        throw(ArgumentError("raw BLACK diagonal coefficient certificate is missing"))
    act=tensor_diagrams(C.gen(:Closure_Act),R.ident(:U,:U))
    lhs=compose_diagrams(R.diagonal_left_action_representative(),
                         R.projection2(),C.gen(:Fock_Theta2))
    rhs=compose_diagrams(tensor_diagrams(R.ident(:Hreg),R.projection2()),
        tensor_diagrams(R.ident(:Hreg),C.gen(:Fock_Theta2)),act)
    b=ProofBuilder(:fock_theta2_black_action,lhs,rhs;
                   assumptions=[:bijective_antipode])
    C.apply_first!(b,rules,:fock_theta2_definition)
    C.apply_first!(b,rules,:fock_theta2_black_diagonal_raw)
    C.apply_target!(b,rules,:fock_theta2_definition,:reverse,rhs)
    p=C.checked_proof(b,rules)
    C.register_checked_derived!(rules,p)
    p
end

"""
Replay the existing D₂(W) and D₂(W⁻¹) quotient vertex identifications and
the paired W→MST T₊/T₋ contractions.  The physical crossing is c followed by
D₂(W) for +, and D₂(W⁻¹) followed by c for −; the bare D₂ coupon has that
port permutation removed.  These are distinct, checked interfaces.
"""
function fock_vertex_comparison!(rules,R,C,F,symmetry_balancing::ProofCertificate)
    haskey(rules.rules,:functor_symmetry_coupon_naturality) ||
        throw(ArgumentError("right-coupon naturality certificate is missing"))
    for (operator,id,raw,wd) in (
        (:Functor_Symmetry,:functor_symmetry_definition,C.relative_symmetry_raw(R),
            symmetry_balancing),
        (:Functor_D2,:functor_D2_definition,R.D2_representative(),
            rules.rules[:relative_D2_descent].certificate),
        (:Functor_D2Inverse,:functor_D2_inverse_definition,
            R.D2_inverse_representative(),rules.rules[:relative_D2_inverse_descent].certificate))
        spec=OperatorSpec(operator,1,1;input_objects=[:Hreg2],
                          output_objects=[:Hreg2],leg_order_policy=:explicit_ports)
        has_operator(C.REGISTRY,operator) || register!(C.REGISTRY,spec)
        body=compose_diagrams(raw,R.projection2())
        has_operator(body.registry,operator) || register!(body.registry,spec)
        haskey(rules.rules,id) || register_quotient_definition!(rules,id,:Pi2,
            operator,body,[wd];assumptions=(:bijective_antipode,))
    end
    vertices=F.base_vertex_certificates!(rules)
    contractions=ProofCertificate[]
    for inverse in (false,true)
        p=C.local_vertex_certificate(rules;inverse)
        C.register_checked_derived!(rules,p)
        push!(contractions,p)
    end
    (vertices=vertices,contractions=contractions)
end

"""Read-only import of the already declared W7 bead vocabulary into rules."""
function fock_register_bead_vocabulary!(rules,B)
    ids=(:bead_vertex_positive,:bead_vertex_negative,:bead_pack_unpack,
         :bead_unpack_pack,:bead_unit,:bead_product_coordinates,
         :bead_antipode_coordinates,:bead_inverse_antipode_coordinates,
         :bead_product,:bead_antipode,:bead_inverse_antipode,:bead_turn)
    all(id->haskey(rules.rules,id),ids) && return nothing
    any(id->haskey(rules.rules,id),ids) && throw(ArgumentError(
        "partial bead vocabulary: pass a complete W7 registry or a fresh relative registry"))
    equations=B.definition_equations()
    isomorphisms=(:bead_pack_unpack,:bead_unpack_pack)
    delayed=(:bead_product,:bead_antipode,:bead_inverse_antipode,:bead_turn)
    for eq in sort(equations;by=eq->!(eq.name in isomorphisms))
        eq.name in delayed && continue
        register_declared_equation!(rules,eq.name,eq.lhs.diagram,eq.rhs.diagram;
            role=eq.name in isomorphisms ? :type_isomorphism : :auto)
    end
    B.packed_operation_certificates!(rules)
    turn=only(eq for eq in equations if eq.name===:bead_turn)
    register_declared_equation!(rules,turn.name,turn.lhs.diagram,turn.rhs.diagram;
        assumptions=(:bijective_antipode,))
    nothing
end

"""Physical W7 (+/−, up/up) to the MST T₊/T₋ contractions at fixed ports."""
function fock_physical_port_certificates!(rules,C,B)
    fock_register_bead_vocabulary!(rules,B)
    proofs=ProofCertificate[]
    for sign in (:positive,:negative)
        p=C.physical_vertex_certificate(B,rules;lower=(:up,:up),sign)
        C.register_checked_derived!(rules,p)
        push!(proofs,p)
    end
    proofs
end

"""
Replay the exact Fock-frame pairing and cup, and expose their primitive bases.
`F(a,x)⋅y = a B(x,y)` identifies the multiplicity wire with A using B.
The cap is `(a,x;b,y) ↦ ab B(x,y)`; the cup uses Ω, the two-sided
Frobenius copairing.  Symmetric self-duality additionally uses ν=id.
No λ(1) inverse or dimension division occurs in these identities.
"""
function fock_duality_witnesses(rules,R,C)
    ids=(:closure_Hreg_Fock_frame_action,:closure_Hreg_Fock_frame_pairing,
         :closure_Hreg_Fock_frame_cup,:closure_frobenius_symmetric,
         :closure_frobenius_trace)
    proofs=Dict{Symbol,ProofCertificate}()
    foundations=Dict{Symbol,Set{Symbol}}()
    for id in ids
        rule=get(rules.rules,id,nothing)
        rule !== nothing && rule.kind===:derived ||
            throw(ArgumentError("missing replayed Fock duality witness $id"))
        p=rule.certificate
        replay_certificate(p,rules).valid ||
            throw(ArgumentError("Fock duality witness $id does not replay"))
        f=certificate_foundation(p,rules)
        any(x->rules.rules[x].kind===:unproved,f) &&
            throw(ArgumentError("Fock duality witness $id has asserted proof debt"))
        proofs[id]=p
        foundations[id]=f
    end
    expected_pairing=compose_diagrams(
        R.perm([1,3,2,4],fill(:A,4)),
        tensor_diagrams(C.gen(:M_A),C.gen(:Frobenius_B)))
    diagram_isomorphic(proofs[:closure_Hreg_Fock_frame_pairing].expected_final,
                       expected_pairing) ||
        throw(ArgumentError("Fock evaluation is not ab B(x,y)"))
    frame=C.relative_fock_frame()
    expected_cup=compose_diagrams(
        tensor_diagrams(R.ident(:A),C.frobenius_cup()),
        tensor_diagrams(frame,C.gen(:Eta_A),R.ident(:A)),
        tensor_diagrams(R.ident(:Hreg),frame),R.projection2())
    diagram_isomorphic(proofs[:closure_Hreg_Fock_frame_cup].expected_final,
                       expected_cup) ||
        throw(ArgumentError("Fock coevaluation is not the Ω copairing"))
    (proofs=proofs,foundations=foundations)
end

"""The right-associated WHITE triple coefficient map, with the same ports.

This is a second *expression* for Θ₃, not a second quotient or an associator
axiom.  Its first two coefficient products are associated as a(bc).
"""
function fock_theta3_right_raw(R,C,F)
    coev=tensor_diagrams(C.gen(:Coev_UA),C.gen(:Coev_UA),C.gen(:Coev_UA))
    compose_diagrams(tensor_diagrams(R.ident(:Hreg,:Hreg,:Hreg),coev),
        R.perm([1,2,3,5,7,9,4,6,8],
            [:Hreg,:Hreg,:Hreg,:U,:A,:U,:A,:U,:A]),
        tensor_diagrams(F.coefficient3(),R.ident(:U,:U,:U)))
end

"""Replay the finite associativity square after the common WHITE Pi₃.

The two sides multiply the three A-valued outputs as (ab)c and a(bc).
The source is the raw triple representative; `Pi3;Fock_Theta3` is its
registered quotient map, so this proves equality on every representative.
"""
function fock_theta3_associativity_certificates!(rules,R,C,F)
    left=fock_theta_raw(R,C,3)
    right=fock_theta3_right_raw(R,C,F)
    b=ProofBuilder(:fock_theta3_associativity_raw,left,right;
        assumptions=[:bijective_antipode])
    C.apply_first!(b,rules,:associativity_A)
    raw=C.checked_proof(b,rules)
    C.register_checked_derived!(rules,raw)
    lhs=compose_diagrams(R.projection3(),C.gen(:Fock_Theta3))
    q=ProofBuilder(:fock_theta3_associativity_white,lhs,right;
        assumptions=[:bijective_antipode])
    C.apply_first!(q,rules,:fock_theta3_definition)
    C.apply_first!(q,rules,raw.theorem)
    white=C.checked_proof(q,rules)
    C.register_checked_derived!(rules,white)
    (raw=raw,white=white)
end

"""The two actual Θ₂/Θ₁ constructions of a three-factor comparison.

`Closure_Coord` is Θ₁, with its two matrix-inverse certificates already in
the closure registry.  The left path applies Θ₂ to factors 1,2; the right
path to factors 2,3.  Both multiply the two A outputs in WHITE order.
"""
function fock_theta3_factorizations(R,C)
    theta2=C.gen(:Fock_Theta2)
    theta1=C.gen(:Closure_Coord)
    multiply=tensor_diagrams(C.gen(:M_A),R.ident(:U,:U,:U))
    left=compose_diagrams(
        tensor_diagrams(R.projection2(),R.ident(:Hreg)),
        tensor_diagrams(theta2,theta1),
        R.perm([1,4,2,3,5],[:A,:U,:U,:A,:U]),multiply)
    right=compose_diagrams(
        tensor_diagrams(R.ident(:Hreg),R.projection2()),
        tensor_diagrams(theta1,theta2),
        R.perm([1,3,2,4,5],[:A,:U,:A,:U,:U]),multiply)
    (left=left,right=right)
end

"""Replay the Θ₂/Θ₁ associativity square on every WHITE raw triple.

Each factorization is reduced through the conservative Θ₂ quotient
definition and the conservative Θ₁ coordinates.  The remaining comparison
is the replayed `associativity_A` step.  Because each path equals Θ₃ raw,
both adjacent WHITE relations are already checked by Θ₃'s two witnesses.
"""
function fock_theta3_comparison_associativity_certificates!(rules,R,C,F)
    paths=fock_theta3_factorizations(R,C)
    raw=(left=fock_theta_raw(R,C,3),right=fock_theta3_right_raw(R,C,F))
    factors=ProofCertificate[]
    for side in (:left,:right)
        b=ProofBuilder(Symbol(:fock_theta3_factor_,side),
            getproperty(paths,side),getproperty(raw,side);
            assumptions=[:bijective_antipode])
        C.apply_first!(b,rules,:fock_theta2_definition)
        C.apply_first!(b,rules,:closure_Hreg_matrix_coordinates)
        p=C.checked_proof(b,rules)
        C.register_checked_derived!(rules,p)
        push!(factors,p)
    end
    b=ProofBuilder(:fock_theta3_comparison_associativity,
        paths.left,paths.right;assumptions=[:bijective_antipode])
    C.apply_first!(b,rules,factors[1].theorem)
    C.apply_first!(b,rules,:fock_theta3_associativity_raw)
    C.apply_first!(b,rules,factors[2].theorem;direction=:reverse)
    square=C.checked_proof(b,rules)
    C.register_checked_derived!(rules,square)
    (left=factors[1],right=factors[2],square=square)
end

"""The two finite hexagon paths on WHITE triple representatives.

The two composites of adjacent c's move one entire factor past the other
two.  The targets are the corresponding permutations of the U coordinates.
This proves the evaluated hexagons for three regular factors; identifying
them with independently defined c_{Q,Q⊗Q} is a separate categorical step.
"""
function fock_theta3_hexagon_certificates!(rules,R,C)
    raw=C.relative_symmetry_raw(R)
    c12=tensor_diagrams(raw,R.ident(:Hreg))
    c23=tensor_diagrams(R.ident(:Hreg),raw)
    theta=fock_theta_raw(R,C,3)
    out=ProofCertificate[]
    for (side,first,second,order,steps) in (
        (:left,c12,c23,[1,3,4,2],(:fock_theta3_c2_raw,:fock_theta3_c1_raw)),
        (:right,c23,c12,[1,4,2,3],(:fock_theta3_c1_raw,:fock_theta3_c2_raw)))
        lhs=compose_diagrams(first,second,theta)
        rhs=compose_diagrams(theta,R.perm(order,[:A,:U,:U,:U]))
        b=ProofBuilder(Symbol(:fock_theta3_hexagon_,side),lhs,rhs;
            assumptions=[:bijective_antipode])
        for rule in steps
            C.apply_first!(b,rules,rule)
        end
        p=C.checked_proof(b,rules)
        C.register_checked_derived!(rules,p)
        push!(out,p)
    end
    out
end

"""The Vect snakes for the actual B and Ω appearing in the Fock frame.

These certificates are intentionally one-step uses of the two *named*
Frobenius primitives.  They expose the precise assumption boundary instead
of treating a finite-dimensional pairing as automatically nondegenerate.
"""
function fock_vector_snake_certificates!(rules,R,C)
    out=ProofCertificate[]
    for (side,operator) in ((:left,:frobenius_copairing_left),
                            (:right,:frobenius_copairing_right))
        primitive=rules.rules[operator]
        b=ProofBuilder(Symbol(:fock_vector_snake_,side),
            primitive.lhs,primitive.rhs)
        C.apply_first!(b,rules,operator)
        p=C.checked_proof(b,rules)
        C.register_checked_derived!(rules,p)
        push!(out,p)
    end
    out
end

"""WHITE unit triangles on free Fock coefficient inputs.

The left unitor is s(a)h, the right unitor is t(a)h, both with *left*
multiplication on Hreg.  The two equalities evaluate them on a free x∈A;
the left gives a(h·x) and the right (h·x)a.  This avoids silently using
h t(a), which belongs to the BLACK action.
"""
function fock_unit_coefficient_certificates!(rules,R,C)
    source,target,mu=(R.gen(op) for op in
        (:Source_Hreg,:Target_Hreg,:Mu_Hreg))
    action=C.gen(:Closure_Act)
    left=compose_diagrams(
        tensor_diagrams(source,R.ident(:Hreg,:A)),
        tensor_diagrams(mu,R.ident(:A)),action)
    left_rhs=compose_diagrams(tensor_diagrams(R.ident(:A),action),C.gen(:M_A))
    right=compose_diagrams(
        R.perm([2,1,3],[:Hreg,:A,:A]),
        tensor_diagrams(target,R.ident(:Hreg,:A)),
        tensor_diagrams(mu,R.ident(:A)),action)
    right_rhs=compose_diagrams(
        R.perm([1,3,2],[:Hreg,:A,:A]),
        tensor_diagrams(action,R.ident(:A)),C.gen(:M_A))
    out=ProofCertificate[]
    for (side,lhs,rhs,rule) in
        ((:left,left,left_rhs,:closure_Hreg_source_action),
         (:right,right,right_rhs,:closure_Hreg_target_action))
        b=ProofBuilder(Symbol(:fock_white_unit_,side,:_coefficients),lhs,rhs;
            assumptions=[:bijective_antipode])
        C.apply_first!(b,rules,:closure_Hreg_action_product)
        C.apply_first!(b,rules,rule)
        p=C.checked_proof(b,rules)
        C.register_checked_derived!(rules,p)
        push!(out,p)
    end
    out
end

"""The two WHITE unit maps commute with the honest DOWN B comparison.

These are typed squares on the separate HregDown wire.  The already replayed
`down_B_linearity` supplies the only non-structural step in each square.
"""
function fock_down_unit_comparison_certificates!(rules,R)
    source,target,mu,action,sharp=(_rd_g(R,op) for op in
        (:Source_Hreg,:Target_Hreg,:Mu_Hreg,:DownAction,:DownBSharp))
    left=compose_diagrams(tensor_diagrams(source,R.ident(:HregDown)),
        action,sharp)
    left_rhs=compose_diagrams(tensor_diagrams(R.ident(:A),sharp),
        tensor_diagrams(source,R.ident(:Hreg)),mu)
    right=compose_diagrams(R.perm([2,1],[:HregDown,:A]),
        tensor_diagrams(target,R.ident(:HregDown)),action,sharp)
    right_rhs=compose_diagrams(tensor_diagrams(sharp,R.ident(:A)),
        R.perm([2,1],[:Hreg,:A]),
        tensor_diagrams(target,R.ident(:Hreg)),mu)
    out=ProofCertificate[]
    for (side,lhs,rhs) in ((:left,left,left_rhs),(:right,right,right_rhs))
        b=ProofBuilder(Symbol(:fock_down_white_unit_,side),lhs,rhs;
            assumptions=[:bijective_antipode,:involutory_U,:nakayama_trivial])
        C=rules.rules[:down_B_linearity]
        match=first(find_matches(C.lhs,b.current))
        apply_rule!(b,rules,:down_B_linearity,:forward,match)
        p=certificate(b)
        replay_certificate(p,rules).valid || error("DOWN WHITE unit square failed")
        register_derived_rule!(rules,p.theorem,p.initial,p.expected_final,p)
        push!(out,p)
    end
    out
end

"""Both old relative snakes conjugated onto the separate DOWN wire.

The diagrams are exactly DownBSharp;old-snake;DownBFlat.  The comparison
with the Frobenius evaluation is the independent `down_evaluation` definition
and `closure_Hreg_Fock_frame_pairing` certificate.  No new duality axiom is
introduced here.
"""
function fock_down_transported_snake_certificates!(rules,R,C)
    sharp,flat=(_rd_g(R,op) for op in (:DownBSharp,:DownBFlat))
    out=ProofCertificate[]
    for side in (:left,:right)
        triangle=Symbol(:closure_Hreg_triangle_,side)
        old=rules.rules[triangle]
        old.kind===:derived && replay_certificate(old.certificate,rules).valid ||
            throw(ArgumentError("old WHITE snake is not replayed: $triangle"))
        lhs=compose_diagrams(sharp,old.lhs,flat)
        b=ProofBuilder(Symbol(:fock_down_transported_snake_,side),
            lhs,R.ident(:HregDown);
            assumptions=[:bijective_antipode,:involutory_U,:nakayama_trivial])
        C.apply_first!(b,rules,triangle)
        C.apply_first!(b,rules,:down_B_left_inverse)
        p=C.checked_proof(b,rules)
        C.register_checked_derived!(rules,p)
        push!(out,p)
    end
    out
end

"""The honest UP/DOWN symmetry swaps Fock inputs after its WHITE projection.

The DOWN leg is first identified by the already certified Frobenius
`DownBSharp`.  The proof checks both mixed WHITE balancing witnesses and the
typed mixed-symmetry representative before rewriting; thus the final swap is
an equality on every mixed quotient representative, not a bare flip.
"""
function fock_mixed_symmetry_coordinate_certificate!(rules,R,C)
    for id in (:down_white_balancing_up_down,
               :down_white_balancing_down_up,
               :mixed_symmetry_representative)
        rule=get(rules.rules,id,nothing)
        rule !== nothing && rule.kind===:derived &&
            replay_certificate(rule.certificate,rules).valid ||
            throw(ArgumentError("missing replayed mixed WHITE witness $id"))
    end
    pi=_rd_g(R,:PiUpDown)
    symmetry=_rd_g(R,:MixedSymmetry)
    unpack_up=_rd_g(R,:UpDownUnpack)
    unpack_down=_rd_g(R,:DownUpUnpack)
    theta=C.gen(:Fock_Theta2)
    swap=R.perm([1,3,2],[:A,:U,:U])
    lhs=compose_diagrams(pi,symmetry,unpack_down,theta)
    rhs=compose_diagrams(pi,unpack_up,theta,swap)
    assumptions=[:bijective_antipode,:involutory_U,:nakayama_trivial]
    l=ProofBuilder(:fock_mixed_white_symmetry_coordinates,lhs,rhs;assumptions)
    r=ProofBuilder(:fock_mixed_white_symmetry_rhs,rhs,rhs;assumptions)
    for id in (:pi_updown,:mixed_symmetry_definition,
               :updown_pack_unpack,:downup_pack_unpack,
               :fock_theta2_white_symmetry)
        C.apply_first!(l,rules,id)
    end
    for id in (:pi_updown,:updown_pack_unpack)
        C.apply_first!(r,rules,id)
    end
    C.join_reductions(l,r,rules)
    p=C.checked_proof(l,rules)
    C.register_checked_derived!(rules,p)
    p
end

"""Length-four associativity sanity check on the A output only.

This is deliberately not named Θ₄: neither WHITE Pi₄ nor its dual-basis
inverse has been registered.  It checks the sole new coefficient-level
overlap of the proposed induction without asserting a fourfold quotient.
"""
function fock_fourfold_product_certificate!(rules,R,C)
    m=C.gen(:M_A)
    left=compose_diagrams(tensor_diagrams(m,R.ident(:A,:A)),
        tensor_diagrams(m,R.ident(:A)),m)
    right=compose_diagrams(tensor_diagrams(R.ident(:A,:A),m),
        tensor_diagrams(R.ident(:A),m),m)
    b=ProofBuilder(:fock_fourfold_A_associativity,left,right)
    for _ in 1:3
        diagram_isomorphic(b.current,right) && break
        C.apply_first!(b,rules,:associativity_A)
    end
    p=C.checked_proof(b,rules)
    C.register_checked_derived!(rules,p)
    p
end

"""Unproved structural induction and the exact simple-signature boundary.

The induction is a proof plan, not a rule in `ProofRuleRegistry`.  It concerns
the compact closed subcategory generated by Q=Hreg, Q*=HregDown and I=A,
not all of Mod(H).  Set ρ(Q)=U, ρ(Q*)=U via DownBSharp, and ρ(I)=k.
For words w,v, φ_{w,v} is concatenation of the U coordinates under Θ_w,
Θ_v and Θ_{wv}; φ₀:k→ρ(A) sends 1 to the unit coordinate.  At length n,
every parenthesization of w must have a WHITE-balanced quotient Pi_w and
a comparison Θ_w to A⊗U^⊗n;
each DOWN letter is first sent through the replayed DownBSharp.  The step
w→wQ or w→wQ* requires (i) both adjacent WHITE balancing relations,
(ii) a two-sided dual-basis inverse, (iii) compatibility with the canonical
associator and WHITE unitors, and (iv) naturality for a generator tensored
on either side.  The length-four A-product certificate checks only one
coefficient-level critical pair of (iii).

For Kelly--Laplaza Theorem 8.2 use the *simple* signature with one object
variable Q and unary morphism variables R_h:Q→Q for the right coupons.
Q* is a formal dual, and the symmetry, cups and caps are compact-closed
structure.  W vertices must first be expanded as finite linear combinations
of tensor products of two unary coupons (with the shared W coefficient);
they cannot themselves be primitive boxes of this simple signature.  Apply
KL termwise in the k-linear envelope, and then use the previously certified
MP/PS bead equalities for the non-structural relations.  A strong symmetric
monoidal functor preserving the displayed duals on this generated category,
with natural comparisons for every unary coupon and every tensor context,
is still required before the closed-value theorem follows.
"""
function fock_coherence_induction_plan()
    (status=:meta_unproved,
     category="compact closed subcategory generated by Hreg and its honest HregDown dual; unit A",
     induction="for each word and parenthesization construct WHITE Pi_w, Θ_w and inverse; add one factor using adjacent WHITE balancing, source/target actions, dual-basis snakes and associativity_A; prove comparison naturality for unary coupons in both tensor contexts",
     finite_naturality="X0 with one regular spectator is checked by the two Θ3 adjacent-swap and hexagon certificates; X± are checked only at their two physical ports; cup/cap only by frame comparison and snakes; DOWN action only by B-linearity and WHITE unit squares",
     missing_naturality="X± with one regular spectator need a contextual Θ3 square, and with a two-factor spectator need Θ4; cup/cap and the DOWN action in arbitrary tensor contexts require the all-length comparison family. These are not kernel-certified here",
     signature="simple: one object Q, unary right-coupon generators R_h:Q→Q; Q* and swap/cup/cap are structural; expand each W vertex into a finite shared-coefficient sum of tensor products of unary coupons",
     theorem="Kelly--Laplaza 1980, Theorem 8.2, applied termwise in the k-linear envelope to the compact closed free category on that simple signature",
     application="for a closed o-tangle D, expand each W vertex with its shared coefficient sum, regard each summand as a simple-signature compact diagram, compare the two functors on Q, unary right coupons and structural duality/symmetry, then sum; the desired scalar identity is epsilon_A(F_H(D)(1_A)) = Z_MST(D), with MP/PS supplied separately by replayed bead identities",
     kernel_boundary="the kernel records WHITE coequalizer relations and maps only after their projections; it has no rule cancelling Pi_n or expressing the coequalizer universal property. Quotient-level naturality for tensor-context morphisms needs that new primitive/scope assumption, or explicit inverse and descent certificates for each remaining mixed and higher quotient",
     missing="all-length WHITE quotients and comparisons, their naturality in arbitrary contexts (including DOWN/DOWN symmetry and pivotal mates), and the final diagram-by-diagram transfer; MP/PS relations remain separate replayed algebraic inputs")
end

"""
Coherence target, not a theorem registered in the proof kernel.

Kelly--Laplaza, *Coherence for compact closed categories* (1980), Thm 8.2,
is the intended theorem for a simple signature.  Selinger, *A survey of
graphical languages for monoidal categories*, Thm 4.33 and Caveat 4.34,
warns that the unrestricted-signature version is not established there.
The local witnesses below do not by themselves construct a strong symmetric
monoidal functor on all of Mod(H) or prove the closed-value statement.
"""
function fock_coherence_obligations()
    (theorem="Kelly--Laplaza (1980), Theorem 8.2, simple compact-closed signature",
     discharged=(:white_theta2_theta3_isomorphisms,
                 :theta2_theta1_triple_comparison_associativity_on_WHITE_representatives,
                 :black_output_action_on_theta2,
                 :white_symmetry_swap_on_theta2,
                 :W7_positive_negative_to_MST_local,
                 :frobenius_frame_pairing_copairing,
                 :triple_WHITE_A_associativity_on_representatives,
                 :WHITE_unit_coefficients,
                 :triple_WHITE_raw_hexagons,
                 :Vect_Frobenius_snakes,
                 :honest_DOWN_B_unit_and_transported_snakes,
                 :honest_UP_DOWN_WHITE_symmetry_swap,
                 :fourfold_A_output_associativity_only),
     remaining=(:natural_comparison_on_all_generated_morphisms,
                :comparison_coherence_for_all_tensor_powers,
                :unit_associator_and_hexagon_on_all_generated_objects,
                :downward_dual_and_pivotal_mate_comparison,
                :simple_signature_presentation_of_the_closed_diagrams,
                :final_assembly_using_existing_eight_port_and_MST_certificates))
end
