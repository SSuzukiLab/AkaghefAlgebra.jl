"""The abstract downward H_reg dual in Frobenius coordinates.

`HregDown` is a separate wire.  The conservative Copy/Uncopy isomorphism
chooses underlying H_reg coordinates.  In these coordinates the canonical
Frobenius identification with the old self-dual realization is `S_H`, and
the dual action is right multiplication by `S_H(h)`.  The identification is
proved linear; it is not an added module or transport axiom.
"""

struct HonestDownwardDual
    wire::Symbol
    action::Symbol
    frobenius_to_regular::Symbol
    frobenius_from_regular::Symbol
    evaluation::Symbol
end

struct HonestMixedSymmetry
    source::Symbol
    target::Symbol
    operator::Symbol
    representative::TensorDiagram
    certificate::ProofCertificate
end

const _RD_REGISTRY = Ref{Any}(nothing)
function _rd_g(R, op)
    registry=_RD_REGISTRY[]
    registry===nothing && throw(ArgumentError(
        "register_honest_downward_definitions! must run first"))
    generator_diagram(op;registry)
end
_rd_c(ds...) = compose_diagrams(ds...)
_rd_t(ds...) = tensor_diagrams(ds...)
_rd_i(xs...) = identity_diagram(Symbol[xs...])
_rd_p(xs, p) = permutation_diagram(p; objects=xs)

function _rd_step!(b, rules, id; direction=:forward)
    matches = find_matches(rules.rules[id].lhs, b.current)
    if direction === :reverse
        matches = find_matches(rules.rules[id].rhs, b.current)
    end
    isempty(matches) && error("downward proof missing $id/$direction")
    apply_rule!(b, rules, id, direction, first(matches))
end

function _rd_finish!(rules, b)
    p = certificate(b)
    any(id -> rules.rules[id].kind === :unproved,
        certificate_foundation(p, rules)) && error("downward proof has debt")
    # register_derived_rule! replays the certificate before insertion.
    register_derived_rule!(rules, p.theorem, p.initial, p.expected_final, p)
    p
end

function _rd_spec!(registry, name, inputs, outputs)
    has_operator(registry, name) || register!(registry,
        OperatorSpec(name, length(inputs), length(outputs);
            input_objects=inputs, output_objects=outputs,
            leg_order_policy=:explicit_ports))
end

"""Register only fresh coordinate and action definitions on the DOWN wire."""
function register_honest_downward_definitions!(rules, R, C)
    _RD_REGISTRY[] = R.relative_registry()
    for (name,spec) in C.REGISTRY.specs
        has_operator(_RD_REGISTRY[],name) || register!(_RD_REGISTRY[],spec)
    end
    for (name, ins, outs) in (
        (:DownCopy, [:Hreg], [:HregDown]),
        (:DownUncopy, [:HregDown], [:Hreg]),
        (:DownBSharp, [:HregDown], [:Hreg]),
        (:DownBFlat, [:Hreg], [:HregDown]),
        (:DownAction, [:Hreg,:HregDown], [:HregDown]),
        (:DownEvaluation, [:Hreg,:HregDown], [:A]))
        _rd_spec!(_RD_REGISTRY[], name, ins, outs)
    end
    copy, uncopy = _rd_g(R,:DownCopy), _rd_g(R,:DownUncopy)
    for (id,lhs,rhs) in (
        (:down_copy_uncopy,_rd_c(copy,uncopy),_rd_i(:Hreg)),
        (:down_uncopy_copy,_rd_c(uncopy,copy),_rd_i(:HregDown)))
        haskey(rules.rules,id) || register_declared_equation!(rules,id,lhs,rhs;
            role=:type_isomorphism)
    end
    tau = _rd_g(R,:Antipode_Hreg)
    sharp,flat = _rd_g(R,:DownBSharp),_rd_g(R,:DownBFlat)
    action = _rd_g(R,:DownAction)
    evaluation = _rd_g(R,:DownEvaluation)
    definitions = (
        (:down_B_sharp,sharp,_rd_c(uncopy,tau)),
        (:down_B_flat,flat,_rd_c(tau,copy)),
        (:down_action,action,_rd_c(_rd_t(tau,uncopy),
            _rd_p([:Hreg,:Hreg],[2,1]),_rd_g(R,:Mu_Hreg),copy)),
        (:down_evaluation,evaluation,_rd_c(_rd_t(_rd_i(:Hreg),sharp),
            R.projection2(),C.gen(:Closure_Ev))))
    for (id,lhs,rhs) in definitions
        haskey(rules.rules,id) || register_declared_equation!(rules,id,lhs,rhs;
            role=:definition)
    end
    return HonestDownwardDual(:HregDown,:DownAction,:DownBSharp,:DownBFlat,
        :DownEvaluation)
end

"""The B-coordinate identification is inverse in the involutory scope."""
function honest_downward_B_inverse_certificates!(rules,R)
    haskey(rules.rules,:symmetry_total_antipode_square) ||
        throw(ArgumentError("S_H involution must be replayed first"))
    sharp,flat = _rd_g(R,:DownBSharp),_rd_g(R,:DownBFlat)
    output = ProofCertificate[]
    for (id,lhs,rhs,defs,iso) in (
        (:down_B_left_inverse,_rd_c(sharp,flat),_rd_i(:HregDown),
            (:down_B_sharp,:down_B_flat),:down_uncopy_copy),
        (:down_B_right_inverse,_rd_c(flat,sharp),_rd_i(:Hreg),
            (:down_B_flat,:down_B_sharp),:down_copy_uncopy))
        b=ProofBuilder(id,lhs,rhs;
            assumptions=[:bijective_antipode,:involutory_U,:nakayama_trivial])
        for definition in defs; _rd_step!(b,rules,definition); end
        if id === :down_B_left_inverse
            _rd_step!(b,rules,:symmetry_total_antipode_square)
            _rd_step!(b,rules,iso)
        else
            _rd_step!(b,rules,iso)
            _rd_step!(b,rules,:symmetry_total_antipode_square)
        end
        push!(output,_rd_finish!(rules,b))
    end
    output
end

"""The honest DOWN action is conjugate by B to left regular multiplication."""
function honest_downward_B_linearity_certificate!(rules,R)
    h, d = _rd_g(R,:Mu_Hreg),_rd_g(R,:DownAction)
    sharp = _rd_g(R,:DownBSharp)
    lhs = _rd_c(d,sharp)
    rhs = _rd_c(_rd_t(_rd_i(:Hreg),sharp),h)
    l = ProofBuilder(:down_B_linearity,lhs,rhs;
        assumptions=[:bijective_antipode,:involutory_U,:nakayama_trivial])
    r = ProofBuilder(:down_B_linearity_rhs,rhs,rhs;
        assumptions=collect(l.declared_assumptions))
    for id in (:down_action,:down_B_sharp)
        _rd_step!(l,rules,id)
    end
    _rd_step!(l,rules,:down_copy_uncopy)
    _rd_step!(l,rules,:relative_antipode_antimultiplicative)
    _rd_step!(l,rules,:symmetry_total_antipode_square)
    _rd_step!(r,rules,:down_B_sharp)
    diagram_isomorphic(l.current,r.current) ||
        error("B linearity reductions differ")
    for i in length(r.steps):-1:1
        step=r.steps[i]
        apply_rule_to_target!(l,rules,step.rule_id,:reverse,r.states[i])
    end
    _rd_finish!(rules,l)
end

"""The inverse Frobenius identification is H-linear as well."""
function honest_downward_B_inverse_linearity_certificate!(rules,R)
    mu,action,sharp,flat = (_rd_g(R,id) for id in
        (:Mu_Hreg,:DownAction,:DownBSharp,:DownBFlat))
    lhs=_rd_c(_rd_t(_rd_i(:Hreg),flat),action)
    rhs=_rd_c(mu,flat)
    assumptions=[:bijective_antipode,:involutory_U,:nakayama_trivial]
    l=ProofBuilder(:down_B_flat_linearity_coordinates,
        _rd_c(lhs,sharp),_rd_c(rhs,sharp);assumptions)
    r=ProofBuilder(:down_B_flat_linearity_rhs,
        _rd_c(rhs,sharp),_rd_c(rhs,sharp);assumptions)
    _rd_step!(l,rules,:down_B_linearity)
    _rd_step!(l,rules,:down_B_right_inverse)
    _rd_step!(r,rules,:down_B_right_inverse)
    diagram_isomorphic(l.current,r.current) ||
        error("inverse B linearity reductions differ")
    for i in length(r.steps):-1:1
        step=r.steps[i]
        apply_rule_to_target!(l,rules,step.rule_id,:reverse,r.states[i])
    end
    _rd_finish!(rules,l)
    b=ProofBuilder(:down_B_flat_linearity,lhs,rhs;assumptions)
    apply_rule_to_target!(b,rules,:down_B_left_inverse,:reverse,
        _rd_c(lhs,sharp,flat))
    _rd_step!(b,rules,:down_B_flat_linearity_coordinates)
    _rd_step!(b,rules,:down_B_left_inverse)
    _rd_finish!(rules,b)
end

"""The two H-module laws follow from B-linearity and the regular laws."""
function honest_downward_module_certificates!(rules,R)
    haskey(rules.rules,:down_B_linearity) ||
        throw(ArgumentError("prove B-linearity first"))
    action, sharp, flat = (_rd_g(R,id) for id in
        (:DownAction,:DownBSharp,:DownBFlat))
    mu = _rd_g(R,:Mu_Hreg)
    unit = _rd_c(_rd_t(_rd_g(R,:Eta_A),_rd_g(R,:Eta)),
        R.pack_Hreg())
    out=ProofCertificate[]
    for (id,lhs,rhs,regular) in (
        (:down_action_associativity,
            _rd_c(_rd_t(mu,_rd_i(:HregDown)),action),
            _rd_c(_rd_t(_rd_i(:Hreg),action),action),
            :associative_Hreg),
        (:down_action_unit,
            _rd_c(_rd_t(unit,_rd_i(:HregDown)),action),
            _rd_i(:HregDown),:relative_left_unit_Hreg))
        assumptions=[:bijective_antipode,:involutory_U,:nakayama_trivial]
        coordinate_id=Symbol(id,:_B_coordinates)
        l=ProofBuilder(coordinate_id,_rd_c(lhs,sharp),_rd_c(rhs,sharp);
            assumptions)
        r=ProofBuilder(Symbol(coordinate_id,:_rhs),_rd_c(rhs,sharp),
            _rd_c(rhs,sharp);assumptions)
        _rd_step!(l,rules,:down_B_linearity)
        for _ in 1:(id===:down_action_associativity ? 2 : 0)
            _rd_step!(r,rules,:down_B_linearity)
        end
        _rd_step!(l,rules,regular)
        diagram_isomorphic(l.current,r.current) ||
            error("$id B-coordinate reductions differ")
        for i in length(r.steps):-1:1
            step=r.steps[i]
            apply_rule_to_target!(l,rules,step.rule_id,:reverse,r.states[i])
        end
        _rd_finish!(rules,l)
        b=ProofBuilder(id,lhs,rhs;assumptions)
        apply_rule_to_target!(b,rules,:down_B_left_inverse,:reverse,
            _rd_c(lhs,sharp,flat))
        _rd_step!(b,rules,coordinate_id)
        _rd_step!(b,rules,:down_B_left_inverse)
        push!(out,_rd_finish!(rules,b))
    end
    out
end

"""The WHITE mixed quotients are Frobenius-coordinate copies of Hreg2.

Their projections include `DownBSharp` on the downward raw leg.  Thus their
WHITE balancing is the pullback of the existing WHITE Pi2 balancing; the
registered pair isomorphisms are only fresh wire coordinates.
"""
function register_honest_mixed_definitions!(rules,R)
    haskey(rules.rules,:down_B_linearity) ||
        throw(ArgumentError("honest mixed quotient requires B-linearity"))
    names = (
        (:UpDownPack,[:Hreg2],[:HregUpDown2]),
        (:UpDownUnpack,[:HregUpDown2],[:Hreg2]),
        (:DownUpPack,[:Hreg2],[:HregDownUp2]),
        (:DownUpUnpack,[:HregDownUp2],[:Hreg2]),
        (:PiUpDown,[:Hreg,:HregDown],[:HregUpDown2]),
        (:PiDownUp,[:HregDown,:Hreg],[:HregDownUp2]),
        (:MixedSymmetry,[:HregUpDown2],[:HregDownUp2]),
        (:Relative_Symmetry,[:Hreg2],[:Hreg2]))
    for (name,ins,outs) in names
        _rd_spec!(_RD_REGISTRY[],name,ins,outs)
    end
    u_pack,u_unpack,d_pack,d_unpack = (_rd_g(R,id) for id in
        (:UpDownPack,:UpDownUnpack,:DownUpPack,:DownUpUnpack))
    for (id,lhs,rhs) in (
        (:updown_pack_unpack,_rd_c(u_pack,u_unpack),_rd_i(:Hreg2)),
        (:updown_unpack_pack,_rd_c(u_unpack,u_pack),_rd_i(:HregUpDown2)),
        (:downup_pack_unpack,_rd_c(d_pack,d_unpack),_rd_i(:Hreg2)),
        (:downup_unpack_pack,_rd_c(d_unpack,d_pack),_rd_i(:HregDownUp2)))
        haskey(rules.rules,id) || register_declared_equation!(rules,id,lhs,rhs;
            role=:type_isomorphism)
    end
    sharp=_rd_g(R,:DownBSharp)
    defs=(
        (:pi_updown,_rd_g(R,:PiUpDown),
            _rd_c(_rd_t(_rd_i(:Hreg),sharp),R.projection2(),u_pack)),
        (:pi_downup,_rd_g(R,:PiDownUp),
            _rd_c(_rd_t(sharp,_rd_i(:Hreg)),R.projection2(),d_pack)),
        (:mixed_symmetry_definition,_rd_g(R,:MixedSymmetry),
            _rd_c(u_unpack,_rd_g(R,:Relative_Symmetry),d_pack)))
    for (id,lhs,rhs) in defs
        haskey(rules.rules,id) || register_declared_equation!(rules,id,lhs,rhs;
            role=:definition)
    end
    nothing
end

function honest_mixed_representative(R,C)
    sharp,flat=_rd_g(R,:DownBSharp),_rd_g(R,:DownBFlat)
    _rd_c(_rd_t(_rd_i(:Hreg),sharp),relative_symmetry_raw(R,C),
        _rd_t(flat,_rd_i(:Hreg)))
end

function honest_mixed_white_representatives(R;order::Symbol)
    order in (:up_down,:down_up) || throw(ArgumentError("mixed order"))
    source,target,mu,action = (_rd_g(R,id) for id in
        (:Source_Hreg,:Target_Hreg,:Mu_Hreg,:DownAction))
    if order===:up_down
        lhs=_rd_c(_rd_p([:Hreg,:A,:HregDown],[2,1,3]),
            _rd_t(target,_rd_i(:Hreg,:HregDown)),
            _rd_t(mu,_rd_i(:HregDown)))
        rhs=_rd_c(_rd_t(_rd_i(:Hreg),source,_rd_i(:HregDown)),
            _rd_t(_rd_i(:Hreg),action))
        return lhs,rhs,_rd_g(R,:PiUpDown)
    end
    lhs=_rd_c(_rd_p([:HregDown,:A,:Hreg],[2,1,3]),
        _rd_t(target,_rd_i(:HregDown,:Hreg)),
        _rd_t(action,_rd_i(:Hreg)))
    rhs=_rd_c(_rd_t(_rd_i(:HregDown),source,_rd_i(:Hreg)),
        _rd_t(_rd_i(:HregDown),mu))
    lhs,rhs,_rd_g(R,:PiDownUp)
end

"""Replay WHITE balance for both conservative copies of the existing Pi2."""
function honest_mixed_white_balancing_certificates!(rules,R)
    register_honest_mixed_definitions!(rules,R)
    out=ProofCertificate[]
    for order in (:up_down,:down_up)
        left,right,pi=honest_mixed_white_representatives(R;order)
        id=Symbol(:down_white_balancing_,order)
        lhs,rhs=_rd_c(left,pi),_rd_c(right,pi)
        assumptions=[:bijective_antipode,:involutory_U,:nakayama_trivial]
        l=ProofBuilder(id,lhs,rhs;assumptions)
        r=ProofBuilder(Symbol(id,:_rhs),rhs,rhs;assumptions)
        projection=order===:up_down ? :pi_updown : :pi_downup
        _rd_step!(l,rules,projection)
        _rd_step!(r,rules,projection)
        if order===:up_down
            _rd_step!(r,rules,:down_B_linearity)
        else
            _rd_step!(l,rules,:down_B_linearity)
        end
        _rd_step!(l,rules,:relative_balancing)
        diagram_isomorphic(l.current,r.current) ||
            error("mixed WHITE balancing reductions differ: $order")
        for i in length(r.steps):-1:1
            step=r.steps[i]
            apply_rule_to_target!(l,rules,step.rule_id,:reverse,r.states[i])
        end
        push!(out,_rd_finish!(rules,l))
    end
    out
end

"""The typed mixed map is exactly c on the WHITE quotient, in B coordinates."""
function honest_mixed_symmetry_certificate!(rules,R,C)
    for order in (:up_down,:down_up)
        id=Symbol(:down_white_balancing_,order)
        rule=get(rules.rules,id,nothing)
        rule !== nothing && rule.kind===:derived ||
            throw(ArgumentError("mixed WHITE balancing witness missing: $id"))
        left,right,pi=honest_mixed_white_representatives(R;order)
        diagram_isomorphic(rule.lhs,_rd_c(left,pi)) &&
            diagram_isomorphic(rule.rhs,_rd_c(right,pi)) &&
            replay_certificate(rule.certificate,rules).valid ||
            throw(ArgumentError("mixed WHITE balancing has wrong actions: $id"))
    end
    raw=honest_mixed_representative(R,C)
    lhs=_rd_c(_rd_g(R,:PiUpDown),_rd_g(R,:MixedSymmetry))
    rhs=_rd_c(raw,_rd_g(R,:PiDownUp))
    l=ProofBuilder(:mixed_symmetry_representative,lhs,rhs;
        assumptions=[:bijective_antipode,:involutory_U,:nakayama_trivial])
    r=ProofBuilder(:mixed_symmetry_representative_rhs,rhs,rhs;
        assumptions=collect(l.declared_assumptions))
    for id in (:pi_updown,:mixed_symmetry_definition,:updown_pack_unpack,
               :Relative_Symmetry_definition)
        _rd_step!(l,rules,id)
    end
    for id in (:pi_downup,:down_B_right_inverse)
        _rd_step!(r,rules,id)
    end
    diagram_isomorphic(l.current,r.current) ||
        error("mixed quotient coordinate reductions differ")
    for i in length(r.steps):-1:1
        step=r.steps[i]
        apply_rule_to_target!(l,rules,step.rule_id,:reverse,r.states[i])
    end
    proof=_rd_finish!(rules,l)
    HonestMixedSymmetry(:HregUpDown2,:HregDownUp2,:MixedSymmetry,raw,proof)
end

function honest_mixed_diagonal_representative(R; order::Symbol)
    order in (:up_down,:down_up) || throw(ArgumentError("mixed order"))
    first=order===:up_down ? :Hreg : :HregDown
    second=order===:up_down ? :HregDown : :Hreg
    left=order===:up_down ? _rd_g(R,:Mu_Hreg) : _rd_g(R,:DownAction)
    right=order===:up_down ? _rd_g(R,:DownAction) : _rd_g(R,:Mu_Hreg)
    _rd_c(_rd_t(_rd_g(R,:Delta_Hreg),_rd_i(first,second)),
        _rd_p([:Hreg,:Hreg,first,second],[1,3,2,4]),
        _rd_t(left,right))
end

"""The Frobenius evaluation on the honest DOWN dual is H-linear."""
function honest_downward_evaluation_linearity_certificate!(rules,R,C)
    diag=honest_mixed_diagonal_representative(R;order=:up_down)
    ev=_rd_g(R,:DownEvaluation)
    lhs=_rd_c(diag,ev)
    rhs=_rd_c(_rd_t(_rd_i(:Hreg),ev),C.gen(:Closure_Act))
    assumptions=[:bijective_antipode,:involutory_U,:nakayama_trivial]
    l=ProofBuilder(:down_evaluation_H_linearity,lhs,rhs;assumptions)
    r=ProofBuilder(:down_evaluation_H_linearity_rhs,rhs,rhs;assumptions)
    for id in (:down_evaluation,:down_B_linearity,
               :closure_Hreg_evaluation_linearity)
        _rd_step!(l,rules,id)
    end
    _rd_step!(r,rules,:down_evaluation)
    diagram_isomorphic(l.current,r.current) ||
        error("honest DOWN evaluation reductions differ")
    for i in length(r.steps):-1:1
        step=r.steps[i]
        apply_rule_to_target!(l,rules,step.rule_id,:reverse,r.states[i])
    end
    _rd_finish!(rules,l)
end

"""Check the certificate bundle making the separate DOWN wire the B-dual.

The old two snakes are transported along the proved inverse pair
`DownBSharp`/`DownBFlat`.  The definition of `DownEvaluation` pins the pairing
to `Closure_Ev(x,DownBSharp(d))`, so the identification is specifically the
existing Frobenius B self-duality rather than an arbitrary vector-space copy.
"""
function certify_honest_downward_duality(rules,R,C)
    expected=_rd_c(_rd_t(_rd_i(:Hreg),_rd_g(R,:DownBSharp)),
        R.projection2(),C.gen(:Closure_Ev))
    rule=get(rules.rules,:down_evaluation,nothing)
    rule !== nothing && rule.kind===:definition &&
        diagram_isomorphic(rule.rhs,expected) ||
        throw(ArgumentError("DOWN pairing is not the Frobenius evaluation"))
    ids=(:closure_Hreg_triangle_left,:closure_Hreg_triangle_right,
        :down_B_left_inverse,:down_B_right_inverse,:down_B_linearity,
        :down_B_flat_linearity,:down_action_associativity,:down_action_unit,
        :down_evaluation_H_linearity)
    proofs=ProofCertificate[]
    foundation=Set{Symbol}()
    for id in ids
        item=get(rules.rules,id,nothing)
        item !== nothing && item.kind===:derived ||
            throw(ArgumentError("missing DOWN duality witness $id"))
        p=item.certificate
        replay_certificate(p,rules).valid || error("DOWN duality replay failed: $id")
        union!(foundation,certificate_foundation(p,rules))
        push!(proofs,p)
    end
    any(id->rules.rules[id].kind===:unproved,foundation) &&
        error("DOWN duality has asserted proof debt")
    (wire=:HregDown,ordinary_dual=:Hreg,
        frobenius_to_regular=:DownBSharp,
        frobenius_from_regular=:DownBFlat,
        evaluation=:DownEvaluation,
        proofs=proofs,foundation=foundation)
end

"""H-linearity of the honest UP/DOWN map after its WHITE projection.

The only change of coordinates is the intrinsic Frobenius B identification;
the proof rewrites both sides to the existing BLACK-diagonal c theorem.
"""
function honest_mixed_linearity_certificate!(rules,R,C)
    raw=honest_mixed_representative(R,C)
    updown=honest_mixed_diagonal_representative(R;order=:up_down)
    downup=honest_mixed_diagonal_representative(R;order=:down_up)
    pi=_rd_g(R,:PiDownUp)
    lhs=_rd_c(updown,raw,pi)
    rhs=_rd_c(_rd_t(_rd_i(:Hreg),raw),downup,pi)
    assumptions=[:bijective_antipode,:involutory_U,:nakayama_trivial]
    l=ProofBuilder(:mixed_symmetry_H_linearity,lhs,rhs;assumptions)
    r=ProofBuilder(:mixed_symmetry_H_linearity_rhs,rhs,rhs;assumptions)
    for id in (:pi_downup,:down_B_right_inverse,
               :down_B_linearity,:symmetry_linearity)
        _rd_step!(l,rules,id)
    end
    for id in (:pi_downup,:down_B_flat_linearity,
               :down_B_right_inverse)
        _rd_step!(r,rules,id)
    end
    diagram_isomorphic(l.current,r.current) ||
        error("honest mixed H-linearity reductions differ")
    for i in length(r.steps):-1:1
        step=r.steps[i]
        apply_rule_to_target!(l,rules,step.rule_id,:reverse,r.states[i])
    end
    _rd_finish!(rules,l)
end

"""Replay cup/cap certificates and expose only their actual primitive leaves."""
function intrinsic_bend_foundations(rules)
    requested = (:right_integral_U,:frobenius_copairing_left,
        :frobenius_copairing_right,:involutory_U,:nakayama_trivial)
    result = Dict{Symbol,NamedTuple}()
    for id in (:closure_Hreg_evaluation_linearity,
               :closure_Hreg_coevaluation_linearity)
        rule=get(rules.rules,id,nothing)
        rule !== nothing && rule.kind===:derived ||
            throw(ArgumentError("missing intrinsic bend certificate $id"))
        proof=rule.certificate
        replay_certificate(proof,rules).valid ||
            error("intrinsic bend replay failed: $id")
        foundation=certificate_foundation(proof,rules)
        result[id]=(assumptions=proof.declared_assumptions,
            selected=sort!(collect(intersect(foundation,Set(requested)))),
            foundation=foundation)
    end
    result
end

_rd_transport_name(id::Symbol) =
    occursin(r"(?i)fock.*(iso|frame|inverse)|comparison[_]?j|monoidal.*comparison|^functor_|^phi_n(_inverse)?$|^j$",String(id))

"""Audit rule dependencies, conservative bodies and operator definitions.

This intentionally scans all derived intermediate rules, not just the leaf set
returned by `certificate_foundation`; a hidden comparison lemma is a failure.
"""
function audit_intrinsic_piece(rules, ids::Vector{Symbol})
    visited=Set{Symbol}()
    operators=Set{Symbol}()
    pending=copy(ids)
    definitions=Dict{Symbol,Symbol}()
    for (id,rule) in rules.rules
        if rule.kind===:definition && length(rule.lhs.vertices)==1
            definitions[only(values(rule.lhs.vertices)).operator]=id
        elseif rule.kind===:quotient_definition
            definitions[rule.certificate.operator]=id
        end
    end
    for id in ids
        rule=get(rules.rules,id,nothing)
        rule===nothing && throw(ArgumentError("missing basic-piece rule $id"))
        if rule.kind===:derived
            replay_certificate(rule.certificate,rules).valid ||
                error("basic-piece replay failed: $id")
        elseif rule.kind===:quotient_definition
            all(p->replay_certificate(p,rules).valid,
                rule.certificate.well_definedness) ||
                error("quotient definition witness failed: $id")
        end
    end
    while !isempty(pending)
        id=pop!(pending)
        id in visited && continue
        rule=get(rules.rules,id,nothing)
        rule===nothing && throw(ArgumentError("missing basic-piece rule $id"))
        push!(visited,id)
        new_operators=union(_diagram_operators(rule.lhs),
            _diagram_operators(rule.rhs))
        if rule.kind===:derived
            append!(pending,(step.rule_id for step in rule.certificate.steps))
            union!(new_operators,_diagram_operators(rule.certificate.initial),
                _diagram_operators(rule.certificate.expected_final))
        elseif rule.kind===:quotient_definition
            for witness in rule.certificate.well_definedness
                append!(pending,(step.rule_id for step in witness.steps))
                union!(new_operators,_diagram_operators(witness.initial),
                    _diagram_operators(witness.expected_final))
            end
        end
        union!(operators,new_operators)
        for op in new_operators
            definition=get(definitions,op,nothing)
            definition===nothing || definition in visited ||
                push!(pending,definition)
        end
    end
    forbidden_rules=sort!(collect(filter(_rd_transport_name,visited)))
    forbidden_operators=sort!(collect(filter(_rd_transport_name,operators)))
    (ok=isempty(forbidden_rules) && isempty(forbidden_operators),
        rules=visited,operators=operators,
        forbidden_rules=forbidden_rules,
        forbidden_operators=forbidden_operators)
end

function audit_basic_piece_transport(rules)
    pieces = (
        X0=[:Relative_Symmetry_definition,:symmetry_linearity],
        Xplus=[:Relative_D2_definition,:symmetry_positive_vertex_linearity],
        Xminus=[:Relative_D2_Inverse_definition,:symmetry_negative_vertex_linearity],
        cup=[:closure_Hreg_coevaluation,:closure_Hreg_coevaluation_linearity],
        cap=[:closure_Hreg_evaluation,:closure_Hreg_evaluation_linearity],
        downward=[:down_action,:down_action_associativity,:down_action_unit])
    NamedTuple{keys(pieces)}(map(ids->audit_intrinsic_piece(rules,ids),values(pieces)))
end
