# Source edges (managed Works, exact anchors):
# [MST24, ^mst24-blk-0048] [MST24, ^mst24-fig-0049]
# [MST24, ^mst24-blk-0093] [MST24, ^mst24-fig-0094]
# [MST24, ^mst24-blk-0095] [MST24, ^mst24-fig-0096]
# [MST25, ^mst25-fig-0011] [MST25, ^mst25-def-0083]
# [MST25, ^mst25-fig-0084] [MST25, ^mst25-fig-0085]
module Area3Beads

import HopfDiagramAsCode
const H = HopfDiagramAsCode
const A3 = H.Area3Heisenberg
const R = Main.Area3Relative
const C = Main.Area3Closure
const MINIMAL = [:bijective_antipode, :involutory_U, :nakayama_trivial]

"""An interval o-tangle value. Boundary pairs follow the oriented components."""
struct BeadValue
    connectivity::Vector{Tuple{Tuple{Symbol,Int},Tuple{Symbol,Int}}}
    beads::H.TensorDiagram
end

"""H=A♯U is one bead wire; Pack/Unpack expose its A,U coordinates."""
function bead_registry()
    r = A3.algebra_registry()
    for (name, ins, outs) in (
        (:Pack_B, [:A,:U], [:B]), (:Unpack_B, [:B], [:A,:U]),
        (:Mu_B, [:B,:B], [:B]), (:Eta_B, Symbol[], [:B]),
        (:S_B, [:B], [:B]), (:Sinv_B, [:B], [:B]),
        (:PositiveVertex_B, Symbol[], [:B,:B]),
        (:NegativeVertex_B, Symbol[], [:B,:B]),
        (:Turn_B, [:B], [:B]))
        H.register!(r, H.OperatorSpec(name, length(ins), length(outs);
            input_objects=ins, output_objects=outs,
            leg_order_policy=:explicit_ports))
    end
    r
end

gen(op) = H.generator_diagram(op; registry=bead_registry())
ident(xs::Symbol...) = H.identity_diagram(Symbol[xs...])
tensor(xs...) = H.tensor_diagrams(xs...)
compose(xs...) = H.compose_diagrams(xs...)
perm(order, objects) = H.permutation_diagram(order; objects=objects)

"""Fixed total-algebra antipode in A,U normal coordinates, not S_U on a W leg.
PJ260911 260922_mst-categorical-note.tex, fixed-antipode section.
"""
function antipode_coordinates()
    coaction = tensor(gamma_R(), ident(:U))
    reorder = perm([1,3,2], [:A,:U,:U])
    maps = tensor(ident(:A), gen(:S), gen(:S))
    maps2 = tensor(ident(:A), ident(:U), gen(:S))
    multiply = tensor(ident(:A), gen(:M))
    cross = compose(perm([2,1], [:A,:U]), gen(:Cross_H_UA))
    compose(coaction, reorder, maps, maps2, multiply, cross)
end

"""The fixed right coaction used in the scalar-extension S_H formula."""
function gamma_R()
    # Same declared right coaction as Area3Relative.gamma_R, expanded here
    # so the bead module remains standalone.
    cup = tensor(gen(:Coev_UA), ident(:A))
    delta = tensor(ident(:U), gen(:Delta_A), ident(:A))
    order = perm([3,4,2,1], [:U,:A,:A,:A])
    inverse = tensor(ident(:A), ident(:A), gen(:Sinv_A), ident(:U))
    products = tensor(gen(:M_A), ident(:A), ident(:U))
    compose(cup, delta, order, inverse, products, tensor(gen(:M_A), ident(:U)))
end

function definition_equations()
    packed = gen(:Pack_B)
    unpacked = gen(:Unpack_B)
    names = (
        (:bead_vertex_positive, gen(:PositiveVertex_B),
            compose(W_beads(),perm([2,1],[:B,:B])), ()),
        (:bead_vertex_negative, gen(:NegativeVertex_B),W_beads(inverse=true),()),
        (:bead_pack_unpack, compose(packed, unpacked), ident(:A,:U), ()),
        (:bead_unpack_pack, compose(unpacked, packed), ident(:B), ()),
        (:bead_unit, gen(:Eta_B), compose(tensor(gen(:Eta_A), gen(:Eta)), packed), ()),
        (:bead_product, compose(tensor(packed, packed), gen(:Mu_B)),
            compose(A3.normal_product(), packed), ()),
        (:bead_antipode, compose(packed, gen(:S_B)),
            compose(antipode_coordinates(), packed), (:bijective_antipode,)),
        (:bead_inverse_antipode, compose(packed, gen(:Sinv_B)),
            compose(R.inverse_antipode_H(), packed), (:bijective_antipode,)),
        (:bead_turn, gen(:Turn_B), gen(:S_B), (:bijective_antipode,)))
    [H.DiagramEquation(id, H.document(lhs), H.document(rhs);
        category=:heisenberg_bead_definition, formula="",
        source=id in (:bead_vertex_positive,:bead_vertex_negative) ?
            "MST24 ^mst24-fig-0049 ^mst24-blk-0093 ^mst24-fig-0094; 260922 note physical ports (-i,+i,-o,+o)" : id === :bead_turn ?
            "PJ260911 260922_mst-categorical-note.tex fixed-antipode/Frobenius mate; right coordinate" :
            "H=A sharp U packed A,U coordinates; PJ260911 260922_mst-categorical-note.tex")
     for (id,lhs,rhs,_) in names]
end

"""W and W⁻¹ share their coevaluation index across both bead wires."""
W_beads(; inverse=false) = compose(inverse ? A3.W_inverse_candidate() : A3.W(),
                                    tensor(gen(:Pack_B), gen(:Pack_B)))

"""Conservative operations on the packed bead wire, then the original equations."""
function packed_operation_definitions()
    unpack = gen(:Unpack_B)
    pack = gen(:Pack_B)
    ((:bead_product_coordinates, gen(:Mu_B),
      compose(tensor(unpack, unpack), A3.normal_product(), pack)),
     (:bead_antipode_coordinates, gen(:S_B),
      compose(unpack, antipode_coordinates(), pack)),
     (:bead_inverse_antipode_coordinates, gen(:Sinv_B),
      compose(unpack, R.inverse_antipode_H(), pack)))
end

function packed_operation_certificates!(registry)
    definitions = packed_operation_definitions()
    old_ids = (:bead_product, :bead_antipode, :bead_inverse_antipode)
    for (id, lhs, rhs) in definitions
        H.register_declared_equation!(registry, id, lhs, rhs;
            assumptions=id === :bead_product_coordinates ? () : (:bijective_antipode,))
    end
    for (id, definition) in zip(old_ids, definitions)
        eq = only(eq for eq in definition_equations() if eq.name === id)
        builder = H.ProofBuilder(id, eq.lhs.diagram, eq.rhs.diagram;
            assumptions=id === :bead_product ? () : (:bijective_antipode,))
        A3._apply_first!(builder, registry, definition[1])
        for _ in 1:(id === :bead_product ? 2 : 1)
            A3._apply_first!(builder, registry, :bead_pack_unpack)
        end
        proof = H.certificate(builder)
        replay = H.replay_certificate(proof, registry)
        replay.valid || error("$(id): $(replay.reason) $(replay.message)")
        H.register_derived_rule!(registry, id, eq.lhs.diagram, eq.rhs.diagram, proof)
    end
end

function rule_registry()
    beadchecks=registration_diagnostics()
    all(c -> c.holds,beadchecks) || error("bead definition registration failed")
    registry, reused, diagnostics = R.rule_registry()
    A3.cross_unit_certificates!(registry)
    inverses = A3.inverse_certificates!(registry, reused)
    pentagon, reduced = A3.pentagon_certificate!(registry)
    core = A3.pentagon_reduced_certificate(registry,reduced)
    H.register_derived_rule!(registry, :bead_pentagon_core,
        core.initial, core.expected_final, core)
    equations = definition_equations()
    isomorphism = (:bead_pack_unpack, :bead_unpack_pack)
    # The type isomorphism goes first so that later definitions may use Pack_B.
    old_operations = (:bead_product, :bead_antipode, :bead_inverse_antipode)
    for eq in sort(equations; by=eq -> !(eq.name in isomorphism))
        eq.name in old_operations && continue
        eq.name === :bead_turn && continue
        assumptions = eq.name in (:bead_antipode,:bead_inverse_antipode,:bead_turn) ?
            (:bijective_antipode,) : ()
        H.register_declared_equation!(registry, eq.name, eq.lhs.diagram,
            eq.rhs.diagram; assumptions=assumptions,
            role=eq.name in isomorphism ? :type_isomorphism : :auto)
    end
    packed_operation_certificates!(registry)
    turn = only(eq for eq in equations if eq.name === :bead_turn)
    H.register_declared_equation!(registry, turn.name, turn.lhs.diagram,
        turn.rhs.diagram; assumptions=(:bijective_antipode,))
    R.antipode_target_certificates!(registry)
    R.antipode_antiproduct_coordinate_certificate!(registry)
    R.antipode_U_generator_certificates!(registry)
    R.antipode_source_certificate!(registry)
    registry, (inverses=inverses,pentagon=pentagon,
               reduced=reduced,core=core), beadchecks
end

"""Finite maps are independent index formulas, used only for registration."""
struct BeadProvider{P} <: H.AbstractHopfAlgProvider
    raw::P
    tensors::Dict{Symbol,Any}
end
H.structure_tensor(p::BeadProvider,op::Symbol)=H.structure_tensor(p.raw,op)
H._typed_operator_tensor(p::BeadProvider,op::Symbol)=
    haskey(p.tensors,op) ? p.tensors[op] : H._typed_operator_tensor(p.raw,op)

function numeric_provider(p)
    n=H.basis_dimension(p); N=n^2
    t(op)=H._typed_operator_tensor(p,op)
    mu,ma,da,s,si=t(:M),t(:M_A),t(:Delta_A),t(:S),t(:Sinv)
    sai=t(:Sinv_A); eu,ea=t(:Eta),t(:Eta_A)
    T=eltype(mu); ix(a,u)=(a-1)*n+u
    cross=A3.cross_tensor(p)
    pack=zeros(T,n,n,N)
    product=zeros(T,N,N,N); unit=zeros(T,N)
    target=zeros(T,n,n,n)
    for a in 1:n,u in 1:n
        pack[a,u,ix(a,u)]=1; unit[ix(a,u)]=ea[a]*eu[u]
    end
    for z in CartesianIndices(cross)
        u,b,x,y=Tuple(z); q=cross[z]; iszero(q) && continue
        for a in 1:n,c in 1:n,v in 1:n,w in 1:n
            product[ix(a,u),ix(b,v),ix(c,w)]+=q*ma[a,x,c]*mu[y,v,w]
        end
    end
    for a in 1:n,c in 1:n,i in 1:n,f1 in 1:n,f2 in 1:n,x in 1:n,y in 1:n
        target[a,c,i]+=da[i,f1,f2]*sai[f1,x]*ma[f2,a,y]*ma[y,x,c]
    end
    sh=zeros(T,N,N); shi=zeros(T,N,N); s2=s*s
    for a in 1:n,b in 1:n,i in 1:n
        q=target[a,b,i]; iszero(q) && continue
        for u in 1:n,p1 in 1:n,p2 in 1:n,z in 1:n
            r=q*s[u,p1]*s2[i,p2]*mu[p1,p2,z]; iszero(r) && continue
            for c in 1:n,v in 1:n
                sh[ix(a,u),ix(c,v)]+=r*cross[z,b,c,v]
            end
        end
        for u in 1:n,p1 in 1:n,c in 1:n,v in 1:n,w in 1:n
            shi[ix(a,u),ix(c,w)]+=q*si[u,p1]*cross[p1,b,c,v]*mu[v,i,w]
        end
    end
    positive=zeros(T,N,N); negative=zeros(T,N,N)
    for a in 1:n,u in 1:n,b in 1:n,v in 1:n
        positive[ix(b,v),ix(a,u)]=ea[a]*(u==b)*eu[v]
        negative[ix(a,u),ix(b,v)]=ea[a]*s[b,u]*eu[v]
    end
    BeadProvider(p,Dict{Symbol,Any}(:Pack_B=>pack,:Unpack_B=>permutedims(pack,(3,1,2)),
        :Mu_B=>product,:Eta_B=>unit,:S_B=>sh,:Sinv_B=>shi,:Turn_B=>sh,:Cross_H_UA=>cross,
        :PositiveVertex_B=>positive,:NegativeVertex_B=>negative))
end

"""S_H^2=id is derived, not an extra pivotal assumption. This is the
parity reduction used when local vertex beads cross component extrema."""
function turn_involution_certificate(registry)
    sh=antipode_coordinates()
    target_jS=tensor(R.target_L(),tensor(gen(:Eta_A),gen(:S)))
    factored=compose(target_jS,perm([3,4,1,2],[:A,:U,:A,:U]),A3.normal_product())
    reduction=H.ProofBuilder(:antipode_factor_units,factored,R.antipode_normal_form())
    A3._remove_structural_units!(reduction,registry)
    finish(reduction,registry)
    b=H.ProofBuilder(:bead_turn_involution,compose(sh,sh),ident(:A,:U);assumptions=MINIMAL)
    H.apply_rule_to_target!(b,registry,:relative_antipode_normal,:forward,
        compose(R.antipode_normal_form(),sh))
    for i in length(reduction.steps):-1:1
        s=reduction.steps[i]
        A3._apply_to_target_first!(b,registry,s.rule_id,:reverse,compose(reduction.states[i],sh))
    end
    for id in (:relative_antipode_antiproduct_coordinates,
               :relative_antipode_target_coordinates,:relative_antipode_U_generator,:involutory_U)
        A3._apply_first!(b,registry,id)
    end
    A3._remove_structural_units!(b,registry)
    p=finish(b,registry;creative_steps=[Dict("step"=>2,
        "reason"=>"factor S_H(a sharp u) as j(Su)t_L(a), then use anti-product and S_H t_L=s_L")])
    H.register_derived_rule!(registry,p.theorem,p.initial,p.expected_final,p)
    packed=gen(:Pack_B)
    b2=H.ProofBuilder(:bead_turn_involution_packed,
        compose(packed,gen(:S_B),gen(:S_B)),packed;assumptions=MINIMAL)
    apply_all!(b2,registry,:bead_antipode)
    A3._apply_first!(b2,registry,:bead_turn_involution)
    pp=finish(b2,registry)
    H.register_derived_rule!(registry,pp.theorem,pp.initial,pp.expected_final,pp)
    p
end

function registration_diagnostics(;mutate_turn=false,providers=nothing)
    rows=[]
    providers===nothing && (providers=(H.cyclic_group_algebra_provider(2),H.sweedler_h4_provider(),H.symmetric_group_algebra_provider()))
    for raw in providers
        p=numeric_provider(raw)
        for eq in definition_equations()
            rhs=mutate_turn && eq.name===:bead_turn ? gen(:Sinv_B) : eq.rhs.diagram
            lhs=eq.lhs.diagram
            # Wire-only identities are expanded by the tested coordinate isomorphism.
            if isempty(rhs.vertices)
                ins,_=H.diagram_boundary_edges(rhs)
                n=H.basis_dimension(raw)
                dims=[rhs.edges[e].object===:B ? n^2 : n for e in ins]
                expected=Dict(Tuple(vcat(collect(Tuple(i)),collect(Tuple(i))))=>1 for i in CartesianIndices(Tuple(dims)))
            else
                expected=C.numeric_contraction(rhs,p)
            end
            holds=C.numeric_contraction(lhs,p)==expected
            push!(rows,(rule=eq.name,provider=H.basis_id(raw),holds=holds))
        end
    end
    rows
end

step(kind, position, lower; sign=:none, turn=:none) =
    H.RTSliceStep(kind,position,sign,turn,Tuple(lower))

function mp_programs()
    x(p)=step(:crossing,p,(:up,:up);sign=:positive)
    v(p)=step(:virtual_crossing,p,(:up,:up))
    # Lower-to-upper reading of MST25 primary figure, also the convention
    # x23 tau12 x23 = x12 x23 x12 in 260922_mst-categorical-note.tex.
    H.RTProgram([:up,:up,:up],[x(2),v(1),x(2)]),
    H.RTProgram([:up,:up,:up],[x(1),x(2),x(1)])
end

function ps_programs()
    programs = Dict{Symbol,Tuple{H.RTProgram,H.RTProgram}}()
    for (id,source,lower,upper) in (
        (:PS_I,[:up,:up],:positive,:negative),
        (:PS_II,[:up,:up],:negative,:positive),
        (:PS_III,[:down,:up],:negative,:positive),
        (:PS_IV,[:up,:down],:negative,:positive))
        first = step(:crossing,1,source;sign=lower)
        second = step(:crossing,1,reverse(source);sign=upper)
        programs[id] = (H.RTProgram(copy(source),[first,second]),
                        H.RTProgram(copy(source),H.RTSliceStep[]))
    end
    programs
end

"""Expand packed multiplication and remove only structural units."""
function normalize_mp!(builder,registry,reduced_target)
    unpack3=tensor(gen(:Unpack_B),gen(:Unpack_B),gen(:Unpack_B))
    pack3=tensor(gen(:Pack_B),gen(:Pack_B),gen(:Pack_B))
    inner=compose(builder.initial,unpack3)
    coordinate_builder=H.ProofBuilder(:mp_coordinate_normalization,inner,inner)
    expand_vertices!(coordinate_builder,registry)
    while !isempty(H.find_matches(registry.rules[:bead_product].lhs,
                                  coordinate_builder.current))
        A3._apply_first!(coordinate_builder,registry,:bead_product)
    end
    while !isempty(H.find_matches(registry.rules[:bead_pack_unpack].lhs,
                                  coordinate_builder.current))
        A3._apply_first!(coordinate_builder,registry,:bead_pack_unpack)
    end
    A3._remove_structural_units!(coordinate_builder,registry)
    H.diagram_isomorphic(coordinate_builder.current,reduced_target) ||
        error("coordinate MP endpoint differs from reduced W word")
    coordinate_builder.expected_final=H.clone_diagram(coordinate_builder.current)
    coordinate_proof=H.certificate(coordinate_builder)
    states=H.replay_certificate(coordinate_proof,registry).states
    # Expose coordinates, then replay exactly the coordinate normalization
    # beneath the three output packs. First-match search in that larger graph
    # can select a different redex, so use each saved target state.
    for n in 1:3
        factors=[i <= n ? compose(gen(:Unpack_B),gen(:Pack_B)) : ident(:B)
                 for i in 1:3]
        target=compose(builder.initial,tensor(factors...))
        H.apply_rule_to_target!(builder,registry,:bead_unpack_pack,:reverse,target)
    end
    H.diagram_isomorphic(builder.current,compose(inner,pack3)) ||
        error("MP pack/unpack insertion does not expose coordinates")
    for (index,step) in enumerate(coordinate_proof.steps)
        H.apply_rule_to_target!(builder,registry,step.rule_id,step.direction,
            compose(states[index+1],pack3))
    end
    H.diagram_isomorphic(builder.current,compose(reduced_target,pack3)) ||
        error("packed MP coordinate endpoint differs from reduced W word")
    builder
end

"""Primary MP: three real vertices to two real and one virtual vertex.

The four-step core is itself a replayed subcertificate of the independent
28-step W pentagon. The outer steps are product definitions and unit laws.
"""
function mp_certificate(registry,lemmas)
    left,right=mp_programs()
    # Incoming-port convention compatible with the W12 W13 W23 = W23 W12
    # pentagon; the source graphic's outgoing-port labels reverse at a vertex.
    lv=bead_value(left)
    rv=bead_value(right)
    lv.connectivity==rv.connectivity || error("primary MP connectivity differs")
    lnorm=H.ProofBuilder(:mp_left_normalization,lv.beads,lv.beads)
    rnorm=H.ProofBuilder(:mp_right_normalization,rv.beads,rv.beads)
    # P=(13): pentagon factors are in outgoing order, while J factors are
    # ordered by oriented incoming component. Ordered interfaces matter.
    output_to_components=perm([5,6,3,4,1,2],repeat([:A,:U],3))
    ltarget=compose(lemmas.reduced[:rhs].expected_final,output_to_components)
    rtarget=compose(lemmas.reduced[:lhs].expected_final,output_to_components)
    normalize_mp!(lnorm,registry,ltarget)
    normalize_mp!(rnorm,registry,rtarget)
    lnorm.expected_final=H.clone_diagram(lnorm.current)
    rnorm.expected_final=H.clone_diagram(rnorm.current)
    lp=H.certificate(lnorm)
    rp=H.certificate(rnorm)
    H.replay_certificate(lp,registry).valid || error("MP left normalization")
    H.replay_certificate(rp,registry).valid || error("MP right normalization")
    pack3=tensor(gen(:Pack_B),gen(:Pack_B),gen(:Pack_B))
    H.diagram_isomorphic(lnorm.current,
        compose(ltarget,pack3)) ||
        error("MP left does not reach W23 W12; got $(sort([v.operator for v in values(lnorm.current.vertices)]))")
    H.diagram_isomorphic(rnorm.current,
        compose(rtarget,pack3)) ||
        error("MP right does not reach W12 W13 W23")
    builder=H.ProofBuilder(:primary_MP_universal,rv.beads,lv.beads)
    for step in rp.steps
        H.apply_rule!(builder,registry,step.rule_id,step.direction,step.location)
    end
    H.apply_rule_to_target!(builder,registry,:bead_pentagon_core,:reverse,
                            lnorm.current)
    states=H.replay_certificate(lp,registry).states
    for index in length(lp.steps):-1:1
        step=lp.steps[index]
        direction=step.direction===:forward ? :reverse : :forward
        A3._apply_to_target_first!(builder,registry,step.rule_id,direction,
                                   states[index])
    end
    proof=H.with_certificate_metadata(H.certificate(builder);
        source_certificate="heisenberg_pentagon (28 steps)",
        creative_steps=[Dict("step"=>length(rp.steps)+1,
            "reason"=>"identify the normalized three-vertex bead word with the replayed pentagon core")])
    result=H.replay_certificate(proof,registry)
    result.valid || error("MP replay: $(result.reason) $(result.message)")
    (connectivity=lv.connectivity,proof=proof,
     normalizations=(left=lp,right=rp))
end

"""Compile real/virtual crossings and Morse turns to (PΓ,JW).

In up/up (and down/down) views positive incoming left/right receive W2/W1;
negative incoming legs receive Winv1/Winv2. The mixed views interchange those
two placements, as required by the fixed four-port tensor's typed mates.
Local downward legs and every intervening extremum transport by the fixed
right-mate S_H. All transports are retained in the IR; reduction of S_H^2
requires the separate minimal-scope certificate. Later beads multiply on the
left. Closed components are rejected.
"""
function bead_value(program::H.RTProgram; flip_sign_at::Int=0,
                    inverse_turn_at::Int=0, swap_legs::Bool=false,
                    inverse_vertex_at::Int=0)
    all(x -> x in (:up,:down),program.source) || error("invalid boundary direction")
    adjacency = Dict{Int,Vector{Int}}()
    endpoints = Dict{Int,Tuple{Symbol,Int}}()
    bead_at = Dict{Int,Tuple{Int,Int}}()
    local_down = Dict{Tuple{Int,Int},Bool}()
    extrema = Set{Int}()
    generators = H.TensorDiagram[]
    next_node = Ref(0)
    function node!()
        next_node[] += 1
        adjacency[next_node[]] = Int[]
        next_node[]
    end
    function join!(a,b)
        push!(adjacency[a],b); push!(adjacency[b],a)
    end
    current = copy(program.source)
    active = Int[]
    for i in eachindex(current)
        n=node!(); endpoints[n]=(:source,i); push!(active,n)
    end
    for (si,step) in enumerate(program.steps)
        step.kind in (:crossing,:virtual_crossing) && length(step.lower)!=2 && error("crossing requires two ordered legs")
        step.kind in (:cup,:cap) && !(step.turn in (:left,:right)) && error("turn requires left/right")
        source,target = H._rt_signature(step)
        all(x -> x in (:up,:down),source) || error("invalid step direction")
        k = length(source)
        maximum_position = k == 0 ? length(current)+1 : length(current)-k+1
        1 <= step.position <= maximum_position || error("bad step position")
        k == 0 || current[step.position:step.position+k-1] == source ||
            error("bad oriented step input")
        before = active[1:step.position-1]
        after = active[step.position+k:end]
        if step.kind === :crossing
            sign = si == flip_sign_at ?
                (step.sign === :positive ? :negative : :positive) : step.sign
            sign in (:positive,:negative) || error("bad vertex sign")
            inverse = xor(sign === :negative, si == inverse_vertex_at)
            crossing = inverse ? gen(:NegativeVertex_B) :
                compose(gen(:PositiveVertex_B),perm([2,1],[:B,:B]))
            # MST24 ^mst24-fig-0049, ^mst24-blk-0093, ^mst24-fig-0094;
            # 260922 note physical ports (-i,+i,-o,+o): positive
            # (LL,LR,UL,UR)=(b,a,c,d), negative=(a,b,d,c).
            mixed = count(==(:down),source)==1
            legs = xor(xor(sign === :positive, mixed), swap_legs) ? [2,1] : [1,2]
            push!(generators,crossing)
            gi=length(generators)
            left,right=node!(),node!()
            join!(active[step.position],left)
            join!(active[step.position+1],right)
            bead_at[left]=(gi,legs[1])
            bead_at[right]=(gi,legs[2])
            local_down[(gi,legs[1])]=source[1] === :down
            local_down[(gi,legs[2])]=source[2] === :down
            active=vcat(before,[right,left],after)
        elseif step.kind === :virtual_crossing
            active=vcat(before,[active[step.position+1],active[step.position]],after)
        elseif step.kind === :cup
            n=node!(); push!(extrema,n); active=vcat(before,[n,n],after)
        elseif step.kind === :cap
            n=node!(); push!(extrema,n); join!(active[step.position],n)
            join!(active[step.position+1],n)
            active=vcat(before,after)
        elseif step.kind !== :identity
            error("unsupported step $(step.kind)")
        end
        current=vcat(current[1:step.position-1],target,current[step.position+k:end])
    end
    for (i,n) in enumerate(active)
        terminal=node!(); endpoints[terminal]=(:target,i); join!(n,terminal)
    end
    for (n,links) in adjacency
        length(links) == (haskey(endpoints,n) ? 1 : 2) ||
            error("non-interval graph")
    end
    incoming=sort([n for n in keys(endpoints) if
        (endpoints[n][1] === :source && program.source[endpoints[n][2]] === :up) ||
        (endpoints[n][1] === :target && current[endpoints[n][2]] === :down)];
        by=n -> (endpoints[n][1] === :source ? 0 : 1,endpoints[n][2]))
    connectivity=Tuple{Tuple{Symbol,Int},Tuple{Symbol,Int}}[]
    words=Vector{Tuple{Int,Int}}[]
    # A vertex leg is first read in its local up/down frame, then moved along
    # the component through its extrema to the oriented incoming frame.
    # Retain every transport in the IR. S_H^2=id is NOT silently reduced by
    # this compiler: the slice certificates replay that separate lemma.
    transported=Dict{Tuple{Int,Int},Int}()
    visited=Set{Int}()
    for start in incoming
        start in visited && continue
        path=Int[start]; previous=0; at=start
        while true
            push!(visited,at)
            choices=[n for n in adjacency[at] if n != previous]
            isempty(choices) && break
            length(choices)==1 || error("branched strand")
            previous,at=at,only(choices)
            at in visited && error("cyclic strand")
            push!(path,at)
        end
        haskey(endpoints,at) || error("no terminal endpoint")
        push!(connectivity,(endpoints[start],endpoints[at]))
        push!(words,[bead_at[n] for n in reverse(path) if haskey(bead_at,n)])
        bends=0
        for n in path
            n in extrema && (bends+=1)
            if haskey(bead_at,n)
                leg=bead_at[n]
                transported[leg]=Int(local_down[leg])+bends
                isodd(transported[leg]) == (endpoints[start][1] === :target) || error("turn parity")
            end
        end
    end
    length(visited)==length(adjacency) || error("closed component")
    source_legs=Tuple{Int,Int}[(gi,leg) for (gi,d) in enumerate(generators)
                                    for leg in 1:last(H.diagram_arity(d))]
    real_steps=findall(s -> s.kind === :crossing,program.steps)
    for gi in eachindex(generators)
        actions=[compose(ident(:B),[gen(real_steps[gi]==inverse_turn_at && j==1 ? :Sinv_B : :Turn_B)
            for j in 1:transported[(gi,leg)]]...) for leg in 1:2]
        generators[gi]=compose(generators[gi],tensor(actions...))
    end
    ordered=reduce(vcat,words;init=Tuple{Int,Int}[])
    length(ordered)==length(source_legs) && length(unique(ordered))==length(ordered) ||
        error("bead leg used incorrectly")
    result = if isempty(source_legs)
        isempty(connectivity) ? ident() : tensor([gen(:Eta_B) for _ in connectivity]...)
    else
        positions=[findfirst(==(leg),source_legs) for leg in ordered]
        all(!isnothing,positions) || error("missing bead leg")
        arranged=compose(tensor(generators...),perm(Int.(positions),fill(:B,length(positions))))
        folds=H.TensorDiagram[]
        for word in words
            if isempty(word)
                push!(folds,gen(:Eta_B))
            else
                fold=ident(:B)
                for _ in 2:length(word)
                    fold=compose(tensor(fold,ident(:B)),gen(:Mu_B))
                end
                push!(folds,fold)
            end
        end
        compose(arranged,tensor(folds...))
    end
    H.assert_valid(result)
    BeadValue(connectivity,result)
end

function apply_all!(b, registry, id; direction=:forward)
    pattern = direction === :forward ? registry.rules[id].lhs : registry.rules[id].rhs
    for _ in 1:100
        isempty(H.find_matches(pattern,b.current)) && return b
        A3._apply_first!(b,registry,id;direction=direction)
    end
    error("unbounded reduction: $id")
end

function expand_vertices!(b,registry)
    apply_all!(b,registry,:bead_vertex_positive)
    apply_all!(b,registry,:bead_vertex_negative)
    b
end

function finish(b,registry; creative_steps=Any[])
    p=H.with_certificate_metadata(H.certificate(b);creative_steps=creative_steps)
    replay=H.replay_certificate(p,registry)
    replay.valid || error("$(p.theorem): $(replay.reason) $(replay.message)")
    p
end

"""PS is a tensor of an inverse identity with an anti-algebra map on each
downward component. Component order follows oriented incoming endpoints."""
function ps_certificate(id,registry)
    lhs,rhs=ps_programs()[id]
    lv,rv=bead_value(lhs),bead_value(rhs)
    lv.connectivity==rv.connectivity || error("PS connectivity")
    mixed=id in (:PS_III,:PS_IV)
    b=H.ProofBuilder(id,lv.beads,rv.beads;assumptions=mixed ? MINIMAL : Symbol[])
    expand_vertices!(b,registry)
    apply_all!(b,registry,:bead_turn)
    apply_all!(b,registry,:bead_antipode)
    apply_all!(b,registry,:bead_product)
    if mixed
        A3._apply_first!(b,registry,:relative_antipode_antiproduct_coordinates;direction=:reverse)
    end
    candidates=[]
    for inv in (:W_inverse_left,:W_inverse_right)
        rule=registry.rules[inv]
        for swap in (false,true), down in (0,1,2)
            mixed == (down>0) || continue
            maps=tensor([i==down ? antipode_coordinates() : ident(:A,:U) for i in 1:2]...)
            order=swap ? perm([3,4,1,2],[:A,:U,:A,:U]) : ident(:A,:U,:A,:U)
            tail=compose(maps,order,tensor(gen(:Pack_B),gen(:Pack_B)))
            H.diagram_isomorphic(b.current,compose(rule.lhs,tail)) && push!(candidates,(inv,tail))
        end
    end
    length(candidates)==1 || error("$id: $(length(candidates)) inverse endpoints; $(sort([v.operator for v in values(b.current.vertices)]))")
    inv,tail=only(candidates)
    creative=length(b.steps)+1
    H.apply_rule_to_target!(b,registry,inv,:forward,compose(registry.rules[inv].rhs,tail))
    if mixed
        A3._apply_first!(b,registry,:relative_antipode_U_generator)
        A3._apply_first!(b,registry,:antipode_unit)
    end
    apply_all!(b,registry,:bead_unit;direction=:reverse)
    p=finish(b,registry;creative_steps=[Dict("step"=>creative,
        "reason"=>"match the ordered component tensor to the replayed W inverse identity after reversing the downward product")])
    (connectivity=lv.connectivity,proof=p,inverse_lemma=inv,
        method_b_required_for_equality=false)
end

"""Fock comparison used only to certify the chosen vertex convention.
It is not used to define, or prove moves for, the universal bead value."""
function vertex_action(;inverse=false)
    p=H.RTProgram([:up,:up],[step(:crossing,1,(:up,:up);sign=inverse ? :negative : :positive)])
    j=bead_value(p).beads
    coords=compose(j,tensor(gen(:Unpack_B),gen(:Unpack_B)))
    compose(tensor(coords,ident(:A,:A)),
        perm([1,2,5,3,4,6],[:A,:U,:A,:U,:A,:A]),
        tensor(C.fock_action(),C.fock_action()),perm([2,1],[:A,:A]))
end

function local_comparison_certificate(registry;inverse=false)
    x=vertex_action(inverse=inverse)
    # Remove the physical crossing permutation to compare the fixed
    # (-i,+i,-o,+o) tensor certified in area3_closure.jl.
    waction=inverse ? compose(x,perm([2,1],[:A,:A])) :
                      compose(perm([2,1],[:A,:A]),x)
    pairing=compose(perm([1,3,2,4],[:A,:A,:U,:U]),tensor(gen(:Eval_AU),gen(:Eval_AU)))
    lhs=compose(tensor(waction,ident(:U,:U)),pairing)
    cp=C.local_vertex_certificate(registry;inverse=inverse)
    H.register_derived_rule!(registry,cp.theorem,cp.initial,cp.expected_final,cp)
    b=H.ProofBuilder(inverse ? :bead_MST_negative : :bead_MST_positive,lhs,cp.expected_final)
    expand_vertices!(b,registry)
    apply_all!(b,registry,:bead_pack_unpack)
    H.diagram_isomorphic(b.current,cp.initial) || error("bead/MST ordered local mismatch")
    A3._apply_first!(b,registry,cp.theorem)
    finish(b,registry)
end

function sequential_program(source,operations)
    current=collect(source); steps=H.RTSliceStep[]
    for (kind,pos,sign) in operations
        s=step(kind,pos,current[pos:pos+1];sign=sign)
        push!(steps,s); current[pos:pos+1]=reverse(current[pos:pos+1])
    end
    H.RTProgram(collect(source),steps)
end

opposite(d)=d===:up ? :down : :up
cupturn(a)=a===:up ? :left : :right
capturn(a)=a===:down ? :left : :right

"""Both quarter-turn directions, all four boundary typings, both signs.
The inserted extrema retain their transport operators until proof replay."""
function rotation_programs(source,sign,side)
    a,b=source
    lhs=H.RTProgram(collect(source),[step(:crossing,1,source;sign=sign)])
    steps=if side===:left
        [step(:cup,1,();turn=cupturn(b)),
         step(:crossing,2,(opposite(b),a);sign=sign),
         step(:cap,3,();turn=capturn(opposite(b)))]
    else
        [step(:cup,3,();turn=cupturn(opposite(a))),
         step(:crossing,2,(b,opposite(a));sign=sign),
         step(:cap,1,();turn=capturn(a))]
    end
    lhs,H.RTProgram(collect(source),steps)
end

function structural_programs()
    pairs=Dict{String,Tuple{H.RTProgram,H.RTProgram}}()
    il,ir,hl,hr=H._structural_programs()
    pairs["slice-unit-strip"]=(il,ir)
    pairs["slice-height-interchange"]=(hl,hr)
    for id in ("2.1a","2.1b","2.2a","2.2b")
        l,r,_=H._kassel_programs()[id]
        pairs["slice-cup-cap-cancellation-"*id]=(l,r)
    end
    for a in (:up,:down),b in (:up,:down),sign in (:positive,:negative),side in (:left,:right)
        pairs["slice-vertex-rotation-$a-$b-$sign-$side"]=rotation_programs((a,b),sign,side)
    end
    # Nonempty disjoint real pieces also test tensor interchange.
    for sign in (:positive,:negative)
        ops=[(:crossing,1,sign),(:crossing,3,sign)]
        pairs["slice-height-real-$sign"]=(sequential_program([:up,:down,:down,:up],ops),
            sequential_program([:up,:down,:down,:up],reverse(ops)))
    end
    for a in (:up,:down),b in (:up,:down)
        p=sequential_program([a,b],[(:virtual_crossing,1,:none),(:virtual_crossing,1,:none)])
        pairs["RM-virtual-II-$a-$b"]=(p,H.RTProgram([a,b],H.RTSliceStep[]))
        for c in (:up,:down)
            src=[a,b,c]
            left=[(:virtual_crossing,k,:none) for k in (1,2,1)]
            right=[(:virtual_crossing,k,:none) for k in (2,1,2)]
            pairs["RM-virtual-III-$a-$b-$c"]=(sequential_program(src,left),sequential_program(src,right))
            for (i,j,label) in ((1,3,"left"),(3,1,"right")),sign in (:positive,:negative)
                l=copy(left); r=copy(right)
                l[i]=(:crossing,left[i][2],sign); r[j]=(:crossing,right[j][2],sign)
                pairs["RM-mixed-$label-$a-$b-$c-$sign"]=(sequential_program(src,l),sequential_program(src,r))
            end
        end
    end
    for a in (:up,:down),side in (:left,:right)
        p=if side===:left
            H.RTProgram([a],[step(:cup,1,();turn=cupturn(opposite(a))),
                step(:virtual_crossing,2,(a,a)),step(:cap,1,();turn=capturn(opposite(a)))])
        else
            H.RTProgram([a],[step(:cup,2,();turn=cupturn(a)),
                step(:virtual_crossing,1,(a,a)),step(:cap,2,();turn=capturn(a))])
        end
        pairs["RM-virtual-kink-$side-$a"]=(p,H.RTProgram([a],H.RTSliceStep[]))
    end
    pairs
end

function structural_certificate(name,programs,registry)
    l,r=bead_value.(programs)
    l.connectivity==r.connectivity || error("$name: connectivity mismatch")
    if H.diagram_isomorphic(l.beads,r.beads)
        return finish(H.ProofBuilder(Symbol(name),l.beads,r.beads),registry)
    end
    left=H.ProofBuilder(Symbol(name),l.beads,r.beads;assumptions=MINIMAL)
    right=H.ProofBuilder(:slice_right,r.beads,r.beads;assumptions=MINIMAL)
    for b in (left,right)
        expand_vertices!(b,registry)
        apply_all!(b,registry,:bead_turn)
        apply_all!(b,registry,:bead_turn_involution_packed)
    end
    R._join_relative!(left,right,registry)
    finish(left,registry)
end

function fault_replay(p,initial,registry)
    changed=H.ProofCertificate(p.theorem,initial,p.expected_final,
        p.declared_assumptions,p.steps,p.metadata)
    rr=H.replay_certificate(changed,registry)
    (rejected=!rr.valid,reason=rr.reason,first_detection=rr.failed_step)
end

end # module
