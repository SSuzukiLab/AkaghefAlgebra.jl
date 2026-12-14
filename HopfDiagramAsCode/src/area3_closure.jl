module Area3Closure

import HopfDiagramAsCode
const H = HopfDiagramAsCode

# All maps below use ordered A=U* and U wires. No component is evaluated here.
const REGISTRY = H.Area3Heisenberg.algebra_registry()
for (name, inputs, outputs) in (
    (:Lambda_U, Symbol[], [:U]), (:Omega_A, Symbol[], [:A,:A]),
    (:Frobenius_B, [:A,:A], Symbol[]), (:Nakayama_A, [:A], [:A]),
    (:G_H, Symbol[], [:A,:U]),
    (:Closure_Act, [:Hreg,:A], [:A]),
    (:Closure_P, [:U], [:Hreg]),
    (:Closure_I, [:A,:U], [:Hreg]),
    (:Closure_Coord, [:Hreg], [:A,:U]),
    (:Closure_Ev, [:Hreg2], [:A]),
    (:Closure_Coev, [:A], [:Hreg2]))
    H.register!(REGISTRY,H.OperatorSpec(name,length(inputs),length(outputs);
        input_objects=inputs,output_objects=outputs,leg_order_policy=:explicit_ports))
end
const REGISTRATION_CACHE = Dict{String,Any}()
gen(op::Symbol) = H.generator_diagram(op; registry=REGISTRY)
ident(objects::Symbol...) = H.identity_diagram(Symbol[objects...])
perm(p, objects) = H.permutation_diagram(p; objects=objects)
compose(ds...) = H.compose_diagrams(ds...)
tensor(ds...) = H.tensor_diagrams(ds...)

"""rho_Fock: A,U,A -> A; (a,u,f) |-> a (u ▷ f).

The right coregular convention is u ▷ f = f_(1) <f_(2),u>.
MST24 ^mst24-blk-0021 and ^mst24-blk-0100.
"""
function fock_action()
    compose(tensor(ident(:A), ident(:U), gen(:Delta_A)),
            perm([1, 3, 4, 2], [:A, :U, :A, :A]),
            tensor(ident(:A), ident(:A), gen(:Eval_AU)),
            gen(:M_A))
end

"""tr: A,U -> k, the dual-basis closure of rho_Fock(a,u)."""
function fock_trace()
    compose(tensor(ident(:A), ident(:U), gen(:Coev_UA)),
            perm([1, 2, 4, 3], [:A, :U, :U, :A]),
            tensor(fock_action(), ident(:U)),
            gen(:Eval_AU))
end

"""Σ_i <f^i,e_i> = dim(U) as a symbolic closed diagram."""
function dimension_loop()
    compose(gen(:Coev_UA), perm([2, 1], [:U, :A]), gen(:Eval_AU))
end

function trace_unit()
    compose(tensor(gen(:Eta_A), gen(:Eta)), fock_trace())
end

"""Reduce the unit trace to one symbolic U/A dimension loop."""
function unit_trace_certificate(registry=H.area2_dual_basis_registry())
    builder = H.ProofBuilder(:fock_trace_unit, trace_unit(), dimension_loop())
    for id in (:pair_unit_U, :right_counit_A, :left_unit_A)
        matches = H.find_matches(registry.rules[id].lhs, builder.current)
        isempty(matches) && error("unit trace: no occurrence of $id")
        H.apply_rule!(builder, registry, id, :forward, first(matches))
    end
    proof = H.certificate(builder)
    result = H.replay_certificate(proof, registry)
    result.valid || error("unit trace: $(result.reason): $(result.message)")
    return proof
end

"""T_+(a,b,c,d)=Σ_j M(c,j,a) Δ(d,j,b), as U,U -> U,U."""
function mst_positive()
    compose(tensor(ident(:U), gen(:Delta)),
            tensor(gen(:M), ident(:U)))
end

"""T_-(a,b,c,d)=Σ_{j,r} M(c,r,a) S(r,j) Δ(d,j,b)."""
function mst_negative()
    compose(tensor(ident(:U), gen(:Delta)),
            tensor(ident(:U), gen(:S), ident(:U)),
            tensor(gen(:M), ident(:U)))
end

"""Ordinary vector-space trace of an endomorphism of U, using coev/ev."""
function trace_U(d::H.TensorDiagram)
    H.diagram_boundary_objects(d) == ([:U], [:U]) ||
        throw(ArgumentError("trace_U expects U -> U"))
    compose(gen(:Coev_UA), tensor(d, ident(:A)),
            perm([2, 1], [:U, :A]), gen(:Eval_AU))
end

"""MST24 ^mst24-blk-0098--0099: one positive vertex closure for S^3."""
single_vertex_mst() = trace_U(compose(gen(:Delta),
    perm([2, 1], [:U, :U]), gen(:M)))

"""MST24 ^mst24-blk-0055--0057: lens L(2,1) scalar endpoint."""
lens_2_1_mst() = trace_U(gen(:S))

"""MST24 ^mst24-blk-0052--0054: T_2 T_1=Σ_i(f^i sharp e_i)."""
function single_vertex_bead()
    compose(gen(:Coev_UA), perm([2, 1], [:U, :A]), fock_trace())
end

"""The Heisenberg cross U,A -> A,U, expanded into Hopf diagrams."""
function heisenberg_cross()
    compose(tensor(gen(:Delta), gen(:Delta_A)),
            perm([4, 1, 3, 2], [:U, :U, :A, :A]),
            tensor(gen(:Eval_AU), ident(:A), ident(:U)))
end

"""(a sharp u)(b sharp v) with its cross expanded; no opaque operator."""
function heisenberg_product()
    compose(tensor(ident(:A), heisenberg_cross(), ident(:U)),
            tensor(gen(:M_A), gen(:M)))
end

"""MST24 ^mst24-blk-0055--0057 word T2 T1 T1' T2', before trace.

This is a source word candidate, not an assertion that W7's J_W emits it.
"""
function lens_2_1_source_word()
    compose(tensor(gen(:Coev_UA), gen(:Coev_UA)),
            perm([2, 1, 3, 4], [:U, :A, :U, :A]),
            tensor(ident(:A), ident(:U), heisenberg_cross()),
            heisenberg_product())
end

lens_2_1_source_trace() = compose(lens_2_1_source_word(), fock_trace())

"""Typed tr(hh') and tr(h'h) endpoints; no relation-specific rule is used."""
function trace_cyclicity_target()
    lhs = compose(heisenberg_product(), fock_trace())
    rhs = compose(perm([3, 4, 1, 2], [:A, :U, :A, :U]),
                  heisenberg_product(), fock_trace())
    return lhs, rhs
end

"""Independent boundary-order diagnostic, agreeing with the repaired kernel."""
function boundary_order_isomorphic(lhs::H.TensorDiagram, rhs::H.TensorDiagram)
    H.diagram_boundary_objects(lhs) == H.diagram_boundary_objects(rhs) || return false
    li, lo = H.diagram_boundary_edges(lhs)
    ri, ro = H.diagram_boundary_edges(rhs)
    for match in H.find_matches(lhs, rhs)
        all(match.edge_map[a] == b for (a, b) in zip(li, ri)) || continue
        all(match.edge_map[a] == b for (a, b) in zip(lo, ro)) || continue
        return true
    end
    return false
end

"""Expanded smash action on a test functional; no End(A) isomorphism is used."""
function action_product_targets()
    lhs = compose(tensor(heisenberg_product(), ident(:A)), fock_action())
    rhs = compose(tensor(ident(:A,:U), fock_action()), fock_action())
    lhs, rhs
end

function apply_first!(builder, registry, id; direction=:forward)
    rule = registry.rules[id]
    pattern = direction === :forward ? rule.lhs : rule.rhs
    matches = H.find_matches(pattern, builder.current)
    isempty(matches) && error("$(builder.theorem): no occurrence of $id ($direction)")
    H.apply_rule!(builder, registry, id, direction, first(matches))
end

"""The two independent dual-basis sums with their evaluation indices crossed."""
function double_trace_contraction()
    compose(tensor(ident(:A,:U,:A,:U), gen(:Coev_UA), gen(:Coev_UA)),
        perm([1,2,6,3,4,8,5,7], [:A,:U,:A,:U,:U,:A,:U,:A]),
        tensor(fock_action(), fock_action(), ident(:U,:U)),
        perm([1,4,2,3], [:A,:A,:U,:U]),
        tensor(gen(:Eval_AU), gen(:Eval_AU)))
end

function local_vertex_targets(; inverse=false)
    # W = (1 sharp e_i) tensor (f^i sharp 1), as in W7.W_beads.
    cup = inverse ? compose(gen(:Coev_UA), tensor(gen(:S),ident(:A))) : gen(:Coev_UA)
    w = tensor(gen(:Eta_A), cup, gen(:Eta))
    action = compose(tensor(w,ident(:A,:A)),
        perm([1,2,5,3,4,6],[:A,:U,:A,:U,:A,:A]),
        tensor(fock_action(), fock_action()))
    pairing = compose(perm([1,3,2,4],[:A,:A,:U,:U]),
        tensor(gen(:Eval_AU),gen(:Eval_AU)))
    lhs = compose(tensor(action,ident(:U,:U)),pairing)
    rhs = compose(tensor(ident(:A,:A),inverse ? mst_negative() : mst_positive()),pairing)
    lhs,rhs
end

function checked_proof(builder, registry; creative_steps=[])
    proof = H.with_certificate_metadata(H.certificate(builder);
        creative_steps=creative_steps)
    result = H.replay_certificate(proof, registry)
    result.valid || error("$(proof.theorem): $(result.reason): $(result.message)")
    proof
end

function apply_target!(builder,registry,id,direction,target)
    rule=registry.rules[id]
    lhs,rhs=H._rule_sides(rule,direction)
    for match in H.find_matches(lhs,builder.current)
        if H.diagram_isomorphic(H.rewrite_diagram(builder.current,lhs,rhs,match),target)
            return H.apply_rule!(builder,registry,id,direction,match)
        end
    end
    error("$id/$direction cannot reach the ordered target")
end

"""Exact sparse contraction of the *actual endpoints*, for registration only.

The package's brute-force evaluator enumerates all internal edge assignments;
that is prohibitive for the closed lens endpoint. Variable elimination changes
only the finite diagnostic algorithm, never the symbolic proof kernel.
"""
function numeric_contraction(d,provider)
    inputs,outputs=H.diagram_boundary_edges(d)
    boundary=vcat(inputs,outputs)
    scalar=eltype(H.structure_tensor(provider,:M).data)
    table_type=Dict{Tuple,scalar}
    factors=Tuple{Vector{Symbol},table_type}[]
    tensors=Dict(op=>H._typed_operator_tensor(provider,op)
        for op in unique([v.operator for v in Base.values(d.vertices)]))
    for vertex in Base.values(d.vertices)
        order=H.local_leg_order(d,vertex.id)
        edges=[x.edge for x in vcat(order.inputs,order.outputs)]
        vars=unique(edges)
        positions=[findfirst(==(e),edges) for e in vars]
        values=table_type()
        tensor=tensors[vertex.operator]
        for index in CartesianIndices(tensor)
            value=tensor[index]
            iszero(value) && continue
            all(index[i]==index[j] for i in eachindex(edges),j in eachindex(edges) if edges[i]==edges[j]) || continue
            key=Tuple(index[i] for i in positions)
            values[key]=value
        end
        push!(factors,(vars,values))
    end
    function join(left,right)
        lv,lt=left; rv,rt=right
        common=intersect(lv,rv)
        li=[findfirst(==(x),lv) for x in common]
        ri=[findfirst(==(x),rv) for x in common]
        extra=[i for i in eachindex(rv) if !(rv[i] in lv)]
        buckets=Dict{Tuple,Vector{Tuple{Tuple,scalar}}}()
        for (key,value) in rt
            push!(get!(buckets,Tuple(key[i] for i in ri),Tuple{Tuple,scalar}[]),(key,value))
        end
        result=table_type()
        for (key,value) in lt
            for (rkey,rvalue) in get(buckets,Tuple(key[i] for i in li),Tuple{Tuple,scalar}[])
                merged=Tuple(vcat(collect(key),[rkey[i] for i in extra]))
                result[merged]=get(result,merged,zero(scalar))+value*rvalue
            end
        end
        (vcat(lv,rv[extra]),result)
    end
    remaining=setdiff(collect(keys(d.edges)),boundary)
    while !isempty(remaining)
        sizes=[length(unique(reduce(vcat,[vars for (vars,_) in factors if edge in vars];init=Symbol[]))) for edge in remaining]
        edge=remaining[argmin(sizes)]
        selected=findall(f->edge in f[1],factors)
        isempty(selected) && error("unrepresented internal edge")
        merged=reduce(join,factors[selected])
        vars,values=merged
        at=findfirst(==(edge),vars)
        reduced=table_type()
        for (key,value) in values
            k=Tuple(key[i] for i in eachindex(vars) if i!=at)
            reduced[k]=get(reduced,k,zero(scalar))+value
        end
        deleteat!(factors,selected)
        deleteat!(vars,at)
        push!(factors,(vars,filter(p->!iszero(last(p)),reduced)))
        filter!(!=(edge),remaining)
    end
    vars,values=reduce(join,factors)
    Set(vars)==Set(boundary) || error("unrepresented boundary wire")
    order=[findfirst(==(x),vars) for x in boundary]
    Dict(Tuple(key[i] for i in order)=>value for (key,value) in values if !iszero(value))
end

function registration_diagnostics(p)
    key=string(p.theorem,H.semantic_hash(p.initial),H.semantic_hash(p.expected_final))
    get!(REGISTRATION_CACHE,key) do
        reports=[Dict("provider"=>String(H.basis_id(provider)),
            "status"=>"verified-computationally",
            "scope"=>"full endpoint tensors on this provider; registration diagnostic only",
            "holds"=>numeric_contraction(p.initial,provider)==numeric_contraction(p.expected_final,provider))
            for provider in (H.cyclic_group_algebra_provider(2),H.sweedler_h4_provider(),H.symmetric_group_algebra_provider())]
        all(row->row["holds"],reports) || error("$(p.theorem): endpoint registration mismatch")
        reports
    end
end

function register_checked_derived!(registry,p)
    # Finite diagnostics are optional and never a proof admission criterion.
    checked_foundation(p,registry)
    haskey(registry.rules,p.theorem) ||
        H.register_derived_rule!(registry,p.theorem,p.initial,p.expected_final,p)
end

"""Replay and classify the transitive foundation, rejecting asserted debt."""
function checked_foundation(p, registry)
    result=H.replay_certificate(p,registry)
    result.valid || error("$(p.theorem): $(result.reason): $(result.message)")
    rows=[Dict("id"=>String(id),"kind"=>String(registry.rules[id].kind))
          for id in sort!(collect(H.certificate_foundation(p,registry));by=String)]
    debt=filter(row->row["kind"]=="unproved",rows)
    isempty(debt) || error("$(p.theorem): unproved foundation $(debt)")
    Dict("rules"=>rows,"primitive"=>[x["id"] for x in rows if x["kind"] in ("base","axiom")],
        "definition"=>[x["id"] for x in rows if x["kind"] in
            ("definition","type_isomorphism","quotient_definition")],
        "quotient_relation"=>[x["id"] for x in rows if x["kind"]=="quotient_relation"],
        "assumption"=>String.(p.declared_assumptions),"unproved"=>String[])
end

function join_reductions(left,right,registry)
    H.diagram_isomorphic(left.current,right.current) || error("common contractions differ")
    for i in length(right.steps):-1:1
        step=right.steps[i]
        apply_target!(left,registry,step.rule_id,
            step.direction === :forward ? :reverse : :forward,right.states[i])
    end
    left
end

function action_product_certificate(registry)
    lhs,rhs=action_product_targets()
    left=H.ProofBuilder(:smash_action_product,lhs,rhs)
    right=H.ProofBuilder(:smash_action_nested,rhs,rhs)
    for id in (:pair_product_U,:associativity_A)
        apply_first!(left,registry,id)
    end
    for id in (:delta_multiplicativity_A,:pair_product_A,:coassociativity_A)
        apply_first!(right,registry,id)
    end
    join_reductions(left,right,registry)
    checked_proof(left,registry; creative_steps=[Dict("step"=>1,
        "reason"=>"expand the u*v pairing and normalize both smash-action expressions to the same threefold dual coproduct")])
end

function trace_cyclicity_certificate(registry)
    action=action_product_certificate(registry)
    register_checked_derived!(registry,action)
    lhs,rhs=trace_cyclicity_target()
    left=H.ProofBuilder(:trace_cyclicity,lhs,rhs)
    right=H.ProofBuilder(:trace_cyclicity_right,rhs,rhs)
    apply_first!(left,registry,action.theorem)
    apply_first!(right,registry,action.theorem)
    double=double_trace_contraction()
    # Reverse a snake to expose the two independently summed basis indices.
    apply_target!(left,registry,:snake_UA_A,:reverse,double)
    apply_target!(left,registry,:snake_UA_A,:forward,right.current)
    apply_target!(left,registry,action.theorem,:reverse,rhs)
    proof=checked_proof(left,registry; creative_steps=[Dict("step"=>2,
        "reason"=>"insert a dual-basis resolution between the two factors; swapping its two dummy indices rotates the closed contraction")])
    (action=action,cyclicity=proof)
end

function local_vertex_certificate(registry; inverse=false)
    lhs,rhs=local_vertex_targets(;inverse)
    b=H.ProofBuilder(inverse ? :W_inverse_MST_local : :W_MST_local,lhs,rhs)
    for id in (:pair_unit_U,:right_counit_A,:left_unit_A,:pair_product_A,:snake_UA_U)
        apply_first!(b,registry,id)
    end
    apply_first!(b,registry,:pair_product_U;direction=:reverse)
    checked_proof(b,registry;creative_steps=[Dict("step"=>5,
        "reason"=>"contract the W canonical element against the first coproduct leg of the second U input; the remaining multiplication has the MST port order")])
end

"""Source-convention single vertex; this does not identify a W7 turn word."""
function single_vertex_certificate(registry)
    b=H.ProofBuilder(:single_vertex_source_MST,single_vertex_bead(),single_vertex_mst())
    apply_first!(b,registry,:pair_product_A)
    apply_first!(b,registry,:snake_UA_U)
    apply_first!(b,registry,:pair_product_U;direction=:reverse)
    checked_proof(b,registry;creative_steps=[Dict("step"=>2,
        "reason"=>"eliminate the vertex dual-basis sum against the first coproduct leg of the trace input")])
end

"""Two positive vertices contracted in the source word order 2,1,3,4.

The four legs are (W1,W2,W1',W2'). Output leg i is paired with the
dual-basis input indexed by p[i], p=[2,4,1,3]. This is a single cycle.
No claim about W7's S_H-transported Morse word is built into this map.
"""
function lens_local_network(; mst=false)
    lhs,rhs=local_vertex_targets()
    cups=tensor(gen(:Coev_UA),gen(:Coev_UA),gen(:Coev_UA),gen(:Coev_UA))
    inputs=compose(cups,perm([2,4,3,7,6,8,1,5],[:U,:A,:U,:A,:U,:A,:U,:A]))
    compose(inputs,tensor(mst ? rhs : lhs,mst ? rhs : lhs))
end

function lens_full_word()
    w=tensor(gen(:Eta_A),gen(:Coev_UA),gen(:Eta))
    arranged=compose(tensor(w,w),perm([3,4,1,2,5,6,7,8],[:A,:U,:A,:U,:A,:U,:A,:U]))
    fold=compose(tensor(heisenberg_product(),heisenberg_product()),heisenberg_product())
    compose(arranged,fold,fock_trace())
end

function structural_units!(b,registry)
    ids=(:pair_unit_U,:pair_unit_A,:delta_unit,:delta_unit_A,
        :left_counit,:right_counit,:left_counit_A,:right_counit_A,
        :left_unit,:right_unit,:left_unit_A,:right_unit_A,
        :epsilon_unit,:epsilon_unit_A)
    for _ in 1:100
        id=findfirst(id->!isempty(H.find_matches(registry.rules[id].lhs,b.current)),ids)
        isnothing(id) && return b
        apply_first!(b,registry,ids[id])
    end
    error("structural-unit reduction exceeded 100 steps")
end

"""Bounded proof discovery; every selected step still enters ordinary replay."""
function reach_by_snakes!(b,registry,target,depth)
    H.diagram_isomorphic(b.current,target) && return true
    depth==0 && return false
    for id in (:snake_UA_A,:snake_UA_U)
        rule=registry.rules[id]
        for match in H.find_matches(rule.lhs,b.current)
            trial=deepcopy(b)
            H.apply_rule!(trial,registry,id,:forward,match)
            if reach_by_snakes!(trial,registry,target,depth-1)
                b.current=trial.current; b.steps=trial.steps; b.states=trial.states
                return true
            end
        end
    end
    false
end

function append_path!(b,path,registry;reverse=false)
    indices=reverse ? (length(path.steps):-1:1) : (1:length(path.steps))
    for i in indices
        step=path.steps[i]
        direction=reverse ? (step.direction===:forward ? :reverse : :forward) : step.direction
        target=path.states[reverse ? i : i+1]
        apply_target!(b,registry,step.rule_id,direction,target)
    end
    b
end

"""Source bead word equals the explicitly wired two-vertex MST network.

This proves the raw source-convention contraction, not its further reduction
to Tr(S), and not the missing identification with W7's transported word.
"""
function lens_source_network_certificate(registry)
    action=action_product_certificate(registry)
    register_checked_derived!(registry,action)
    localproof=local_vertex_certificate(registry)
    register_checked_derived!(registry,localproof)
    full=lens_full_word()
    units=H.ProofBuilder(:lens_full_units,full,lens_2_1_source_trace())
    structural_units!(units,registry)
    checked_proof(units,registry)
    acted=H.ProofBuilder(:lens_four_actions,full,full)
    for _ in 1:3
        apply_first!(acted,registry,action.theorem)
    end
    network=H.ProofBuilder(:lens_network_snakes,lens_local_network(),acted.current)
    reach_by_snakes!(network,registry,acted.current,3) || error("four-factor trace wiring mismatch")
    checked_proof(network,registry)
    b=H.ProofBuilder(:lens_source_MST_network,lens_2_1_source_trace(),lens_local_network(;mst=true))
    append_path!(b,units,registry;reverse=true)
    append_path!(b,acted,registry)
    append_path!(b,network,registry;reverse=true)
    apply_first!(b,registry,localproof.theorem)
    apply_first!(b,registry,localproof.theorem)
    checked_proof(b,registry;creative_steps=[
        Dict("step"=>1,"reason"=>"restore units to expose four individual W legs without changing the source word"),
        Dict("step"=>length(units.steps)+4,"reason"=>"split the single trace into four dual-basis contractions along the recorded one-cycle permutation"),
        Dict("step"=>length(b.steps)-1,"reason"=>"replace each local W contraction by its replayed MST tensor")])
end

"""Original W8 targets: single vertex now certified; lens Tr(S) remains open."""
function targets()
    Dict(
        "single_vertex" => (single_vertex_bead(), single_vertex_mst()),
        "lens_2_1" => (lens_2_1_source_trace(), lens_2_1_mst()),
    )
end

# KA1: actual W7 cut words. B is the imported Area3Beads module; its registry
# and R registry supply every definition and derived antipode rule used here.
"""K_h(f,x)=<h acting on f,x>; h occupies ordered A,U input wires."""
coefficient()=compose(tensor(fock_action(),ident(:U)),gen(:Eval_AU))

function coefficient_product_targets()
    lhs=compose(tensor(heisenberg_product(),ident(:A,:U)),coefficient())
    rhs=compose(tensor(ident(:A,:U,:A,:U,:A,:U),gen(:Coev_UA)),
        perm([1,2,8,6,3,4,5,7],[:A,:U,:A,:U,:A,:U,:U,:A]),
        tensor(coefficient(),coefficient()))
    lhs,rhs
end

"""Universal edge composition: K_(hk)(c,a)=sum_b K_h(c,b) K_k(b,a)."""
function coefficient_product_certificate(registry)
    haskey(registry.rules,:smash_action_product) ||
        register_checked_derived!(registry,action_product_certificate(registry))
    lhs,rhs=coefficient_product_targets()
    b=H.ProofBuilder(:closure_coefficient_product,lhs,rhs)
    apply_first!(b,registry,:smash_action_product)
    apply_target!(b,registry,:snake_UA_A,:reverse,rhs)
    checked_proof(b,registry)
end

"""Arbitrary closed local-coefficient network. wiring[i] is the input index
paired with coefficient output i; the shared W sum at a vertex is preserved.
This function has no Morse/mate convention built into it.
"""
function coefficient_network(signs,wiring;mst=false,empty_loops=0)
    all(s->s in (:positive,:negative),signs) || throw(ArgumentError("vertex sign"))
    n=2length(signs)
    sort(collect(wiring))==collect(1:n) || throw(ArgumentError("ordered edge permutation"))
    empty_loops>=0 || throw(ArgumentError("empty loop count"))
    network=ident()
    if n>0
        order=Int[]
        for v in eachindex(signs)
            i,j=2v-1,2v
            append!(order,[2i,2j,2wiring[i]-1,2wiring[j]-1])
        end
        cups=tensor([gen(:Coev_UA) for _ in 1:n]...)
        locals=[local_vertex_targets(inverse=s===:negative)[mst ? 2 : 1] for s in signs]
        network=compose(cups,perm(order,repeat([:U,:A],n)),tensor(locals...))
    end
    tensor(network,[dimension_loop() for _ in 1:empty_loops]...)
end

"""Apply the local theorem once per vertex in its actual wiring context.
The constructor accepts any finite sign list and permutation, not a finite
algebra provider. Together with coefficient_product and trace_cyclicity this
is the composition step, conditional on the oriented local/mate dictionary.
"""
function coefficient_network_certificate(registry,signs,wiring;empty_loops=0)
    for inverse in (false,true)
        p=local_vertex_certificate(registry;inverse)
        register_checked_derived!(registry,p)
    end
    lhs=coefficient_network(signs,wiring;empty_loops)
    rhs=coefficient_network(signs,wiring;mst=true,empty_loops)
    b=H.ProofBuilder(:closure_coefficient_network,lhs,rhs)
    for s in signs
        apply_first!(b,registry,s===:positive ? :W_MST_local : :W_inverse_MST_local)
    end
    checked_proof(b,registry)
end

function w7_cut(B; lens=false)
    x=B.step(:crossing,1,(:down,:up);sign=:positive)
    v=B.step(:virtual_crossing,1,(:up,:down))
    B.bead_value(H.RTProgram([:down,:up],lens ? [x,v,x] : [x]))
end

"""Close the two intervals in the specified W7 cap order (second, first)."""
function w7_cut_trace(B; lens=false)
    cut=w7_cut(B;lens)
    length(cut.connectivity)==2 || error("fixture must have two cut intervals")
    compose(cut.beads,perm([2,1],[:B,:B]),B.gen(:Mu_B),
        B.gen(:Unpack_B),fock_trace())
end

"""Specified W7 words, in normal coordinates after cyclic rotation of trace.

single: s(f^i) j(S(e_i)); lens: s(f^j f^i) j(S(e_i)S(e_j)).
The first is cyclically S_H(W1)W2; the second is cyclically
S_H(W1)S_H(W1')W2'W2, after the generator restriction of S_H.
"""
function w7_normal_trace(;lens=false)
    if !lens
        return compose(gen(:Coev_UA),tensor(gen(:S),ident(:A)),
            perm([2,1],[:U,:A]),fock_trace())
    end
    compose(tensor(gen(:Coev_UA),gen(:Coev_UA)),
        perm([4,2,1,3],[:U,:A,:U,:A]),
        tensor(gen(:M_A),gen(:S),gen(:S)),
        tensor(ident(:A),gen(:M)),fock_trace())
end

function w7_trace_endomorphism(;lens=false)
    if !lens
        return compose(gen(:Delta),perm([2,1],[:U,:U]),
            tensor(ident(:U),gen(:S)),gen(:M))
    end
    compose(gen(:Delta),tensor(gen(:Delta),ident(:U)),
        perm([3,2,1],[:U,:U,:U]),tensor(ident(:U),gen(:S),gen(:S)),
        tensor(gen(:M),ident(:U)),gen(:M))
end

"""The paired normal word reduces to the explicitly ordered U endomorphism."""
function w7_normal_trace_certificate(registry;lens=false)
    b=H.ProofBuilder(lens ? :w7_lens_trace_endomorphism : :w7_single_trace_endomorphism,
        w7_normal_trace(;lens),trace_U(w7_trace_endomorphism(;lens)))
    for _ in 1:(lens ? 2 : 1)
        apply_first!(b,registry,:pair_product_A)
    end
    for _ in 1:(lens ? 2 : 1)
        apply_first!(b,registry,:snake_UA_U)
    end
    apply_first!(b,registry,:pair_product_U;direction=:reverse)
    if lens && !H.diagram_isomorphic(b.current,b.expected_final)
        apply_target!(b,registry,:associativity,:reverse,b.expected_final)
    end
    checked_proof(b,registry)
end

"""Normalize the actual compiler output, retaining the cap order and S_H."""
function w7_cut_normalization_certificate(B,registry;lens=false)
    b=H.ProofBuilder(lens ? :w7_lens_cut_normalization : :w7_single_cut_normalization,
        w7_cut_trace(B;lens),w7_normal_trace(;lens);
        assumptions=[:bijective_antipode])
    for id in (:bead_vertex_positive,:bead_turn,:bead_product_coordinates,
               :bead_antipode_coordinates,:bead_pack_unpack,:relative_antipode_U_generator,
               :heisenberg_cross)
        B.apply_all!(b,registry,id)
    end
    # The expanded trace has one factor from each interval. Rotate it before
    # unit reduction; this is an application of cyclicity, not a wire swap.
    apply_first!(b,registry,:trace_cyclicity)
    structural_units!(b,registry)
    checked_proof(b,registry)
end

"""Reduce the two actual U endomorphisms by opposite antipode contraction."""
function w7_value_certificate(B,registry;lens=false)
    if !haskey(registry.rules,:closure_involutory_opposite_left)
        haskey(registry.rules,:relative_involutory_inverse_U) ||
            B.R.involutory_inverse_certificate!(registry)
        haskey(registry.rules,:inverse_opposite_antipode_left) ||
            H._inverse_opposite_antipode_certificates!(registry)
        contraction=H.ProofBuilder(:closure_involutory_opposite_left,
            w7_trace_endomorphism(),compose(gen(:Epsilon),gen(:Eta));
            assumptions=[:bijective_antipode,:involutory_U])
        apply_first!(contraction,registry,:relative_involutory_inverse_U;direction=:reverse)
        apply_first!(contraction,registry,:inverse_opposite_antipode_left)
        register_checked_derived!(registry,checked_proof(contraction,registry))
    end
    endpoint=lens ? lens_2_1_mst() : ident()
    b=H.ProofBuilder(lens ? :w7_lens_value_TraceS : :w7_single_value_one,
        trace_U(w7_trace_endomorphism(;lens)),endpoint;
        assumptions=[:bijective_antipode,:involutory_U])
    if lens
        apply_first!(b,registry,:coassociativity)
    end
    apply_first!(b,registry,:closure_involutory_opposite_left)
    if lens
        apply_first!(b,registry,:left_unit)
        apply_first!(b,registry,:right_counit)
    else
        # Trace of the rank-one map eta*epsilon contracts by the U snake.
        apply_first!(b,registry,:snake_UA_U)
        apply_first!(b,registry,:epsilon_unit)
    end
    checked_proof(b,registry)
end

"""Concatenate all three replays from the actual cut compiler to the value."""
function w7_closed_value_certificate(registry,normalization,contraction,value)
    b=H.ProofBuilder(value.theorem===:w7_lens_value_TraceS ?
        :w7_lens_closed_value : :w7_single_closed_value,
        normalization.initial,value.expected_final;
        assumptions=[:bijective_antipode,:involutory_U])
    for p in (normalization,contraction,value)
        register_checked_derived!(registry,p)
        apply_target!(b,registry,p.theorem,:forward,p.expected_final)
    end
    checked_proof(b,registry)
end

# KA3 stops at the first missing datum: a chosen nondegenerate integral
# pairing. The following are certificates of its necessary condition, NOT
# certificates of a Frobenius mate and NOT new integral assumptions.

"""B_L(x,y)=<xy,L>, with L a FREE U input (not a chosen integral).

Boundary order is (L,x,y): U,A,A -> k. This expanded diagram is the
pairing proposed in the inbound review, question 4.2. No operator or rule
is registered, and nondegeneracy is not asserted.
"""
function frobenius_cap_parameter()
    compose(tensor(ident(:U),gen(:M_A)),perm([2,1],[:U,:A]),gen(:Eval_AU))
end

"""j(u) acting on x, in the existing right-coregular convention."""
function closure_coregular_action()
    compose(tensor(ident(:U),gen(:Delta_A)),perm([2,3,1],[:U,:A,:A]),
        tensor(ident(:A),gen(:Eval_AU)))
end

"""The proposed j(u) cap mate at y=1, still with free L,u,x inputs.

Left: B_L(u acting on x,1). Right: B_L(x,S(u) acting on 1).
Using S here is justified by the existing relative_antipode_U_generator
certificate; the two maps below are not declared equal.
"""
function integral_mate_specialization_targets()
    action=closure_coregular_action()
    left=compose(tensor(ident(:U),action,gen(:Eta_A)),frobenius_cap_parameter())
    right=compose(tensor(ident(:U,:U,:A),gen(:Eta_A)),
        perm([1,3,2,4],[:U,:U,:A,:A]),
        tensor(ident(:U,:A),compose(tensor(gen(:S),ident(:A)),action)),
        frobenius_cap_parameter())
    left,right
end

"""Pair x with the two sides Lu and L epsilon(u) of the missing relation."""
function integral_mate_normal_targets()
    pairing=compose(perm([2,1],[:U,:A]),gen(:Eval_AU))
    (compose(tensor(gen(:M),ident(:A)),pairing),
     compose(tensor(ident(:U),gen(:Epsilon),ident(:A)),pairing))
end

"""Recover a U-valued map from its pairing with a final free A argument."""
function unpair_last_A(d)
    H.diagram_boundary_objects(d)==([:U,:U,:A],Symbol[]) ||
        throw(ArgumentError("expected U,U,A -> k"))
    compose(tensor(ident(:U,:U),gen(:Coev_UA)),
        perm([1,2,4,3],[:U,:U,:U,:A]),tensor(d,ident(:U)))
end

"""Replay the precise necessary condition for the proposed Frobenius mate.

The first two proofs normalize its y=1 specialization. The next two
unpair it by a snake, yielding M(L,u) and L epsilon(u). Thus equality of
the cap mates would imply the right-integral equation for the chosen L.
This implication is a meta-argument by congruence/transitivity; all four
normalizations are ordinary kernel replays. The final two proofs show
that substituting eta_U for L leaves id_U versus eta_U epsilon_U.
No equality between those endpoints is admitted.
"""
function integral_mate_obstruction_certificates(registry)
    left,right=integral_mate_specialization_targets()
    normal_left,normal_right=integral_mate_normal_targets()
    bleft=H.ProofBuilder(:closure_cap_mate_requires_integral_left,left,normal_left)
    apply_first!(bleft,registry,:right_unit_A)
    apply_first!(bleft,registry,:pair_product_U;direction=:reverse)
    bright=H.ProofBuilder(:closure_cap_mate_requires_integral_right,right,normal_right)
    structural_units!(bright,registry)
    apply_first!(bright,registry,:counit_antipode)
    proofs=H.ProofCertificate[checked_proof(bleft,registry),checked_proof(bright,registry)]
    conditions=(gen(:M),tensor(ident(:U),gen(:Epsilon)))
    for (side,normal,condition) in zip((:left,:right),(normal_left,normal_right),conditions)
        b=H.ProofBuilder(Symbol(:closure_cap_mate_unpair_,side),unpair_last_A(normal),condition)
        apply_first!(b,registry,:snake_UA_U)
        push!(proofs,checked_proof(b,registry))
    end
    for (side,condition,endpoint) in zip((:left,:right),conditions,
            (ident(:U),compose(gen(:Epsilon),gen(:Eta))))
        initial=compose(tensor(gen(:Eta),ident(:U)),condition)
        b=H.ProofBuilder(Symbol(:closure_cap_mate_unit_candidate_,side),initial,endpoint)
        side===:left && apply_first!(b,registry,:left_unit)
        push!(proofs,checked_proof(b,registry))
    end
    foreach(p->checked_foundation(p,registry),proofs)
    proofs
end

# KA3b: exactly three explicitly authorized existential primitives. Neither
# the adjoint identity nor any Nakayama formula is a primitive.
const INTEGRAL_SOURCE = "Larson-Sweedler finite-dimensional Hopf Frobenius theorem; Radford, Hopf Algebras, Theorem 10.2.2 and section 10.6 (owner-specified theorem locator)"
const CLOSURE_PRIMITIVES = (:right_integral_U,
    :frobenius_copairing_left,:frobenius_copairing_right)

frobenius_cap() = compose(tensor(gen(:M_A),gen(:Lambda_U)),gen(:Eval_AU))
frobenius_cup() = gen(:Omega_A)

"""nu(x)=sum Omega_1 B(x,Omega_2), so B(x,y)=B(y,nu(x))."""
nakayama() = compose(tensor(ident(:A),frobenius_cup()),
    perm([2,1,3],[:A,:A,:A]),tensor(ident(:A),gen(:Frobenius_B)))

function frobenius_primitive_equations()
    b=gen(:Frobenius_B); omega=frobenius_cup()
    [(id=id,lhs=lhs,rhs=rhs,source=INTEGRAL_SOURCE) for (id,lhs,rhs) in (
        (:right_integral_U,compose(tensor(gen(:Lambda_U),ident(:U)),gen(:M)),
            compose(gen(:Epsilon),gen(:Lambda_U))),
        (:frobenius_copairing_left,compose(tensor(ident(:A),omega),tensor(b,ident(:A))),ident(:A)),
        (:frobenius_copairing_right,compose(tensor(omega,ident(:A)),tensor(ident(:A),b)),ident(:A)))]
end

function register_frobenius_primitives!(registry)
    # Definitions precede every rule mentioning the defined operator.
    for (id,op,body) in ((:closure_frobenius_B,:Frobenius_B,frobenius_cap()),
                        (:closure_nakayama_A,:Nakayama_A,nakayama()),
                        (:closure_G_H,:G_H,G_element()))
        haskey(registry.rules,id) || H.register_declared_equation!(registry,id,gen(op),body;role=:definition)
    end
    for eq in frobenius_primitive_equations()
        eq.lhs.metadata["source"]=eq.source
        eq.rhs.metadata["source"]=eq.source
        haskey(registry.rules,eq.id) || H.register_declared_equation!(registry,
            eq.id,eq.lhs,eq.rhs;role=:axiom)
    end
    registry
end

"""Delta(Lambda)(u tensor 1) = Delta(Lambda)(1 tensor S(u))."""
function integral_slide_targets()
    dl=compose(gen(:Lambda_U),gen(:Delta))
    left=compose(tensor(dl,ident(:U)),perm([1,3,2],[:U,:U,:U]),tensor(gen(:M),ident(:U)))
    right=compose(tensor(dl,gen(:S)),tensor(ident(:U),gen(:M)))
    left,right
end

function integral_slide_certificate(registry)
    lhs,rhs=integral_slide_targets()
    # Middle = Delta(Lambda*u1)(1 tensor S(u2)).
    middle=compose(tensor(gen(:Lambda_U),gen(:Delta)),
        tensor(gen(:M),gen(:S)),tensor(gen(:Delta),ident(:U)),
        tensor(ident(:U),gen(:M)))
    left=H.ProofBuilder(:closure_integral_slide_left,middle,lhs)
    for (id,dir) in ((:delta_multiplicativity,:forward),(:associativity,:forward),
                    (:coassociativity,:forward),(:right_antipode,:forward),
                    (:right_unit,:forward),(:right_counit,:forward))
        apply_first!(left,registry,id;direction=dir)
    end
    checked_proof(left,registry)
    right=H.ProofBuilder(:closure_integral_slide_right,middle,rhs)
    apply_first!(right,registry,:right_integral_U)
    apply_first!(right,registry,:left_counit)
    checked_proof(right,registry)
    b=H.ProofBuilder(:closure_right_integral_slide,lhs,rhs)
    append_path!(b,left,registry;reverse=true)
    append_path!(b,right,registry)
    checked_proof(b,registry;creative_steps=[Dict("step"=>1,
        "reason"=>"review equation 4.1: expose u1*u2*S(u3), then use the right integral on Lambda*u1")])
end

function coregular_cap_mate_targets()
    action=closure_coregular_action(); cap=gen(:Frobenius_B)
    lhs=compose(tensor(action,ident(:A)),cap)
    rhs=compose(perm([2,1,3],[:U,:A,:A]),
        tensor(ident(:A),gen(:S),ident(:A)),tensor(ident(:A),action),cap)
    lhs,rhs
end

function coregular_cap_mate_certificate(registry)
    haskey(registry.rules,:closure_right_integral_slide) ||
        register_checked_derived!(registry,integral_slide_certificate(registry))
    lhs,rhs=coregular_cap_mate_targets()
    l=H.ProofBuilder(:closure_coregular_cap_mate,lhs,rhs)
    r=H.ProofBuilder(:closure_coregular_cap_mate_rhs,rhs,rhs)
    for b in (l,r)
        apply_first!(b,registry,:closure_frobenius_B)
        apply_first!(b,registry,:pair_product_A)
        apply_first!(b,registry,:pair_product_U;direction=:reverse)
    end
    apply_first!(l,registry,:closure_right_integral_slide)
    join_reductions(l,r,registry)
    checked_proof(l,registry)
end

"""The defining Nakayama pairing identity is proved by a copairing snake."""
function nakayama_pairing_certificate(registry)
    rhs=compose(perm([2,1],[:A,:A]),tensor(ident(:A),gen(:Nakayama_A)),gen(:Frobenius_B))
    red=H.ProofBuilder(:closure_nakayama_pairing_rhs,rhs,gen(:Frobenius_B))
    apply_first!(red,registry,:closure_nakayama_A)
    apply_first!(red,registry,:frobenius_copairing_left)
    checked_proof(red,registry)
    b=H.ProofBuilder(:closure_nakayama_pairing,gen(:Frobenius_B),rhs)
    append_path!(b,red,registry;reverse=true)
    checked_proof(b,registry)
end

"""rho(t(a))(x)=x*a, from source/target commutation evaluated at 1_A."""
function target_action_certificate(R,registry)
    haskey(registry.rules,:smash_action_product) ||
        register_checked_derived!(registry,action_product_certificate(registry))
    haskey(registry.rules,:relative_source_target_coordinates) || R.source_target_certificates!(registry)
    haskey(registry.rules,:relative_gamma_counit) || R.gamma_coaction_certificates!(registry)
    eq=R.source_target_coordinate_equation()
    actunit(d)=compose(tensor(d,gen(:Eta_A)),fock_action())
    lhs=compose(tensor(R.gamma_R(),ident(:A)),fock_action())
    rhs=compose(perm([2,1],[:A,:A]),gen(:M_A))
    l=H.ProofBuilder(:closure_target_action_left,actunit(eq.lhs.diagram),lhs;
        assumptions=[:bijective_antipode])
    r=H.ProofBuilder(:closure_target_action_right,actunit(eq.rhs.diagram),rhs;
        assumptions=[:bijective_antipode])
    for b in (l,r)
        apply_first!(b,registry,:heisenberg_cross)
        apply_first!(b,registry,:smash_action_product)
        # Reduce only structural units; gamma_R has no Eta vertices.
        structural_units!(b,registry)
    end
    apply_first!(r,registry,:relative_gamma_counit)
    checked_proof(l,registry); checked_proof(r,registry)
    b=H.ProofBuilder(:closure_target_action,lhs,rhs;assumptions=[:bijective_antipode])
    append_path!(b,l,registry;reverse=true)
    apply_first!(b,registry,:relative_source_target_coordinates)
    append_path!(b,r,registry)
    checked_proof(b,registry)
end

"""j(u)s(a) acting on x is u acting on a*x, with the cross expanded."""
function cross_action_certificate(registry)
    lhs=compose(tensor(heisenberg_cross(),ident(:A)),fock_action())
    rhs=compose(tensor(ident(:U),gen(:M_A)),closure_coregular_action())
    l=H.ProofBuilder(:closure_cross_action,lhs,rhs)
    r=H.ProofBuilder(:closure_cross_action_rhs,rhs,rhs)
    apply_first!(r,registry,:delta_multiplicativity_A)
    apply_first!(r,registry,:pair_product_A)
    join_reductions(l,r,registry)
    checked_proof(l,registry)
end

"""rho(t(a_[0])j(S(a_[1])))(x)=a*x, by the coaction snake."""
function source_decomposition_action_certificate(R,registry)
    haskey(registry.rules,:relative_gamma_coassociative) || R.gamma_coaction_certificates!(registry)
    haskey(registry.rules,:closure_target_action) ||
        register_checked_derived!(registry,target_action_certificate(R,registry))
    haskey(registry.rules,:relative_coregular_module) || R.coregular_module_certificate!(registry)
    lhs=compose(tensor(R.gamma_R(),ident(:A)),
        tensor(ident(:A),gen(:S),ident(:A)),
        tensor(ident(:A),closure_coregular_action()),
        perm([2,1],[:A,:A]),gen(:M_A))
    b=H.ProofBuilder(:closure_source_decomposition_action,lhs,gen(:M_A);
        assumptions=[:bijective_antipode])
    # Reintroduce t on the first leg, expose gamma(gamma(a)), then cancel.
    expanded=compose(tensor(R.gamma_R(),ident(:A)),
        tensor(R.gamma_R(),gen(:S),ident(:A)),
        tensor(ident(:A,:U),closure_coregular_action()),fock_action())
    apply_target!(b,registry,:closure_target_action,:reverse,expanded)
    apply_first!(b,registry,:relative_gamma_coassociative)
    apply_first!(b,registry,:relative_coregular_module;direction=:reverse)
    apply_first!(b,registry,:right_antipode)
    structural_units!(b,registry)
    apply_first!(b,registry,:relative_gamma_counit)
    checked_proof(b,registry)
end

"""B(a*x,y)=B(x,rho(S_H(s(a)))y), without nu=id or involutivity."""
function source_cap_mate_certificate(R,registry)
    for f in (coregular_cap_mate_certificate,cross_action_certificate)
        p=f(registry); register_checked_derived!(registry,p)
    end
    register_checked_derived!(registry,source_decomposition_action_certificate(R,registry))
    cap=gen(:Frobenius_B)
    lhs=compose(tensor(gen(:M_A),ident(:A)),cap)
    rhs=compose(tensor(R.source_L(),ident(:A,:A)),
        tensor(R.antipode_H(),ident(:A,:A)),
        perm([3,1,2,4],[:A,:U,:A,:A]),tensor(ident(:A),fock_action()),cap)
    red=H.ProofBuilder(:closure_source_cap_mate_rhs,rhs,lhs;assumptions=[:bijective_antipode])
    for id in (:antipode_unit,:left_unit,:heisenberg_cross,:closure_cross_action)
        apply_first!(red,registry,id)
    end
    apply_first!(red,registry,:closure_coregular_cap_mate;direction=:reverse)
    apply_first!(red,registry,:closure_frobenius_B)
    apply_first!(red,registry,:associativity_A;direction=:reverse)
    apply_first!(red,registry,:closure_source_decomposition_action)
    apply_first!(red,registry,:closure_frobenius_B;direction=:reverse)
    checked_proof(red,registry)
    b=H.ProofBuilder(:closure_source_cap_mate,lhs,rhs;assumptions=[:bijective_antipode])
    append_path!(b,red,registry;reverse=true)
    checked_proof(b,registry)
end

function antipode_cap_mate_targets(R)
    lhs=compose(tensor(fock_action(),ident(:A)),gen(:Frobenius_B))
    rhs=compose(tensor(R.antipode_H(),ident(:A,:A)),
        perm([3,1,2,4],[:A,:U,:A,:A]),tensor(ident(:A),fock_action()),gen(:Frobenius_B))
    lhs,rhs
end

"""B(rho(h)x,y)=B(x,rho(S_H(h))y), for arbitrary h, x and y."""
function antipode_cap_mate_certificate(R,registry)
    haskey(registry.rules,:closure_source_cap_mate) ||
        register_checked_derived!(registry,source_cap_mate_certificate(R,registry))
    lhs,rhs=antipode_cap_mate_targets(R)
    l=H.ProofBuilder(:closure_antipode_cap_mate,lhs,rhs;assumptions=[:bijective_antipode])
    red=H.ProofBuilder(:closure_antipode_cap_mate_rhs,rhs,rhs;assumptions=[:bijective_antipode])
    apply_first!(l,registry,:closure_source_cap_mate)
    for id in (:antipode_unit,:left_unit,:heisenberg_cross,:closure_cross_action)
        apply_first!(l,registry,id)
    end
    apply_first!(l,registry,:closure_coregular_cap_mate)
    apply_first!(l,registry,:relative_coregular_module;direction=:reverse)
    apply_first!(red,registry,:heisenberg_cross)
    apply_first!(red,registry,:closure_cross_action)
    join_reductions(l,red,registry)
    checked_proof(l,registry)
end

"""Under involutivity, the encoded theta has the Nakayama pairing property.
This is a theorem, not a renaming of the assumption nakayama_trivial.
"""
function theta_pairing_certificate(R,registry)
    haskey(registry.rules,:relative_antipode_source_theta) || R.antipode_source_theta_certificate!(registry)
    haskey(registry.rules,:closure_source_cap_mate) ||
        register_checked_derived!(registry,source_cap_mate_certificate(R,registry))
    eta=gen(:Eta_A); cap=gen(:Frobenius_B)
    # Specialize the source cap mate at y=1; source's first two inputs are a,x.
    specialized=compose(tensor(ident(:A,:A),eta),registry.rules[:closure_source_cap_mate].lhs)
    rhs=compose(perm([2,1],[:A,:A]),tensor(ident(:A),R.theta()),cap)
    l=H.ProofBuilder(:closure_theta_pairing_left,specialized,cap;
        assumptions=[:bijective_antipode,:involutory_U])
    apply_first!(l,registry,:closure_frobenius_B)
    apply_first!(l,registry,:right_unit_A)
    apply_target!(l,registry,:closure_frobenius_B,:reverse,cap)
    red=H.ProofBuilder(:closure_theta_pairing_right,specialized,rhs;
        assumptions=[:bijective_antipode,:involutory_U])
    apply_first!(red,registry,:closure_source_cap_mate)
    apply_first!(red,registry,:relative_antipode_source_theta)
    structural_units!(red,registry)
    apply_first!(red,registry,:relative_gamma_counit)
    checked_proof(red,registry)
    b=H.ProofBuilder(:closure_theta_pairing,cap,rhs;assumptions=[:bijective_antipode,:involutory_U])
    append_path!(b,l,registry;reverse=true); append_path!(b,red,registry)
    checked_proof(b,registry)
end

"""nu=theta follows by contracting their pairing identity with Omega."""
function nakayama_theta_certificate(R,registry)
    haskey(registry.rules,:closure_theta_pairing) ||
        register_checked_derived!(registry,theta_pairing_certificate(R,registry))
    b=H.ProofBuilder(:closure_nakayama_theta,gen(:Nakayama_A),R.theta();
        assumptions=[:bijective_antipode,:involutory_U])
    apply_first!(b,registry,:closure_nakayama_A)
    apply_first!(b,registry,:closure_theta_pairing)
    apply_first!(b,registry,:frobenius_copairing_right)
    checked_proof(b,registry)
end

function nakayama_trivial_certificate(R,registry)
    haskey(registry.rules,:closure_nakayama_theta) ||
        register_checked_derived!(registry,nakayama_theta_certificate(R,registry))
    R.register_involutory_nakayama_assumptions!(registry)
    b=H.ProofBuilder(:closure_nakayama_identity,gen(:Nakayama_A),ident(:A);
        assumptions=[:bijective_antipode,:involutory_U,:nakayama_trivial])
    apply_first!(b,registry,:closure_nakayama_theta)
    apply_first!(b,registry,:nakayama_trivial)
    checked_proof(b,registry)
end

"""Exact H-coordinate source label, in the authorized minimal scope.
The nu on the right is the Frobenius-derived operator, not a second assumption.
"""
function antipode_source_nakayama_certificate(R,registry)
    haskey(registry.rules,:closure_nakayama_identity) ||
        register_checked_derived!(registry,nakayama_trivial_certificate(R,registry))
    haskey(registry.rules,:relative_antipode_source_coordinates) || R.antipode_source_certificate!(registry)
    rhs=compose(gen(:Nakayama_A),R.target_L())
    lhs=compose(R.source_L(),R.antipode_H())
    H.register!(lhs.registry,H.operator_spec(REGISTRY,:Nakayama_A))
    b=H.ProofBuilder(:closure_antipode_source_nakayama,
        lhs,rhs;
        assumptions=[:bijective_antipode,:involutory_U,:nakayama_trivial])
    apply_first!(b,registry,:relative_antipode_source_coordinates)
    # Reverse at the external A input, never on an internal coaction leg.
    apply_target!(b,registry,:closure_nakayama_identity,:reverse,rhs)
    checked_proof(b,registry)
end

"""nu(a)=S_U^2(a_[1]) acting on a_[0]. The alternate form transposes
S_U^2 onto the second coproduct leg of a_[0] as S_A^2, retaining gamma_R.
This is not the unsupported simplification nu=S_A^2.
"""
function nakayama_coaction_formula(R;transpose=false)
    if !transpose
        return compose(R.gamma_R(),tensor(ident(:A),compose(gen(:S),gen(:S))),
            perm([2,1],[:A,:U]),closure_coregular_action())
    end
    compose(R.gamma_R(),tensor(gen(:Delta_A),ident(:U)),
        tensor(ident(:A),compose(gen(:S_A),gen(:S_A)),ident(:U)),
        tensor(ident(:A),gen(:Eval_AU)))
end

function nakayama_coaction_certificates(R,registry)
    cap=gen(:Frobenius_B)
    haskey(registry.rules,:closure_source_cap_mate) ||
        register_checked_derived!(registry,source_cap_mate_certificate(R,registry))
    specialized=compose(tensor(ident(:A,:A),gen(:Eta_A)),registry.rules[:closure_source_cap_mate].lhs)
    rhs=compose(perm([2,1],[:A,:A]),tensor(ident(:A),nakayama_coaction_formula(R)),cap)
    l=H.ProofBuilder(:closure_nakayama_coaction_left,specialized,cap;assumptions=[:bijective_antipode])
    for id in (:closure_frobenius_B,:right_unit_A)
        apply_first!(l,registry,id)
    end
    apply_target!(l,registry,:closure_frobenius_B,:reverse,cap)
    red=H.ProofBuilder(:closure_nakayama_coaction_right,specialized,rhs;assumptions=[:bijective_antipode])
    for id in (:closure_source_cap_mate,:antipode_unit,:left_unit,
               :heisenberg_cross,:closure_cross_action,:right_unit_A)
        apply_first!(red,registry,id)
    end
    checked_proof(red,registry)
    b=H.ProofBuilder(:closure_nakayama_coaction_pairing,cap,rhs;assumptions=[:bijective_antipode])
    append_path!(b,l,registry;reverse=true); append_path!(b,red,registry)
    pairing=checked_proof(b,registry); register_checked_derived!(registry,pairing)
    b=H.ProofBuilder(:closure_nakayama_coaction,gen(:Nakayama_A),nakayama_coaction_formula(R);
        assumptions=[:bijective_antipode])
    for id in (:closure_nakayama_A,:closure_nakayama_coaction_pairing,:frobenius_copairing_right)
        apply_first!(b,registry,id)
    end
    formula=checked_proof(b,registry); register_checked_derived!(registry,formula)
    b=H.ProofBuilder(:closure_nakayama_S2_formula,gen(:Nakayama_A),nakayama_coaction_formula(R;transpose=true);
        assumptions=[:bijective_antipode])
    apply_first!(b,registry,:closure_nakayama_coaction)
    for _ in 1:2; apply_first!(b,registry,:pair_antipode;direction=:reverse); end
    (pairing=pairing,coaction=formula,antipode_square=checked_proof(b,registry))
end

function antipode_cup_mate_targets(R)
    omega=frobenius_cup()
    lhs=compose(tensor(ident(:A,:U),omega),perm([3,1,2,4],[:A,:U,:A,:A]),
        tensor(ident(:A),fock_action()))
    rhs=compose(tensor(R.antipode_H(),omega),tensor(fock_action(),ident(:A)))
    lhs,rhs
end

"""(id tensor rho(h))Omega=(rho(S_H(h)) tensor id)Omega.
The side carrying S_H is forced by the two ordered Frobenius snakes.
"""
function antipode_cup_mate_certificate(R,registry)
    haskey(registry.rules,:closure_antipode_cap_mate) ||
        register_checked_derived!(registry,antipode_cap_mate_certificate(R,registry))
    lhs,rhs=antipode_cup_mate_targets(R)
    middle=compose(tensor(ident(:A,:U),frobenius_cup(),frobenius_cup()),
        perm([3,1,2,4,5,6],[:A,:U,:A,:A,:A,:A]),
        tensor(ident(:A),fock_action(),ident(:A,:A)),
        tensor(ident(:A),gen(:Frobenius_B),ident(:A)))
    l=H.ProofBuilder(:closure_cup_mate_left,middle,lhs;assumptions=[:bijective_antipode])
    apply_first!(l,registry,:frobenius_copairing_left)
    checked_proof(l,registry)
    r=H.ProofBuilder(:closure_cup_mate_right,middle,rhs;assumptions=[:bijective_antipode])
    apply_first!(r,registry,:closure_antipode_cap_mate)
    apply_first!(r,registry,:frobenius_copairing_right)
    checked_proof(r,registry)
    b=H.ProofBuilder(:closure_antipode_cup_mate,lhs,rhs;assumptions=[:bijective_antipode])
    append_path!(b,l,registry;reverse=true); append_path!(b,r,registry)
    checked_proof(b,registry)
end

"""Ordered MST tensor for transported W factors (first j(U), second s(A)).
If down=(d1,d2), T(x,y)=x*S^(inverse xor d1)(y_(1+d2)) tensor y_(2-d2).
This formula is restricted to the declared involutory, theta=id scope.
"""
function oriented_mst(;inverse=false,down=(false,false))
    all(x->x isa Bool,down) && length(down)==2 || throw(ArgumentError("two Boolean directions"))
    coproduct=down[2] ? compose(gen(:Delta),perm([2,1],[:U,:U])) : gen(:Delta)
    compose(tensor(ident(:U),coproduct),
        tensor(ident(:U),xor(inverse,down[1]) ? gen(:S) : ident(:U),ident(:U)),
        tensor(gen(:M),ident(:U)))
end

function oriented_local_vertex_targets(R;inverse=false,down=(false,false))
    cup=inverse ? compose(gen(:Coev_UA),tensor(gen(:S),ident(:A))) : gen(:Coev_UA)
    w=tensor(gen(:Eta_A),cup,gen(:Eta))
    transported=compose(w,tensor([d ? R.antipode_H() : ident(:A,:U) for d in down]...))
    action=compose(tensor(transported,ident(:A,:A)),
        perm([1,2,5,3,4,6],[:A,:U,:A,:U,:A,:A]),tensor(fock_action(),fock_action()))
    pairing=compose(perm([1,3,2,4],[:A,:A,:U,:U]),tensor(gen(:Eval_AU),gen(:Eval_AU)))
    lhs=compose(tensor(action,ident(:U,:U)),pairing)
    rhs=compose(tensor(ident(:A,:A),oriented_mst(;inverse,down)),pairing)
    lhs,rhs
end

oriented_local_id(inverse,down)=Symbol(:closure_MST_,inverse ? :negative : :positive,
    :_,down[1] ? :down : :up,:_,down[2] ? :down : :up)

function oriented_local_vertex_certificate(R,registry;inverse=false,down=(false,false))
    haskey(registry.rules,:relative_antipode_U_generator) || R.antipode_U_generator_certificates!(registry)
    haskey(registry.rules,:relative_antipode_source_coordinates) || R.antipode_source_certificate!(registry)
    haskey(registry.rules,:closure_target_action) ||
        register_checked_derived!(registry,target_action_certificate(R,registry))
    lhs,rhs=oriented_local_vertex_targets(R;inverse,down)
    b=H.ProofBuilder(oriented_local_id(inverse,down),lhs,rhs;
        assumptions=[:bijective_antipode,:involutory_U,:nakayama_trivial])
    down[1] && apply_first!(b,registry,:relative_antipode_U_generator)
    if down[2]
        apply_first!(b,registry,:relative_antipode_source_coordinates)
        apply_first!(b,registry,:closure_target_action)
    end
    inverse && down[1] && apply_first!(b,registry,:involutory_U)
    structural_units!(b,registry)
    apply_first!(b,registry,:pair_product_A)
    apply_first!(b,registry,:snake_UA_U)
    apply_first!(b,registry,:pair_product_U;direction=:reverse)
    checked_proof(b,registry)
end

"""A finite closed oriented coefficient graph. directions labels the two
ordered W factors at each vertex, not merely the geometric left/right ports.
Every edge joins a U coefficient output to its recorded A coefficient input.
"""
function oriented_coefficient_network(R,signs,wiring,directions;mst=false,empty_loops=0)
    length(signs)==length(directions) || throw(ArgumentError("one direction pair per vertex"))
    all(s->s in (:positive,:negative),signs) || throw(ArgumentError("vertex sign"))
    n=2length(signs)
    sort(collect(wiring))==collect(1:n) || throw(ArgumentError("ordered edge permutation"))
    empty_loops>=0 || throw(ArgumentError("empty loop count"))
    network=ident()
    if n>0
        order=Int[]
        for v in eachindex(signs)
            i,j=2v-1,2v
            append!(order,[2i,2j,2wiring[i]-1,2wiring[j]-1])
        end
        locals=[oriented_local_vertex_targets(R;inverse=signs[v]===:negative,down=directions[v])[mst ? 2 : 1]
            for v in eachindex(signs)]
        network=compose(tensor([gen(:Coev_UA) for _ in 1:n]...),
            perm(order,repeat([:U,:A],n)),tensor(locals...))
    end
    tensor(network,[dimension_loop() for _ in 1:empty_loops]...)
end

function oriented_coefficient_network_certificate(R,registry,signs,wiring,directions;empty_loops=0)
    for (s,down) in unique(collect(zip(signs,directions)))
        id=oriented_local_id(s===:negative,down)
        haskey(registry.rules,id) || register_checked_derived!(registry,
            oriented_local_vertex_certificate(R,registry;inverse=s===:negative,down))
    end
    lhs=oriented_coefficient_network(R,signs,wiring,directions;empty_loops)
    rhs=oriented_coefficient_network(R,signs,wiring,directions;mst=true,empty_loops)
    b=H.ProofBuilder(:closure_oriented_coefficient_network,lhs,rhs;
        assumptions=[:bijective_antipode,:involutory_U,:nakayama_trivial])
    for (s,down) in zip(signs,directions)
        apply_first!(b,registry,oriented_local_id(s===:negative,down))
    end
    checked_proof(b,registry)
end

"""MST22 Appendix A / inbound review (11.3):
G=sum_ij f^i*f^j sharp S_U^-1(e_j)*S_U^2(e_i).
No square root or identification with the Nakayama operator is asserted.
"""
function G_element()
    compose(tensor(gen(:Coev_UA),gen(:Coev_UA)),
        perm([2,4,3,1],[:U,:A,:U,:A]),
        tensor(gen(:M_A),gen(:Sinv),compose(gen(:S),gen(:S))),
        tensor(ident(:A),gen(:M)))
end

function G_identity_certificate(registry)
    haskey(registry.rules,:inverse_opposite_antipode_right) || H._inverse_opposite_antipode_certificates!(registry)
    b=H.ProofBuilder(:closure_G_identity,gen(:G_H),tensor(gen(:Eta_A),gen(:Eta));
        assumptions=[:bijective_antipode,:involutory_U])
    for (id,dir) in ((:closure_G_H,:forward),(:involutory_U,:forward),
        (:dual_delta_product,:reverse),(:inverse_opposite_antipode_right,:forward),
        (:dual_counit_unit_A,:forward))
        apply_first!(b,registry,id;direction=dir)
    end
    checked_proof(b,registry)
end

function frobenius_symmetry_certificate(R,registry)
    haskey(registry.rules,:closure_nakayama_pairing) || register_checked_derived!(registry,nakayama_pairing_certificate(registry))
    haskey(registry.rules,:closure_nakayama_identity) || register_checked_derived!(registry,nakayama_trivial_certificate(R,registry))
    b=H.ProofBuilder(:closure_frobenius_symmetric,gen(:Frobenius_B),
        compose(perm([2,1],[:A,:A]),gen(:Frobenius_B));
        assumptions=[:bijective_antipode,:involutory_U,:nakayama_trivial])
    apply_first!(b,registry,:closure_nakayama_pairing)
    apply_first!(b,registry,:closure_nakayama_identity)
    checked_proof(b,registry)
end

"""Four physically labelled mate identities for the Fock self-duality.
right cap: (up,down), B; right cup: (down,up), Omega;
left cap: (down,up), B after swap; left cup: (up,down), swapped Omega.
On a cap h moves from up to down as S_H(h). On a cup h on up
equals S_H(h) on down. This fixes which leg carries the antipode.
"""
function turning_point_certificates(R,registry)
    cap=antipode_cap_mate_certificate(R,registry); register_checked_derived!(registry,cap)
    cup=antipode_cup_mate_certificate(R,registry); register_checked_derived!(registry,cup)
    rows=NamedTuple[]
    for (kind,p) in ((:cap,cap),(:cup,cup)), turn in (:right,:left)
        wrap(d)=turn===:right ? d : kind===:cap ?
            compose(perm([1,2,4,3],[:A,:U,:A,:A]),d) : compose(d,perm([2,1],[:A,:A]))
        b=H.ProofBuilder(Symbol(:closure_,turn,:_,kind,:_mate),wrap(p.initial),wrap(p.expected_final);
            assumptions=[:bijective_antipode])
        apply_first!(b,registry,p.theorem)
        source=kind===:cup ? Symbol[] : turn===:right ? [:up,:down] : [:down,:up]
        target=kind===:cap ? Symbol[] : turn===:right ? [:down,:up] : [:up,:down]
        push!(rows,(kind=kind,turn=turn,source=source,target=target,proof=checked_proof(b,registry)))
    end
    rows
end

"""Close the up action against the right cup/cap: B(h*Omega2,Omega1)."""
function frobenius_trace()
    compose(tensor(ident(:A,:U),frobenius_cup()),
        perm([1,2,4,3],[:A,:U,:A,:A]),tensor(fock_action(),ident(:A)),gen(:Frobenius_B))
end

"""The actual Frobenius cap/cup closure is the ordinary vector-space trace.
No normalization, dimension divisor, or identification H=End(A) is used.
"""
function frobenius_trace_certificate(registry)
    middle=compose(tensor(ident(:A,:U),gen(:Coev_UA),frobenius_cup()),
        perm([1,2,6,3,4,5],[:A,:U,:U,:A,:A,:A]),
        tensor(coefficient(),gen(:Frobenius_B)))
    b=H.ProofBuilder(:closure_frobenius_trace,frobenius_trace(),fock_trace())
    apply_target!(b,registry,:snake_UA_A,:reverse,middle)
    apply_first!(b,registry,:frobenius_copairing_left)
    checked_proof(b,registry)
end

"""Compile one actual W7 crossing and reorder its component outputs into
the canonical W1,W2 order. The geometric endpoint correspondence is retained.
"""
function physical_vertex_data(B;lower=(:up,:up),sign=:positive)
    all(x->x in (:up,:down),lower) && length(lower)==2 || throw(ArgumentError("two oriented ports"))
    sign in (:positive,:negative) || throw(ArgumentError("crossing sign"))
    program=H.RTProgram(collect(lower),[B.step(:crossing,1,lower;sign)])
    value=B.bead_value(program)
    mixed=count(==(:down),lower)==1
    legs=xor(sign===:positive,mixed) ? [2,1] : [1,2]
    factors=[legs[first(c)[1]===:source ? first(c)[2] : 3-first(c)[2]] for c in value.connectivity]
    order=[findfirst(==(i),factors) for i in 1:2]
    down=Tuple(lower[findfirst(==(i),legs)]===:down for i in 1:2)
    coordinates=compose(value.beads,perm(Int.(order),[:B,:B]),
        tensor(B.gen(:Unpack_B),B.gen(:Unpack_B)))
    (coordinates=coordinates,down=down,connectivity=value.connectivity,
        canonical_output_order=Int.(order),lower_position_to_W_factor=legs,program=program)
end

function physical_vertex_coefficient(B;lower=(:up,:up),sign=:positive)
    d=physical_vertex_data(B;lower,sign)
    compose(tensor(d.coordinates,ident(:A,:A,:U,:U)),
        perm([1,2,5,7,3,4,6,8],[:A,:U,:A,:U,:A,:A,:U,:U]),
        tensor(coefficient(),coefficient()))
end

function physical_vertex_certificate(B,registry;lower=(:up,:up),sign=:positive)
    data=physical_vertex_data(B;lower,sign)
    localproof=oriented_local_vertex_certificate(B.R,registry;inverse=sign===:negative,down=data.down)
    register_checked_derived!(registry,localproof)
    b=H.ProofBuilder(Symbol(:closure_W7_MST_,sign,:_,lower[1],:_,lower[2]),
        physical_vertex_coefficient(B;lower,sign),localproof.expected_final;
        assumptions=[:bijective_antipode,:involutory_U,:nakayama_trivial])
    for id in (:bead_vertex_positive,:bead_vertex_negative,:bead_turn,
               :bead_antipode_coordinates,:bead_pack_unpack)
        B.apply_all!(b,registry,id)
    end
    H.diagram_isomorphic(b.current,localproof.initial) || error("W7 canonical factor/physical port mismatch")
    apply_first!(b,registry,localproof.theorem)
    checked_proof(b,registry)
end

function wiring_cycles(wiring)
    n=length(wiring)
    sort(collect(wiring))==collect(1:n) || throw(ArgumentError("ordered edge permutation"))
    remaining=Set(1:n); cycles=Vector{Int}[]
    while !isempty(remaining)
        i=minimum(remaining); cycle=Int[]
        while i in remaining
            push!(cycle,i); delete!(remaining,i); i=wiring[i]
        end
        push!(cycles,cycle)
    end
    cycles
end

"""Product of ordinary component traces on n free, ordered H coefficients."""
function component_traces(wiring;frobenius=false)
    cycles=wiring_cycles(wiring)
    isempty(cycles) && return ident()
    order=reduce(vcat,reverse.(cycles))
    pairorder=reduce(vcat,[[2i-1,2i] for i in order])
    traces=H.TensorDiagram[]
    for cycle in cycles
        fold=ident(:A,:U)
        for k in 2:length(cycle)
            fold=compose(tensor(fold,ident(:A,:U)),heisenberg_product())
        end
        push!(traces,compose(fold,frobenius ? frobenius_trace() : fock_trace()))
    end
    compose(perm(pairorder,repeat([:A,:U],length(wiring))),tensor(traces...))
end

function coefficient_contraction(wiring)
    wiring_cycles(wiring) # validates the gluing
    n=length(wiring); n==0 && return ident()
    order=reduce(vcat,[[2i-1,2i,2n+2i,2n+2wiring[i]-1] for i in 1:n])
    compose(tensor(ident(repeat([:A,:U],n)...),tensor([gen(:Coev_UA) for _ in 1:n]...)),
        perm(order,vcat(repeat([:A,:U],n),repeat([:U,:A],n))),
        tensor([coefficient() for _ in 1:n]...))
end

"""Uniform reduction schema: split products, insert exactly n-c snakes.
The boundary has arbitrary H coefficients, so the certificate is independent
of the chosen vertices or any finite-dimensional algebra provider.
"""
function component_trace_certificate(registry,wiring)
    haskey(registry.rules,:smash_action_product) || register_checked_derived!(registry,action_product_certificate(registry))
    lhs=component_traces(wiring); rhs=coefficient_contraction(wiring)
    count=length(wiring)-length(wiring_cycles(wiring))
    l=H.ProofBuilder(Symbol(:closure_component_trace_,join(wiring,"_")),lhs,rhs)
    for _ in 1:count; apply_first!(l,registry,:smash_action_product); end
    red=H.ProofBuilder(:closure_component_trace_snakes,rhs,l.current)
    reach_by_snakes!(red,registry,l.current,count) || error("component trace/cut wiring mismatch")
    checked_proof(red,registry)
    append_path!(l,red,registry;reverse=true)
    checked_proof(l,registry)
end

"""Closure of actual W7 local vertex words, along the explicit oriented
edge permutation, equals the corresponding mixed-direction MST contraction.
This is a port-graph schema; it does not assert a manifold presentation theorem.
"""
function closed_physical_graph_certificate(B,registry,signs,wiring,lowers;empty_loops=0)
    length(signs)==length(lowers) || throw(ArgumentError("one physical typing per vertex"))
    length(wiring)==2length(signs) || throw(ArgumentError("one edge per W factor"))
    data=[physical_vertex_data(B;lower,sign) for (sign,lower) in zip(signs,lowers)]
    haskey(registry.rules,:closure_frobenius_trace) || register_checked_derived!(registry,frobenius_trace_certificate(registry))
    haskey(registry.rules,:fock_trace_unit) || register_checked_derived!(registry,unit_trace_certificate(registry))
    # Reuse the registered equations; the final kernel replay still recursively
    # validates every dependency, including cached certificates and endpoints.
    traceid=Symbol(:closure_component_trace_,join(wiring,"_"))
    traceproof=if haskey(registry.rules,traceid)
        registry.rules[traceid].certificate
    else
        p=component_trace_certificate(registry,wiring); register_checked_derived!(registry,p); p
    end
    localproofs=H.ProofCertificate[]
    for (sign,lower) in zip(signs,lowers)
        id=Symbol(:closure_W7_MST_,sign,:_,lower[1],:_,lower[2])
        p=if haskey(registry.rules,id)
            registry.rules[id].certificate
        else
            q=physical_vertex_certificate(B,registry;lower,sign); register_checked_derived!(registry,q); q
        end
        push!(localproofs,p)
    end
    beads=isempty(data) ? ident() : tensor([d.coordinates for d in data]...)
    emptycircle=compose(tensor(gen(:Eta_A),gen(:Eta)),frobenius_trace())
    lhs=tensor(compose(beads,component_traces(wiring;frobenius=true)),[emptycircle for _ in 1:empty_loops]...)
    rhs=oriented_coefficient_network(B.R,signs,wiring,[d.down for d in data];mst=true,empty_loops)
    b=H.ProofBuilder(:closure_W7_physical_graph_MST,lhs,rhs;
        assumptions=[:bijective_antipode,:involutory_U,:nakayama_trivial])
    for _ in 1:(length(wiring_cycles(wiring))+empty_loops)
        apply_first!(b,registry,:closure_frobenius_trace)
    end
    for _ in 1:empty_loops; apply_first!(b,registry,:fock_trace_unit); end
    apply_first!(b,registry,traceproof.theorem)
    for p in localproofs; apply_first!(b,registry,p.theorem); end
    (proof=checked_proof(b,registry),trace=traceproof,locals=localproofs,
        directions=[d.down for d in data],cycles=wiring_cycles(wiring))
end

"""Build the closure extension without changing any imported registry owner."""
function frobenius_certificates!(B,registry)
    register_frobenius_primitives!(registry)
    proofs=H.ProofCertificate[]
    keep(p)=(register_checked_derived!(registry,p); push!(proofs,p); p)
    for f in (integral_slide_certificate,coregular_cap_mate_certificate,
              nakayama_pairing_certificate,cross_action_certificate)
        keep(f(registry))
    end
    for f in (target_action_certificate,source_decomposition_action_certificate,
              source_cap_mate_certificate,antipode_cap_mate_certificate,
              theta_pairing_certificate,nakayama_theta_certificate,nakayama_trivial_certificate,
              antipode_source_nakayama_certificate)
        keep(f(B.R,registry))
    end
    foreach(keep,values(nakayama_coaction_certificates(B.R,registry)))
    keep(antipode_cup_mate_certificate(B.R,registry))
    keep(G_identity_certificate(registry))
    keep(frobenius_symmetry_certificate(B.R,registry))
    keep(frobenius_trace_certificate(registry))
    turns=turning_point_certificates(B.R,registry)
    foreach(row->keep(row.proof),turns)
    (proofs=proofs,turns=turns)
end

"""Deterministic graph fixtures, not concrete algebra models or a claim that
every fixture is a normal manifold o-graph. The schema accepts every finite
closed port graph, hence any normal o-graph supplied in this port convention.
"""
function generated_closed_graphs()
    rows=NamedTuple[]
    push!(rows,(signs=Symbol[],wiring=Int[],lowers=Tuple{Symbol,Symbol}[],empty_loops=1))
    for sign in (:positive,:negative), lower in ((:up,:up),(:up,:down),(:down,:up),(:down,:down))
        push!(rows,(signs=[sign],wiring=[2,1],lowers=[lower],empty_loops=0))
    end
    for (signs,wiring,lowers,loops) in (
        ([:positive,:positive],[2,4,1,3],[(:down,:up),(:down,:up)],0),
        ([:positive,:negative],[1,3,2,4],[(:up,:down),(:down,:up)],1),
        ([:negative,:positive],[2,1,4,3],[(:down,:down),(:up,:up)],0),
        ([:positive,:negative,:positive],[2,3,4,5,6,1],[(:up,:down),(:down,:up),(:down,:down)],0),
        ([:negative,:negative,:positive],[3,4,1,2,6,5],[(:up,:up),(:down,:up),(:up,:down)],0))
        push!(rows,(signs=signs,wiring=wiring,lowers=lowers,empty_loops=loops))
    end
    rows
end

# KA4. Raw formulas precede any quotient admission. The inbound review is a
# candidate source, not a rule: all consequences below require ordinary replay.
"""P_u = sum_j f^j sharp S^-1(e_j)u (review 5.1)."""
function relative_P_coordinates()
    compose(tensor(gen(:Coev_UA),ident(:U)),perm([2,1,3],[:U,:A,:U]),
        tensor(ident(:A),gen(:Sinv),ident(:U)),tensor(ident(:A),gen(:M)))
end

"""I(a,u)=s(a)P_u, in raw A,U coordinates (review 4.4)."""
relative_I_coordinates() = compose(tensor(ident(:A),relative_P_coordinates()),
    tensor(gen(:M_A),ident(:U)))

"""ev_raw(h,k)=sum h(Omega_2) k(Omega_1), hence C=B^-t.

The output multiplication order is h then k, even when A is noncommutative.
"""
function relative_evaluation_raw()
    compose(tensor(ident(:Hreg,:Hreg),frobenius_cup()),
        perm([1,4,2,3],[:Hreg,:Hreg,:A,:A]),
        tensor(gen(:Closure_Act),gen(:Closure_Act)),gen(:M_A))
end

"""coev_raw(a)=sum_ij B(f^j,f^i) I_i(a) tensor P_j.

This is a raw representative with two Hreg outputs. Its projection through
Pi2 defines a map INTO the quotient; unlike ev, this requires no descent of
the domain (the domain is A, not a quotient).
"""
function relative_coevaluation_raw()
    compose(tensor(ident(:A),gen(:Coev_UA),gen(:Coev_UA)),
        perm([1,2,4,5,3],[:A,:U,:A,:U,:A]),
        tensor(gen(:Closure_I),gen(:Closure_P),gen(:Frobenius_B)))
end

function relative_duality_definitions!(R,registry)
    # Keep the pre-existing Fock-only module loadable on its own. Hreg proof
    # contexts need the relative operator vocabulary only when this extension
    # is requested, since the rewrite kernel retains the host vocabulary.
    for (name,spec) in R.relative_registry().specs
        haskey(REGISTRY.specs,name) || H.register!(REGISTRY,spec)
    end
    for (id,op,body) in (
        (:closure_Hreg_action,:Closure_Act,
            compose(tensor(R.unpack_Hreg(),ident(:A)),fock_action())),
        (:closure_rank_one_P,:Closure_P,compose(relative_P_coordinates(),R.pack_Hreg())),
        (:closure_rank_one_I,:Closure_I,compose(relative_I_coordinates(),R.pack_Hreg())),
        (:closure_Hreg_matrix_coordinates,:Closure_Coord,
            compose(tensor(ident(:Hreg),gen(:Coev_UA)),
                perm([1,3,2],[:Hreg,:U,:A]),
                tensor(gen(:Closure_Act),ident(:U)))),
        (:closure_Hreg_coevaluation,:Closure_Coev,
            compose(relative_coevaluation_raw(),R.projection2())))
        haskey(registry.rules,id) || H.register_declared_equation!(registry,id,
            gen(op),body;role=:definition)
    end
    registry
end

function closure_expand!(b,registry,ids)
    for id in ids
        while !isempty(H.find_matches(registry.rules[id].lhs,b.current))
            apply_first!(b,registry,id)
        end
    end
    b
end

"""rho(hk)x=rho(h)rho(k)x, with actual Hreg inputs."""
function relative_action_product_certificate(R,registry)
    haskey(registry.rules,:smash_action_product) ||
        register_checked_derived!(registry,action_product_certificate(registry))
    lhs=compose(tensor(R.gen(:Mu_Hreg),ident(:A)),gen(:Closure_Act))
    rhs=compose(tensor(ident(:Hreg),gen(:Closure_Act)),gen(:Closure_Act))
    l=H.ProofBuilder(:closure_Hreg_action_product,lhs,rhs)
    r=H.ProofBuilder(:closure_Hreg_action_product_rhs,rhs,rhs)
    for b in (l,r)
        closure_expand!(b,registry,(:closure_Hreg_action,:relative_multiply_Hreg,
            :relative_pack_unpack_Hreg,:heisenberg_cross))
    end
    apply_first!(l,registry,:smash_action_product)
    join_reductions(l,r,registry)
    checked_proof(l,registry)
end

function relative_source_target_action_certificates(R,registry)
    result=H.ProofCertificate[]
    for target in (false,true)
        lhs=compose(tensor(R.gen(target ? :Target_Hreg : :Source_Hreg),ident(:A)),
            gen(:Closure_Act))
        rhs=target ? compose(perm([2,1],[:A,:A]),gen(:M_A)) : gen(:M_A)
        b=H.ProofBuilder(target ? :closure_Hreg_target_action : :closure_Hreg_source_action,
            lhs,rhs;assumptions=[:bijective_antipode])
        closure_expand!(b,registry,(:closure_Hreg_action,
            target ? :relative_target_Hreg : :relative_source_Hreg,
            :relative_pack_unpack_Hreg,
            target ? :relative_target_L : :relative_source_L))
        if target
            apply_first!(b,registry,:closure_target_action)
        else
            structural_units!(b,registry)
        end
        push!(result,checked_proof(b,registry))
    end
    result
end

function relative_evaluation_balancing_certificate(R,registry)
    raw=relative_evaluation_raw()
    left,right=R.balancing_representatives()
    lhs,rhs=compose(left,raw),compose(right,raw)
    l=H.ProofBuilder(:closure_Hreg_evaluation_balancing,lhs,rhs;
        assumptions=[:bijective_antipode])
    r=H.ProofBuilder(:closure_Hreg_evaluation_balancing_rhs,rhs,rhs;
        assumptions=[:bijective_antipode])
    for b in (l,r)
        apply_first!(b,registry,:closure_Hreg_action_product)
    end
    apply_first!(l,registry,:closure_Hreg_target_action)
    apply_first!(r,registry,:closure_Hreg_source_action)
    apply_first!(l,registry,:associativity_A)
    join_reductions(l,r,registry)
    checked_proof(l,registry)
end

function relative_evaluation_quotient_definition!(R,registry)
    proof=relative_evaluation_balancing_certificate(R,registry)
    haskey(registry.rules,:closure_Hreg_evaluation) ||
        H.register_quotient_definition!(registry,:closure_Hreg_evaluation,
            :Pi2,:Closure_Ev,relative_evaluation_raw(),H.ProofCertificate[proof];
            assumptions=(:bijective_antipode,))
    proof
end

function relative_rank_one_action_certificates(R,registry)
    lhs=compose(tensor(gen(:Closure_P),ident(:A)),gen(:Closure_Act))
    rhs=compose(perm([2,1],[:U,:A]),gen(:Eval_AU),gen(:Eta_A))
    pair(d)=compose(tensor(d,ident(:U)),gen(:Eval_AU))
    b=H.ProofBuilder(:closure_rank_one_P_action_paired,pair(lhs),pair(rhs);
        assumptions=[:bijective_antipode])
    closure_expand!(b,registry,(:closure_rank_one_P,:closure_Hreg_action,
        :relative_pack_unpack_Hreg))
    for (id,dir) in ((:pair_product_A,:forward),(:snake_UA_U,:forward),
                    (:pair_product_U,:reverse),(:associativity,:reverse),
                    (:inverse_opposite_antipode_left,:forward))
        apply_first!(b,registry,id;direction=dir)
    end
    structural_units!(b,registry)
    right=H.ProofBuilder(:closure_rank_one_P_action_paired_rhs,pair(rhs),pair(rhs);
        assumptions=[:bijective_antipode])
    structural_units!(right,registry)
    join_reductions(b,right,registry)
    paired=checked_proof(b,registry)
    register_checked_derived!(registry,paired)
    unpair(d)=compose(tensor(ident(:U,:A),gen(:Coev_UA)),tensor(d,ident(:A)))
    p=H.ProofBuilder(:closure_rank_one_P_action,lhs,rhs;
        assumptions=[:bijective_antipode])
    apply_target!(p,registry,:snake_UA_A,:reverse,unpair(paired.initial))
    apply_first!(p,registry,paired.theorem)
    apply_first!(p,registry,:snake_UA_A)
    (paired=paired,action=checked_proof(p,registry))
end

function relative_evaluation_mate_certificate(R,registry)
    ev=compose(R.projection2(),gen(:Closure_Ev))
    lhs=compose(tensor(R.gen(:Mu_Hreg),ident(:Hreg)),ev)
    rhs=compose(perm([1,3,2],fill(:Hreg,3)),
        tensor(ident(:Hreg,:Hreg),R.gen(:Antipode_Hreg)),
        tensor(ident(:Hreg),R.gen(:Mu_Hreg)),ev)
    l=H.ProofBuilder(:closure_Hreg_evaluation_mate,lhs,rhs;
        assumptions=[:bijective_antipode])
    r=H.ProofBuilder(:closure_Hreg_evaluation_mate_rhs,rhs,rhs;
        assumptions=[:bijective_antipode])
    for b in (l,r)
        apply_first!(b,registry,:closure_Hreg_evaluation)
        apply_first!(b,registry,:closure_Hreg_action_product)
        closure_expand!(b,registry,(:closure_Hreg_action,:relative_antipode_Hreg,
            :relative_pack_unpack_Hreg,:relative_antipode_H))
    end
    apply_first!(l,registry,:closure_antipode_cup_mate)
    join_reductions(l,r,registry)
    checked_proof(l,registry)
end

function relative_I_action_certificate(R,registry)
    lhs=compose(tensor(gen(:Closure_I),ident(:A)),gen(:Closure_Act))
    middle=compose(tensor(ident(:A),gen(:Closure_P),ident(:A)),
        tensor(ident(:A),gen(:Closure_Act)),gen(:M_A))
    rhs=compose(perm([1,3,2],[:A,:U,:A]),tensor(ident(:A),gen(:Eval_AU)))
    l=H.ProofBuilder(:closure_rank_one_I_action,lhs,rhs;
        assumptions=[:bijective_antipode])
    r=H.ProofBuilder(:closure_rank_one_I_action_rhs,middle,middle;
        assumptions=[:bijective_antipode])
    for b in (l,r)
        closure_expand!(b,registry,(:closure_rank_one_I,:closure_rank_one_P,
            :closure_Hreg_action,:relative_pack_unpack_Hreg))
    end
    apply_first!(l,registry,:associativity_A)
    join_reductions(l,r,registry)
    apply_first!(l,registry,:closure_rank_one_P_action)
    structural_units!(l,registry)
    checked_proof(l,registry)
end

"""The two matrix-coordinate inverses are derived, never type-isomorphism axioms."""
function relative_matrix_inverse_certificates(R,registry)
    lhs=compose(gen(:Closure_Coord),gen(:Closure_I))
    b=H.ProofBuilder(:closure_Hreg_matrix_reconstruction,lhs,ident(:Hreg);
        assumptions=[:bijective_antipode])
    closure_expand!(b,registry,(:closure_Hreg_matrix_coordinates,:closure_rank_one_I,
        :closure_Hreg_action))
    for (id,dir) in ((:associativity_A,:forward),(:dual_product_delta,:forward),
                    (:snake_UA_U,:forward),(:associativity,:reverse),
                    (:dual_delta_product,:reverse),
                    (:inverse_opposite_antipode_right,:forward),
                    (:dual_counit_unit_A,:forward))
        apply_first!(b,registry,id;direction=dir)
    end
    structural_units!(b,registry)
    apply_first!(b,registry,:relative_unpack_pack_Hreg)
    reconstruction=checked_proof(b,registry)
    lhs=compose(gen(:Closure_I),gen(:Closure_Coord))
    c=H.ProofBuilder(:closure_Hreg_matrix_resolution,lhs,ident(:A,:U);
        assumptions=[:bijective_antipode])
    apply_first!(c,registry,:closure_Hreg_matrix_coordinates)
    apply_first!(c,registry,:closure_rank_one_I_action)
    apply_first!(c,registry,:snake_UA_U)
    (reconstruction=reconstruction,resolution=checked_proof(c,registry))
end

function relative_evaluation_linearity_certificate(R,registry)
    ev=compose(R.projection2(),gen(:Closure_Ev))
    lhs=compose(R.diagonal_left_action_representative(),ev)
    rhs=compose(tensor(ident(:Hreg),ev),gen(:Closure_Act))
    l=H.ProofBuilder(:closure_Hreg_evaluation_linearity,lhs,rhs;
        assumptions=[:bijective_antipode])
    r=H.ProofBuilder(:closure_Hreg_evaluation_linearity_rhs,rhs,rhs;
        assumptions=[:bijective_antipode])
    for b in (l,r)
        closure_expand!(b,registry,(:closure_Hreg_evaluation,:closure_Hreg_action_product,
            :closure_Hreg_action,:relative_coproduct_Hreg,:relative_pack_unpack_Hreg))
        structural_units!(b,registry)
    end
    apply_first!(r,registry,:delta_multiplicativity_A)
    apply_first!(r,registry,:pair_product_A)
    apply_first!(l,registry,:associativity_A)
    join_reductions(l,r,registry)
    checked_proof(l,registry)
end

function relative_I_linearity_certificates(R,registry)
    lhs=compose(tensor(ident(:Hreg),gen(:Closure_I)),R.gen(:Mu_Hreg))
    rhs=compose(tensor(gen(:Closure_Act),ident(:U)),gen(:Closure_I))
    coordinates=compose(tensor(gen(:Closure_Act),ident(:U)))
    p=H.ProofBuilder(:closure_Hreg_I_linearity_coordinates,
        compose(lhs,gen(:Closure_Coord)),coordinates;assumptions=[:bijective_antipode])
    for id in (:closure_Hreg_matrix_coordinates,:closure_Hreg_action_product,
               :closure_rank_one_I_action,:snake_UA_U)
        apply_first!(p,registry,id)
    end
    coord=checked_proof(p,registry); register_checked_derived!(registry,coord)
    b=H.ProofBuilder(:closure_Hreg_I_linearity,lhs,rhs;
        assumptions=[:bijective_antipode])
    apply_target!(b,registry,:closure_Hreg_matrix_reconstruction,:reverse,
        compose(lhs,gen(:Closure_Coord),gen(:Closure_I)))
    apply_first!(b,registry,coord.theorem)
    linear=checked_proof(b,registry)
    lhs=compose(tensor(gen(:Eta_A),ident(:U)),gen(:Closure_I))
    rhs=gen(:Closure_P)
    l=H.ProofBuilder(:closure_rank_one_I_unit,lhs,rhs)
    r=H.ProofBuilder(:closure_rank_one_I_unit_rhs,rhs,rhs)
    apply_first!(l,registry,:closure_rank_one_I)
    apply_first!(l,registry,:left_unit_A)
    apply_first!(r,registry,:closure_rank_one_P)
    join_reductions(l,r,registry)
    (coordinates=coord,linearity=linear,unit=checked_proof(l,registry))
end

function relative_P_covariance_certificate(R,registry;target=false)
    lhs=compose(tensor(R.gen(target ? :Target_Hreg : :Source_Hreg),gen(:Closure_P)),
        R.gen(:Mu_Hreg))
    b=H.ProofBuilder(target ? :closure_Hreg_target_P : :closure_Hreg_source_P,
        lhs,gen(:Closure_I);assumptions=[:bijective_antipode])
    expanded=compose(tensor(R.gen(target ? :Target_Hreg : :Source_Hreg),
        gen(:Eta_A),ident(:U)),tensor(ident(:Hreg),gen(:Closure_I)),R.gen(:Mu_Hreg))
    apply_target!(b,registry,:closure_rank_one_I_unit,:reverse,expanded)
    apply_first!(b,registry,:closure_Hreg_I_linearity)
    apply_first!(b,registry,target ? :closure_Hreg_target_action : :closure_Hreg_source_action)
    structural_units!(b,registry)
    checked_proof(b,registry)
end

"""Both A-relative snakes, expressed with raw coevaluation representatives
and the genuine Pi2;Ev composite. Unit maps are s(a)h and t(a)h.
"""
function relative_triangle_certificates(R,registry)
    cup=compose(gen(:Eta_A),relative_coevaluation_raw())
    ev=compose(R.projection2(),gen(:Closure_Ev))
    left=compose(tensor(ident(:Hreg),cup),tensor(ev,ident(:Hreg)),
        tensor(R.gen(:Source_Hreg),ident(:Hreg)),R.gen(:Mu_Hreg))
    right=compose(tensor(cup,ident(:Hreg)),tensor(ident(:Hreg),ev),
        perm([2,1],[:Hreg,:A]),tensor(R.gen(:Target_Hreg),ident(:Hreg)),R.gen(:Mu_Hreg))
    proofs=H.ProofCertificate[]
    for (side,lhs) in ((:left,left),(:right,right))
        b=H.ProofBuilder(Symbol(:closure_Hreg_triangle_,side),lhs,ident(:Hreg);
            assumptions=[:bijective_antipode])
        apply_first!(b,registry,:closure_rank_one_I_unit)
        apply_first!(b,registry,:closure_Hreg_evaluation)
        apply_first!(b,registry,:closure_rank_one_P_action)
        structural_units!(b,registry)
        apply_first!(b,registry,side===:left ? :closure_Hreg_source_P : :closure_Hreg_target_P)
        apply_first!(b,registry,:snake_UA_A)
        apply_first!(b,registry,side===:left ? :frobenius_copairing_left : :frobenius_copairing_right)
        apply_first!(b,registry,:closure_Hreg_matrix_coordinates;direction=:reverse)
        apply_first!(b,registry,:closure_Hreg_matrix_reconstruction)
        push!(proofs,checked_proof(b,registry))
    end
    proofs
end

"""I_i(a) tensor_A I_j(b) = I_i(ab) tensor_A P_j.
The sole balancing step is the registered Pi2 coequalizer relation.
"""
function relative_I_tensor_certificate(R,registry)
    lhs=compose(tensor(gen(:Closure_I),gen(:Closure_I)),R.projection2())
    rhs=compose(perm([1,3,2,4],[:A,:U,:A,:U]),
        tensor(gen(:M_A),ident(:U,:U)),tensor(gen(:Closure_I),gen(:Closure_P)),R.projection2())
    b=H.ProofBuilder(:closure_Hreg_I_tensor,lhs,rhs;assumptions=[:bijective_antipode])
    middle=compose(tensor(gen(:Closure_I),R.gen(:Source_Hreg),gen(:Closure_P)),
        tensor(ident(:Hreg),R.gen(:Mu_Hreg)),R.projection2())
    apply_target!(b,registry,:closure_Hreg_source_P,:reverse,middle)
    apply_first!(b,registry,:relative_balancing;direction=:reverse)
    apply_first!(b,registry,:closure_Hreg_I_linearity)
    apply_first!(b,registry,:closure_Hreg_target_action)
    checked_proof(b,registry)
end

function relative_coevaluation_linearity_certificate(R,registry)
    lhs=compose(tensor(ident(:Hreg),relative_coevaluation_raw()),
        R.diagonal_left_action_representative(),R.projection2())
    rhs=compose(gen(:Closure_Act),gen(:Closure_Coev))
    l=H.ProofBuilder(:closure_Hreg_coevaluation_linearity,lhs,rhs;
        assumptions=[:bijective_antipode])
    # Replace the P_j on the second cup leg by I_j(1).
    cup=compose(tensor(ident(:A),gen(:Coev_UA),gen(:Coev_UA)),
        perm([1,2,4,5,3],[:A,:U,:A,:U,:A]),
        tensor(gen(:Closure_I),gen(:Eta_A),ident(:U),gen(:Frobenius_B)),
        tensor(ident(:Hreg),gen(:Closure_I)))
    expanded=compose(tensor(ident(:Hreg),cup),R.diagonal_left_action_representative(),R.projection2())
    apply_target!(l,registry,:closure_rank_one_I_unit,:reverse,expanded)
    closure_expand!(l,registry,(:closure_Hreg_I_linearity,))
    apply_first!(l,registry,:closure_Hreg_I_tensor)
    closure_expand!(l,registry,(:relative_coproduct_Hreg,:closure_Hreg_action,
        :relative_pack_unpack_Hreg))
    structural_units!(l,registry)
    r=H.ProofBuilder(:closure_Hreg_coevaluation_linearity_rhs,rhs,rhs;
        assumptions=[:bijective_antipode])
    closure_expand!(r,registry,(:closure_Hreg_coevaluation,:closure_Hreg_action))
    join_reductions(l,r,registry)
    checked_proof(l,registry)
end

"""Register only replayed consequences of KA3b's existing three primitives."""
function relative_duality_certificates!(B,registry)
    R=B.R
    haskey(registry.rules,:closure_antipode_cup_mate) || frobenius_certificates!(B,registry)
    # Linearity on representatives presupposes this already available descent
    # theorem for the diagonal action; replay it instead of assuming it.
    haskey(registry.rules,:relative_diagonal_action_descent) ||
        R.diagonal_action_descent_certificate!(registry)
    relative_duality_definitions!(R,registry)
    proofs=H.ProofCertificate[]
    keep(p)=(register_checked_derived!(registry,p); push!(proofs,p); p)
    keep(relative_action_product_certificate(R,registry))
    foreach(keep,relative_source_target_action_certificates(R,registry))
    balancing=relative_evaluation_quotient_definition!(R,registry)
    keep(balancing)
    foreach(keep,values(relative_rank_one_action_certificates(R,registry)))
    keep(relative_I_action_certificate(R,registry))
    foreach(keep,values(relative_matrix_inverse_certificates(R,registry)))
    foreach(keep,values(relative_I_linearity_certificates(R,registry)))
    for t in (false,true); keep(relative_P_covariance_certificate(R,registry;target=t)); end
    keep(relative_I_tensor_certificate(R,registry))
    foreach(keep,relative_triangle_certificates(R,registry))
    keep(relative_evaluation_linearity_certificate(R,registry))
    keep(relative_coevaluation_linearity_certificate(R,registry))
    keep(relative_evaluation_mate_certificate(R,registry))
    keep(relative_symmetry_coefficient_certificate(R,registry))
    keep(relative_fock_frame_pairing_certificate(R,registry))
    foreach(keep,values(relative_fock_frame_certificates(R,registry)))
    (proofs=proofs,balancing=balancing,
        action_descent=registry.rules[:relative_diagonal_action_descent].certificate)
end

"""Review (5.5), BEFORE Pi2: sum s(f^i f^j)P_j k tensor P_i h."""
function relative_symmetry_raw(R)
    compose(tensor(ident(:Hreg,:Hreg),gen(:Coev_UA),gen(:Coev_UA)),
        perm([4,6,5,2,3,1],[:Hreg,:Hreg,:U,:A,:U,:A]),
        tensor(gen(:M_A),gen(:Closure_P),ident(:Hreg),gen(:Closure_P),ident(:Hreg)),
        tensor(R.gen(:Source_Hreg),ident(:Hreg,:Hreg,:Hreg,:Hreg)),
        tensor(R.gen(:Mu_Hreg),ident(:Hreg),R.gen(:Mu_Hreg)),
        tensor(R.gen(:Mu_Hreg),ident(:Hreg)))
end

"""Theta(c(h,k))(x,y)=h(y)k(x), NOT k(x)h(y).
Together with the replayed matrix inverses and I-tensor balancing, this checks
the review's symmetry candidate in its separating coefficient coordinates.
No bare flip on Hreg or additional symmetry axiom is registered.
"""
function relative_symmetry_coefficient_certificate(R,registry)
    theta=compose(perm([1,3,2,4],[:Hreg,:Hreg,:A,:A]),
        tensor(gen(:Closure_Act),gen(:Closure_Act)),gen(:M_A))
    lhs=compose(tensor(relative_symmetry_raw(R),ident(:A,:A)),theta)
    rhs=compose(perm([1,2,4,3],[:Hreg,:Hreg,:A,:A]),theta)
    b=H.ProofBuilder(:closure_Hreg_symmetry_coefficients,lhs,rhs;
        assumptions=[:bijective_antipode])
    closure_expand!(b,registry,(:closure_Hreg_action_product,:closure_Hreg_source_action,
        :closure_rank_one_P_action))
    structural_units!(b,registry)
    apply_first!(b,registry,:snake_UA_A)
    apply_first!(b,registry,:snake_UA_A)
    checked_proof(b,registry)
end

"""F(a,x)=sum_i B(x,f^i) I_i(a). This is the explicit B-transpose
identification of the multiplicity space of Hreg with the Fock wire.
"""
function relative_fock_frame()
    flat=compose(tensor(ident(:A),gen(:Coev_UA)),perm([2,1,3],[:A,:U,:A]),
        tensor(ident(:U),gen(:Frobenius_B)))
    compose(tensor(ident(:A),flat),gen(:Closure_I))
end

function relative_fock_frame_pairing_certificate(R,registry)
    lhs=compose(tensor(relative_fock_frame(),relative_fock_frame()),
        R.projection2(),gen(:Closure_Ev))
    rhs=compose(perm([1,3,2,4],fill(:A,4)),tensor(gen(:M_A),gen(:Frobenius_B)))
    b=H.ProofBuilder(:closure_Hreg_Fock_frame_pairing,lhs,rhs;
        assumptions=[:bijective_antipode])
    apply_first!(b,registry,:closure_Hreg_evaluation)
    closure_expand!(b,registry,(:closure_rank_one_I_action,))
    apply_first!(b,registry,:snake_UA_A)
    apply_first!(b,registry,:snake_UA_A)
    apply_first!(b,registry,:frobenius_copairing_left)
    checked_proof(b,registry)
end

function relative_fock_frame_certificates(R,registry)
    frame=relative_fock_frame()
    lhs=compose(tensor(frame,ident(:A)),gen(:Closure_Act))
    rhs=tensor(ident(:A),gen(:Frobenius_B))
    b=H.ProofBuilder(:closure_Hreg_Fock_frame_action,lhs,rhs;assumptions=[:bijective_antipode])
    apply_first!(b,registry,:closure_rank_one_I_action)
    apply_first!(b,registry,:snake_UA_A)
    action=checked_proof(b,registry); register_checked_derived!(registry,action)

    cup=compose(tensor(ident(:A),frobenius_cup()),
        tensor(frame,gen(:Eta_A),ident(:A)),tensor(ident(:Hreg),frame),R.projection2())
    red=H.ProofBuilder(:closure_Hreg_Fock_frame_cup_reduction,cup,
        compose(relative_coevaluation_raw(),R.projection2());
        assumptions=[:bijective_antipode])
    apply_first!(red,registry,:frobenius_copairing_right)
    apply_first!(red,registry,:closure_rank_one_I_unit)
    checked_proof(red,registry)
    b=H.ProofBuilder(:closure_Hreg_Fock_frame_cup,gen(:Closure_Coev),cup;
        assumptions=[:bijective_antipode])
    apply_first!(b,registry,:closure_Hreg_coevaluation)
    H.diagram_isomorphic(b.current,red.current) || error("Fock frame cup order")
    append_path!(b,red,registry;reverse=true)
    coeval=checked_proof(b,registry)

    lhs=compose(tensor(frame,R.gen(:Antipode_Hreg)),R.gen(:Mu_Hreg))
    rhs=compose(perm([1,3,2],[:A,:A,:Hreg]),tensor(ident(:A),gen(:Closure_Act)),frame)
    pair(d)=compose(tensor(d,ident(:A)),gen(:Closure_Act))
    l=H.ProofBuilder(:closure_Hreg_Fock_frame_right_action_paired,pair(lhs),pair(rhs);
        assumptions=[:bijective_antipode])
    r=H.ProofBuilder(:closure_Hreg_Fock_frame_right_action_rhs,pair(rhs),pair(rhs);
        assumptions=[:bijective_antipode])
    apply_first!(l,registry,:closure_Hreg_action_product)
    for bb in (l,r)
        apply_first!(bb,registry,action.theorem)
        closure_expand!(bb,registry,(:closure_Hreg_action,:relative_antipode_Hreg,
            :relative_pack_unpack_Hreg,:relative_antipode_H))
    end
    apply_first!(l,registry,:closure_antipode_cap_mate;direction=:reverse)
    join_reductions(l,r,registry)
    paired=checked_proof(l,registry); register_checked_derived!(registry,paired)
    b=H.ProofBuilder(:closure_Hreg_Fock_frame_right_action,lhs,rhs;
        assumptions=[:bijective_antipode])
    apply_target!(b,registry,:closure_Hreg_matrix_reconstruction,:reverse,
        compose(lhs,gen(:Closure_Coord),gen(:Closure_I)))
    apply_first!(b,registry,:closure_Hreg_matrix_coordinates)
    apply_first!(b,registry,paired.theorem)
    apply_first!(b,registry,:closure_Hreg_matrix_coordinates;direction=:reverse)
    apply_first!(b,registry,:closure_Hreg_matrix_reconstruction)
    (action=action,coevaluation=coeval,paired=paired,intertwiner=checked_proof(b,registry))
end

# A Morse program is read bottom to top. Nodes below are occurrences along
# oriented strands, NOT algebra elements. A real crossing has two such nodes;
# its four physical ports and W-factor dictionary remain separate data.
function morse_port_graph(program::H.RTProgram)
    isempty(program.source) || throw(ArgumentError("closed Morse program requires empty source"))
    successor=Int[]; predecessor=Int[]; kind=Symbol[]; factor=Int[]
    step_index=Int[]; active=Int[]; current=Symbol[]
    signs=Symbol[]; lowers=Tuple{Symbol,Symbol}[]
    function node!(k,f,si)
        push!(successor,0); push!(predecessor,0); push!(kind,k)
        push!(factor,f); push!(step_index,si); length(kind)
    end
    function link!(a,b)
        successor[a]==0 && predecessor[b]==0 || error("Morse strand branches")
        successor[a]=b; predecessor[b]=a
    end
    for (si,s) in enumerate(program.steps)
        s.kind in (:crossing,:virtual_crossing,:cup,:cap,:identity) ||
            throw(ArgumentError("unsupported Morse generator"))
        s.kind in (:cup,:cap) && !(s.turn in (:left,:right)) &&
            throw(ArgumentError("extremum handedness"))
        s.kind in (:crossing,:virtual_crossing) && length(s.lower)!=2 &&
            throw(ArgumentError("two crossing legs required"))
        lower,upper=H._rt_signature(s); k=length(lower); p=s.position
        all(x->x in (:up,:down),lower) || throw(ArgumentError("Morse orientation"))
        1<=p<=length(current)-k+1 || throw(ArgumentError("Morse position"))
        current[p:p+k-1]==lower || throw(ArgumentError("Morse boundary mismatch"))
        before=active[1:p-1]; after=active[p+k:end]
        if s.kind===:crossing
            s.sign in (:positive,:negative) || throw(ArgumentError("Morse sign"))
            push!(signs,s.sign); push!(lowers,Tuple(lower)); vi=length(signs)
            legs=xor(s.sign===:positive,count(==(:down),lower)==1) ? [2,1] : [1,2]
            nodes=[node!(:bead,2vi-2+legs[j],si) for j in 1:2]
            for j in 1:2
                lower[j]===:up ? link!(active[p+j-1],nodes[j]) : link!(nodes[j],active[p+j-1])
            end
            active=vcat(before,reverse(nodes),after)
        elseif s.kind===:virtual_crossing
            active=vcat(before,reverse(active[p:p+1]),after)
        elseif s.kind===:cup
            n=node!(:cup,0,si); active=vcat(before,[n,n],after)
        elseif s.kind===:cap
            n=node!(:cap,0,si)
            for j in 1:2
                lower[j]===:up ? link!(active[p+j-1],n) : link!(n,active[p+j-1])
            end
            active=vcat(before,after)
        end
        current=vcat(current[1:p-1],upper,current[p+k:end])
    end
    isempty(current) || throw(ArgumentError("closed Morse program requires empty target"))
    all(!=(0),successor) && all(!=(0),predecessor) || error("unclosed Morse strand")
    sort(successor)==collect(eachindex(kind)) || error("Morse incidence is not a union of circles")
    cycles=wiring_cycles(successor)
    wiring=zeros(Int,2length(signs)); paths=Vector{Int}[]; empty_cycles=Vector{Int}[]
    for cycle in cycles
        beads=filter(n->kind[n]===:bead,cycle)
        if isempty(beads)
            push!(empty_cycles,cycle); continue
        end
        for n in beads
            path=[n]; m=successor[n]
            while kind[m]!==:bead
                push!(path,m); m=successor[m]
            end
            push!(path,m); wiring[factor[n]]=factor[m]; push!(paths,path)
        end
    end
    (signs=signs,lowers=lowers,wiring=wiring,empty_loops=length(empty_cycles),
        successor=successor,predecessor=predecessor,kind=kind,factor=factor,
        step_index=step_index,paths=paths,empty_cycles=empty_cycles)
end

"""Check the path-contraction certificate, including every erased extremum.

This checker does not recalculate paths. It checks local incidence, coverage,
orientation, ordered crossing factors and the returned graph against them.
The compiler itself is additionally exercised exhaustively by the generator.
"""
function check_morse_port_graph(program,graph)
    fail(reason)=(valid=false,reason=reason)
    n=length(graph.kind)
    length(graph.successor)==n && length(graph.predecessor)==n &&
        length(graph.factor)==n && length(graph.step_index)==n || return fail(:node_count)
    sort(graph.successor)==collect(1:n) || return fail(:incidence)
    all(i->graph.predecessor[graph.successor[i]]==i,1:n) || return fail(:incidence)
    sort(graph.wiring)==collect(eachindex(graph.wiring)) || return fail(:edge_permutation)
    length(graph.wiring)==2length(graph.signs)==2length(graph.lowers) || return fail(:port_count)
    sort(filter(>(0),graph.factor))==collect(eachindex(graph.wiring)) || return fail(:factor_coverage)
    # Replay only the source incidence. Do not infer its correctness from the
    # path witness: a permutation of otherwise well-typed circles is not the
    # original Morse program. This pass never constructs or contracts paths.
    isempty(program.source) || return fail(:source)
    boundary=Int[]; directions=Symbol[]; vi=0; used=Int[]
    agrees(a,b)=graph.successor[a]==b
    for (si,s) in enumerate(program.steps)
        lo,hi=H._rt_signature(s); p=s.position; k=length(lo)
        1<=p<=length(directions)-k+1 && directions[p:p+k-1]==lo || return fail(:source_typing)
        nodes=findall(==(si),graph.step_index); append!(used,nodes)
        pre=boundary[1:p-1]; post=boundary[p+k:end]
        if s.kind===:crossing
            vi+=1
            length(nodes)==2 && all(n->graph.kind[n]===:bead,nodes) || return fail(:source_nodes)
            legs=s.sign===:positive ? (lo[1]===lo[2] ? (2,1) : (1,2)) :
                (lo[1]===lo[2] ? (1,2) : (2,1))
            ns=Int[]
            for j in 1:2
                hit=filter(n->graph.factor[n]==2vi-2+legs[j],nodes)
                length(hit)==1 || return fail(:source_factor)
                n=only(hit); push!(ns,n)
                (lo[j]===:up ? agrees(boundary[p+j-1],n) : agrees(n,boundary[p+j-1])) ||
                    return fail(:source_incidence)
            end
            boundary=vcat(pre,reverse(ns),post)
        elseif s.kind===:cup
            length(nodes)==1 && graph.kind[only(nodes)]===:cup || return fail(:source_nodes)
            boundary=vcat(pre,[only(nodes),only(nodes)],post)
        elseif s.kind===:cap
            length(nodes)==1 && graph.kind[only(nodes)]===:cap || return fail(:source_nodes)
            n=only(nodes)
            all(j->lo[j]===:up ? agrees(boundary[p+j-1],n) : agrees(n,boundary[p+j-1]),1:2) ||
                return fail(:source_incidence)
            boundary=vcat(pre,post)
        elseif s.kind===:virtual_crossing
            isempty(nodes) || return fail(:source_nodes)
            boundary=vcat(pre,reverse(boundary[p:p+1]),post)
        elseif s.kind===:identity
            isempty(nodes) || return fail(:source_nodes)
        else
            return fail(:source_generator)
        end
        directions=vcat(directions[1:p-1],hi,directions[p+k:end])
    end
    isempty(directions) && sort(used)==collect(1:n) || return fail(:source_coverage)
    covered=zeros(Int,n); edges=zeros(Int,length(graph.wiring))
    down=zeros(Bool,length(graph.wiring))
    real=findall(s->s.kind===:crossing,program.steps)
    length(real)==length(graph.signs) || return fail(:crossing_count)
    for (vi,si) in enumerate(real)
        s=program.steps[si]
        s.sign==graph.signs[vi] && Tuple(s.lower)==graph.lowers[vi] || return fail(:crossing_data)
        # Pin the physical dictionary independently as the four rows of W7.
        legs = s.sign===:positive ?
            (s.lower[1]===s.lower[2] ? (2,1) : (1,2)) :
            (s.lower[1]===s.lower[2] ? (1,2) : (2,1))
        for j in 1:2
            f=2vi-2+legs[j]; down[f]=s.lower[j]===:down
            hit=findall(==(f),graph.factor)
            length(hit)==1 && graph.step_index[only(hit)]==si || return fail(:crossing_incidence)
        end
    end
    for path in graph.paths
        length(path)>=2 && all(i->1<=i<=n,path) || return fail(:path)
        a,b=first(path),last(path)
        graph.kind[a]===graph.kind[b]===:bead || return fail(:path_boundary)
        all(i->graph.successor[path[i]]==path[i+1],1:length(path)-1) || return fail(:path_incidence)
        fa,fb=graph.factor[a],graph.factor[b]
        graph.wiring[fa]==fb || return fail(:wiring)
        edges[fa]+=1
        direction=down[fa]
        for m in path[2:end-1]
            graph.kind[m] in (:cup,:cap) || return fail(:erased_bead)
            (graph.kind[m]===:cup)==direction || return fail(:extremum_orientation)
            direction=!direction
        end
        direction==down[fb] || return fail(:transport_parity)
        for m in path[1:end-1]; covered[m]+=1; end
    end
    for cycle in graph.empty_cycles
        length(cycle)>=2 && all(i->1<=i<=n,cycle) || return fail(:empty_circle)
        for i in eachindex(cycle)
            a,b=cycle[i],cycle[mod1(i+1,length(cycle))]
            graph.successor[a]==b || return fail(:empty_incidence)
            graph.kind[a] in (:cup,:cap) && graph.kind[b] in (:cup,:cap) &&
                graph.kind[a]!==graph.kind[b] || return fail(:empty_extrema)
            covered[a]+=1
        end
    end
    all(==(1),covered) && all(==(1),edges) || return fail(:coverage)
    graph.empty_loops==length(graph.empty_cycles) || return fail(:empty_loop_count)
    (valid=true,reason=:checked)
end

"""Enumerate ALL closed, oriented programs with at most max_steps nonidentity
generators; both real signs, virtual crossings, both cup/cap hands, every
legal insertion position. No width cutoff, random sampling or algebra model.
Identity strips are omitted since they are the actual identity diagram.
"""
function exhaustive_closed_morse_programs(B;max_steps=6)
    max_steps>=0 || throw(ArgumentError("negative Morse size"))
    programs=H.RTProgram[]
    function visit(current,steps)
        isempty(current) && push!(programs,H.RTProgram(Symbol[],copy(steps)))
        remaining=max_steps-length(steps)
        remaining==0 && return
        # Even closing every subsequent slice cannot remove more than two legs.
        length(current)>2remaining && return
        choices=H.RTSliceStep[]
        if length(current)+2<=2(remaining-1)
            for p in 1:length(current)+1,turn in (:left,:right)
                push!(choices,B.step(:cup,p,();turn))
            end
        end
        for p in 1:length(current)-1
            lower=Tuple(current[p:p+1])
            if lower[1]!==lower[2]
                push!(choices,B.step(:cap,p,();turn=lower[1]===:up ? :right : :left))
            end
            if length(current)<=2(remaining-1)
                for sign in (:positive,:negative)
                    push!(choices,B.step(:crossing,p,lower;sign))
                end
                push!(choices,B.step(:virtual_crossing,p,lower))
            end
        end
        for s in choices
            lower,upper=H._rt_signature(s); p=s.position
            next=vcat(current[1:p-1],upper,current[p+length(lower):end])
            push!(steps,s); visit(next,steps); pop!(steps)
        end
    end
    visit(Symbol[],H.RTSliceStep[])
    programs
end

"""Scalar bead diagram BEFORE sliding: interpret each slice literally in the
Fock representation. Downward labels have not yet been moved through a cap.
The normal form will apply S_H exactly on the physically downward W legs.
This also accepts open programs for checking the local snake diagrams.
"""
function morse_bead_diagram(B,program::H.RTProgram)
    all(x->x in (:up,:down),program.source) || throw(ArgumentError("Morse source orientation"))
    current=copy(program.source); result=ident(fill(:A,length(current))...)
    for s in program.steps
        s.kind in (:cup,:cap) && !(s.turn in (:left,:right)) &&
            throw(ArgumentError("extremum handedness"))
        s.kind in (:crossing,:virtual_crossing) && length(s.lower)!=2 &&
            throw(ArgumentError("two crossing legs required"))
        lower,upper=H._rt_signature(s); p=s.position; k=length(lower)
        1<=p<=length(current)-k+1 && current[p:p+k-1]==lower ||
            throw(ArgumentError("Morse slice boundary"))
        localmap=if s.kind===:cup
            s.turn===:right ? frobenius_cup() : compose(frobenius_cup(),perm([2,1],[:A,:A]))
        elseif s.kind===:cap
            s.turn===:right ? gen(:Frobenius_B) : compose(perm([2,1],[:A,:A]),gen(:Frobenius_B))
        elseif s.kind===:identity
            ident(fill(:A,k)...)
        elseif s.kind===:virtual_crossing
            perm([2,1],[:A,:A])
        elseif s.kind===:crossing
            d=physical_vertex_data(B;lower=Tuple(lower),sign=s.sign)
            # Use the actual W7 generator; only its local turns are deferred
            # to the mate reduction, never deleted from an asserted equality.
            w=compose(B.W_beads(;inverse=s.sign===:negative),
                tensor(B.gen(:Unpack_B),B.gen(:Unpack_B)))
            legs=d.lower_position_to_W_factor
            order=vcat([2legs[1]-1,2legs[1],5],[2legs[2]-1,2legs[2],6])
            compose(tensor(w,ident(:A,:A)),perm(order,[:A,:U,:A,:U,:A,:A]),
                tensor(fock_action(),fock_action()),perm([2,1],[:A,:A]))
        else
            throw(ArgumentError("unsupported Morse slice"))
        end
        result=compose(result,tensor(ident(fill(:A,p-1)...),localmap,
            ident(fill(:A,length(current)-p-k+1)...)))
        current=vcat(current[1:p-1],upper,current[p+k:end])
    end
    H.assert_valid(result)
end

function morse_local_certificates!(B,registry)
    haskey(registry.rules,:bead_turn_involution) || B.turn_involution_certificate(registry)
    proofs=H.ProofCertificate[]
    for (name,(left,right)) in sort!(collect(B.structural_programs());by=first)
        startswith(name,"slice-cup-cap-cancellation-") || continue
        lhs=morse_bead_diagram(B,left); rhs=morse_bead_diagram(B,right)
        b=H.ProofBuilder(Symbol("closure_morse_",name),lhs,rhs)
        found=false
        for id in (:frobenius_copairing_left,:frobenius_copairing_right)
            if !isempty(H.find_matches(registry.rules[id].lhs,b.current))
                apply_first!(b,registry,id); found=true; break
            end
        end
        found || error("Morse snake convention mismatch: $name")
        p=checked_proof(b,registry); register_checked_derived!(registry,p); push!(proofs,p)
    end
    proofs
end

# Historical KA4 argument, retained with its saved evidence. WP2's
# morse_program_certificate below supplies the single-program kernel bridge.
const MORSE_INDUCTION = [
    "Scope: finite oriented Morse programs with real crossings of either sign, virtual crossings, either handed cap/cup, and identity strips; closed source and target; bijective_antipode, involutory_U, nakayama_trivial. This is no presentation theorem for manifold moves.",
    "Generator interpretation of the pre-sliding scalar: morse_bead_diagram puts the actual W7 W or W^-1 generator at a real crossing, acts on the two ordered Fock wires, and uses the specified Frobenius cups/caps. The replayed Hreg Fock-frame pairing, cup and right-action identities identify ev_C, coev_C and the corrected right action R_{S_H(h)} with precisely these generators. The symmetry coefficient certificate swaps the multiplicity inputs while preserving the base-A output product. Thus this is the existing Fock-character interpretation before accumulating component words, not a new scalar functional. It does not call the open-only B.bead_value on a closed program.",
    "Source induction: after each slice, active positions are precisely the unglued oriented strand ends. A cup creates an interval, a cap joins two ends, a crossing subdivides the two strands by ordered W-factor occurrences and exchanges their upper positions, a virtual crossing only exchanges positions. On empty final boundary, every node has one predecessor and one successor, so there is a disjoint union of directed circles. The incidence verifier replays this prefix invariant against the given source program.",
    "Path contraction induction: replace each maximal directed path between bead occurrences by an edge, retaining every removed extremum in its witness. Concatenation preserves orientation and cyclic bead order. A component with no bead is retained as an empty circle. Coverage and successor checks prove that no source node or component was omitted or duplicated.",
    "Algebraic induction on a circle: cut just after a minimum, and sweep in its orientation. Represent coupons on a down-going segment in the up-going frame using the cap/cup mate. The anti-product law reverses products when the frame reverses, while the directed bead order is retained. Opposite extremum pairs cancel by the corresponding snake. In this minimal scope S_H^2=id, so repeated changes of frame leave S_H exactly on the originally downward physical W legs. Moving coupons and then deleting a pair decreases the number of remaining extrema by two; after finitely many steps only a closing cup and cap remain. The number of coupons swept decreases between such deletions. No extremum-pair cancellation deletes a whole bead-free circle.",
    "The surviving closure is closure_frobenius_trace of the reverse directed component product. smash_action_product accounts for word composition, trace_cyclicity changes the chosen cut, and fock_trace_unit gives dim(U) for each bead-free circle. Hence the normal form is exactly the initial endpoint of closed_physical_graph_certificate on the returned port graph, with no dimension division or unstated G factor (closure_G_identity).",
    "Apply the eight replayed signed/typed physical-port certificates in their tensor contexts and preserve the edge permutation. The replayed closed_physical_graph_certificate gives the MST endpoint. A generic height and subdivision make every finite closed o-tangle diagram such a Morse program; this elementary diagram decomposition and the unbounded induction above are meta-arguments, not kernel theorems or consequences of the finite enumeration.",
    "Machine boundary: the kernel replays the local algebraic equalities and each requested port-graph equality. The combinatorial verifier checks each supplied program and path-contraction witness. Exhaustive enumeration checks only the recorded finite size. There is no single kernel replay from an arbitrary whole Morse diagram to its normal form; composition of the local substitutions in arbitrary contexts is the stated proved/agent induction."
]

"""Return the verified combinatorial reduction and replayed graph theorem.
The whole-program algebraic bridge is MORSE_INDUCTION, explicitly a
meta-argument. Do not expose the graph certificate as a replay of that bridge.
"""
function morse_closure_certificate(B,registry,program::H.RTProgram)
    graph=morse_port_graph(program)
    check=check_morse_port_graph(program,graph)
    check.valid || error("Morse normal form: $(check.reason)")
    all(id->haskey(registry.rules,id),(:closure_Hreg_Fock_frame_right_action,
        :relative_diagonal_action_descent)) || relative_duality_certificates!(B,registry)
    localproofs=morse_local_certificates!(B,registry)
    for id in (:closure_antipode_cap_mate,:closure_antipode_cup_mate,
               :bead_turn_involution,:relative_antipode_antiproduct_coordinates,
               :closure_Hreg_triangle_left,:closure_Hreg_triangle_right,
               :closure_Hreg_evaluation_mate,:closure_Hreg_Fock_frame_pairing,
               :closure_Hreg_Fock_frame_cup,:closure_Hreg_Fock_frame_right_action,
               :relative_diagonal_action_descent,:closure_frobenius_trace)
        haskey(registry.rules,id) || throw(ArgumentError("missing local certificate $id"))
        # Public derived-rule registration has already replayed this proof.
        # Check its transitive leaves and scope at each program boundary.
        rule=registry.rules[id]
        rule.kind===:derived || throw(ArgumentError("local rule $id is not derived"))
        Set(rule.required_assumptions) ⊆ Set(B.MINIMAL) ||
            throw(ArgumentError("local rule $id exceeds the minimal scope"))
        foundation=H.certificate_foundation(rule.certificate,registry)
        any(j->registry.rules[j].kind===:unproved,foundation) &&
            throw(ArgumentError("local rule $id depends on asserted debt"))
    end
    closed=closed_physical_graph_certificate(B,registry,graph.signs,graph.wiring,
        graph.lowers;empty_loops=graph.empty_loops)
    (graph=graph,combinatorial_check=check,local_snakes=localproofs,
        port_graph=closed,whole_program_bridge=:proved_agent_meta_induction)
end

"""Replay the scalar circle with either legal cup/cap handedness.

The two rewrites are the reverse ordinary A snake followed by the Frobenius
snake. The search selects the occurrence by its checked scalar endpoint;
it never treats graph isomorphism alone as an algebraic rewrite.
"""
function morse_empty_circle_certificate(B,registry;cup_turn::Symbol=:left)
    cup_turn in (:left,:right) || throw(ArgumentError("cup handedness"))
    cap_turn=cup_turn===:left ? :right : :left
    program=H.RTProgram(Symbol[],[B.step(:cup,1,();turn=cup_turn),
        B.step(:cap,1,();turn=cap_turn)])
    b=H.ProofBuilder(Symbol(:closure_morse_empty_circle_,cup_turn),
        morse_bead_diagram(B,program),dimension_loop())
    snake=registry.rules[:snake_UA_A]
    for snake_match in H.find_matches(snake.rhs,b.current)
        middle=H.rewrite_diagram(b.current,snake.rhs,snake.lhs,snake_match)
        for id in (:frobenius_copairing_left,:frobenius_copairing_right)
            rule=registry.rules[id]
            for match in H.find_matches(rule.lhs,middle)
                H.diagram_isomorphic(H.rewrite_diagram(middle,rule.lhs,rule.rhs,match),
                    b.expected_final) || continue
                H.apply_rule!(b,registry,:snake_UA_A,:reverse,snake_match)
                H.apply_rule!(b,registry,id,:forward,match)
                return checked_proof(b,registry)
            end
        end
    end
    error("empty Morse circle has no snake-to-dimension rewrite")
end

"""Conservative abbreviations for proof search on the self-dual Fock wire.
Their equations are expanded before using the existing mate/involution proofs.
Neither abbreviation asserts an equation between old operators.
"""
function morse_definitions!(B,registry)
    # Register lazily: unused search abbreviations must not change the
    # serialized operator catalogs of the historical KA3/KA4 diagrams.
    for (name,inputs,outputs) in ((:Closure_Fock,[:A,:U,:A],[:A]),
                                  (:Closure_Transpose,[:A,:U],[:A,:U]))
        H.has_operator(REGISTRY,name) || H.register!(REGISTRY,H.OperatorSpec(name,length(inputs),length(outputs);
            input_objects=inputs,output_objects=outputs,leg_order_policy=:explicit_ports))
    end
    for (id,op,body) in ((:closure_morse_action_definition,:Closure_Fock,fock_action()),
                        (:closure_morse_transpose_definition,:Closure_Transpose,B.R.antipode_H()))
        haskey(registry.rules,id) || H.register_declared_equation!(registry,id,gen(op),body;role=:definition)
    end
    registry
end

function morse_rewrite_rules!(B,registry)
    morse_definitions!(B,registry)
    all(id->haskey(registry.rules,id),(:closure_morse_cap_mate,:closure_morse_cup_mate,
        :closure_morse_transpose_involution,:closure_morse_copairing_symmetric)) && return
    haskey(registry.rules,:bead_turn_involution) || B.turn_involution_certificate(registry)
    act=gen(:Closure_Fock); tr=gen(:Closure_Transpose); cap=gen(:Frobenius_B); cup=frobenius_cup()
    equations=[
        (:closure_morse_cap_mate,:closure_antipode_cap_mate,
            compose(tensor(act,ident(:A)),cap),
            compose(tensor(tr,ident(:A,:A)),perm([3,1,2,4],[:A,:U,:A,:A]),tensor(ident(:A),act),cap)),
        (:closure_morse_cup_mate,:closure_antipode_cup_mate,
            compose(tensor(ident(:A,:U),cup),perm([3,1,2,4],[:A,:U,:A,:A]),tensor(ident(:A),act)),
            compose(tensor(tr,cup),tensor(act,ident(:A)))),
        (:closure_morse_transpose_involution,:bead_turn_involution,compose(tr,tr),ident(:A,:U))]
    for (id,old,lhs,rhs) in equations
        l=H.ProofBuilder(id,lhs,rhs;assumptions=B.MINIMAL)
        red=H.ProofBuilder(Symbol(id,:_expanded),rhs,rhs;assumptions=B.MINIMAL)
        for b in (l,red), def in (:closure_morse_action_definition,:closure_morse_transpose_definition)
            B.apply_all!(b,registry,def)
        end
        apply_target!(l,registry,old,:forward,red.current)
        append_path!(l,red,registry;reverse=true)
        register_checked_derived!(registry,checked_proof(l,registry))
    end
    # Symmetry of the inverse pairing follows from symmetry of B and its two
    # inverse identities; it is not an extra self-duality primitive.
    lhs=cup; rhs=compose(cup,perm([2,1],[:A,:A]))
    b=H.ProofBuilder(:closure_morse_copairing_symmetric,lhs,rhs;assumptions=B.MINIMAL)
    for snakeid in (:frobenius_copairing_left,:frobenius_copairing_right)
        snake=registry.rules[snakeid]
        for m in H.find_matches(snake.rhs,lhs)
            trial=deepcopy(b); H.apply_rule!(trial,registry,snakeid,:reverse,m)
            apply_first!(trial,registry,:closure_frobenius_symmetric)
            for finalid in (:frobenius_copairing_left,:frobenius_copairing_right)
                rule=registry.rules[finalid]
                for fm in H.find_matches(rule.lhs,trial.current)
                    H.diagram_isomorphic(H.rewrite_diagram(trial.current,rule.lhs,rule.rhs,fm),rhs) || continue
                    H.apply_rule!(trial,registry,finalid,:forward,fm)
                    register_checked_derived!(registry,checked_proof(trial,registry))
                    return
                end
            end
        end
    end
    error("inverse Frobenius pairing symmetry did not replay")
end

"""The literal Morse diagram with independent A,U inputs for each W factor.
All coefficients are retained at the input, in canonical W1,W2 order. The
source graph is otherwise exactly morse_bead_diagram, including every extremum.
"""
function morse_free_diagram(B,program)
    isempty(program.source) || throw(ArgumentError("closed source required"))
    n=2count(s->s.kind===:crossing,program.steps)
    unused=n; current=Symbol[]; result=ident(repeat([:A,:U],n)...)
    for s in program.steps
        lo,hi=H._rt_signature(s); p=s.position; k=length(lo)
        1<=p<=length(current)-k+1 && current[p:p+k-1]==lo || throw(ArgumentError("Morse boundary"))
        if s.kind===:crossing
            legs=physical_vertex_data(B;lower=Tuple(lo),sign=s.sign).lower_position_to_W_factor
            # Move the next two coefficient pairs past the remaining inputs
            # and past the unaffected strands to the local action block.
            order=vcat(collect(5:2unused),collect(2unused+1:2unused+p-1),
                [2legs[1]-1,2legs[1],2unused+p,2legs[2]-1,2legs[2],2unused+p+1],
                collect(2unused+p+2:2unused+length(current)))
            objects=vcat(repeat([:A,:U],unused),fill(:A,length(current)))
            localmap=compose(tensor(fock_action(),fock_action()),perm([2,1],[:A,:A]))
            result=compose(result,perm(order,objects),tensor(ident(vcat(repeat([:A,:U],unused-2),fill(:A,p-1))...),localmap,ident(fill(:A,length(current)-p-1)...)))
            unused-=2
        else
            localmap=s.kind===:cup ? (s.turn===:right ? frobenius_cup() : compose(frobenius_cup(),perm([2,1],[:A,:A]))) :
                s.kind===:cap ? (s.turn===:right ? gen(:Frobenius_B) : compose(perm([2,1],[:A,:A]),gen(:Frobenius_B))) :
                s.kind===:virtual_crossing ? perm([2,1],[:A,:A]) : ident(fill(:A,k)...)
            result=compose(result,tensor(ident(vcat(repeat([:A,:U],unused),fill(:A,p-1))...),localmap,ident(fill(:A,length(current)-p-k+1)...)))
        end
        current=vcat(current[1:p-1],hi,current[p+k:end])
    end
    isempty(current) && unused==0 || throw(ArgumentError("closed target required"))
    result
end

# The following selector chooses occurrences only. All mutations go through
# apply_rule!, and every resulting certificate is replayed by the same kernel.
function morse_apply_at!(b,registry,id,operator,vertex;direction=:forward)
    rule=registry.rules[id]; pattern=direction===:forward ? rule.lhs : rule.rhs
    pattern_vertex=only(v.id for v in values(pattern.vertices) if v.operator===operator)
    matches=filter(m->m.vertex_map[pattern_vertex]==vertex,H.find_matches(pattern,b.current))
    isempty(matches) && error("$id has no occurrence at $operator $vertex")
    old=setdiff(Set(v.id for v in values(b.current.vertices) if v.operator===operator),Set(values(first(matches).vertex_map)))
    H.apply_rule!(b,registry,id,direction,first(matches))
    fresh=[v.id for v in values(b.current.vertices) if v.operator===operator && !(v.id in old)]
    length(fresh)==1 ? only(fresh) : nothing
end

function morse_insert_snake!(b,registry,edge)
    rule=registry.rules[:snake_UA_A]; pe=only(keys(rule.rhs.edges))
    match=only(filter(m->m.edge_map[pe]==edge,H.find_matches(rule.rhs,b.current)))
    H.apply_rule!(b,registry,:snake_UA_A,:reverse,match)
end

function morse_branch(d,cap,side)
    edge=d.edges[H.local_leg_order(d,cap).inputs[side].edge]; actions=Symbol[]
    while edge.from.kind===H.VertexOwner && d.vertices[edge.from.id].operator===:Closure_Fock
        a=edge.from.id; push!(actions,a)
        edge=d.edges[H.local_leg_order(d,a).inputs[3].edge]
    end
    edge.from.kind===H.VertexOwner && d.vertices[edge.from.id].operator===:Omega_A ||
        error("Morse action branch must terminate at a cup")
    cup=edge.from.id
    port=findfirst(ref->ref.edge==edge.id,H.local_leg_order(d,cup).outputs)
    (actions=actions,cup=cup,port=port)
end

function morse_action_label(d,action)
    edge=d.edges[H.local_leg_order(d,action).inputs[1].edge]; parity=false
    while edge.from.kind===H.VertexOwner && d.vertices[edge.from.id].operator===:Closure_Transpose
        parity=!parity
        edge=d.edges[H.local_leg_order(d,edge.from.id).inputs[1].edge]
    end
    edge.from.kind===H.BoundaryOwner || error("free Morse coefficient lost its boundary label")
    index=findfirst(==(edge.id),first(H.diagram_boundary_edges(d)))
    (index,parity)
end

function morse_push_cap_branch!(B,b,registry,cap,side)
    side==2 && (cap=morse_apply_at!(b,registry,:closure_frobenius_symmetric,:Frobenius_B,cap))
    while !isempty(morse_branch(b.current,cap,1).actions)
        cap=morse_apply_at!(b,registry,:closure_morse_cap_mate,:Frobenius_B,cap)
        B.apply_all!(b,registry,:closure_morse_transpose_involution)
    end
    cap
end

"""Normalize a closed self-dual wire diagram with freely labelled coupons.

First remove cup/cap pairs between distinct minima, sliding every intervening
action by the proved cap mate. On each remaining circle choose the orientation
in which its lowest-numbered free coefficient is not transposed. A duality
snake then removes the last Frobenius pair, and snakes at all action/action
edges expose the cyclic coefficient contraction. Thus no chosen trace cut
survives. This is proof discovery, not an extra equality checker.
"""
function morse_normalize!(B,b,registry)
    for id in (:closure_morse_action_definition,:closure_morse_transpose_definition)
        B.apply_all!(b,registry,id;direction=:reverse)
    end
    while true
        caps=[v.id for v in values(b.current.vertices) if v.operator===:Frobenius_B]
        candidate=findfirst(c->morse_branch(b.current,c,1).cup!=morse_branch(b.current,c,2).cup,caps)
        isnothing(candidate) && break
        cap=morse_push_cap_branch!(B,b,registry,caps[candidate],1)
        branch=morse_branch(b.current,cap,1)
        branch.port==2 || morse_apply_at!(b,registry,:closure_morse_copairing_symmetric,:Omega_A,branch.cup)
        morse_apply_at!(b,registry,:frobenius_copairing_right,:Frobenius_B,cap)
    end
    while true
        caps=[v.id for v in values(b.current.vertices) if v.operator===:Frobenius_B]
        isempty(caps) && break
        cap=first(caps)
        branches=[morse_branch(b.current,cap,j) for j in 1:2]
        actions=vcat(branches[1].actions,branches[2].actions)
        if isempty(actions)
            # Both scalar handedness cases have already been proved by two
            # snakes. Select their occurrence, retaining the whole circle.
            applied=false
            for turn in (:left,:right)
                turn===:right && (cap=morse_apply_at!(b,registry,:closure_frobenius_symmetric,:Frobenius_B,cap))
                id=Symbol(:closure_morse_empty_circle_,turn)
                haskey(registry.rules,id) || register_checked_derived!(registry,morse_empty_circle_certificate(B,registry;cup_turn=turn))
                rule=registry.rules[id]
                pv=only(v.id for v in values(rule.lhs.vertices) if v.operator===:Frobenius_B)
                matches=filter(m->m.vertex_map[pv]==cap,H.find_matches(rule.lhs,b.current))
                isempty(matches) && continue
                H.apply_rule!(b,registry,id,:forward,first(matches)); applied=true; break
            end
            applied || error("unreduced empty Frobenius circle")
            continue
        end
        cap=morse_push_cap_branch!(B,b,registry,cap,1)
        branch=morse_branch(b.current,cap,2)
        labels=[morse_action_label(b.current,a) for a in branch.actions]
        anchor=argmin(first.(labels))
        if labels[anchor][2]
            # Reverse the entire circle, rather than silently exchanging its
            # ordered A/U inputs. Every action receives its explicit transpose.
            cap=morse_push_cap_branch!(B,b,registry,cap,2)
        end
        blank=morse_branch(b.current,cap,1)
        blank.port==2 || morse_apply_at!(b,registry,:closure_morse_copairing_symmetric,:Omega_A,blank.cup)
        acted_edge=H.local_leg_order(b.current,cap).inputs[2].edge
        morse_insert_snake!(b,registry,acted_edge)
        morse_apply_at!(b,registry,:frobenius_copairing_right,:Frobenius_B,cap)
    end
    while true
        edge=findfirst(e->e.object===:A && e.from.kind===H.VertexOwner && e.to.kind===H.VertexOwner &&
            b.current.vertices[e.from.id].operator===:Closure_Fock &&
            b.current.vertices[e.to.id].operator===:Closure_Fock,collect(values(b.current.edges)))
        isnothing(edge) && break
        morse_insert_snake!(b,registry,collect(values(b.current.edges))[edge].id)
    end
    b
end

function morse_transport_certificate(B,registry,program)
    morse_rewrite_rules!(B,registry)
    graph=morse_port_graph(program)
    check_morse_port_graph(program,graph).valid || error("invalid Morse graph")
    data=[physical_vertex_data(B;lower,sign) for (sign,lower) in zip(graph.signs,graph.lowers)]
    down=reduce(vcat,[collect(d.down) for d in data];init=Bool[])
    turns=isempty(down) ? ident() : tensor([x ? B.R.antipode_H() : ident(:A,:U) for x in down]...)
    lhs=morse_free_diagram(B,program)
    rhs=tensor(compose(turns,component_traces(graph.wiring;frobenius=true)),[dimension_loop() for _ in 1:graph.empty_loops]...)
    id=Symbol(:closure_morse_transport_,H.diagram_equivalence_hash(lhs)[1:16],:_,H.diagram_equivalence_hash(rhs)[1:16])
    haskey(registry.rules,id) && return registry.rules[id].certificate
    l=H.ProofBuilder(id,lhs,rhs;assumptions=B.MINIMAL)
    red=H.ProofBuilder(Symbol(id,:_target),rhs,rhs;assumptions=B.MINIMAL)
    # Product expansion is algebraic, not a graph-order convention.
    B.apply_all!(red,registry,:smash_action_product)
    morse_normalize!(B,l,registry); morse_normalize!(B,red,registry)
    join_reductions(l,red,registry)
    proof=H.certificate(l)
    H.register_derived_rule!(registry,proof.theorem,proof.initial,proof.expected_final,proof)
    proof
end

"""tr_F(rho(h)) = tr_F(rho(S_H(h))). Reversing a circle transports
every coupon, rather than exchanging its A/U coefficient assignments.
The ordered multi-coupon version follows from the same normalization and
is replayed, with independent inputs, in each morse_transport_certificate.
"""
function morse_trace_transpose_certificate(B,registry)
    id=:closure_morse_trace_transpose
    haskey(registry.rules,id) && return registry.rules[id].certificate
    morse_rewrite_rules!(B,registry)
    lhs=frobenius_trace(); rhs=compose(B.R.antipode_H(),frobenius_trace())
    l=H.ProofBuilder(id,lhs,rhs;assumptions=B.MINIMAL)
    red=H.ProofBuilder(Symbol(id,:_target),rhs,rhs;assumptions=B.MINIMAL)
    morse_normalize!(B,l,registry); morse_normalize!(B,red,registry)
    join_reductions(l,red,registry)
    p=H.certificate(l)
    H.register_derived_rule!(registry,id,p.initial,p.expected_final,p)
    p
end

"""One replay from the literal closed Morse scalar to its MST contraction.
The free-input transport lemma is replayed before registration. No graph
correspondence, numerical model or prose induction is admitted as a rule.
The registry must contain the Frobenius extension and smash_action_product;
the generator entrypoint prepares both before calling this constructor.
"""
function morse_program_certificate(B,registry,program)
    transport=morse_transport_certificate(B,registry,program)
    graph=morse_port_graph(program)
    closed=closed_physical_graph_certificate(B,registry,graph.signs,graph.wiring,graph.lowers;empty_loops=graph.empty_loops)
    raw=isempty(graph.signs) ? ident() : tensor([s===:negative ? B.A3.W_inverse_candidate() : B.A3.W() for s in graph.signs]...)
    normal=compose(raw,transport.expected_final)
    b=H.ProofBuilder(Symbol(:closure_morse_program_,H.diagram_equivalence_hash(morse_bead_diagram(B,program))[1:16]),
        morse_bead_diagram(B,program),closed.proof.expected_final;assumptions=B.MINIMAL)
    B.apply_all!(b,registry,:bead_pack_unpack)
    apply_target!(b,registry,transport.theorem,:forward,normal)
    bridge=H.ProofBuilder(:closure_morse_graph_source,closed.proof.initial,normal;assumptions=B.MINIMAL)
    if !haskey(registry.rules,:closure_morse_unit_circle)
        unitcircle=compose(tensor(gen(:Eta_A),gen(:Eta)),frobenius_trace())
        ub=H.ProofBuilder(:closure_morse_unit_circle,unitcircle,dimension_loop())
        apply_first!(ub,registry,:closure_frobenius_trace)
        apply_first!(ub,registry,:fock_trace_unit)
        register_checked_derived!(registry,checked_proof(ub,registry))
    end
    B.apply_all!(bridge,registry,:closure_morse_unit_circle)
    for id in (:bead_vertex_positive,:bead_vertex_negative,:bead_turn,:bead_antipode_coordinates,:bead_pack_unpack)
        B.apply_all!(bridge,registry,id)
    end
    checked_proof(bridge,registry)
    append_path!(b,bridge,registry;reverse=true)
    replay=H.replay_certificate(closed.proof,registry)
    replay.valid || error("port graph certificate failed replay")
    for (i,s) in enumerate(closed.proof.steps)
        apply_target!(b,registry,s.rule_id,s.direction,replay.states[i+1])
    end
    proof=checked_proof(b,registry)
    (proof=proof,transport=transport,graph=graph,port_graph=closed)
end

end # module
