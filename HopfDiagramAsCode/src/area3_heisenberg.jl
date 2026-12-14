module Area3Heisenberg

import HopfDiagramAsCode
const H = HopfDiagramAsCode

"""The PJ260911 smash product uses the right coregular action on A=U*."""
function algebra_registry()
    registry = H.area2_algebra_registry()
    H.register!(registry, H.OperatorSpec(:Cross_H_UA, 2, 2;
        input_objects=[:U, :A], output_objects=[:A, :U],
        latex_label="\\chi_H", component_symbol="\\chi_H",
        leg_order_policy=:explicit_ports))
    return registry
end

gen(op::Symbol) = H.generator_diagram(op; registry=algebra_registry())
ident(objects::Symbol...) = H.identity_diagram(collect(objects))
perm(p, objects) = H.permutation_diagram(p; objects=objects)

"""u f = (u_(1) ▷ f) u_(2), u ▷ f=f_(1)<f_(2),u>."""
function cross_equation()
    lhs = gen(:Cross_H_UA)
    expanded = H.tensor_diagrams(gen(:Delta), gen(:Delta_A))
    # [u1,u2,f1,f2] -> [f2,u1,f1,u2].
    arranged = perm([4, 1, 3, 2], [:U, :U, :A, :A])
    contracted = H.tensor_diagrams(gen(:Eval_AU), ident(:A), ident(:U))
    rhs = H.compose_diagrams(expanded, arranged, contracted)
    return H.DiagramEquation(:heisenberg_cross, H.document(lhs), H.document(rhs);
        category=:heisenberg_definition, formula="",
        source="PJ260911 260922_mst-categorical-note.tex §2; Kas96 (2.2), ^kasnd-blk-0023")
end

"""Normal product (a,u)(b,v) in the vector-space order A,U."""
function normal_product()
    H.compose_diagrams(H.tensor_diagrams(ident(:A), gen(:Cross_H_UA), ident(:U)),
        H.tensor_diagrams(gen(:M_A), gen(:M)); id=:heisenberg_normal_product)
end

"""Σ (1♯e_i)⊗(f^i♯1), with the cup in U,A order."""
function W()
    H.tensor_diagrams(gen(:Eta_A), gen(:Coev_UA), gen(:Eta); id=:heisenberg_W)
end

function W_inverse_candidate()
    cup = H.compose_diagrams(gen(:Coev_UA),
        H.tensor_diagrams(gen(:S), ident(:A)))
    H.tensor_diagrams(gen(:Eta_A), cup, gen(:Eta); id=:heisenberg_W_inverse)
end

function unit()
    H.tensor_diagrams(gen(:Eta_A), gen(:Eta), gen(:Eta_A), gen(:Eta);
        id=:heisenberg_tensor_unit)
end

function pair_product(x::H.TensorDiagram, y::H.TensorDiagram)
    shuffle = perm([1, 2, 5, 6, 3, 4, 7, 8],
        [:A, :U, :A, :U, :A, :U, :A, :U])
    H.compose_diagrams(H.tensor_diagrams(x, y), shuffle,
        H.tensor_diagrams(normal_product(), normal_product()))
end

inverse_equation(; left::Bool) = H.DiagramEquation(
    left ? :W_inverse_left : :W_inverse_right,
    H.document(left ? pair_product(W_inverse_candidate(), W()) :
                      pair_product(W(), W_inverse_candidate())),
    H.document(unit()); category=:heisenberg, formula="",
    source="dual-basis coproduct and the two Hopf antipode equations")

function W_placement(i::Int, j::Int)
    (i, j) in ((1, 2), (1, 3), (2, 3)) ||
        throw(ArgumentError("W placement must be 12, 13, or 23"))
    a, u, cup = gen(:Eta_A), gen(:Eta), gen(:Coev_UA)
    if (i, j) == (1, 2)
        return H.tensor_diagrams(a, cup, u, a, u; id=:W12)
    elseif (i, j) == (2, 3)
        return H.tensor_diagrams(a, u, a, cup, u; id=:W23)
    end
    H.compose_diagrams(H.tensor_diagrams(a, cup, a, u, u),
        perm([1, 2, 4, 5, 3, 6], [:A, :U, :A, :A, :U, :U]); id=:W13)
end

function triple_product()
    shuffle = perm([1, 2, 7, 8, 3, 4, 9, 10, 5, 6, 11, 12],
        repeat([:A, :U], 6))
    H.compose_diagrams(shuffle,
        H.tensor_diagrams(normal_product(), normal_product(), normal_product());
        id=:heisenberg_triple_product)
end

function W_word(placements)
    result = W_placement(placements[1]...)
    for ij in placements[2:end]
        result = H.compose_diagrams(H.tensor_diagrams(result, W_placement(ij...)),
            triple_product())
    end
    result
end

function pentagon_equation()
    H.DiagramEquation(:heisenberg_pentagon,
        H.document(W_word([(1, 2), (1, 3), (2, 3)])),
        H.document(W_word([(2, 3), (1, 2)]));
        category=:heisenberg, formula="",
        source="Kas96 (1.2), §2 theorem, ^kasnd-blk-0023")
end

"""Independent coefficient formula for the defining cross map; diagnostics only."""
function cross_tensor(provider)
    d = H.basis_dimension(provider)
    T = eltype(H.structure_tensor(provider, :M).data)
    du = H.structure_tensor(provider, :Delta).data
    ma = H.structure_tensor(provider, :M).data
    result = zeros(T, d, d, d, d)
    # Δ_A(f)_{a,g}=M_U(a,g;f), and <g,u1>=δ(g,u1).
    for u in 1:d, f in 1:d, a in 1:d, v in 1:d, x in 1:d
        result[u, f, a, v] += du[u, x, v] * ma[a, x, f]
    end
    result
end

"""Check the cross equation against C2, H4, Q[S3] before registration."""
function registration_checks(; equation=cross_equation())
    providers = (H.cyclic_group_algebra_provider(2),
        H.sweedler_h4_provider(), H.symmetric_group_algebra_provider())
    [(provider=H.basis_id(p),
      holds=cross_tensor(p) == H._typed_numeric_value(equation.rhs.diagram, p))
     for p in providers]
end

function rule_registry()
    registry, reused = H.area2_universal_certificates()
    eq = cross_equation()
    checks = registration_checks(equation=eq)
    all(c -> c.holds, checks) || error("Heisenberg cross registration diagnostic failed")
    H._register_definition_equation!(registry, eq; assumptions=())
    return registry, reused, checks
end

function _apply_first!(builder, registry, id::Symbol; direction=:forward)
    rule = registry.rules[id]
    pattern = direction === :forward ? rule.lhs : rule.rhs
    matches = H.find_matches(pattern, builder.current)
    isempty(matches) && error("no $id/$direction occurrence")
    H.apply_rule!(builder, registry, id, direction, first(matches))
end

function _apply_to_target_first!(builder, registry, id::Symbol,
                                 direction::Symbol, target)
    rule = registry.rules[id]
    lhs, rhs = direction === :forward ? (rule.lhs, rule.rhs) :
                                        (rule.rhs, rule.lhs)
    for match in H.find_matches(lhs, builder.current)
        next = H.rewrite_diagram(builder.current, lhs, rhs, match)
        H.diagram_isomorphic(next, target) || continue
        return H.apply_rule!(builder, registry, id, direction, match)
    end
    error("no $id/$direction occurrence reaches requested target")
end

"""Derive the two cross/unit compatibilities from the defining cross diagram."""
function cross_unit_certificates!(registry)
    proofs = Dict{Symbol,H.ProofCertificate}()
    for side in (:U, :A)
        initial = side === :U ?
            H.compose_diagrams(H.tensor_diagrams(ident(:U), gen(:Eta_A)),
                gen(:Cross_H_UA)) :
            H.compose_diagrams(H.tensor_diagrams(gen(:Eta), ident(:A)),
                gen(:Cross_H_UA))
        final = side === :U ? H.tensor_diagrams(gen(:Eta_A), ident(:U)) :
                               H.tensor_diagrams(ident(:A), gen(:Eta))
        name = Symbol(:heisenberg_cross_unit_, side)
        builder = H.ProofBuilder(name, initial, final)
        _apply_first!(builder, registry, :heisenberg_cross)
        if side === :U
            _apply_first!(builder, registry, :delta_unit_A)
            _apply_first!(builder, registry, :pair_unit_A)
            _apply_first!(builder, registry, :left_counit)
        else
            _apply_first!(builder, registry, :delta_unit)
            _apply_first!(builder, registry, :pair_unit_U)
            _apply_first!(builder, registry, :right_counit_A)
        end
        proof = H.certificate(builder)
        replay = H.replay_certificate(proof, registry)
        replay.valid || error("$name: $(replay.reason) $(replay.message)")
        H.register_derived_rule!(registry, name, initial, final, proof)
        proofs[name] = proof
    end
    return proofs
end

function _remove_structural_units!(builder, registry)
    ids = (:heisenberg_cross_unit_U, :heisenberg_cross_unit_A,
           :left_unit, :right_unit, :left_unit_A, :right_unit_A)
    for _ in 1:80
        selected = findfirst(id -> !isempty(H.find_matches(registry.rules[id].lhs,
                                                           builder.current)), ids)
        selected === nothing && return builder
        _apply_first!(builder, registry, ids[selected])
    end
    error("structural unit reduction did not terminate in 80 steps")
end

function inverse_certificates!(registry, area2_proofs)
    haskey(registry.rules, :heisenberg_cross_unit_U) ||
        cross_unit_certificates!(registry)
    proofs = Dict{Symbol,H.ProofCertificate}()
    for left in (true, false)
        eq = inverse_equation(left=left)
        name = eq.name
        builder = H.ProofBuilder(name, eq.lhs.diagram, eq.rhs.diagram)
        _remove_structural_units!(builder, registry)
        source = area2_proofs[left ? :R_inverse_left : :R_inverse_right]
        states = H.replay_certificate(source, registry).states
        wrapped(state) = H.tensor_diagrams(gen(:Eta_A), state, gen(:Eta))
        H.diagram_isomorphic(builder.current, wrapped(first(states))) ||
            error("$name: unit reduction does not reach the Area2 dual-basis inverse pattern")
        for (index, step) in enumerate(source.steps)
            H.apply_rule_to_target!(builder, registry, step.rule_id,
                                    step.direction, wrapped(states[index + 1]))
        end
        proof = H.with_certificate_metadata(H.certificate(builder);
            creative_steps=[Dict("step" => length(builder.steps) - length(source.steps) + 1,
                "reason" => "reverse dual_delta_product to expose the antipode contraction")])
        replay = H.replay_certificate(proof, registry)
        replay.valid || error("$name: $(replay.reason) $(replay.message)")
        H.register_derived_rule!(registry, name, eq.lhs.diagram, eq.rhs.diagram, proof)
        proofs[name] = proof
    end
    return proofs
end

function pentagon_unit_reductions(registry)
    eq = pentagon_equation()
    results = Dict{Symbol,H.ProofCertificate}()
    for side in (:lhs, :rhs)
        initial = side === :lhs ? eq.lhs.diagram : eq.rhs.diagram
        builder = H.ProofBuilder(Symbol(:pentagon_, side, :_units), initial, initial)
        _remove_structural_units!(builder, registry)
        builder.expected_final = H.clone_diagram(builder.current)
        proof = H.certificate(builder)
        H.replay_certificate(proof, registry).valid || error("pentagon $side unit replay failed")
        results[side] = proof
    end
    results
end

function pentagon_reduced_certificate(registry, reduced)
    start = reduced[:rhs].expected_final
    goal = reduced[:lhs].expected_final
    builder = H.ProofBuilder(:pentagon_reduced, start, goal)
    for id in (:heisenberg_cross, :dual_product_delta,
               :dual_delta_product, :snake_UA_U)
        _apply_first!(builder, registry, id)
    end
    proof = H.certificate(builder)
    result = H.replay_certificate(proof, registry)
    result.valid || error("pentagon core: $(result.reason) $(result.message)")
    return proof
end

"""Replay W23 W12 -> W12 W13 W23; equality orientation is symmetric."""
function pentagon_certificate!(registry)
    haskey(registry.rules, :heisenberg_cross_unit_U) ||
        cross_unit_certificates!(registry)
    reduced = pentagon_unit_reductions(registry)
    core = pentagon_reduced_certificate(registry, reduced)
    eq = pentagon_equation()
    builder = H.ProofBuilder(:heisenberg_pentagon,
        eq.rhs.diagram, eq.lhs.diagram)
    rhs_proof = reduced[:rhs]
    for step in rhs_proof.steps
        H.apply_rule!(builder, registry, step.rule_id, step.direction, step.location)
    end
    for step in core.steps
        H.apply_rule!(builder, registry, step.rule_id, step.direction, step.location)
    end
    lhs_proof = reduced[:lhs]
    lhs_states = H.replay_certificate(lhs_proof, registry).states
    for index in length(lhs_proof.steps):-1:1
        step = lhs_proof.steps[index]
        direction = step.direction === :forward ? :reverse : :forward
        _apply_to_target_first!(builder, registry, step.rule_id,
                                direction, lhs_states[index])
    end
    proof = H.with_certificate_metadata(H.certificate(builder);
        orientation="W23 W12 to W12 W13 W23",
        creative_steps=[
            Dict("step" => length(rhs_proof.steps) + 1,
                 "reason" => "expand the one remaining Heisenberg cross"),
            Dict("steps" => [length(rhs_proof.steps) + 2,
                              length(rhs_proof.steps) + 3],
                 "reason" => "expand both dual-basis coproduct identities before the snake contraction")])
    replay = H.replay_certificate(proof, registry)
    replay.valid || error("pentagon: $(replay.reason) $(replay.message)")
    H.register_derived_rule!(registry, :heisenberg_pentagon,
                             eq.rhs.diagram, eq.lhs.diagram, proof)
    return proof, reduced
end

end # module
