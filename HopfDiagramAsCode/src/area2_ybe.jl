"""Canonical R in the indicated pair of three normal-ordered double factors."""
function double_R_placement(first::Int, second::Int)
    (first, second) in ((1, 2), (1, 3), (2, 3)) ||
        throw(ArgumentError("R placement must be 12, 13, or 23"))
    r = area2_algebra_registry()
    unit_a = _area2_gen(r, :Eta_A)
    unit_u = _area2_gen(r, :Eta)
    cup = _area2_gen(r, :Coev_UA)
    if (first, second) == (1, 2)
        return tensor_diagrams(unit_a, cup, unit_u, unit_a, unit_u;
            id=:double_R12)
    elseif (first, second) == (2, 3)
        return tensor_diagrams(unit_a, unit_u, unit_a, cup, unit_u;
            id=:double_R23)
    end
    unsorted = tensor_diagrams(unit_a, cup, unit_a, unit_u, unit_u)
    return compose_diagrams(unsorted,
        _area2_perm([1, 2, 4, 5, 3, 6], [:A, :U, :A, :A, :U, :U]);
        id=:double_R13)
end

"""Pointwise product in `D(U)^{⊗3}` using Kassel's normal `A,U` order."""
function double_normal_triple_product()
    permutation = _area2_perm([1, 2, 7, 8, 3, 4, 9, 10, 5, 6, 11, 12],
        [:A, :U, :A, :U, :A, :U, :A, :U, :A, :U, :A, :U])
    multiplication = tensor_diagrams(
        double_normal_product(), double_normal_product(),
        double_normal_product())
    return compose_diagrams(permutation, multiplication;
        id=:double_normal_triple_product)
end

function double_R_triple_product(placements::NTuple{3,Tuple{Int,Int}})
    r1, r2, r3 = (double_R_placement(pair...) for pair in placements)
    product = double_normal_triple_product()
    first_two = compose_diagrams(tensor_diagrams(r1, r2), product)
    return compose_diagrams(tensor_diagrams(first_two, r3), product;
        id=:double_R_triple_product)
end

"""Typed Yang--Baxter endpoints, before any simplifying rewrite."""
function double_ybe_equation()
    lhs = double_R_triple_product(((1, 2), (1, 3), (2, 3)))
    rhs = double_R_triple_product(((2, 3), (1, 3), (1, 2)))
    return DiagramEquation(:double_YBE, document(lhs), document(rhs);
        category=:drinfeld_double, formula="",
        source="R12 R13 R23 = R23 R13 R12, via Kassel IX.4")
end

"""Plug the canonical U,A cup into the proven U-generator QT equality."""
function double_ybe_quasitriangular_context(side::Symbol)
    side in (:lhs, :rhs) || throw(ArgumentError("QT side must be :lhs or :rhs"))
    equation = double_quasitriangular_equation(:U)
    quasi = side === :lhs ? equation.lhs.diagram : equation.rhs.diagram
    return _double_ybe_wrap_quasi(quasi; id=Symbol(:double_ybe_quasi_, side))
end

function _double_ybe_wrap_quasi(quasi::TensorDiagram;
                                id::Symbol=:double_ybe_quasi_state)
    r = area2_algebra_registry()
    with_cup = compose_diagrams(_area2_gen(r, :Coev_UA),
        tensor_diagrams(quasi, identity_diagram([:A])))
    with_third_unit = compose_diagrams(with_cup,
        tensor_diagrams(identity_diagram([:A, :U, :A, :U, :A]),
            _area2_gen(r, :Eta));
        id=id)
    return with_third_unit
end

function _double_reduce_units(registry::ProofRuleRegistry, name::Symbol,
                              initial::TensorDiagram)
    builder = ProofBuilder(name, initial, initial;
        assumptions=[:bijective_antipode])
    for _ in 1:60
        selected = nothing
        for id in (:cross_unit_U, :cross_unit_A,
                   :left_unit, :right_unit,
                   :left_unit_A, :right_unit_A)
            if !isempty(find_matches(registry.rules[id].lhs, builder.current))
                selected = id
                break
            end
        end
        selected === nothing && break
        _area2_apply_first!(builder, registry, selected)
    end
    builder.expected_final = clone_diagram(builder.current)
    proof = certificate(builder)
    replay_certificate(proof, registry).valid || error(
        "$(name) reduction failed to replay")
    return proof
end

"""Remove only structural units from each explicit YBE word."""
function double_ybe_unit_reductions(; registry=nothing)
    if registry === nothing
        registry, _ = area2_cross_unit_certificates()
    end
    equation = double_ybe_equation()
    proofs = OrderedDict{Symbol,ProofCertificate}()
    proofs[:ybe_lhs_units] = _double_reduce_units(registry,
        :ybe_lhs_units, equation.lhs.diagram)
    proofs[:ybe_rhs_units] = _double_reduce_units(registry,
        :ybe_rhs_units, equation.rhs.diagram)
    return registry, proofs
end

function double_ybe_context_reductions(; registry=nothing)
    if registry === nothing
        registry, _ = area2_cross_unit_certificates()
    end
    proofs = OrderedDict{Symbol,ProofCertificate}()
    for side in (:lhs, :rhs)
        name = Symbol(:ybe_quasi_context_, side, :_units)
        proofs[side] = _double_reduce_units(registry, name,
            double_ybe_quasitriangular_context(side))
    end
    return registry, proofs
end

"""Match each normal threefold R product to its coproduct R context."""
function double_ybe_coproduct_bridges(; registry=nothing,
                                     raw_units=nothing, context_units=nothing)
    if registry === nothing || raw_units === nothing || context_units === nothing
        registry, raw_units = double_ybe_unit_reductions()
        _, context_units = double_ybe_context_reductions(registry=registry)
    end
    proofs = OrderedDict{Symbol,ProofCertificate}()
    for side in (:lhs, :rhs)
        initial = raw_units[Symbol(:ybe_, side, :_units)].expected_final
        final = context_units[side].expected_final
        builder = ProofBuilder(Symbol(:ybe_, side, :_coproduct_bridge),
            initial, final; assumptions=[:bijective_antipode])
        apply_rule_to_target!(builder, registry, :dual_delta_product,
                              :reverse, final)
        proof = certificate(builder)
        replay_certificate(proof, registry).valid || error(
            "$(side) YBE coproduct bridge failed to replay")
        proofs[side] = proof
    end
    return registry, proofs
end

function _double_apply_to_target!(builder::ProofBuilder,
                                  registry::ProofRuleRegistry,
                                  rule_id::Symbol, direction::Symbol,
                                  target::TensorDiagram)
    lhs, rhs = _rule_sides(registry.rules[rule_id], direction)
    target_hash = diagram_equivalence_hash(target)
    for location in find_matches(lhs, builder.current)
        next = rewrite_diagram(builder.current, lhs, rhs, location)
        diagram_equivalence_hash(next) == target_hash || continue
        return apply_rule!(builder, registry, rule_id, direction, location)
    end
    error("no $(rule_id)/$(direction) rewrite reaches the requested YBE state")
end

function _double_follow_proof!(builder::ProofBuilder,
                               registry::ProofRuleRegistry,
                               proof::ProofCertificate;
                               reverse::Bool=false, fast::Bool=false)
    states = replay_certificate(proof, registry).states
    if fast
        reverse && throw(ArgumentError("fast replay supports only forward proofs"))
        for step in proof.steps
            apply_rule!(builder, registry, step.rule_id,
                        step.direction, step.location)
        end
        return builder
    end
    if reverse
        diagram_isomorphic(builder.current, last(states)) || error(
            "reverse proof $(proof.theorem) starts at the wrong state")
        for index in length(proof.steps):-1:1
            step = proof.steps[index]
            direction = step.direction === :forward ? :reverse : :forward
            _double_apply_to_target!(builder, registry, step.rule_id,
                                     direction, states[index])
        end
    else
        diagram_isomorphic(builder.current, first(states)) || error(
            "proof $(proof.theorem) starts at the wrong state")
        for (index, step) in enumerate(proof.steps)
            _double_apply_to_target!(builder, registry, step.rule_id,
                                     step.direction, states[index + 1])
        end
    end
    return builder
end

"""Replay YBE using the U-generator QT certificate and coproduct R identity."""
function double_ybe_certificate(; progress::Bool=false)
    progress && (println("YBE build: begin"); flush(stdout))
    registry, raw_units = double_ybe_unit_reductions()
    progress && (println("YBE build: raw units"); flush(stdout))
    _, context_units = double_ybe_context_reductions(registry=registry)
    progress && (println("YBE build: context units"); flush(stdout))
    _, bridges = double_ybe_coproduct_bridges(
        registry=registry, raw_units=raw_units, context_units=context_units)
    progress && (println("YBE build: bridges"); flush(stdout))
    _, qt_units = area2_quasitriangular_unit_reductions(registry=registry)
    progress && (println("YBE build: QT units"); flush(stdout))
    _, qt_proof = area2_quasitriangular_u_certificate(
        registry=registry, units=qt_units)
    progress && (println("YBE build: QT proof"); flush(stdout))

    builder = ProofBuilder(:double_YBE,
        raw_units[:ybe_rhs_units].initial,
        raw_units[:ybe_lhs_units].initial;
        assumptions=[:bijective_antipode])
    _double_follow_proof!(builder, registry, raw_units[:ybe_rhs_units];
                          fast=true)
    progress && (println("YBE replay: RHS units"); flush(stdout))
    _double_follow_proof!(builder, registry, bridges[:rhs]; fast=true)
    progress && (println("YBE replay: RHS coproduct bridge"); flush(stdout))
    _double_follow_proof!(builder, registry, context_units[:rhs]; reverse=true)
    progress && (println("YBE replay: RHS context restored"); flush(stdout))
    qt_states = replay_certificate(qt_proof, registry).states
    for (index, step) in enumerate(qt_proof.steps)
        target = _double_ybe_wrap_quasi(qt_states[index + 1])
        _double_apply_to_target!(builder, registry, step.rule_id,
                                 step.direction, target)
        progress && index % 5 == 0 &&
            (println("YBE replay: QT step $index"); flush(stdout))
    end
    _double_follow_proof!(builder, registry, context_units[:lhs])
    progress && (println("YBE replay: LHS context units"); flush(stdout))
    _double_follow_proof!(builder, registry, bridges[:lhs]; reverse=true)
    progress && (println("YBE replay: LHS coproduct bridge reversed"); flush(stdout))
    _double_follow_proof!(builder, registry, raw_units[:ybe_lhs_units]; reverse=true)
    progress && (println("YBE replay: LHS units reversed"); flush(stdout))
    proof = with_certificate_metadata(certificate(builder);
        creative_steps=[
            Dict("reason" => "reverse the canonical dual-basis coproduct identity to identify each threefold R product with a coproduct R context",
                 "rules" => ["dual_delta_product"]),
            Dict("reason" => "whisker and replay all 20 steps of the proved U-generator quasitriangularity certificate at the first leg of the canonical R cup",
                 "source_certificate" => "R_delta_U"),
        ])
    result = replay_certificate(proof, registry)
    result.valid || error("YBE proof failed: $(result.reason) $(result.message)")
    register_derived_rule!(registry, :double_YBE,
        proof.initial, proof.expected_final, proof)
    return registry, proof
end
