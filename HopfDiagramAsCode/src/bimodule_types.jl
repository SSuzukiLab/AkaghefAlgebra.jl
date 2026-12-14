"""The two A-bimodule structures on a total algebra wire (Nis25, ^anonnde-blk-0300).

These types record definitions and a coequalizer, not bialgebroid axioms. In
particular a map is certified to land in the Takeuchi subspace only after the
projected black-action equation has a replayed symbolic certificate.
"""
abstract type BimoduleColour end
struct White <: BimoduleColour end
struct Black <: BimoduleColour end

struct TotalAlgebraWire
    base::Symbol
    total::Symbol
    source::Symbol
    target::Symbol
    multiply::Symbol
    operators::OperatorRegistry
    function TotalAlgebraWire(base::Symbol, total::Symbol, source::Symbol,
                              target::Symbol, multiply::Symbol,
                              operators::OperatorRegistry)
        for (op, inputs, outputs) in (
                (source, [base], [total]), (target, [base], [total]),
                (multiply, [total, total], [total]))
            spec = operator_spec(operators, op)
            (spec.input_objects, spec.output_objects) == (inputs, outputs) ||
                throw(ArgumentError("$(op) has the wrong total-algebra signature"))
        end
        new(base, total, source, target, multiply, operators)
    end
end

struct BimoduleAction{C<:BimoduleColour,S}
    operator::Symbol
    definition::Symbol
end

struct TypedBimodule{C<:BimoduleColour}
    wire::TotalAlgebraWire
    left::BimoduleAction{C,:left}
    right::BimoduleAction{C,:right}
end

_bimodule_gen(w::TotalAlgebraWire, op::Symbol) =
    generator_diagram(op; registry=w.operators)
_bimodule_id(object::Symbol) = identity_diagram([object])
_bimodule_tensor(ds...) = tensor_diagrams(ds...)
_bimodule_compose(ds...) = compose_diagrams(ds...)

function _action_body(w::TotalAlgebraWire, ::Type{White}, side::Symbol)
    s, t, m = (_bimodule_gen(w, op) for op in
               (w.source, w.target, w.multiply))
    if side === :left                 # (r,b) ↦ s(r)b
        return _bimodule_compose(_bimodule_tensor(s, _bimodule_id(w.total)), m)
    elseif side === :right            # (b,r) ↦ t(r)b
        return _bimodule_compose(
            _bimodule_tensor(_bimodule_id(w.total), t),
            permutation_diagram([2, 1]; objects=[w.total, w.total]), m)
    end
    throw(ArgumentError("unknown action side $(side)"))
end

function _action_body(w::TotalAlgebraWire, ::Type{Black}, side::Symbol)
    s, t, m = (_bimodule_gen(w, op) for op in
               (w.source, w.target, w.multiply))
    if side === :left                 # (r,b) ↦ b t(r)
        return _bimodule_compose(
            _bimodule_tensor(t, _bimodule_id(w.total)),
            permutation_diagram([2, 1]; objects=[w.total, w.total]), m)
    elseif side === :right            # (b,r) ↦ b s(r)
        return _bimodule_compose(_bimodule_tensor(_bimodule_id(w.total), s), m)
    end
    throw(ArgumentError("unknown action side $(side)"))
end

function _check_action_definition(rules::ProofRuleRegistry,
                                  w::TotalAlgebraWire, ::Type{C},
                                  action::BimoduleAction{C,S}) where {C<:BimoduleColour,S}
    expected_inputs = S === :left ? [w.base, w.total] : [w.total, w.base]
    spec = operator_spec(w.operators, action.operator)
    (spec.input_objects, spec.output_objects) ==
        (expected_inputs, [w.total]) || throw(RuleRegistrationError(
            :bimodule_action_type, "$(action.operator) has the wrong action signature"))
    rule = get(rules.rules, action.definition, nothing)
    rule !== nothing && rule.kind === :definition &&
        diagram_isomorphic(rule.lhs, _bimodule_gen(w, action.operator)) &&
        diagram_isomorphic(rule.rhs, _action_body(w, C, S)) ||
        throw(RuleRegistrationError(:bimodule_action_definition,
            "$(action.operator) is not the registered $(C) $(S) definition"))
    return nothing
end

function _check_bimodule(rules::ProofRuleRegistry, module_::TypedBimodule{C}) where C
    _check_action_definition(rules, module_.wire, C, module_.left)
    _check_action_definition(rules, module_.wire, C, module_.right)
    return nothing
end

"""Register the two fresh action operators as conservative definitions."""
function register_bimodule_actions!(rules::ProofRuleRegistry,
                                    w::TotalAlgebraWire, ::Type{C};
                                    left::Symbol, right::Symbol,
                                    left_definition::Symbol=Symbol(left, :_definition),
                                    right_definition::Symbol=Symbol(right, :_definition),
                                    left_body::Union{Nothing,TensorDiagram}=nothing,
                                    right_body::Union{Nothing,TensorDiagram}=nothing) where {C<:BimoduleColour}
    C in (White, Black) || throw(ArgumentError("unsupported bimodule colour"))
    for (side, supplied) in ((:left, left_body), (:right, right_body))
        isnothing(supplied) && continue
        diagram_isomorphic(supplied, _action_body(w, C, side)) ||
            throw(RuleRegistrationError(:bimodule_colour_mismatch,
                "$(C) $(side) action does not have its defining multiplication order"))
    end
    length(Set((left, right, left_definition, right_definition))) == 4 ||
        throw(ArgumentError("action operators and rule ids must be distinct"))
    for op in (left, right)
        has_operator(w.operators, op) && throw(ArgumentError("operator $(op) already exists"))
    end
    for id in (left_definition, right_definition)
        haskey(rules.rules, id) && throw(RuleRegistrationError(:duplicate_rule,
            "rule $(id) already exists"))
    end
    for (op, inputs) in ((left, [w.base, w.total]),
                         (right, [w.total, w.base]))
        register!(w.operators, OperatorSpec(op, 2, 1;
            input_objects=inputs, output_objects=[w.total],
            leg_order_policy=:explicit_ports))
    end
    for (id, op, side) in ((left_definition, left, :left),
                           (right_definition, right, :right))
        register_declared_equation!(rules, id, _bimodule_gen(w, op),
            _action_body(w, C, side); role=:definition)
    end
    module_ = TypedBimodule{C}(w, BimoduleAction{C,:left}(left, left_definition),
        BimoduleAction{C,:right}(right, right_definition))
    _check_bimodule(rules, module_)
    return module_
end

function white_balancing_representatives(module_::TypedBimodule{White})
    w = module_.wire
    left = _bimodule_tensor(_bimodule_gen(w, module_.right.operator),
                           _bimodule_id(w.total))
    right = _bimodule_tensor(_bimodule_id(w.total),
                            _bimodule_gen(w, module_.left.operator))
    return left, right # (a ◁ r)⊗b and a⊗(r ▷ b), inputs [B,A,B]
end

struct WhiteBalancedTensor
    module_::TypedBimodule{White}
    projection::Symbol
    quotient::Symbol
    relation::Symbol
end

"""Reject a raw relation unless it is exactly the white balancing pair."""
function check_white_balancing(rules::ProofRuleRegistry,
                               module_::TypedBimodule{White},
                               raw_lhs::TensorDiagram, raw_rhs::TensorDiagram)
    _check_bimodule(rules, module_)
    expected_lhs, expected_rhs = white_balancing_representatives(module_)
    diagram_isomorphic(raw_lhs, expected_lhs) &&
        diagram_isomorphic(raw_rhs, expected_rhs) ||
        throw(RuleRegistrationError(:bimodule_colour_mismatch,
            "quotient relation must use white right and left actions in order"))
    return nothing
end

function register_white_balanced_tensor!(rules::ProofRuleRegistry,
                                         module_::TypedBimodule{White},
                                         projection::Symbol, quotient::Symbol;
                                         relation::Symbol=Symbol(projection, :_white_balance),
                                         raw_lhs::Union{Nothing,TensorDiagram}=nothing,
                                         raw_rhs::Union{Nothing,TensorDiagram}=nothing)
    w = module_.wire
    spec = operator_spec(w.operators, projection)
    (spec.input_objects, spec.output_objects) ==
        ([w.total, w.total], [quotient]) || throw(RuleRegistrationError(
            :bimodule_projection_type, "$(projection) is not B⊗B → $(quotient)"))
    expected_lhs, expected_rhs = white_balancing_representatives(module_)
    lhs = isnothing(raw_lhs) ? expected_lhs : raw_lhs
    rhs = isnothing(raw_rhs) ? expected_rhs : raw_rhs
    check_white_balancing(rules, module_, lhs, rhs)
    register_quotient_relation!(rules, relation, projection, lhs, rhs)
    return WhiteBalancedTensor(module_, projection, quotient, relation)
end

struct TakeuchiSubspace
    ambient::WhiteBalancedTensor
    black::TypedBimodule{Black}
    function TakeuchiSubspace(ambient::WhiteBalancedTensor,
                              black::TypedBimodule{Black})
        a, b = ambient.module_.wire, black.wire
        (a.base, a.total, a.source, a.target, a.multiply) ==
            (b.base, b.total, b.source, b.target, b.multiply) &&
            a.operators === b.operators || throw(ArgumentError(
                "Takeuchi black actions must belong to the ambient total algebra"))
        new(ambient, black)
    end
end

function _check_takeuchi_space(rules::ProofRuleRegistry, space::TakeuchiSubspace)
    _check_bimodule(rules, space.ambient.module_)
    _check_bimodule(rules, space.black)
    ambient = space.ambient
    relation = get(rules.rules, ambient.relation, nothing)
    lhs, rhs = white_balancing_representatives(ambient.module_)
    relation !== nothing && relation.kind === :quotient_relation &&
        relation.certificate.projection === ambient.projection &&
        diagram_isomorphic(relation.certificate.raw_lhs, lhs) &&
        diagram_isomorphic(relation.certificate.raw_rhs, rhs) ||
        throw(RuleRegistrationError(:bimodule_ambient_mismatch,
            "ambient quotient lacks its white balancing relation"))
    return nothing
end

"""Projected Takeuchi predicate for a representative X → B⊗B.

Returns the two maps A⊗X → B⊗_A B; equality is a proof obligation, not an axiom.
"""
function takeuchi_condition(space::TakeuchiSubspace, representative::TensorDiagram)
    w = space.black.wire
    inputs, outputs = diagram_boundary_objects(representative)
    outputs == [w.total, w.total] || throw(ArgumentError(
        "Takeuchi representative must have two total-algebra outputs"))
    pair = _bimodule_tensor(_bimodule_id(w.base), representative)
    left = _bimodule_compose(pair,
        _bimodule_tensor(_bimodule_gen(w, space.black.left.operator),
                         _bimodule_id(w.total)),
        _bimodule_gen(w, space.ambient.projection))
    right = _bimodule_compose(pair,
        permutation_diagram([2, 3, 1]; objects=[w.base, w.total, w.total]),
        _bimodule_tensor(_bimodule_id(w.total),
                         _bimodule_gen(w, space.black.right.operator)),
        _bimodule_gen(w, space.ambient.projection))
    return left, right
end

struct TakeuchiCoproduct
    codomain::TakeuchiSubspace
    operator::Symbol
    certificate::ProofCertificate
end

"""Type a coproduct into Takeuchi only after symbolic replay of its predicate."""
function certify_takeuchi_coproduct(rules::ProofRuleRegistry,
                                    space::TakeuchiSubspace,
                                    operator::Symbol,
                                    proof::ProofCertificate;
                                    predicate_lhs::Union{Nothing,TensorDiagram}=nothing,
                                    predicate_rhs::Union{Nothing,TensorDiagram}=nothing)
    _check_takeuchi_space(rules, space)
    w = space.black.wire
    spec = operator_spec(w.operators, operator)
    (spec.input_objects, spec.output_objects) ==
        ([w.total], [w.total, w.total]) || throw(RuleRegistrationError(
            :takeuchi_coproduct_type, "$(operator) is not B → B⊗B"))
    lhs, rhs = takeuchi_condition(space, _bimodule_gen(w, operator))
    (isnothing(predicate_lhs) || diagram_isomorphic(predicate_lhs, lhs)) &&
        (isnothing(predicate_rhs) || diagram_isomorphic(predicate_rhs, rhs)) ||
        throw(RuleRegistrationError(:bimodule_colour_mismatch,
            "coproduct predicate must use the black actions"))
    diagram_isomorphic(proof.initial, lhs) &&
        diagram_isomorphic(proof.expected_final, rhs) &&
        replay_certificate(proof, rules).valid || throw(RuleRegistrationError(
            :takeuchi_certificate_failed,
            "coproduct has no replayed proof of the black-action predicate"))
    any(id -> rules.rules[id].kind === :unproved,
        certificate_foundation(proof, rules)) && throw(RuleRegistrationError(
            :takeuchi_unproved_dependency,
            "coproduct predicate depends on an unproved rule"))
    return TakeuchiCoproduct(space, operator, proof)
end
