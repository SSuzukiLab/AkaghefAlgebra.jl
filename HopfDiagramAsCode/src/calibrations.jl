_phase1_generator(operator::Symbol) = generator_diagram(operator; id=operator)
_phase1_identity(n::Int=1) = identity_diagram(n)
_phase1_tensor(diagrams::TensorDiagram...) = tensor_diagrams(diagrams...)
_phase1_compose(diagrams::TensorDiagram...) = compose_diagrams(diagrams...)

function phase1_assumption_equations()
    delta = _phase1_generator(:Delta)
    multiplication = _phase1_generator(:M)
    swap = permutation_diagram([2, 1])
    cocommutative = (delta, _phase1_compose(delta, swap))
    commutative = (_phase1_compose(swap, multiplication), multiplication)
    return OrderedDict(
        :cocommutative => cocommutative,
        :commutative => commutative,
    )
end

function register_phase1_assumptions!(registry::ProofRuleRegistry)
    for (id, (lhs, rhs)) in phase1_assumption_equations()
        register_assumption!(registry, id, lhs, rhs)
    end
    return registry
end

function _s_eta_proof(registry::ProofRuleRegistry)
    eta, antipode, multiplication, delta, epsilon =
        (_phase1_generator(op) for op in (:Eta, :S, :M, :Delta, :Epsilon))
    initial = _phase1_compose(eta, antipode)
    final = eta
    states = TensorDiagram[
        _phase1_compose(_phase1_tensor(initial, eta), multiplication),
        _phase1_compose(eta, delta, _phase1_tensor(antipode, _phase1_identity()), multiplication),
        _phase1_tensor(_phase1_compose(eta, epsilon), eta),
        final,
    ]
    moves = [
        (:right_unit, :reverse),
        (:delta_unit, :reverse),
        (:left_antipode, :forward),
        (:epsilon_unit, :forward),
    ]
    builder = ProofBuilder(:antipode_unit, initial, final)
    for ((rule, direction), target) in zip(moves, states)
        apply_rule_to_target!(builder, registry, rule, direction, target)
    end
    return certificate(builder)
end

function _epsilon_s_proof(registry::ProofRuleRegistry)
    eta, antipode, multiplication, delta, epsilon =
        (_phase1_generator(op) for op in (:Eta, :S, :M, :Delta, :Epsilon))
    initial = _phase1_compose(antipode, epsilon)
    final = epsilon
    state1 = _phase1_compose(delta,
        _phase1_tensor(_phase1_compose(antipode, epsilon), epsilon))
    state2 = _phase1_compose(delta,
        _phase1_tensor(antipode, _phase1_identity()), multiplication, epsilon)
    state3 = _phase1_tensor(epsilon, _phase1_compose(eta, epsilon))
    states = [state1, state2, state3, final]
    moves = [
        (:right_counit, :reverse),
        (:epsilon_multiplicativity, :reverse),
        (:left_antipode, :forward),
        (:epsilon_unit, :forward),
    ]
    builder = ProofBuilder(:counit_antipode, initial, final)
    for ((rule, direction), target) in zip(moves, states)
        apply_rule_to_target!(builder, registry, rule, direction, target)
    end
    return certificate(builder)
end

_reverse_direction(direction::Symbol) = direction === :forward ? :reverse : :forward

function _apply_unique!(builder::ProofBuilder, registry::ProofRuleRegistry,
                        rule_id::Symbol, direction::Symbol)
    rule = registry.rules[rule_id]
    lhs, _ = _rule_sides(rule, direction)
    matches = find_matches(lhs, builder.current)
    length(matches) == 1 || throw(ArgumentError(
        "expected one occurrence of $(rule_id)/$(direction); found $(length(matches))"))
    return apply_rule!(builder, registry, rule_id, direction, only(matches))
end

function _ordered_path(current::TensorDiagram, target::TensorDiagram,
                       registry::ProofRuleRegistry, moves, index::Int=1)
    index > length(moves) && return diagram_isomorphic(current, target) ?
        Tuple{Symbol,Symbol,DiagramMatch}[] : nothing
    rule_id, direction = moves[index]
    lhs, rhs = _rule_sides(registry.rules[rule_id], direction)
    for match in find_matches(lhs, current)
        next = rewrite_diagram(current, lhs, rhs, match)
        tail = _ordered_path(next, target, registry, moves, index + 1)
        tail === nothing || return vcat([(rule_id, direction, match)], tail)
    end
    return nothing
end

function _apply_ordered_path!(builder::ProofBuilder, registry::ProofRuleRegistry,
                              moves, target::TensorDiagram)
    path = _ordered_path(builder.current, target, registry, moves)
    path === nothing && throw(ArgumentError(
        "no ordered rewrite path of length $(length(moves)) reaches target"))
    for (rule_id, direction, match) in path
        apply_rule!(builder, registry, rule_id, direction, match)
    end
    return builder
end

function _bialgebra_split()
    delta = _phase1_generator(:Delta)
    return _phase1_compose(_phase1_tensor(delta, delta),
        permutation_diagram([1, 3, 2, 4]))
end

function _convolution(left::TensorDiagram, right::TensorDiagram)
    diagram_arity(left) == diagram_arity(right) || throw(ArgumentError(
        "convolution maps must have equal boundary arity"))
    diagram_arity(left)[2] == 1 || throw(ArgumentError(
        "phase-1 convolution currently targets H"))
    multiplication = _phase1_generator(:M)
    return _phase1_compose(_bialgebra_split(),
        _phase1_tensor(left, right), multiplication)
end

function _convolution_maps()
    multiplication = _phase1_generator(:M)
    antipode = _phase1_generator(:S)
    epsilon = _phase1_generator(:Epsilon)
    eta = _phase1_generator(:Eta)
    h = multiplication
    f = _phase1_compose(multiplication, antipode)
    g = _phase1_compose(_phase1_tensor(antipode, antipode),
        permutation_diagram([2, 1]), multiplication)
    unit = _phase1_compose(_phase1_tensor(epsilon, epsilon), eta)
    return h, f, g, unit
end

function _multiplication_tree(shape)
    shape === :leaf && return _phase1_identity()
    left, right = shape
    return _phase1_compose(_phase1_tensor(_multiplication_tree(left),
        _multiplication_tree(right)), _phase1_generator(:M))
end

function _four_input_product(transform::TensorDiagram, permutation, shape)
    return _phase1_compose(transform, permutation_diagram(permutation),
        _multiplication_tree(shape))
end

function _h_f_inverse_proof(registry::ProofRuleRegistry; left::Bool)
    h, f, _, unit = _convolution_maps()
    initial = left ? _convolution(f, h) : _convolution(h, f)
    delta = _phase1_generator(:Delta)
    antipode = _phase1_generator(:S)
    multiplication = _phase1_generator(:M)
    epsilon = _phase1_generator(:Epsilon)
    eta = _phase1_generator(:Eta)
    middle = left ?
        _phase1_compose(multiplication, delta,
            _phase1_tensor(antipode, _phase1_identity()), multiplication) :
        _phase1_compose(multiplication, delta,
            _phase1_tensor(_phase1_identity(), antipode), multiplication)
    collapsed = _phase1_compose(multiplication, epsilon, eta)
    antipode_rule = left ? :left_antipode : :right_antipode
    builder = ProofBuilder(left ? :f_convolution_h : :h_convolution_f,
        initial, unit)
    apply_rule_to_target!(builder, registry, :delta_multiplicativity, :reverse, middle)
    apply_rule_to_target!(builder, registry, antipode_rule, :forward, collapsed)
    apply_rule_to_target!(builder, registry, :epsilon_multiplicativity, :forward, unit)
    return builder
end

function _g_h_inverse_proof(registry::ProofRuleRegistry; left::Bool)
    h, _, g, unit = _convolution_maps()
    initial = left ? _convolution(g, h) : _convolution(h, g)
    antipode = _phase1_generator(:S)
    identity = _phase1_identity()
    transform = left ?
        _phase1_tensor(antipode, antipode, identity, identity) :
        _phase1_tensor(identity, identity, antipode, antipode)
    permutation = left ? [2, 1, 3, 4] : [1, 2, 4, 3]
    shape0 = ((:leaf, :leaf), (:leaf, :leaf))
    shape1 = (:leaf, (:leaf, (:leaf, :leaf)))
    shape2 = (:leaf, ((:leaf, :leaf), :leaf))
    state0 = _phase1_compose(_bialgebra_split(),
        _four_input_product(transform, permutation, shape0))
    diagram_isomorphic(initial, state0) || throw(ArgumentError(
        "four-input convolution encoding drifted"))
    state1 = _phase1_compose(_bialgebra_split(),
        _four_input_product(transform, permutation, shape1))
    state2 = _phase1_compose(_bialgebra_split(),
        _four_input_product(transform, permutation, shape2))
    builder = ProofBuilder(left ? :g_convolution_h : :h_convolution_g,
        initial, unit)
    apply_rule_to_target!(builder, registry, :associativity, :forward, state1)
    apply_rule_to_target!(builder, registry, :associativity, :reverse, state2)
    _apply_unique!(builder, registry, left ? :left_antipode : :right_antipode, :forward)
    _apply_unique!(builder, registry, :left_unit, :forward)
    _apply_unique!(builder, registry, left ? :left_antipode : :right_antipode, :forward)
    diagram_isomorphic(builder.current, unit) || throw(ArgumentError(
        "convolution inverse proof did not reach its unit"))
    return builder
end

function _anti_multiplicative_proof(registry::ProofRuleRegistry)
    h, f, g, unit = _convolution_maps()
    gh = _g_h_inverse_proof(registry; left=true)
    hf = _h_f_inverse_proof(registry; left=false)
    builder = ProofBuilder(:antipode_anti_multiplicative, f, g)

    with_unit = _phase1_compose(_phase1_tensor(_phase1_generator(:Eta), f),
        _phase1_generator(:M))
    apply_rule_to_target!(builder, registry, :left_unit, :reverse, with_unit)
    _apply_ordered_path!(builder, registry,
        [(:left_counit, :reverse), (:left_counit, :reverse)],
        _convolution(unit, f))

    for index in length(gh.steps):-1:1
        step = gh.steps[index]
        target = _convolution(gh.states[index], f)
        apply_rule_to_target!(builder, registry, step.rule_id,
            _reverse_direction(step.direction), target)
    end

    reassociated = _convolution(g, _convolution(h, f))
    _apply_ordered_path!(builder, registry,
        [(:associativity, :forward),
         (:coassociativity, :forward),
         (:coassociativity, :forward)], reassociated)

    for index in eachindex(hf.steps)
        step = hf.steps[index]
        target = _convolution(g, hf.states[index + 1])
        apply_rule_to_target!(builder, registry, step.rule_id, step.direction, target)
    end

    _apply_ordered_path!(builder, registry,
        [(:right_counit, :forward), (:right_counit, :forward),
         (:right_unit, :forward)], g)
    diagram_isomorphic(builder.current, g) || throw(ArgumentError(
        "anti-multiplicativity proof did not reach its endpoint"))
    return certificate(builder)
end

function _one_base_rewrite_to_target(current::TensorDiagram,
                                     target::TensorDiagram,
                                     registry::ProofRuleRegistry)
    candidates = Tuple{Symbol,Symbol,DiagramMatch}[]
    for (rule_id, rule) in registry.rules
        rule.kind === :base || continue
        for direction in (:forward, :reverse)
            lhs, rhs = _rule_sides(rule, direction)
            for match in find_matches(lhs, current)
                next = rewrite_diagram(current, lhs, rhs, match)
                diagram_isomorphic(next, target) &&
                    push!(candidates, (rule_id, direction, match))
            end
        end
    end
    isempty(candidates) && throw(ArgumentError(
        "no base-rule rewrite reaches the dual target"))
    sort!(candidates; by=item -> (String(item[1]), String(item[2]),
        join(sort!(String.(collect(values(item[3].vertex_map)))), ",")))
    return first(candidates)
end

function _anti_comultiplicative_proof(registry::ProofRuleRegistry,
                                      anti_multiplicative::ProofCertificate)
    replay = replay_certificate(anti_multiplicative, registry)
    replay.valid || throw(ArgumentError("anti-multiplicativity certificate is invalid"))
    dual_states = [dual_diagram(state; id=Symbol(:dual_, index))
                   for (index, state) in enumerate(replay.states)]
    builder = ProofBuilder(:antipode_anti_comultiplicative,
        first(dual_states), last(dual_states))
    for target in Iterators.drop(dual_states, 1)
        rule_id, direction, match =
            _one_base_rewrite_to_target(builder.current, target, registry)
        apply_rule!(builder, registry, rule_id, direction, match)
    end
    return certificate(builder)
end

function _endomorphism_convolution(left::TensorDiagram, right::TensorDiagram)
    return _phase1_compose(_phase1_generator(:Delta),
        _phase1_tensor(left, right), _phase1_generator(:M))
end

function _s_s2_inverse_proof(registry::ProofRuleRegistry)
    antipode = _phase1_generator(:S)
    identity = _phase1_identity()
    s_squared = _phase1_compose(antipode, antipode)
    unit = _phase1_compose(_phase1_generator(:Epsilon),
        _phase1_generator(:Eta))
    initial = _endomorphism_convolution(antipode, s_squared)
    anti_rhs = registry.rules[:antipode_anti_multiplicative].rhs
    state1 = _phase1_compose(_phase1_generator(:Delta),
        _phase1_tensor(antipode, identity), anti_rhs)
    state2 = _phase1_compose(_phase1_generator(:Delta),
        _phase1_tensor(antipode, identity), _phase1_generator(:M), antipode)
    state3 = _phase1_compose(_phase1_generator(:Epsilon),
        _phase1_generator(:Eta), antipode)
    builder = ProofBuilder(:s_convolution_s_squared, initial, unit;
        assumptions=[:cocommutative])
    apply_rule_to_target!(builder, registry, :cocommutative, :forward, state1)
    apply_rule_to_target!(builder, registry, :antipode_anti_multiplicative,
        :reverse, state2)
    apply_rule_to_target!(builder, registry, :left_antipode, :forward, state3)
    apply_rule_to_target!(builder, registry, :antipode_unit, :forward, unit)
    return builder
end

function _s_squared_proof(registry::ProofRuleRegistry)
    antipode = _phase1_generator(:S)
    identity = _phase1_identity()
    s_squared = _phase1_compose(antipode, antipode)
    unit = _phase1_compose(_phase1_generator(:Epsilon),
        _phase1_generator(:Eta))
    ss2 = _s_s2_inverse_proof(registry)
    builder = ProofBuilder(:antipode_squared_cocommutative, s_squared, identity;
        assumptions=[:cocommutative])

    with_unit = _phase1_compose(_phase1_tensor(_phase1_generator(:Eta), s_squared),
        _phase1_generator(:M))
    apply_rule_to_target!(builder, registry, :left_unit, :reverse, with_unit)
    apply_rule_to_target!(builder, registry, :left_counit, :reverse,
        _endomorphism_convolution(unit, s_squared))

    id_s = _endomorphism_convolution(identity, antipode)
    apply_rule_to_target!(builder, registry, :right_antipode, :reverse,
        _endomorphism_convolution(id_s, s_squared))
    _apply_ordered_path!(builder, registry,
        [(:associativity, :forward), (:coassociativity, :forward)],
        _endomorphism_convolution(identity,
            _endomorphism_convolution(antipode, s_squared)))

    for index in eachindex(ss2.steps)
        step = ss2.steps[index]
        target = _endomorphism_convolution(identity, ss2.states[index + 1])
        apply_rule_to_target!(builder, registry, step.rule_id, step.direction, target)
    end
    _apply_ordered_path!(builder, registry,
        [(:right_counit, :forward), (:right_unit, :forward)], identity)
    return certificate(builder)
end

function phase1_registry(; include_calibrations::Bool=true)
    registry = ProofRuleRegistry()
    register_hopf_axioms!(registry)
    register_phase1_assumptions!(registry)
    include_calibrations || return registry

    s_eta = _s_eta_proof(registry)
    register_derived_rule!(registry, :antipode_unit,
        s_eta.initial, s_eta.expected_final, s_eta)
    epsilon_s = _epsilon_s_proof(registry)
    register_derived_rule!(registry, :counit_antipode,
        epsilon_s.initial, epsilon_s.expected_final, epsilon_s)
    anti_multiplicative = _anti_multiplicative_proof(registry)
    register_derived_rule!(registry, :antipode_anti_multiplicative,
        anti_multiplicative.initial, anti_multiplicative.expected_final,
        anti_multiplicative)
    anti_comultiplicative = _anti_comultiplicative_proof(registry,
        anti_multiplicative)
    register_derived_rule!(registry, :antipode_anti_comultiplicative,
        anti_comultiplicative.initial, anti_comultiplicative.expected_final,
        anti_comultiplicative)
    s_squared = _s_squared_proof(registry)
    register_derived_rule!(registry, :antipode_squared_cocommutative,
        s_squared.initial, s_squared.expected_final, s_squared;
        assumptions=[:cocommutative])
    return registry
end

function phase1_calibration_certificates()
    registry = phase1_registry()
    return registry, OrderedDict(
        :antipode_unit => registry.rules[:antipode_unit].certificate,
        :counit_antipode => registry.rules[:counit_antipode].certificate,
        :antipode_anti_multiplicative =>
            registry.rules[:antipode_anti_multiplicative].certificate,
        :antipode_anti_comultiplicative =>
            registry.rules[:antipode_anti_comultiplicative].certificate,
        :antipode_squared_cocommutative =>
            registry.rules[:antipode_squared_cocommutative].certificate,
    )
end
