"""Operator registry for the basis-free `U`/`A=U*` Area2 algebra layer."""
function area2_algebra_registry()
    registry = standard_hopf_registry()
    specs = (
        OperatorSpec(:M_A, 2, 1; input_objects=[:A, :A], output_objects=[:A],
            latex_label="m_A", component_symbol="m_A"),
        OperatorSpec(:Delta_A, 1, 2; input_objects=[:A], output_objects=[:A, :A],
            latex_label="\\Delta_A", component_symbol="\\Delta_A"),
        OperatorSpec(:S_A, 1, 1; input_objects=[:A], output_objects=[:A],
            latex_label="S_A", component_symbol="S_A"),
        OperatorSpec(:Sinv_A, 1, 1; input_objects=[:A], output_objects=[:A],
            latex_label="S_A^{-1}", component_symbol="S_A^{-1}"),
        OperatorSpec(:Sinv, 1, 1; input_objects=[:U], output_objects=[:U],
            latex_label="S^{-1}", component_symbol="S^{-1}"),
        OperatorSpec(:Eta_A, 0, 1; output_objects=[:A],
            latex_label="1_A", component_symbol="\\eta_A"),
        OperatorSpec(:Epsilon_A, 1, 0; input_objects=[:A],
            latex_label="\\varepsilon_A", component_symbol="\\varepsilon_A"),
        OperatorSpec(:Coev_UA, 0, 2; output_objects=[:U, :A],
            latex_label="\\operatorname{coev}_{U,A}", component_symbol="\\delta",
            leg_order_policy=:explicit_ports),
        OperatorSpec(:Embed_U, 1, 1; input_objects=[:U], output_objects=[:D],
            latex_label="i_U", component_symbol="i_U"),
        OperatorSpec(:Embed_A, 1, 1; input_objects=[:A], output_objects=[:D],
            latex_label="i_A", component_symbol="i_A"),
        OperatorSpec(:Pack_D, 2, 1; input_objects=[:A, :U], output_objects=[:D],
            latex_label="A\\otimes U", component_symbol="\\pi_D",
            leg_order_policy=:explicit_ports),
        OperatorSpec(:Eval_AU, 2, 0; input_objects=[:A, :U],
            latex_label="\\langle-,-\\rangle", component_symbol="\\mathrm{ev}_{A,U}",
            leg_order_policy=:explicit_ports),
        OperatorSpec(:Cross_UA, 2, 2; input_objects=[:U, :A],
            output_objects=[:A, :U], latex_label="\\chi_D",
            component_symbol="\\chi_D", leg_order_policy=:explicit_ports),
    )
    foreach(spec -> register!(registry, spec), specs)
    return registry
end

"""Kassel IX.4 (4.5) as a diagram `U tensor A -> A tensor U`."""
function drinfeld_cross_equation()
    r = area2_algebra_registry()
    lhs = _area2_gen(r, :Cross_UA; id=:double_cross_lhs)
    delta2_u = compose_diagrams(_area2_gen(r, :Delta),
        tensor_diagrams(identity_diagram([:U]), _area2_gen(r, :Delta)))
    delta2_a = compose_diagrams(_area2_gen(r, :Delta_A),
        tensor_diagrams(identity_diagram([:A]), _area2_gen(r, :Delta_A)))
    expanded = tensor_diagrams(delta2_u, delta2_a)
    apply_sinv = tensor_diagrams(identity_diagram([:U]), identity_diagram([:U]),
        _area2_gen(r, :Sinv), identity_diagram([:A]), identity_diagram([:A]),
        identity_diagram([:A]))
    arrange = _area2_perm([4, 3, 6, 1, 5, 2],
        [:U, :U, :U, :A, :A, :A])
    contract = tensor_diagrams(_area2_gen(r, :Eval_AU),
        _area2_gen(r, :Eval_AU), identity_diagram([:A]), identity_diagram([:U]))
    rhs = compose_diagrams(expanded, apply_sinv, arrange, contract;
        id=:double_cross_rhs)
    return DiagramEquation(:double_cross_relation, document(lhs), document(rhs);
        category=:drinfeld_double, formula="",
        source="Kas95 Definition IX.4.1 and straightening formula IX.4 (4.5), ^kas95-sec-0881--0882")
end

_area2_gen(registry, operator; id=operator) =
    generator_diagram(operator; id=id, registry=registry)

function _area2_perm(permutation, objects; id=:typed_permutation)
    permutation_diagram(permutation; id=id, objects=objects)
end

function _dual_basis_diagrams()
    r = area2_algebra_registry()
    coev = _area2_gen(r, :Coev_UA)
    idu, ida = identity_diagram([:U]), identity_diagram([:A])

    delta_product_lhs = compose_diagrams(coev,
        tensor_diagrams(_area2_gen(r, :Delta), ida))
    delta_product_rhs = compose_diagrams(
        tensor_diagrams(coev, coev),
        _area2_perm([1, 3, 2, 4], [:U, :A, :U, :A]),
        tensor_diagrams(idu, idu, _area2_gen(r, :M_A)))

    product_delta_lhs = compose_diagrams(coev,
        tensor_diagrams(idu, _area2_gen(r, :Delta_A)))
    product_delta_rhs = compose_diagrams(
        tensor_diagrams(coev, coev),
        _area2_perm([1, 3, 2, 4], [:U, :A, :U, :A]),
        tensor_diagrams(_area2_gen(r, :M), ida, ida))

    antipode_lhs = compose_diagrams(coev,
        tensor_diagrams(_area2_gen(r, :S), ida))
    antipode_rhs = compose_diagrams(coev,
        tensor_diagrams(idu, _area2_gen(r, :S_A)))

    counit_unit_a_lhs = compose_diagrams(coev,
        tensor_diagrams(_area2_gen(r, :Epsilon), ida))
    counit_unit_a_rhs = _area2_gen(r, :Eta_A)
    counit_unit_u_lhs = compose_diagrams(coev,
        tensor_diagrams(idu, _area2_gen(r, :Epsilon_A)))
    counit_unit_u_rhs = _area2_gen(r, :Eta)

    return OrderedDict(
        :dual_delta_product => (delta_product_lhs, delta_product_rhs),
        :dual_product_delta => (product_delta_lhs, product_delta_rhs),
        :dual_antipode => (antipode_lhs, antipode_rhs),
        :dual_counit_unit_A => (counit_unit_a_lhs, counit_unit_a_rhs),
        :dual_counit_unit_U => (counit_unit_u_lhs, counit_unit_u_rhs),
    )
end

"""The four dual-basis identity groups; unit/counit is represented by two typed sides."""
function dual_basis_axiom_suite()
    equations = DiagramEquation[]
    for (name, (lhs, rhs)) in _dual_basis_diagrams()
        push!(equations, DiagramEquation(name, document(lhs), document(rhs);
            category=:dual_basis, formula="",
            source="basis-free canonical coevaluation identities"))
    end
    return AxiomSuite(:dual_basis, equations; metadata=Dict(
        "basis_independent" => true,
        "canonical_element" => "Coev_UA",
    ))
end

"""Pairing equations for the ordinary dual Hopf algebra `A=U*`.

The product equations keep the evaluation order `(f,x₁),(g,x₂)` and
`(f₁,x),(f₂,y)`, respectively.  No coproduct of `A^cop` is used here.
"""
function dual_pairing_axiom_suite()
    r = area2_algebra_registry()
    gen(op) = _area2_gen(r, op)
    idu, ida = identity_diagram([:U]), identity_diagram([:A])
    pairs = OrderedDict{Symbol,Tuple{TensorDiagram,TensorDiagram}}()

    pairs[:pair_unit_A] = (
        compose_diagrams(tensor_diagrams(gen(:Eta_A), idu), gen(:Eval_AU)),
        gen(:Epsilon))
    pairs[:pair_unit_U] = (
        compose_diagrams(tensor_diagrams(ida, gen(:Eta)), gen(:Eval_AU)),
        gen(:Epsilon_A))

    pairs[:pair_product_A] = (
        compose_diagrams(tensor_diagrams(gen(:M_A), idu), gen(:Eval_AU)),
        compose_diagrams(tensor_diagrams(ida, ida, gen(:Delta)),
            _area2_perm([1, 3, 2, 4], [:A, :A, :U, :U]),
            tensor_diagrams(gen(:Eval_AU), gen(:Eval_AU))))
    pairs[:pair_product_U] = (
        compose_diagrams(tensor_diagrams(ida, gen(:M)), gen(:Eval_AU)),
        compose_diagrams(tensor_diagrams(gen(:Delta_A), idu, idu),
            _area2_perm([1, 3, 2, 4], [:A, :A, :U, :U]),
            tensor_diagrams(gen(:Eval_AU), gen(:Eval_AU))))
    pairs[:pair_antipode] = (
        compose_diagrams(tensor_diagrams(gen(:S_A), idu), gen(:Eval_AU)),
        compose_diagrams(tensor_diagrams(ida, gen(:S)), gen(:Eval_AU)))

    pairs[:snake_UA_U] = (
        compose_diagrams(tensor_diagrams(gen(:Coev_UA), idu),
            tensor_diagrams(idu, gen(:Eval_AU))), idu)
    pairs[:snake_UA_A] = (
        compose_diagrams(tensor_diagrams(ida, gen(:Coev_UA)),
            tensor_diagrams(gen(:Eval_AU), ida)), ida)

    equations = DiagramEquation[]
    for (name, (lhs, rhs)) in pairs
        push!(equations, DiagramEquation(name, document(lhs), document(rhs);
            category=:dual_pairing, formula="",
            source="definition of the ordinary dual Hopf algebra A=U*"))
    end
    return AxiomSuite(:dual_pairing, equations; metadata=Dict(
        "basis_independent" => true,
        "product_A_leg_order" => "(f,x_1),(g,x_2)",
        "product_U_leg_order" => "(f_1,x),(f_2,y)",
    ))
end

"""Inverse-map equations, conditional on the named bijectivity assumption."""
function inverse_antipode_definition_suite()
    r = area2_algebra_registry()
    pairs = OrderedDict{Symbol,Tuple{TensorDiagram,TensorDiagram}}()
    for (object, antipode, inverse) in
        ((:U, :S, :Sinv), (:A, :S_A, :Sinv_A))
        pairs[Symbol(:inverse_antipode_, object, :_right)] = (
            compose_diagrams(_area2_gen(r, antipode), _area2_gen(r, inverse)),
            identity_diagram([object]))
        pairs[Symbol(:inverse_antipode_, object, :_left)] = (
            compose_diagrams(_area2_gen(r, inverse), _area2_gen(r, antipode)),
            identity_diagram([object]))
    end
    equations = DiagramEquation[
        DiagramEquation(name, document(lhs), document(rhs);
            category=:inverse_map_definition, formula="",
            source="definition of the inverse of a bijective antipode")
        for (name, (lhs, rhs)) in pairs]
    return AxiomSuite(:inverse_antipode_definition, equations)
end

const _AREA2_A_OPERATOR = Dict(
    :M => :M_A, :Delta => :Delta_A, :S => :S_A,
    :Eta => :Eta_A, :Epsilon => :Epsilon_A,
)

function _area2_retype_A(diagram::TensorDiagram)
    result = clone_diagram(diagram)
    result.registry = area2_algebra_registry()
    for vertex in values(result.vertices)
        vertex.operator = _AREA2_A_OPERATOR[vertex.operator]
    end
    for (id, edge) in result.edges
        result.edges[id] = DirectedEdge(id, edge.from, edge.to;
            object=:A, metadata=edge.metadata)
    end
    return assert_valid(result)
end

"""Structural equations to derive for the dual Hopf algebra A=U*."""
function dual_hopf_definition_suite()
    r = area2_algebra_registry()
    gen(op) = _area2_gen(r, op)
    ida = identity_diagram([:A])
    pairs = OrderedDict{Symbol,Tuple{TensorDiagram,TensorDiagram}}(
        :left_unit_A => (
            compose_diagrams(tensor_diagrams(gen(:Eta_A), ida), gen(:M_A)), ida),
        :right_unit_A => (
            compose_diagrams(tensor_diagrams(ida, gen(:Eta_A)), gen(:M_A)), ida),
        :delta_unit_A => (
            compose_diagrams(gen(:Eta_A), gen(:Delta_A)),
            tensor_diagrams(gen(:Eta_A), gen(:Eta_A))),
        :left_counit_A => (
            compose_diagrams(gen(:Delta_A),
                tensor_diagrams(gen(:Epsilon_A), ida)), ida),
        :right_counit_A => (
            compose_diagrams(gen(:Delta_A),
                tensor_diagrams(ida, gen(:Epsilon_A))), ida),
        :epsilon_unit_A => (
            compose_diagrams(gen(:Eta_A), gen(:Epsilon_A)),
            identity_diagram(0)),
    )
    source = full_hopf_axioms().equations
    for name in (:associativity, :coassociativity,
                 :delta_multiplicativity, :epsilon_multiplicativity,
                 :left_antipode, :right_antipode)
        equation = source[name]
        pairs[Symbol(name, :_A)] = (
            _area2_retype_A(equation.lhs.diagram),
            _area2_retype_A(equation.rhs.diagram))
    end
    equations = DiagramEquation[
        DiagramEquation(name, document(lhs), document(rhs);
            category=:dual_hopf_definition, formula="",
            source="Hopf-algebra defining axioms of A=U*")
        for (name, (lhs, rhs)) in pairs]
    return AxiomSuite(:dual_hopf_definition, equations)
end

"""Conservative transposes along `Coev_UA` and `Eval_AU`.

The two product legs are paired in their existing left-to-right order.  These
are operator definitions, rather than extra Hopf or pairing axioms.
"""
function _area2_A_transpose_definitions()
    r = area2_algebra_registry()
    gen(op) = _area2_gen(r, op)
    ida, idu = identity_diagram([:A]), identity_diagram([:U])
    cup, ev = gen(:Coev_UA), gen(:Eval_AU)
    product = compose_diagrams(
        tensor_diagrams(ida, ida, cup),
        tensor_diagrams(ida, ida, gen(:Delta), ida),
        _area2_perm([1, 3, 2, 4, 5], [:A, :A, :U, :U, :A]),
        tensor_diagrams(ev, ev, ida))
    coproduct = compose_diagrams(
        tensor_diagrams(ida, cup, cup),
        _area2_perm([1, 2, 4, 3, 5], [:A, :U, :A, :U, :A]),
        tensor_diagrams(ida, gen(:M), ida, ida),
        tensor_diagrams(ev, ida, ida))
    antipode = compose_diagrams(tensor_diagrams(ida, cup),
        tensor_diagrams(ida, gen(:S), ida),
        tensor_diagrams(ev, ida))
    inverse = compose_diagrams(tensor_diagrams(ida, cup),
        tensor_diagrams(ida, gen(:Sinv), ida),
        tensor_diagrams(ev, ida))
    return OrderedDict(
        :Eta_A => compose_diagrams(cup,
            tensor_diagrams(gen(:Epsilon), ida)),
        :Epsilon_A => compose_diagrams(
            tensor_diagrams(ida, gen(:Eta)), ev),
        :M_A => product,
        :Delta_A => coproduct,
        :S_A => antipode,
        :Sinv_A => inverse,
    )
end

function _register_A_phase1_lemma!(registry::ProofRuleRegistry,
                                   phase1::ProofRuleRegistry, id::Symbol)
    source = phase1.rules[id].certificate
    source_states = replay_certificate(source, phase1).states
    states = _area2_retype_A.(source_states)
    builder = ProofBuilder(Symbol(id, :_A),
        first(states), last(states))
    for (index, step) in enumerate(source.steps)
        rule_id = Symbol(step.rule_id, :_A)
        rule = registry.rules[rule_id]
        lhs, rhs = _rule_sides(rule, step.direction)
        candidates = [match for match in find_matches(lhs, builder.current)
            if diagram_isomorphic(rewrite_diagram(builder.current, lhs, rhs, match),
                                  states[index + 1])]
        isempty(candidates) && error("A $(id) step $(index) has no replayable match")
        apply_rule!(builder, registry, rule_id, step.direction, first(candidates))
    end
    proof = certificate(builder)
    replay_certificate(proof, registry).valid || error(
        "A $(id) proof failed to replay")
    register_derived_rule!(registry, proof.theorem,
        proof.initial, proof.expected_final, proof)
    return proof
end

"""Finite-dimensional duality and the bijective antipode: the only primitive
axioms beyond the Hopf axioms of U."""
const PRIMITIVE_AXIOM_IDS = (:snake_UA_U, :snake_UA_A,
    :inverse_antipode_U_right, :inverse_antipode_U_left)

function _register_definition_equation!(registry::ProofRuleRegistry,
                                        eq::DiagramEquation;
                                        assumptions=(:bijective_antipode,))
    role = eq.name in PRIMITIVE_AXIOM_IDS ? :axiom : :auto
    return register_declared_equation!(registry, eq.name, eq.lhs.diagram,
        eq.rhs.diagram; assumptions=assumptions, role=role,
        reject_numeric_failure=true)
end

function _area2_register_A_transposes!(registry::ProofRuleRegistry)
    r = area2_algebra_registry()
    for (operator, body) in _area2_A_transpose_definitions()
        assumptions = operator === :Sinv_A ? (:bijective_antipode,) : ()
        register_declared_equation!(registry, Symbol(:transpose_, operator),
            _area2_gen(r, operator), body;
            assumptions=assumptions, role=:definition,
            reject_numeric_failure=true)
    end
    return registry
end

function _area2_register_debt_proof!(registry::ProofRuleRegistry, id::Symbol,
                                     lhs::TensorDiagram, rhs::TensorDiagram,
                                     steps; reverse::Bool=false,
                                     assumptions=())
    start, finish = reverse ? (rhs, lhs) : (lhs, rhs)
    builder = ProofBuilder(id, start, finish; assumptions=collect(assumptions))
    for (rule, direction) in steps
        _area2_apply_first!(builder, registry, rule, direction)
    end
    diagram_isomorphic(builder.current, finish) || error(
        "$(id) did not reach its asserted endpoint")
    if reverse
        back = ProofBuilder(id, lhs, rhs; assumptions=collect(assumptions))
        for (index, step) in Iterators.reverse(collect(enumerate(builder.steps)))
            direction = step.direction === :forward ? :reverse : :forward
            apply_rule_to_target!(back, registry, step.rule_id, direction,
                builder.states[index])
        end
        builder = back
    end
    proof = certificate(builder)
    register_derived_rule!(registry, id, lhs, rhs, proof)
    return proof
end

function _area2_register_basic_A_debt!(registry::ProofRuleRegistry)
    dual = _dual_basis_diagrams()
    pair = dual_pairing_axiom_suite().equations
    specs = (
        (:dual_counit_unit_A, [(:transpose_Eta_A, :reverse)], false),
        (:dual_counit_unit_U, [(:transpose_Epsilon_A, :forward),
            (:snake_UA_U, :forward)], false),
        (:dual_product_delta, [(:transpose_Delta_A, :forward),
            (:snake_UA_U, :forward)], false),
        (:dual_delta_product, [(:transpose_M_A, :forward),
            (:snake_UA_U, :forward), (:snake_UA_U, :forward)], true),
        (:dual_antipode, [(:transpose_S_A, :forward),
            (:snake_UA_U, :forward)], true),
        (:pair_unit_A, [(:transpose_Eta_A, :forward),
            (:snake_UA_U, :forward)], false),
        (:pair_unit_U, [(:transpose_Epsilon_A, :reverse)], false),
        (:pair_product_A, [(:transpose_M_A, :forward),
            (:snake_UA_U, :forward)], false),
        (:pair_product_U, [(:transpose_Delta_A, :forward),
            (:snake_UA_U, :forward), (:snake_UA_U, :forward)], true),
        (:pair_antipode, [(:transpose_S_A, :forward),
            (:snake_UA_U, :forward)], false),
    )
    for (id, steps, reverse) in specs
        lhs, rhs = haskey(dual, id) ? dual[id] :
            (pair[id].lhs.diagram, pair[id].rhs.diagram)
        _area2_register_debt_proof!(registry, id, lhs, rhs, steps;
            reverse=reverse)
    end
    return registry
end

function _area2_register_inverse_A_debt!(registry::ProofRuleRegistry)
    equations = inverse_antipode_definition_suite().equations
    for (id, u_rule) in ((:inverse_antipode_A_right,
                          :inverse_antipode_U_left),
                         (:inverse_antipode_A_left,
                          :inverse_antipode_U_right))
        eq = equations[id]
        steps = [(:transpose_S_A, :forward),
                 (:transpose_Sinv_A, :forward),
                 (:snake_UA_U, :forward),
                 (u_rule, :forward),
                 (:snake_UA_A, :forward)]
        _area2_register_debt_proof!(registry, id, eq.lhs.diagram,
            eq.rhs.diagram, steps; assumptions=(:bijective_antipode,))
    end
    return registry
end

function _area2_register_elementary_A_axioms!(registry::ProofRuleRegistry)
    equations = dual_hopf_definition_suite().equations
    specs = (
        (:left_unit_A, [(:transpose_Eta_A, :forward),
            (:transpose_M_A, :forward), (:snake_UA_U, :forward),
            (:left_counit, :forward), (:snake_UA_A, :forward)]),
        (:right_unit_A, [(:transpose_Eta_A, :forward),
            (:transpose_M_A, :forward), (:snake_UA_U, :forward),
            (:right_counit, :forward), (:snake_UA_A, :forward)]),
        (:left_counit_A, [(:transpose_Delta_A, :forward),
            (:transpose_Epsilon_A, :forward), (:snake_UA_U, :forward),
            (:left_unit, :forward), (:snake_UA_A, :forward)]),
        (:right_counit_A, [(:transpose_Delta_A, :forward),
            (:transpose_Epsilon_A, :forward), (:snake_UA_U, :forward),
            (:right_unit, :forward), (:snake_UA_A, :forward)]),
        (:epsilon_unit_A, [(:transpose_Eta_A, :forward),
            (:transpose_Epsilon_A, :forward), (:snake_UA_U, :forward),
            (:epsilon_unit, :forward)]),
        (:delta_unit_A, [(:transpose_Eta_A, :forward),
            (:transpose_Delta_A, :forward), (:snake_UA_U, :forward),
            (:epsilon_multiplicativity, :forward),
            (:transpose_Eta_A, :reverse),
            (:transpose_Eta_A, :reverse)]),
    )
    for (id, steps) in specs
        eq = equations[id]
        _area2_register_debt_proof!(registry, id, eq.lhs.diagram,
            eq.rhs.diagram, steps)
    end
    return registry
end

function _area2_A_expanded_side(registry::ProofRuleRegistry, id::Symbol,
                                diagram::TensorDiagram)
    builder = ProofBuilder(id, diagram, diagram)
    for operator in keys(_area2_A_transpose_definitions())
        rule_id = Symbol(:transpose_, operator)
        lhs = registry.rules[rule_id].lhs
        while !isempty(find_matches(lhs, builder.current))
            _area2_apply_first!(builder, registry, rule_id)
        end
    end
    snake = registry.rules[:snake_UA_U].lhs
    while !isempty(find_matches(snake, builder.current))
        _area2_apply_first!(builder, registry, :snake_UA_U)
    end
    builder.expected_final = clone_diagram(builder.current)
    return builder
end

function _area2_register_transposed_A_axioms!(registry::ProofRuleRegistry)
    equations = dual_hopf_definition_suite().equations
    u_axioms = Dict(
        :associativity_A => :coassociativity,
        :coassociativity_A => :associativity,
        :delta_multiplicativity_A => :delta_multiplicativity,
        :epsilon_multiplicativity_A => :delta_unit,
        :left_antipode_A => :left_antipode,
        :right_antipode_A => :right_antipode,
    )
    for id in keys(u_axioms)
        eq = equations[id]
        lhs, rhs = eq.lhs.diagram, eq.rhs.diagram
        left = _area2_A_expanded_side(registry, id, lhs)
        right = _area2_A_expanded_side(registry, id, rhs)
        u_rule = registry.rules[u_axioms[id]]
        chosen = nothing
        for direction in (:forward, :reverse)
            source, target = _rule_sides(u_rule, direction)
            for match in find_matches(source, left.current)
                candidate = rewrite_diagram(left.current, source, target, match)
                if diagram_isomorphic(candidate, right.current)
                    chosen = (direction, match)
                    break
                end
            end
            chosen !== nothing && break
        end
        chosen === nothing && error("$(id) expanded sides do not differ by $(u_rule.id)")
        builder = ProofBuilder(id, lhs, rhs)
        for step in left.steps
            apply_rule!(builder, registry, step.rule_id, step.direction,
                        step.location)
        end
        apply_rule!(builder, registry, u_rule.id, chosen[1], chosen[2])
        for (index, step) in Iterators.reverse(collect(enumerate(right.steps)))
            direction = step.direction === :forward ? :reverse : :forward
            apply_rule_to_target!(builder, registry, step.rule_id, direction,
                right.states[index])
        end
        proof = certificate(builder)
        register_derived_rule!(registry, id, lhs, rhs, proof)
    end
    return registry
end

# The default gate checks fixed equation suites on three fixed models, so its
# result is the same every time; the registry is built many times per process
# (once per certificate family), and the exact evaluation is the costly part.
const _AREA2_DEFAULT_REGISTRATION_CHECKS = Ref{Any}(nothing)

function _area2_default_registration_checks()
    cached = _AREA2_DEFAULT_REGISTRATION_CHECKS[]
    cached === nothing || return copy(cached)
    reports = area2_registration_checks()
    _AREA2_DEFAULT_REGISTRATION_CHECKS[] = reports
    return copy(reports)
end

"""Registry with U axioms, two snakes, conservative A transposes, and replayed A laws."""
function area2_dual_basis_registry()
    registry = ProofRuleRegistry(providers=AbstractHopfAlgProvider[])
    register_hopf_axioms!(registry)
    for id in (:snake_UA_U, :snake_UA_A)
        eq = dual_pairing_axiom_suite().equations[id]
        _register_definition_equation!(registry, eq; assumptions=())
    end
    for id in (:inverse_antipode_U_right, :inverse_antipode_U_left)
        eq = inverse_antipode_definition_suite().equations[id]
        _register_definition_equation!(registry, eq)
    end
    _area2_register_A_transposes!(registry)
    _area2_register_basic_A_debt!(registry)
    _area2_register_inverse_A_debt!(registry)
    _area2_register_elementary_A_axioms!(registry)
    _area2_register_transposed_A_axioms!(registry)
    _register_definition_equation!(registry, drinfeld_cross_equation())
    # The generic kernel has no typed numeric providers; use the Area2 exact
    # evaluator as an actual registration gate on all three designated models.
    reports = _area2_default_registration_checks()
    all(report -> report.holds, reports) || throw(RuleRegistrationError(
        :numeric_mismatch, "Area2 base-rule registration failed exact diagnostics"))
    return registry
end


struct Area2RegistrationCheck
    rule::Symbol
    provider::Symbol
    applicable::Bool
    holds::Bool
    reason::Symbol
end

function _typed_operator_tensor(provider::AbstractHopfAlgProvider, operator::Symbol)
    d = basis_dimension(provider)
    operator in (:M, :Delta, :S, :Eta, :Epsilon) &&
        return structure_tensor(provider, operator).data
    S = structure_tensor(provider, :S).data
    Sinv = inv(Matrix(S))
    operator === :Sinv && return Sinv
    operator === :M_A && return permutedims(structure_tensor(provider, :Delta).data,
                                             (2, 3, 1))
    operator === :Delta_A && return permutedims(structure_tensor(provider, :M).data,
                                                 (3, 1, 2))
    operator === :S_A && return permutedims(S, (2, 1))
    operator === :Sinv_A && return permutedims(Sinv, (2, 1))
    operator === :Eta_A && return copy(structure_tensor(provider, :Epsilon).data)
    operator === :Epsilon_A && return copy(structure_tensor(provider, :Eta).data)
    if operator === :Coev_UA
        return Matrix{eltype(S)}(I, d, d)
    elseif operator === :Eval_AU
        return Matrix{eltype(S)}(I, d, d)
    elseif operator === :Cross_UA
        return _cross_tensor(provider; inverse=true)
    end
    throw(KeyError(operator))
end

function _typed_numeric_value(diagram::TensorDiagram,
                              provider::AbstractHopfAlgProvider)
    assert_valid(diagram)
    unsupported = setdiff(Set(v.operator for v in values(diagram.vertices)),
        Set((:M, :Delta, :S, :Sinv, :Eta, :Epsilon, :M_A, :Delta_A,
             :S_A, :Sinv_A, :Eta_A, :Epsilon_A, :Coev_UA, :Eval_AU,
             :Cross_UA)))
    isempty(unsupported) || throw(ArgumentError("unsupported numeric operators: $unsupported"))
    edge_ids = collect(keys(diagram.edges))
    d = basis_dimension(provider)
    T = eltype(structure_tensor(provider, :M).data)
    inputs, outputs = diagram_boundary_edges(diagram)
    shape = ntuple(_ -> d, length(inputs) + length(outputs))
    result = zeros(T, shape)
    ranges = ntuple(_ -> 1:d, length(edge_ids))
    edge_position = Dict(id => i for (i, id) in enumerate(edge_ids))
    # The operator tensors (one of them needs a rational matrix inverse) and
    # the leg positions depend only on the vertex, not on the assignment;
    # compute them once instead of once per assignment.
    operator_tensors = Dict(op => _typed_operator_tensor(provider, op)
        for op in unique(v.operator for v in values(diagram.vertices)))
    factors = [(operator_tensors[v.operator],
                [edge_position[ref.edge] for ref in
                 vcat(local_leg_order(diagram, v.id).inputs,
                      local_leg_order(diagram, v.id).outputs)])
               for v in values(diagram.vertices)]
    for assignment in Iterators.product(ranges...)
        coefficient = one(T)
        for (tensor, positions) in factors
            coefficient *= tensor[(assignment[p] for p in positions)...]
            iszero(coefficient) && break
        end
        iszero(coefficient) && continue
        boundary_indices = Tuple(assignment[edge_position[id]]
                                 for id in vcat(inputs, outputs))
        result[boundary_indices...] += coefficient
    end
    return result
end

function _cross_tensor(provider::AbstractHopfAlgProvider; inverse::Bool)
    d = basis_dimension(provider)
    T = eltype(structure_tensor(provider, :M).data)
    M = structure_tensor(provider, :M).data
    Delta = structure_tensor(provider, :Delta).data
    Smap = inverse ? inv(Matrix(structure_tensor(provider, :S).data)) :
                     structure_tensor(provider, :S).data
    tensor = zeros(T, d, d, d, d)
    for a in 1:d, f in 1:d, functional_output in 1:d, middle in 1:d
        value = zero(T)
        for a1 in 1:d, tail in 1:d
            c1 = Delta[a, a1, tail]
            iszero(c1) && continue
            for a3 in 1:d
                c2 = Delta[tail, middle, a3]
                iszero(c2) && continue
                for sa3 in 1:d
                    c3 = Smap[a3, sa3]
                    iszero(c3) && continue
                    for left_product in 1:d
                        c4 = M[sa3, functional_output, left_product]
                        iszero(c4) && continue
                        c5 = M[left_product, a1, f]
                        iszero(c5) && continue
                        value += c1 * c2 * c3 * c4 * c5
                    end
                end
            end
        end
        tensor[a, f, functional_output, middle] = value
    end
    return tensor
end

function _cross_rhs_numeric(eq::DiagramEquation, provider)
    expected = drinfeld_cross_equation().rhs.diagram
    diagram_isomorphic(eq.rhs.diagram, expected) && return _cross_tensor(provider; inverse=true)
    operators = [v.operator for v in values(eq.rhs.diagram.vertices)]
    if :S in operators && !(:Sinv in operators)
        return _cross_tensor(provider; inverse=false)
    end
    return nothing
end

"""Exact registration diagnostics; these detect encoding errors but are not proofs."""
function area2_registration_checks(; suite=dual_basis_axiom_suite(),
        pairing_suite=dual_pairing_axiom_suite(),
        inverse_suite=inverse_antipode_definition_suite(),
        dual_hopf_suite=dual_hopf_definition_suite(),
        cross=drinfeld_cross_equation(),
        providers=AbstractHopfAlgProvider[cyclic_group_algebra_provider(2),
            sweedler_h4_provider(), symmetric_group_algebra_provider()])
    reports = Area2RegistrationCheck[]
    for eq in Iterators.flatten((values(suite.equations),
                                 values(pairing_suite.equations),
                                 values(inverse_suite.equations),
                                 values(dual_hopf_suite.equations))), provider in providers
        holds = try
            _typed_numeric_value(eq.lhs.diagram, provider) ==
                _typed_numeric_value(eq.rhs.diagram, provider)
        catch
            false
        end
        push!(reports, Area2RegistrationCheck(eq.name, basis_id(provider), true,
            holds, holds ? :equal : :numeric_mismatch))
    end
    for provider in providers
        rhs = _cross_rhs_numeric(cross, provider)
        holds = rhs !== nothing && _cross_tensor(provider; inverse=true) == rhs
        push!(reports, Area2RegistrationCheck(cross.name, basis_id(provider), true,
            holds, holds ? :equal : :numeric_mismatch))
    end
    return reports
end

"""Normalize an `A`/`U` factor word; every step lowers the `U-before-A` inversion count."""
function normalize_double_word(word::AbstractVector{Symbol}; strategy::Symbol=:leftmost)
    all(x -> x in (:A, :U), word) || throw(ArgumentError("double words use only :A and :U"))
    strategy in (:leftmost, :rightmost) || throw(ArgumentError("unknown strategy"))
    current = collect(word)
    trace = Vector{NamedTuple{(:before, :after, :position, :measure),
        Tuple{Vector{Symbol},Vector{Symbol},Int,Int}}}()
    inversions(xs) = count(i < j && xs[i] === :U && xs[j] === :A
                           for i in eachindex(xs) for j in eachindex(xs))
    while true
        positions = [i for i in 1:(length(current) - 1)
                     if current[i] === :U && current[i + 1] === :A]
        isempty(positions) && break
        position = strategy === :leftmost ? first(positions) : last(positions)
        before = copy(current)
        current[position], current[position + 1] = current[position + 1], current[position]
        push!(trace, (before=before, after=copy(current), position=position,
                      measure=inversions(current)))
    end
    return (normal=current, trace=trace, terminated=true,
            final_measure=inversions(current))
end

"""Multiplication of two double factors in vector-space coordinates `A,U,A,U`.

This is the definition of the double product: the only `U,A` inversion is
straightened by Kassel IX.4 (4.5), then the two same-object pairs multiply.
The result is in `A,U` order; no new proof rule is introduced here.
"""
function double_normal_product()
    r = area2_algebra_registry()
    straightened = tensor_diagrams(identity_diagram([:A]),
        _area2_gen(r, :Cross_UA), identity_diagram([:U]))
    return compose_diagrams(straightened,
        tensor_diagrams(_area2_gen(r, :M_A), _area2_gen(r, :M));
        id=:double_normal_product)
end

"""Canonical `R` in `(A,U) tensor (A,U)` coordinates, without a basis index."""
function double_normal_R()
    r = area2_algebra_registry()
    return tensor_diagrams(_area2_gen(r, :Eta_A),
        _area2_gen(r, :Coev_UA), _area2_gen(r, :Eta);
        id=:double_normal_R)
end

"""Double coproduct restricted to its `U` or `A^cop` generator subalgebra."""
function double_generator_coproduct(part::Symbol; opposite::Bool=false)
    r = area2_algebra_registry()
    if part === :U
        delta = _area2_gen(r, :Delta)
        units = tensor_diagrams(_area2_gen(r, :Eta_A),
            identity_diagram([:U]), _area2_gen(r, :Eta_A),
            identity_diagram([:U]))
    elseif part === :A
        # The A subalgebra of D(U) has the opposite dual coproduct.
        delta = compose_diagrams(_area2_gen(r, :Delta_A),
            _area2_perm([2, 1], [:A, :A]))
        units = tensor_diagrams(identity_diagram([:A]), _area2_gen(r, :Eta),
            identity_diagram([:A]), _area2_gen(r, :Eta))
    else
        throw(ArgumentError("double generator must be :U or :A"))
    end
    result = compose_diagrams(delta, units)
    if opposite
        result = compose_diagrams(result,
            _area2_perm([3, 4, 1, 2], [:A, :U, :A, :U]))
    end
    result.id = Symbol(:double_delta_, part, opposite ? :_op : :_ordinary)
    return result
end

"""Typed endpoints of `R Delta(x) = Delta^op(x) R` for a double generator.

The equation is deliberately not registered as a rule.  It is a proof target
whose two sides are built using the double product and the canonical cup.
"""
function double_quasitriangular_equation(part::Symbol)
    part in (:U, :A) || throw(ArgumentError("double generator must be :U or :A"))
    r = double_normal_R()
    delta = double_generator_coproduct(part)
    delta_op = double_generator_coproduct(part; opposite=true)
    pair_order = _area2_perm([1, 2, 5, 6, 3, 4, 7, 8],
        [:A, :U, :A, :U, :A, :U, :A, :U])
    multiply = tensor_diagrams(double_normal_product(), double_normal_product())
    lhs = compose_diagrams(tensor_diagrams(r, delta), pair_order, multiply;
        id=Symbol(:quasitriangular_, part, :_lhs))
    rhs = compose_diagrams(tensor_diagrams(delta_op, r), pair_order, multiply;
        id=Symbol(:quasitriangular_, part, :_rhs))
    return DiagramEquation(Symbol(:R_delta_, part), document(lhs), document(rhs);
        category=:drinfeld_double, formula="",
        source="Kassel IX.4, proof target for Theorem IX.4.4")
end

"""Unit compatibility proof target for the double straightening map.

This is a prerequisite for reducing the quasitriangularity endpoints.  It is
not entered in the base-rule registry: it must itself have a certificate.
"""
function double_cross_unit_equation(part::Symbol)
    r = area2_algebra_registry()
    if part === :U
        initial = tensor_diagrams(identity_diagram([:U]), _area2_gen(r, :Eta_A))
        final = tensor_diagrams(_area2_gen(r, :Eta_A), identity_diagram([:U]))
    elseif part === :A
        initial = tensor_diagrams(_area2_gen(r, :Eta), identity_diagram([:A]))
        final = tensor_diagrams(identity_diagram([:A]), _area2_gen(r, :Eta))
    else
        throw(ArgumentError("double generator must be :U or :A"))
    end
    lhs = compose_diagrams(initial, _area2_gen(r, :Cross_UA))
    return DiagramEquation(Symbol(:cross_unit_, part), document(lhs),
        document(final); category=:drinfeld_double, formula="",
        source="unit compatibility proof target for Kassel IX.4 (4.5)")
end

"""Rewrite invariant of the current Area2 rule set, used to locate gaps."""
function double_pairing_weight(diagram::TensorDiagram)
    return sum((v.operator === :Eval_AU ? 1 :
                v.operator === :Cross_UA ? 2 : 0
                for v in values(diagram.vertices)); init=0)
end

"""Countermodel for the missing symbolic equation tying `Sinv` to `S`.

In the alternate interpretation both `Sinv` and `Cross_UA` use `S` in
Kassel's displayed straightening formula.  Thus the cross *rule* still holds
by definition, while the other registered base rules do not mention either
operator.  Exact H4 arithmetic then tests the U-generator quasi-triangular
target.  This is a non-derivability witness for the current rule registry,
not a counterexample to the Drinfeld-double theorem.
"""
function area2_quasitriangular_gap_witness(;
        part::Symbol=:U,
        provider::AbstractHopfAlgProvider=sweedler_h4_provider())
    part in (:U, :A) || throw(ArgumentError("quasitriangularity part must be :U or :A"))
    p = provider
    n = basis_dimension(p)
    M = structure_tensor(p, :M).data
    delta = structure_tensor(p, :Delta).data
    eta = structure_tensor(p, :Eta).data
    etaA = structure_tensor(p, :Epsilon).data
    MA = permutedims(delta, (2, 3, 1))
    DA = permutedims(M, (3, 1, 2))
    T = eltype(M)

    function check(inverse::Bool)
        cross = _cross_tensor(p; inverse=inverse)
        product = zeros(T, n, n, n, n, n, n)
        for a in 1:n, u in 1:n, b in 1:n, v in 1:n, c in 1:n, w in 1:n
            product[a, u, b, v, c, w] = sum(
                cross[u, b, f, t] * MA[a, f, c] * M[t, v, w]
                for f in 1:n, t in 1:n; init=zero(T))
        end
        R = [(a, u, b, v, etaA[a] * eta[v])
             for a in 1:n, u in 1:n, b in 1:n, v in 1:n
             if u == b && !iszero(etaA[a] * eta[v])]
        function tensor_product(left, right)
            result = zeros(T, n, n, n, n)
            for (a, u, b, v, lc) in left, (e, y, f, z, rc) in right
                for c in 1:n, w in 1:n, d in 1:n, t in 1:n
                    result[c, w, d, t] += lc * rc *
                        product[a, u, e, y, c, w] * product[b, v, f, z, d, t]
                end
            end
            return result
        end
        for x in 1:n
            ordinary = [(a, u, b, v, part === :U ?
                etaA[a] * etaA[b] * delta[x, u, v] :
                eta[u] * eta[v] * DA[x, b, a])
                for a in 1:n, u in 1:n, b in 1:n, v in 1:n
                if !iszero(part === :U ? etaA[a] * etaA[b] * delta[x, u, v] :
                           eta[u] * eta[v] * DA[x, b, a])]
            opposite = [(a, u, b, v, part === :U ?
                etaA[a] * etaA[b] * delta[x, v, u] :
                eta[u] * eta[v] * DA[x, a, b])
                for a in 1:n, u in 1:n, b in 1:n, v in 1:n
                if !iszero(part === :U ? etaA[a] * etaA[b] * delta[x, v, u] :
                           eta[u] * eta[v] * DA[x, a, b])]
            difference = tensor_product(R, ordinary) - tensor_product(opposite, R)
            iszero(difference) || return (passes=false, first_basis=x,
                differing_coefficients=count(!iszero, difference))
        end
        return (passes=true, first_basis=nothing, differing_coefficients=0)
    end
    return (provider=basis_id(p), part=part, genuine_inverse=check(true),
            unconstrained_sinv_as_s=check(false))
end

function _one_step_certificate(theorem, initial, final, registry, rule_id,
                               direction=:forward; assumptions=Symbol[])
    builder = ProofBuilder(theorem, initial, final; assumptions=assumptions)
    apply_rule_to_target!(builder, registry, rule_id, direction, final)
    proof = certificate(builder)
    replay_certificate(proof, registry).valid || error("internal Area2 replay failure")
    return proof
end

function _area2_apply_first!(builder::ProofBuilder, registry::ProofRuleRegistry,
                             rule_id::Symbol, direction::Symbol=:forward)
    rule = registry.rules[rule_id]
    lhs, _ = _rule_sides(rule, direction)
    matches = find_matches(lhs, builder.current)
    isempty(matches) && error("no $(rule_id)/$(direction) occurrence in $(builder.theorem)")
    return apply_rule!(builder, registry, rule_id, direction, first(matches))
end

function _register_phase1_area2_lemmas!(registry::ProofRuleRegistry)
    phase1 = phase1_registry()
    for id in (:antipode_unit, :counit_antipode,
               :antipode_anti_multiplicative)
        proof = phase1.rules[id].certificate
        register_derived_rule!(registry, id, proof.initial, proof.expected_final,
                               proof)
    end
    for id in (:antipode_unit, :counit_antipode,
               :antipode_anti_multiplicative)
        _register_A_phase1_lemma!(registry, phase1, id)
    end
    return registry
end

function _inverse_opposite_antipode_certificates!(registry::ProofRuleRegistry)
    r = area2_algebra_registry()
    gen(op) = _area2_gen(r, op)
    proofs = OrderedDict{Symbol,ProofCertificate}()
    for object in (:U, :A), side in (:left, :right)
        suffix = object === :U ? "" : "_A"
        delta = object === :U ? :Delta : :Delta_A
        multiplication = object === :U ? :M : :M_A
        antipode = object === :U ? :S : :S_A
        inverse = object === :U ? :Sinv : :Sinv_A
        counit = object === :U ? :Epsilon : :Epsilon_A
        unit = object === :U ? :Eta : :Eta_A
        swap = _area2_perm([2, 1], [object, object])
        inverse_on_pair = side === :left ?
            tensor_diagrams(identity_diagram([object]), gen(inverse)) :
            tensor_diagrams(gen(inverse), identity_diagram([object]))
        initial = compose_diagrams(gen(delta), swap, inverse_on_pair,
                                   gen(multiplication))
        final = compose_diagrams(gen(counit), gen(unit))
        name = Symbol(:inverse_opposite_antipode_, side, suffix)
        builder = ProofBuilder(name, initial, final;
            assumptions=[:bijective_antipode])
        inserted = compose_diagrams(initial, gen(antipode), gen(inverse))
        apply_rule_to_target!(builder, registry,
                              Symbol(:inverse_antipode_, object, :_right),
                              :reverse, inserted)
        _area2_apply_first!(builder, registry,
            Symbol(:antipode_anti_multiplicative, suffix))
        _area2_apply_first!(builder, registry,
            Symbol(:inverse_antipode_, object, :_left))
        _area2_apply_first!(builder, registry,
            Symbol(side === :left ? :right_antipode : :left_antipode, suffix))
        _area2_apply_first!(builder, registry,
            object === :U ? :sinv_unit : :sinv_unit_A)
        proof = with_certificate_metadata(certificate(builder);
            creative_steps=[Dict(
                "step" => 1,
                "reason" => "insert S followed by S-inverse before antipode anti-multiplicativity",
            )])
        result = replay_certificate(proof, registry)
        result.valid || error("$(name) replay failed: $(result.reason)")
        register_derived_rule!(registry, name, initial, final, proof)
        proofs[name] = proof
    end
    return proofs
end

function _pair_inverse_antipode_certificate!(registry::ProofRuleRegistry)
    r = area2_algebra_registry()
    gen(op) = _area2_gen(r, op)
    initial = compose_diagrams(
        tensor_diagrams(identity_diagram([:A]), gen(:Sinv)), gen(:Eval_AU))
    inserted = compose_diagrams(tensor_diagrams(
        compose_diagrams(gen(:Sinv_A), gen(:S_A)), gen(:Sinv)), gen(:Eval_AU))
    final = compose_diagrams(
        tensor_diagrams(gen(:Sinv_A), identity_diagram([:U])), gen(:Eval_AU))
    builder = ProofBuilder(:pair_inverse_antipode, initial, final;
        assumptions=[:bijective_antipode])
    apply_rule_to_target!(builder, registry, :inverse_antipode_A_left,
                          :reverse, inserted)
    _area2_apply_first!(builder, registry, :pair_antipode)
    _area2_apply_first!(builder, registry, :inverse_antipode_U_left)
    proof = with_certificate_metadata(certificate(builder);
        creative_steps=[Dict(
            "step" => 1,
            "reason" => "insert inverse_A followed by S_A to transpose the inverse antipode across pairing",
        )])
    replay_certificate(proof, registry).valid || error(
        "inverse pairing antipode proof failed to replay")
    register_derived_rule!(registry, proof.theorem, initial, final, proof)
    return proof
end

function _inverse_antipode_unit_counit_certificates!(registry::ProofRuleRegistry)
    r = area2_algebra_registry()
    gen(op) = _area2_gen(r, op)
    specs = (
        (:counit_sinv, compose_diagrams(gen(:Sinv), gen(:Epsilon)),
            gen(:Epsilon), :counit_antipode, :inverse_antipode_U_left),
        (:sinv_unit, compose_diagrams(gen(:Eta), gen(:Sinv)),
            gen(:Eta), :antipode_unit, :inverse_antipode_U_right),
        (:counit_sinv_A, compose_diagrams(gen(:Sinv_A), gen(:Epsilon_A)),
            gen(:Epsilon_A), :counit_antipode_A, :inverse_antipode_A_left),
        (:sinv_unit_A, compose_diagrams(gen(:Eta_A), gen(:Sinv_A)),
            gen(:Eta_A), :antipode_unit_A, :inverse_antipode_A_right),
    )
    proofs = OrderedDict{Symbol,ProofCertificate}()
    for (name, lhs, rhs, phase1_rule, inverse_rule) in specs
        builder = ProofBuilder(name, lhs, rhs;
            assumptions=[:bijective_antipode])
        _area2_apply_first!(builder, registry, phase1_rule, :reverse)
        _area2_apply_first!(builder, registry, inverse_rule)
        proof = with_certificate_metadata(certificate(builder);
            creative_steps=[Dict(
                "step" => 1,
                "reason" => "reverse the phase-1 antipode unit/counit lemma to insert S before inverse cancellation",
            )])
        result = replay_certificate(proof, registry)
        result.valid || error("$(name) replay failed: $(result.reason)")
        register_derived_rule!(registry, name, lhs, rhs, proof)
        proofs[name] = proof
    end
    return proofs
end

"""Derive the two unit compatibilities of Kassel's cross relation by replay."""
function area2_cross_unit_certificates()
    registry = area2_dual_basis_registry()
    _register_phase1_area2_lemmas!(registry)
    auxiliary = _inverse_antipode_unit_counit_certificates!(registry)
    merge!(auxiliary, _inverse_opposite_antipode_certificates!(registry))
    auxiliary[:pair_inverse_antipode] =
        _pair_inverse_antipode_certificate!(registry)
    proofs = OrderedDict{Symbol,ProofCertificate}()
    for part in (:U, :A)
        eq = double_cross_unit_equation(part)
        builder = ProofBuilder(eq.name, eq.lhs.diagram, eq.rhs.diagram;
            assumptions=[:bijective_antipode])
        _area2_apply_first!(builder, registry, :double_cross_relation)
        if part === :U
            for _ in 1:2
                _area2_apply_first!(builder, registry, :delta_unit_A)
            end
            for _ in 1:2
                _area2_apply_first!(builder, registry, :pair_unit_A)
            end
            _area2_apply_first!(builder, registry, :counit_sinv)
            _area2_apply_first!(builder, registry, :right_counit)
            _area2_apply_first!(builder, registry, :left_counit)
        else
            for _ in 1:2
                _area2_apply_first!(builder, registry, :delta_unit)
            end
            _area2_apply_first!(builder, registry, :sinv_unit)
            for _ in 1:2
                _area2_apply_first!(builder, registry, :pair_unit_U)
            end
            _area2_apply_first!(builder, registry, :right_counit_A)
            _area2_apply_first!(builder, registry, :left_counit_A)
        end
        proof = certificate(builder)
        result = replay_certificate(proof, registry)
        result.valid || error("$(eq.name) replay failed: $(result.reason) $(result.message)")
        register_derived_rule!(registry, eq.name, eq.lhs.diagram,
                               eq.rhs.diagram, proof)
        proofs[eq.name] = proof
    end
    return registry, merge(auxiliary, proofs)
end

"""Replay the dual-basis and snake reduction of the A-side cross term."""
function area2_quasitriangular_a_expansion(; registry=nothing,
                                           unit_proofs=nothing)
    if registry === nothing || unit_proofs === nothing
        registry, unit_proofs = area2_quasitriangular_unit_reductions()
    end
    initial = unit_proofs[:R_delta_A_lhs_unit_reduction].expected_final
    builder = ProofBuilder(:R_delta_A_lhs_dual_basis_expansion,
        initial, initial; assumptions=[:bijective_antipode])
    _area2_apply_first!(builder, registry, :double_cross_relation)
    for _ in 1:2
        _area2_apply_first!(builder, registry, :dual_delta_product)
    end
    _area2_apply_first!(builder, registry, :snake_UA_A)
    _area2_apply_first!(builder, registry, :pair_inverse_antipode)
    _area2_apply_first!(builder, registry, :snake_UA_A)
    builder.expected_final = clone_diagram(builder.current)
    proof = certificate(builder)
    replay_certificate(proof, registry).valid || error(
        "A cross expansion failed to replay")
    return registry, proof
end

"""Replay the unit/cross simplification of each quasitriangularity endpoint."""
function area2_quasitriangular_unit_reductions(; registry=nothing)
    if registry === nothing
        registry, _ = area2_cross_unit_certificates()
    end
    proofs = OrderedDict{Symbol,ProofCertificate}()
    rules = (:cross_unit_U, :cross_unit_A, :left_unit, :right_unit,
             :left_unit_A, :right_unit_A)
    for part in (:U, :A)
        equation = double_quasitriangular_equation(part)
        for (side, initial) in ((:lhs, equation.lhs.diagram),
                                (:rhs, equation.rhs.diagram))
            name = Symbol(:R_delta_, part, :_, side, :_unit_reduction)
            builder = ProofBuilder(name, initial, initial;
                assumptions=[:bijective_antipode])
            for _ in 1:30
                selected = findfirst(id -> !isempty(find_matches(
                    registry.rules[id].lhs, builder.current)), rules)
                selected === nothing && break
                _area2_apply_first!(builder, registry, rules[selected])
            end
            builder.expected_final = clone_diagram(builder.current)
            proof = certificate(builder)
            result = replay_certificate(proof, registry)
            result.valid || error("$(name) replay failed: $(result.reason)")
            proofs[name] = proof
        end
    end
    return registry, proofs
end

"""Replay dual-basis expansion of the remaining U-side cross term."""
function area2_quasitriangular_u_expansion(; registry=nothing,
                                           unit_proofs=nothing)
    if registry === nothing || unit_proofs === nothing
        registry, unit_proofs = area2_quasitriangular_unit_reductions()
    end
    initial = unit_proofs[:R_delta_U_rhs_unit_reduction].expected_final
    builder = ProofBuilder(:R_delta_U_rhs_dual_basis_expansion,
        initial, initial; assumptions=[:bijective_antipode])
    _area2_apply_first!(builder, registry, :double_cross_relation)
    for _ in 1:2
        _area2_apply_first!(builder, registry, :dual_product_delta)
    end
    for _ in 1:2
        _area2_apply_first!(builder, registry, :snake_UA_U)
    end
    builder.expected_final = clone_diagram(builder.current)
    proof = certificate(builder)
    result = replay_certificate(proof, registry)
    result.valid || error("U cross expansion replay failed: $(result.reason)")
    return registry, proof
end

"""Expose a proved inverse-antipode cancellation by associativity rewrites."""
function area2_quasitriangular_u_cancellation(; registry=nothing,
                                              expansion=nothing)
    if registry === nothing || expansion === nothing
        registry, expansion = area2_quasitriangular_u_expansion()
    end
    initial = expansion.expected_final
    moves = ((:coassociativity, :forward),
             (:coassociativity, :reverse),
             (:associativity, :forward),
             (:associativity, :reverse))
    goals = (:inverse_opposite_antipode_left,
             :inverse_opposite_antipode_right)
    queue = [(clone_diagram(initial), Tuple{Symbol,Symbol,DiagramMatch}[])]
    seen = Set([diagram_equivalence_hash(initial)])
    cursor = 1
    while cursor <= length(queue) && length(queue) <= 500
        current, path = queue[cursor]
        cursor += 1
        for goal in goals
            matches = find_matches(registry.rules[goal].lhs, current)
            isempty(matches) && continue
            builder = ProofBuilder(:R_delta_U_rhs_antipode_cancellation,
                initial, initial; assumptions=[:bijective_antipode])
            for (id, direction, location) in path
                apply_rule!(builder, registry, id, direction, location)
            end
            apply_rule!(builder, registry, goal, :forward, first(matches))
            builder.expected_final = clone_diagram(builder.current)
            proof = certificate(builder)
            replay_certificate(proof, registry).valid || error(
                "inverse-antipode cancellation certificate failed to replay")
            return registry, proof
        end
        length(path) >= 6 && continue
        for (id, direction) in moves
            lhs, rhs = _rule_sides(registry.rules[id], direction)
            for location in find_matches(lhs, current)
                next = rewrite_diagram(current, lhs, rhs, location)
                digest = diagram_equivalence_hash(next)
                digest in seen && continue
                push!(seen, digest)
                push!(queue, (next, vcat(path, [(id, direction, location)])))
            end
        end
    end
    error("no inverse-antipode cancellation exposed in $(length(queue)) reassociations")
end

"""Expose the corresponding A-side inverse-antipode cancellation."""
function area2_quasitriangular_a_cancellation(; registry=nothing,
                                              expansion=nothing)
    if registry === nothing || expansion === nothing
        registry, expansion = area2_quasitriangular_a_expansion()
    end
    initial = expansion.expected_final
    moves = ((:coassociativity_A, :forward),
             (:coassociativity_A, :reverse),
             (:associativity_A, :forward),
             (:associativity_A, :reverse))
    goals = (:inverse_opposite_antipode_left_A,
             :inverse_opposite_antipode_right_A)
    queue = [(clone_diagram(initial), Tuple{Symbol,Symbol,DiagramMatch}[])]
    seen = Set([diagram_equivalence_hash(initial)])
    cursor = 1
    while cursor <= length(queue) && length(queue) <= 500
        current, path = queue[cursor]
        cursor += 1
        for goal in goals
            matches = find_matches(registry.rules[goal].lhs, current)
            isempty(matches) && continue
            builder = ProofBuilder(:R_delta_A_lhs_antipode_cancellation,
                initial, initial; assumptions=[:bijective_antipode])
            for (id, direction, location) in path
                apply_rule!(builder, registry, id, direction, location)
            end
            apply_rule!(builder, registry, goal, :forward, first(matches))
            builder.expected_final = clone_diagram(builder.current)
            proof = certificate(builder)
            replay_certificate(proof, registry).valid || error(
                "A inverse-antipode cancellation certificate failed to replay")
            return registry, proof
        end
        length(path) >= 6 && continue
        for (id, direction) in moves
            lhs, rhs = _rule_sides(registry.rules[id], direction)
            for location in find_matches(lhs, current)
                next = rewrite_diagram(current, lhs, rhs, location)
                digest = diagram_equivalence_hash(next)
                digest in seen && continue
                push!(seen, digest)
                push!(queue, (next, vcat(path, [(id, direction, location)])))
            end
        end
    end
    error("no A inverse-antipode cancellation exposed in $(length(queue)) reassociations")
end

"""Compose the proved U-side reductions and simplify the exposed units."""
function area2_quasitriangular_u_alignment(; registry=nothing, units=nothing)
    if registry === nothing || units === nothing
        registry, units = area2_quasitriangular_unit_reductions()
    end
    _, expansion = area2_quasitriangular_u_expansion(
        registry=registry, unit_proofs=units)
    _, cancellation = area2_quasitriangular_u_cancellation(
        registry=registry, expansion=expansion)
    rhs = double_quasitriangular_equation(:U).rhs.diagram
    builder = ProofBuilder(:R_delta_U_rhs_to_lhs_reduction,
        rhs, rhs; assumptions=[:bijective_antipode])
    for proof in (units[:R_delta_U_rhs_unit_reduction], expansion, cancellation)
        for step in proof.steps
            apply_rule!(builder, registry, step.rule_id, step.direction,
                        step.location)
        end
    end
    for _ in 1:30
        selected = nothing
        for id in (:left_unit, :right_unit, :left_counit, :right_counit,
                   :epsilon_unit)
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
        "U quasitriangularity alignment failed to replay")
    aligned = diagram_isomorphic(builder.current,
        units[:R_delta_U_lhs_unit_reduction].expected_final)
    return registry, units, proof, aligned
end

"""Prove `R Δ(x)=Δᵒᵖ(x) R` on the U generators, in reverse replay direction."""
function area2_quasitriangular_u_certificate(; registry=nothing, units=nothing)
    registry, units, aligned, matches = area2_quasitriangular_u_alignment(
        registry=registry, units=units)
    matches || error("U quasitriangularity normal forms do not agree")
    target_equation = double_quasitriangular_equation(:U)
    builder = ProofBuilder(:R_delta_U,
        target_equation.rhs.diagram, target_equation.lhs.diagram;
        assumptions=[:bijective_antipode])
    for step in aligned.steps
        apply_rule!(builder, registry, step.rule_id, step.direction,
                    step.location)
    end
    lhs_reduction = units[:R_delta_U_lhs_unit_reduction]
    states = replay_certificate(lhs_reduction, registry).states
    for index in length(lhs_reduction.steps):-1:1
        step = lhs_reduction.steps[index]
        opposite = step.direction === :forward ? :reverse : :forward
        apply_rule_to_target!(builder, registry, step.rule_id, opposite,
                              states[index])
    end
    proof = with_certificate_metadata(certificate(builder);
        creative_steps=[
            Dict("steps" => [10, 11, 12],
                 "reason" => "reassociate coproduct and product to expose the proved inverse-opposite antipode cancellation"),
            Dict("steps" => collect(16:20),
                 "reason" => "reverse the independently replayed unit reduction to recover the original endpoint"),
        ])
    result = replay_certificate(proof, registry)
    result.valid || error("U quasitriangularity proof failed: $(result.reason)")
    register_derived_rule!(registry, :R_delta_U, proof.initial,
                           proof.expected_final, proof)
    return registry, proof
end

"""Compose the A-side reductions and compare with its opposite endpoint."""
function area2_quasitriangular_a_alignment(; registry=nothing, units=nothing)
    if registry === nothing || units === nothing
        registry, units = area2_quasitriangular_unit_reductions()
    end
    _, expansion = area2_quasitriangular_a_expansion(
        registry=registry, unit_proofs=units)
    _, cancellation = area2_quasitriangular_a_cancellation(
        registry=registry, expansion=expansion)
    lhs = double_quasitriangular_equation(:A).lhs.diagram
    builder = ProofBuilder(:R_delta_A_lhs_to_rhs_reduction,
        lhs, lhs; assumptions=[:bijective_antipode])
    for proof in (units[:R_delta_A_lhs_unit_reduction], expansion, cancellation)
        for step in proof.steps
            apply_rule!(builder, registry, step.rule_id, step.direction,
                        step.location)
        end
    end
    for _ in 1:30
        selected = nothing
        for id in (:left_unit_A, :right_unit_A,
                   :left_counit_A, :right_counit_A, :epsilon_unit_A)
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
        "A quasitriangularity alignment failed to replay")
    aligned = diagram_isomorphic(builder.current,
        units[:R_delta_A_rhs_unit_reduction].expected_final)
    return registry, units, proof, aligned
end

"""Prove `R Δ(f)=Δᵒᵖ(f) R` on the A generators."""
function area2_quasitriangular_a_certificate(; registry=nothing, units=nothing)
    registry, units, aligned, matches = area2_quasitriangular_a_alignment(
        registry=registry, units=units)
    matches || error("A quasitriangularity normal forms do not agree")
    target_equation = double_quasitriangular_equation(:A)
    builder = ProofBuilder(:R_delta_A,
        target_equation.lhs.diagram, target_equation.rhs.diagram;
        assumptions=[:bijective_antipode])
    for step in aligned.steps
        apply_rule!(builder, registry, step.rule_id, step.direction,
                    step.location)
    end
    rhs_reduction = units[:R_delta_A_rhs_unit_reduction]
    states = replay_certificate(rhs_reduction, registry).states
    for index in length(rhs_reduction.steps):-1:1
        step = rhs_reduction.steps[index]
        opposite = step.direction === :forward ? :reverse : :forward
        apply_rule_to_target!(builder, registry, step.rule_id, opposite,
                              states[index])
    end
    proof = with_certificate_metadata(certificate(builder);
        creative_steps=[
            Dict("steps" => [11, 12, 13],
                 "reason" => "reassociate coproduct and product to expose the proved inverse-opposite antipode cancellation"),
            Dict("steps" => collect(17:21),
                 "reason" => "reverse the independently replayed unit reduction to recover the original endpoint"),
        ])
    result = replay_certificate(proof, registry)
    result.valid || error("A quasitriangularity proof failed: $(result.reason)")
    register_derived_rule!(registry, :R_delta_A, proof.initial,
                           proof.expected_final, proof)
    return registry, proof
end

function _r_inverse_certificate(registry; left::Bool)
    r = area2_algebra_registry()
    pairs = _dual_basis_diagrams()
    db_lhs, db_rhs = pairs[:dual_delta_product]
    idu, ida = identity_diagram([:U]), identity_diagram([:A])
    antipode = _area2_gen(r, :S)
    placement = left ? tensor_diagrams(antipode, idu, ida) :
                       tensor_diagrams(idu, antipode, ida)
    multiplication = tensor_diagrams(_area2_gen(r, :M), ida)
    initial = compose_diagrams(db_rhs, placement, multiplication;
        id=left ? :Rinv_R : :R_Rinv)
    after_dual = compose_diagrams(db_lhs, placement, multiplication)
    antipode_eq = left ? left_antipode_equation() : right_antipode_equation()
    after_antipode = compose_diagrams(_area2_gen(r, :Coev_UA),
        tensor_diagrams(antipode_eq.rhs.diagram, ida))
    final = tensor_diagrams(_area2_gen(r, :Eta), _area2_gen(r, :Eta_A);
        id=:unit_U_tensor_unit_A)

    builder = ProofBuilder(left ? :R_inverse_left : :R_inverse_right,
        initial, final)
    apply_rule_to_target!(builder, registry, :dual_delta_product, :reverse,
        after_dual)
    apply_rule_to_target!(builder, registry, antipode_eq.name, :forward,
        after_antipode)
    apply_rule_to_target!(builder, registry, :dual_counit_unit_A, :forward,
        final)
    proof = with_certificate_metadata(certificate(builder);
        creative_steps=[Dict(
            "step" => 1,
            "reason" => "reverse the canonical dual-basis coproduct identity before antipode contraction",
        )])
    result = replay_certificate(proof, registry)
    result.valid || error("R inverse certificate failed: $(result.reason) $(result.message)")
    return proof
end

function _r_antipode_invariance_certificate(registry)
    r = area2_algebra_registry()
    coev = _area2_gen(r, :Coev_UA)
    initial = compose_diagrams(coev,
        tensor_diagrams(_area2_gen(r, :S), _area2_gen(r, :Sinv_A));
        id=:S_tensor_S_of_R)
    after_dual = compose_diagrams(coev,
        tensor_diagrams(identity_diagram([:U]),
            compose_diagrams(_area2_gen(r, :S_A), _area2_gen(r, :Sinv_A))))
    final = coev
    builder = ProofBuilder(:R_antipode_invariant, initial, final;
        assumptions=[:bijective_antipode])
    apply_rule_to_target!(builder, registry, :dual_antipode, :forward, after_dual)
    apply_rule_to_target!(builder, registry, :inverse_antipode_A_right, :forward, final)
    proof = certificate(builder)
    result = replay_certificate(proof, registry)
    result.valid || error("R antipode certificate failed: $(result.reason) $(result.message)")
    return proof
end

"""Machine-replayed dual-basis certificates available before the double cross relation."""
function area2_universal_certificates()
    registry = area2_dual_basis_registry()
    pairs = _dual_basis_diagrams()
    proofs = OrderedDict{Symbol,ProofCertificate}()
    proofs[:R_delta_left] = _one_step_certificate(:R_delta_left,
        pairs[:dual_delta_product]..., registry, :dual_delta_product)
    proofs[:R_delta_right] = _one_step_certificate(:R_delta_right,
        pairs[:dual_product_delta]..., registry, :dual_product_delta)
    proofs[:R_antipode_transpose] = _one_step_certificate(:R_antipode_transpose,
        pairs[:dual_antipode]..., registry, :dual_antipode)
    proofs[:R_inverse_left] = _r_inverse_certificate(registry; left=true)
    proofs[:R_inverse_right] = _r_inverse_certificate(registry; left=false)
    proofs[:R_antipode_invariant] = _r_antipode_invariance_certificate(registry)
    return registry, proofs
end

"""Exact group algebra Q[S3], used only as a rule-registration diagnostic."""
function symmetric_group_algebra_provider()
    elements = [(a, b, c) for a in 1:3 for b in 1:3 for c in 1:3
                if length(Set((a, b, c))) == 3]
    index = Dict(element => i for (i, element) in enumerate(elements))
    compose_perm(p, q) = (p[q[1]], p[q[2]], p[q[3]])
    inverse_perm(p) = ntuple(i -> findfirst(==(i), p), 3)
    d = length(elements)
    T = Rational{Int}
    M = zeros(T, d, d, d)
    Delta = zeros(T, d, d, d)
    S = zeros(T, d, d)
    Eta = zeros(T, d)
    Epsilon = ones(T, d)
    for i in 1:d, j in 1:d
        M[i, j, index[compose_perm(elements[i], elements[j])]] = 1
    end
    for i in 1:d
        Delta[i, i, i] = 1
        S[i, index[inverse_perm(elements[i])]] = 1
    end
    Eta[index[(1, 2, 3)]] = 1
    basis = :S3_group_basis
    tensors = OrderedDict(
        :M => StructureTensor(:M, basis, M, 2, 1),
        :Delta => StructureTensor(:Delta, basis, Delta, 1, 2),
        :S => StructureTensor(:S, basis, S, 1, 1),
        :Eta => StructureTensor(:Eta, basis, Eta, 0, 1),
        :Epsilon => StructureTensor(:Epsilon, basis, Epsilon, 1, 0),
    )
    return TableHopfProvider(basis, d; tensors=tensors,
        metadata=Dict("algebra" => "Q[S3]", "diagnostic_only" => true))
end
