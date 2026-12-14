"""Coordinate equations for the double operations used by the universal bead value.

The left sides name operations on the D wire.  The right sides expand them
in Kassel IX.4 normal coordinates A⊗U. The suite includes defining formulas
and compatibility/inverse identities; `area2_bead_registry` derives the latter
from conservative operator definitions. They are not tangle-relation rules.
The last equation defines the
orientation-reversing bead transport of Hab06 §7.3, Figs. placing4--5.
"""
function area2_bead_definition_suite()
    r = area2_tangle_registry()
    gen(op) = _area2_gen(r, op)
    pack = gen(:Pack_D)
    pairs = OrderedDict{Symbol,Tuple{TensorDiagram,TensorDiagram}}()
    pairs[:double_embed_U_bead] = (gen(:Embed_U),
        compose_diagrams(tensor_diagrams(gen(:Eta_A), identity_diagram([:U])), pack))
    pairs[:double_embed_A_bead] = (gen(:Embed_A),
        compose_diagrams(tensor_diagrams(identity_diagram([:A]), gen(:Eta)), pack))
    pairs[:double_unit_bead] = (gen(:Eta_D),
        compose_diagrams(tensor_diagrams(gen(:Eta_A), gen(:Eta)), pack))
    pairs[:double_product_bead] = (
        compose_diagrams(tensor_diagrams(pack, pack), gen(:Mul_D)),
        compose_diagrams(double_normal_product(), pack))
    # S_D(a u)=S_D(u) S_D(a); on A^cop the antipode is S_A^{-1}.
    pairs[:double_antipode_bead] = (
        compose_diagrams(pack, gen(:Antipode_D)),
        compose_diagrams(_area2_perm([2, 1], [:A, :U]),
            tensor_diagrams(gen(:S), gen(:Sinv_A)),
            gen(:Cross_UA), pack))
    pairs[:double_inverse_antipode_bead] = (
        compose_diagrams(pack, gen(:AntipodeInv_D)),
        compose_diagrams(_area2_perm([2, 1], [:A, :U]),
            tensor_diagrams(gen(:Sinv), gen(:S_A)),
            gen(:Cross_UA), pack))
    pairs[:double_inverse_antipode_D_right] = (
        compose_diagrams(gen(:Antipode_D), gen(:AntipodeInv_D)),
        identity_diagram([:D]))
    pairs[:double_inverse_antipode_D_left] = (
        compose_diagrams(gen(:AntipodeInv_D), gen(:Antipode_D)),
        identity_diagram([:D]))
    # The coalgebra of D(U) is A^cop ⊗ U, independently of its cross product.
    pairs[:double_coproduct_bead] = (
        compose_diagrams(pack, gen(:Delta_D)),
        compose_diagrams(tensor_diagrams(gen(:Delta_A), gen(:Delta)),
            _area2_perm([2, 3, 1, 4], [:A, :A, :U, :U]),
            tensor_diagrams(pack, pack)))
    pairs[:double_counit_bead] = (
        compose_diagrams(pack, gen(:Epsilon_D)),
        tensor_diagrams(gen(:Epsilon_A), gen(:Epsilon)))
    for (part, embed, delta, epsilon, order) in (
        (:U, :Embed_U, :Delta, :Epsilon, [1, 2]),
        (:A, :Embed_A, :Delta_A, :Epsilon_A, [2, 1]))
        delta_rhs = compose_diagrams(gen(delta),
            _area2_perm(order, part === :U ? [:U, :U] : [:A, :A]),
            tensor_diagrams(gen(embed), gen(embed)))
        pairs[Symbol(:double_coproduct_embed_, part)] =
            (compose_diagrams(gen(embed), gen(:Delta_D)), delta_rhs)
        pairs[Symbol(:double_counit_embed_, part)] =
            (compose_diagrams(gen(embed), gen(:Epsilon_D)), gen(epsilon))
    end
    pairs[:turn_transport_bead] = (gen(:TurnTransport_D), gen(:Antipode_D))
    return AxiomSuite(:area2_bead_definitions, [
        DiagramEquation(id, document(lhs), document(rhs);
            category=:double_structure_definition, formula="",
            source=id === :turn_transport_bead ?
                "Hab06 §7.3, Figs. placing4--5: upward bead uses S_D" :
                "Kas95 IX.4: D(U)=A^cop bowtie U; tensor coalgebra and (4.5) product in A⊗U coordinates")
        for (id, (lhs, rhs)) in pairs])
end

"""Concrete D(U) structure in the basis (f^a,e_u), for diagnostics only."""
function _area2_double_numeric_maps(provider::AbstractHopfAlgProvider)
    n = basis_dimension(provider)
    T = eltype(structure_tensor(provider, :M).data)
    M = structure_tensor(provider, :M).data
    Delta = structure_tensor(provider, :Delta).data
    S = structure_tensor(provider, :S).data
    Sinv = inv(Matrix(S))
    Sinv_A = permutedims(Sinv, (2, 1))
    S_A = permutedims(S, (2, 1))
    eta = structure_tensor(provider, :Eta).data
    epsilon = structure_tensor(provider, :Epsilon).data
    cross = _cross_tensor(provider; inverse=true)
    index(a, u) = (a - 1) * n + u
    N = n * n
    unit = zeros(T, N)
    product = zeros(T, N, N, N)
    antipode = zeros(T, N, N)
    inverse_antipode = zeros(T, N, N)
    coproduct = zeros(T, N, N, N)
    counit = zeros(T, N)
    for a in 1:n, u in 1:n
        unit[index(a, u)] = epsilon[a] * eta[u]
        counit[index(a, u)] = eta[a] * epsilon[u]
        for b in 1:n, c in 1:n, v in 1:n, w in 1:n
            coproduct[index(a, u), index(b, v), index(c, w)] =
                M[c, b, a] * Delta[u, v, w]
        end
        for b in 1:n, v in 1:n, c in 1:n, w in 1:n
            coefficient = cross[u, b, c, w]
            iszero(coefficient) && continue
            for d in 1:n, z in 1:n
                product[index(a, u), index(b, v), index(d, z)] +=
                    coefficient * Delta[d, a, c] * M[w, v, z]
            end
        end
        for w in 1:n, c in 1:n
            forward = S[u, w] * Sinv_A[a, c]
            backward = Sinv[u, w] * S_A[a, c]
            iszero(forward) && iszero(backward) && continue
            for d in 1:n, z in 1:n
                antipode[index(a, u), index(d, z)] +=
                    forward * cross[w, c, d, z]
                inverse_antipode[index(a, u), index(d, z)] +=
                    backward * cross[w, c, d, z]
            end
        end
    end
    return (; unit, product, antipode, inverse_antipode, coproduct, counit,
            index, n, N, M, Delta, cross, S, Sinv, S_A, Sinv_A, eta, epsilon)
end

"""Exact finite diagnostics for the bead coordinate equations on C2, H4, Q[S3].

These check the coordinate maps and named operator placement, not an
unrestricted theorem.  In particular no ribbon element is selected here.
"""
const _AREA2_BEAD_CHECK_CACHE = Ref{Any}(nothing)

function area2_bead_registration_checks(; suite=nothing, providers=nothing)
    default = suite === nothing && providers === nothing
    default && _AREA2_BEAD_CHECK_CACHE[] !== nothing &&
        return deepcopy(_AREA2_BEAD_CHECK_CACHE[])
    suite === nothing && (suite = area2_bead_definition_suite())
    providers === nothing && (providers = AbstractHopfAlgProvider[
        cyclic_group_algebra_provider(2), sweedler_h4_provider(),
        symmetric_group_algebra_provider()])
    expected = Set((:double_embed_U_bead, :double_embed_A_bead,
                    :double_unit_bead, :double_product_bead,
                    :double_antipode_bead, :double_inverse_antipode_bead,
                    :double_inverse_antipode_D_right,
                    :double_inverse_antipode_D_left,
                    :double_coproduct_bead, :double_counit_bead,
                    :double_coproduct_embed_U, :double_coproduct_embed_A,
                    :double_counit_embed_U, :double_counit_embed_A,
                    :turn_transport_bead))
    Set(keys(suite.equations)) == expected || throw(RuleRegistrationError(
        :bead_definition_catalog, "bead definition catalog changed"))
    r = area2_tangle_registry()
    gen(op) = _area2_gen(r, op)
    coordinate_rhs = OrderedDict{Symbol,TensorDiagram}(
        :double_embed_U_bead => tensor_diagrams(gen(:Eta_A), identity_diagram([:U])),
        :double_embed_A_bead => tensor_diagrams(identity_diagram([:A]), gen(:Eta)),
        :double_unit_bead => tensor_diagrams(gen(:Eta_A), gen(:Eta)),
        :double_product_bead => double_normal_product(),
        :double_antipode_bead => compose_diagrams(
            _area2_perm([2, 1], [:A, :U]),
            tensor_diagrams(gen(:S), gen(:Sinv_A)), gen(:Cross_UA)),
        :double_inverse_antipode_bead => compose_diagrams(
            _area2_perm([2, 1], [:A, :U]),
            tensor_diagrams(gen(:Sinv), gen(:S_A)), gen(:Cross_UA)),
        :double_coproduct_bead => compose_diagrams(
            tensor_diagrams(gen(:Delta_A), gen(:Delta)),
            _area2_perm([2, 3, 1, 4], [:A, :A, :U, :U]),
            tensor_diagrams(gen(:Pack_D), gen(:Pack_D))),
    )
    structural = Dict(id => diagram_isomorphic(suite.equations[id].rhs.diagram,
        id === :double_coproduct_bead ? rhs :
        compose_diagrams(rhs, gen(:Pack_D))) for (id, rhs) in coordinate_rhs)
    structural[:double_counit_bead] = diagram_isomorphic(
        suite.equations[:double_counit_bead].rhs.diagram,
        tensor_diagrams(gen(:Epsilon_A), gen(:Epsilon)))
    for part in (:U, :A)
        embed = part === :U ? :Embed_U : :Embed_A
        delta = part === :U ? :Delta : :Delta_A
        eps = part === :U ? :Epsilon : :Epsilon_A
        objects = part === :U ? [:U, :U] : [:A, :A]
        structural[Symbol(:double_coproduct_embed_, part)] = diagram_isomorphic(
            suite.equations[Symbol(:double_coproduct_embed_, part)].rhs.diagram,
            compose_diagrams(gen(delta),
                _area2_perm(part === :U ? [1, 2] : [2, 1], objects),
                tensor_diagrams(gen(embed), gen(embed))))
        structural[Symbol(:double_counit_embed_, part)] = diagram_isomorphic(
            suite.equations[Symbol(:double_counit_embed_, part)].rhs.diagram,
            gen(eps))
    end
    turn = suite.equations[:turn_transport_bead]
    structural[:turn_transport_bead] =
        diagram_isomorphic(turn.lhs.diagram, gen(:TurnTransport_D))
    turn_rhs = only(values(turn.rhs.diagram.vertices)).operator
    reports = Area2RegistrationCheck[]
    for provider in providers
        maps = _area2_double_numeric_maps(provider)
        (; unit, product, antipode, inverse_antipode, coproduct, counit,
           index, n, N, M, Delta, cross, S, Sinv, S_A, Sinv_A,
           eta, epsilon) = maps
        T = eltype(unit)
        checks = Dict{Symbol,Bool}()
        checks[:double_embed_U_bead] = structural[:double_embed_U_bead] &&
            all(sum(eta[v] * epsilon[a] * (u == v ? one(T) : zero(T))
                    for v in 1:n) == unit[index(a, u)]
                for a in 1:n for u in 1:n)
        checks[:double_embed_A_bead] = structural[:double_embed_A_bead] &&
            all(sum(epsilon[b] * (a == b ? one(T) : zero(T)) * eta[u]
                    for b in 1:n) == unit[index(a, u)]
                for a in 1:n for u in 1:n)
        checks[:double_unit_bead] = structural[:double_unit_bead] &&
            all(unit[index(a, u)] == epsilon[a] * eta[u]
                for a in 1:n for u in 1:n)
        checks[:double_product_bead] = structural[:double_product_bead] &&
            all(product[index(a, u), index(b, v), index(d, z)] ==
                sum(Delta[d, a, c] * cross[u, b, c, w] * M[w, v, z]
                    for c in 1:n for w in 1:n)
                for a in 1:n for u in 1:n for b in 1:n for v in 1:n
                for d in 1:n for z in 1:n)
        checks[:double_product_bead] = all(begin
            left = sum(unit[k] * product[k, i, j] for k in 1:N)
            right = sum(product[i, k, j] * unit[k] for k in 1:N)
            left == right == (i == j ? one(eltype(unit)) : zero(eltype(unit)))
        end for i in 1:N for j in 1:N) && checks[:double_product_bead]
        checks[:double_antipode_bead] = structural[:double_antipode_bead] &&
            all(antipode[index(a, u), index(d, z)] ==
                sum(S[u, w] * Sinv_A[a, c] * cross[w, c, d, z]
                    for w in 1:n for c in 1:n)
                for a in 1:n for u in 1:n for d in 1:n for z in 1:n)
        checks[:double_antipode_bead] &= all(begin
            u_image = sum(epsilon[a] * antipode[index(a, u), index(b, v)]
                for a in 1:n)
            a_image = sum(eta[w] * antipode[index(u, w), index(b, v)]
                for w in 1:n)
            u_image == epsilon[b] * S[u, v] &&
                a_image == Sinv_A[u, b] * eta[v]
        end for u in 1:n for b in 1:n for v in 1:n)
        checks[:double_inverse_antipode_bead] =
            structural[:double_inverse_antipode_bead] &&
            all(inverse_antipode[index(a, u), index(d, z)] ==
                sum(Sinv[u, w] * S_A[a, c] * cross[w, c, d, z]
                    for w in 1:n for c in 1:n)
                for a in 1:n for u in 1:n for d in 1:n for z in 1:n)
        checks[:double_inverse_antipode_bead] &= all(begin
            u_image = sum(epsilon[a] * inverse_antipode[index(a, u), index(b, v)]
                for a in 1:n)
            a_image = sum(eta[w] * inverse_antipode[index(u, w), index(b, v)]
                for w in 1:n)
            u_image == epsilon[b] * Sinv[u, v] &&
                a_image == S_A[u, b] * eta[v]
        end for u in 1:n for b in 1:n for v in 1:n)
        checks[:double_inverse_antipode_bead] &=
            antipode * inverse_antipode == Matrix{eltype(unit)}(I, N, N) &&
            inverse_antipode * antipode == Matrix{eltype(unit)}(I, N, N)
        checks[:double_inverse_antipode_D_right] =
            diagram_isomorphic(suite.equations[:double_inverse_antipode_D_right].lhs.diagram,
                compose_diagrams(gen(:Antipode_D), gen(:AntipodeInv_D))) &&
            diagram_isomorphic(suite.equations[:double_inverse_antipode_D_right].rhs.diagram,
                identity_diagram([:D])) &&
            antipode * inverse_antipode == Matrix{T}(I, N, N)
        checks[:double_inverse_antipode_D_left] =
            diagram_isomorphic(suite.equations[:double_inverse_antipode_D_left].lhs.diagram,
                compose_diagrams(gen(:AntipodeInv_D), gen(:Antipode_D))) &&
            diagram_isomorphic(suite.equations[:double_inverse_antipode_D_left].rhs.diagram,
                identity_diagram([:D])) &&
            inverse_antipode * antipode == Matrix{T}(I, N, N)
        checks[:double_coproduct_bead] = structural[:double_coproduct_bead] &&
            all(coproduct[index(a, u), index(b, v), index(c, w)] ==
                M[c, b, a] * Delta[u, v, w]
                for a in 1:n for u in 1:n for b in 1:n for v in 1:n
                for c in 1:n for w in 1:n)
        checks[:double_counit_bead] = structural[:double_counit_bead] &&
            all(counit[index(a, u)] == eta[a] * epsilon[u]
                for a in 1:n for u in 1:n)
        # These inspect the generator restrictions of the independently
        # constructed D coalgebra; the A restriction must reverse its legs.
        checks[:double_coproduct_embed_U] =
            structural[:double_coproduct_embed_U] && all(
                sum(epsilon[a] * coproduct[index(a, u), index(b, v), index(c, w)]
                    for a in 1:n) == epsilon[b] * epsilon[c] * Delta[u, v, w]
                for u in 1:n for b in 1:n for v in 1:n
                for c in 1:n for w in 1:n)
        checks[:double_coproduct_embed_A] =
            structural[:double_coproduct_embed_A] && all(
                sum(eta[u] * coproduct[index(a, u), index(b, v), index(c, w)]
                    for u in 1:n) == M[c, b, a] * eta[v] * eta[w]
                for a in 1:n for b in 1:n for v in 1:n
                for c in 1:n for w in 1:n)
        checks[:double_counit_embed_U] =
            structural[:double_counit_embed_U] && all(
                sum(epsilon[a] * counit[index(a, u)] for a in 1:n) == epsilon[u]
                for u in 1:n)
        checks[:double_counit_embed_A] =
            structural[:double_counit_embed_A] && all(
                sum(eta[u] * counit[index(a, u)] for u in 1:n) == eta[a]
                for a in 1:n)
        # Transport_D is interpreted by the same computed S_D map.  The
        # equation's diagram is also checked for the exact named operators.
        transported = turn_rhs === :Antipode_D ? antipode :
            turn_rhs === :AntipodeInv_D ? inverse_antipode : nothing
        checks[:turn_transport_bead] = structural[:turn_transport_bead] &&
            transported !== nothing && transported == antipode
        for id in keys(suite.equations)
            holds = checks[id]
            push!(reports, Area2RegistrationCheck(id, basis_id(provider), true,
                holds, holds ? :equal : :numeric_mismatch))
        end
    end
    default && (_AREA2_BEAD_CHECK_CACHE[] = deepcopy(reports))
    return reports
end

"""Define the D operators on the A⊗U vector-space coordinates.

The two Pack_D/Unpack_D equations declare the coordinate isomorphism. Every
remaining left side is a fresh bare generator, so none of the coordinate
formulas assumes a double-structure identity. The product and tensor
coalgebra coordinates follow Kas95 IX.4 (4.5); the antipode coordinates are
the formulas recorded in `area2_bead_definition_suite()`.
"""
function _area2_register_packed_double!(registry::ProofRuleRegistry)
    r = area2_tangle_registry()
    gen(op) = _area2_gen(r, op)
    pack, unpack = gen(:Pack_D), gen(:Unpack_D)
    register_declared_equation!(registry, :pack_unpack_D,
        compose_diagrams(pack, unpack), identity_diagram([:A, :U]);
        role=:type_isomorphism)
    register_declared_equation!(registry, :unpack_pack_D,
        compose_diagrams(unpack, pack), identity_diagram([:D]);
        role=:type_isomorphism)

    suite = area2_bead_definition_suite()
    for id in (:double_embed_U_bead, :double_embed_A_bead, :double_unit_bead)
        _register_definition_equation!(registry, suite.equations[id]; assumptions=())
    end

    definitions = (
        (:double_product_coordinate_definition, :Mul_D,
            compose_diagrams(tensor_diagrams(unpack, unpack),
                double_normal_product(), pack), ()),
        (:double_antipode_coordinate_definition, :Antipode_D,
            compose_diagrams(unpack, _area2_perm([2, 1], [:A, :U]),
                tensor_diagrams(gen(:S), gen(:Sinv_A)), gen(:Cross_UA), pack),
            (:bijective_antipode,)),
        (:double_inverse_antipode_coordinate_definition, :AntipodeInv_D,
            compose_diagrams(unpack, _area2_perm([2, 1], [:A, :U]),
                tensor_diagrams(gen(:Sinv), gen(:S_A)), gen(:Cross_UA), pack),
            (:bijective_antipode,)),
        (:double_coproduct_coordinate_definition, :Delta_D,
            compose_diagrams(unpack,
                tensor_diagrams(gen(:Delta_A), gen(:Delta)),
                _area2_perm([2, 3, 1, 4], [:A, :A, :U, :U]),
                tensor_diagrams(pack, pack)), ()),
        (:double_counit_coordinate_definition, :Epsilon_D,
            compose_diagrams(unpack,
                tensor_diagrams(gen(:Epsilon_A), gen(:Epsilon))), ()),
    )
    for (id, operator, body, assumptions) in definitions
        register_declared_equation!(registry, id, gen(operator), body;
            role=:definition, assumptions=assumptions)
    end
    return registry
end

function _area2_register_bead_derivation!(registry::ProofRuleRegistry,
                                           eq::DiagramEquation,
                                           steps; assumptions=(), reverse_final=())
    builder = ProofBuilder(eq.name, eq.lhs.diagram, eq.rhs.diagram;
        assumptions=assumptions)
    for id in steps
        _area2_apply_first!(builder, registry, id)
    end
    for id in reverse_final
        _area2_apply_first!(builder, registry, id, :reverse)
    end
    proof = with_certificate_metadata(certificate(builder); source=eq.source)
    result = replay_certificate(proof, registry)
    result.valid || error("$(eq.name) failed: $(result.reason) $(result.message)")
    register_derived_rule!(registry, eq.name, eq.lhs.diagram, eq.rhs.diagram,
        proof; assumptions=assumptions)
end

"""Coproduct transport needed to cancel the two expanded double crossings.

These are replayed consequences of the U antipode laws and their derived
transposes on A; inverse transport inserts S followed by Sinv on each output.
"""
function _area2_double_inverse_coproduct_lemmas!(registry)
    phase1 = phase1_registry()
    id = :antipode_anti_comultiplicative
    if !haskey(registry.rules, id)
        proof = phase1.rules[id].certificate
        register_derived_rule!(registry, id, proof.initial, proof.expected_final, proof)
    end
    haskey(registry.rules, :antipode_anti_comultiplicative_A) ||
        _register_A_phase1_lemma!(registry, phase1, id)
    r = area2_tangle_registry()
    gen(op) = _area2_gen(r, op)
    for object in (:U, :A)
        suffix = object === :U ? "" : "_A"
        name = Symbol(:sinv_anti_comultiplicative, suffix)
        haskey(registry.rules, name) && continue
        s = gen(object === :U ? :S : :S_A)
        si = gen(object === :U ? :Sinv : :Sinv_A)
        delta = gen(object === :U ? :Delta : :Delta_A)
        initial = compose_diagrams(si, delta)
        final = compose_diagrams(delta, _area2_perm([2, 1], [object, object]),
            tensor_diagrams(si, si))
        builder = ProofBuilder(name, initial, final; assumptions=[:bijective_antipode])
        inserted1 = compose_diagrams(initial,
            tensor_diagrams(compose_diagrams(s, si), identity_diagram([object])))
        inserted2 = compose_diagrams(initial, tensor_diagrams(s, s),
            tensor_diagrams(si, si))
        inverse_rule = Symbol(:inverse_antipode_, object, :_right)
        apply_rule_to_target!(builder, registry, inverse_rule, :reverse, inserted1)
        apply_rule_to_target!(builder, registry, inverse_rule, :reverse, inserted2)
        _area2_apply_first!(builder, registry,
            Symbol(:antipode_anti_comultiplicative, suffix), :reverse)
        _area2_apply_first!(builder, registry,
            Symbol(:inverse_antipode_, object, :_left))
        proof = certificate(builder)
        register_derived_rule!(registry, name, initial, final, proof)
    end
    return registry
end

function _area2_double_inverse_reduce!(builder, registry)
    moves = ((:inverse_antipode_U_right, :forward),
        (:inverse_antipode_U_left, :forward),
        (:inverse_antipode_A_right, :forward),
        (:inverse_antipode_A_left, :forward),
        (:antipode_anti_comultiplicative, :forward),
        (:antipode_anti_comultiplicative_A, :forward),
        (:sinv_anti_comultiplicative, :forward),
        (:sinv_anti_comultiplicative_A, :forward),
        (:pair_antipode, :forward), (:pair_inverse_antipode, :reverse),
        (:left_antipode, :forward), (:right_antipode, :forward),
        (:inverse_opposite_antipode_left, :forward),
        (:inverse_opposite_antipode_right, :forward),
        (:left_unit, :forward), (:right_unit, :forward),
        (:left_counit, :forward), (:right_counit, :forward),
        (:left_counit_A, :forward), (:right_counit_A, :forward),
        (:pair_unit_U, :forward), (:pair_product_U, :reverse))
    for _ in 1:100
        applied = false
        for (id, direction) in moves
            lhs, _ = _rule_sides(registry.rules[id], direction)
            matches = find_matches(lhs, builder.current)
            isempty(matches) && continue
            apply_rule!(builder, registry, id, direction, first(matches))
            applied = true
            break
        end
        applied || return builder
    end
    error("double inverse reduction exceeded its step bound")
end

"""Select the single coassociativity rotation exposing a specified contraction."""
function _area2_double_inverse_expose!(builder, registry, association, contraction)
    id, direction = association
    goal, goal_direction = contraction
    lhs, rhs = _rule_sides(registry.rules[id], direction)
    goal_lhs, _ = _rule_sides(registry.rules[goal], goal_direction)
    for location in find_matches(lhs, builder.current)
        next = rewrite_diagram(builder.current, lhs, rhs, location)
        matches = find_matches(goal_lhs, next)
        isempty(matches) && continue
        apply_rule!(builder, registry, id, direction, location)
        apply_rule!(builder, registry, goal, goal_direction, first(matches))
        return builder
    end
    error("no $id rotation exposes $goal in $(builder.theorem)")
end

"""Cancel the stated double antipode and inverse in both orders.

After pairing the A output with y, both expanded compositions on f tensor x
reduce to sum f(x5 S^-1(x4) y x2 S^-1(x1)) tensor x3. The two opposite-antipode
contractions remove the outer pairs. Here the five x legs are in their
coproduct order; the code keeps each reassociation and contraction as a
kernel step instead of trusting this Sweedler calculation as a rule.
"""
function _area2_double_inverse_coordinate_certificates!(registry)
    if !haskey(registry.rules, :pair_inverse_antipode)
        _register_phase1_area2_lemmas!(registry)
        _inverse_antipode_unit_counit_certificates!(registry)
        _inverse_opposite_antipode_certificates!(registry)
        _pair_inverse_antipode_certificate!(registry)
    end
    _area2_double_inverse_coproduct_lemmas!(registry)
    r = area2_tangle_registry()
    gen(op) = _area2_gen(r, op)
    coordinate(inverse) = compose_diagrams(_area2_perm([2, 1], [:A, :U]),
        tensor_diagrams(gen(inverse ? :Sinv : :S),
            gen(inverse ? :S_A : :Sinv_A)), gen(:Cross_UA))
    for (side, inverse) in ((:right, false), (:left, true))
        initial = compose_diagrams(coordinate(inverse), coordinate(!inverse))
        final = identity_diagram([:A, :U])
        name = Symbol(:double_inverse_antipode_coordinate_, side)
        builder = ProofBuilder(name, initial, final; assumptions=[:bijective_antipode])
        _area2_apply_first!(builder, registry, :double_cross_relation)
        _area2_apply_first!(builder, registry, :double_cross_relation)
        _area2_double_inverse_reduce!(builder, registry)
        # Pair the two outer adjacent A legs, leaving the middle A output.
        _area2_double_inverse_expose!(builder, registry,
            (:coassociativity_A, :reverse), (:pair_product_U, :reverse))
        for _ in 1:2
            _area2_apply_first!(builder, registry, :coassociativity_A)
        end
        _area2_double_inverse_reduce!(builder, registry)
        # Each evaluation now contains an opposite-antipode product in U.
        _area2_double_inverse_expose!(builder, registry,
            (:coassociativity, :reverse), (:inverse_opposite_antipode_left, :forward))
        _area2_double_inverse_reduce!(builder, registry)
        _area2_apply_first!(builder, registry, :coassociativity)
        _area2_double_inverse_reduce!(builder, registry)
        proof = with_certificate_metadata(certificate(builder);
            source="Kas95 IX.4 (4.5) Cross_UA coordinates; Hopf antipode laws and derived A transposes",
            creative_steps=[Dict("step" => 1,
                "reason" => "expand both crossings, move antipodes through coproducts and evaluations, then reassociate to expose the two opposite-antipode contractions")])
        register_derived_rule!(registry, name, initial, final, proof)
    end
    return registry
end

function area2_bead_registry(; with_cross_units::Bool=false)
    checks = area2_bead_registration_checks()
    all(check -> check.holds, checks) || throw(RuleRegistrationError(
        :numeric_mismatch, "Area2 bead definitions failed exact diagnostics"))
    registry = with_cross_units ? first(area2_cross_unit_certificates()) :
        area2_dual_basis_registry()
    _area2_register_packed_double!(registry)
    suite = area2_bead_definition_suite()
    for (id, definition, cancellations) in (
        (:double_product_bead, :double_product_coordinate_definition, 2),
        (:double_antipode_bead, :double_antipode_coordinate_definition, 1),
        (:double_inverse_antipode_bead,
            :double_inverse_antipode_coordinate_definition, 1),
        (:double_coproduct_bead, :double_coproduct_coordinate_definition, 1),
        (:double_counit_bead, :double_counit_coordinate_definition, 1))
        assumptions = id in (:double_antipode_bead,
            :double_inverse_antipode_bead) ? (:bijective_antipode,) : ()
        steps = (definition, ntuple(_ -> :pack_unpack_D, cancellations)...)
        _area2_register_bead_derivation!(registry, suite.equations[id], steps;
            assumptions=assumptions)
    end
    for part in (:U, :A)
        embed = Symbol(:double_embed_, part, :_bead)
        delta = Symbol(:double_coproduct_embed_, part)
        epsilon = Symbol(:double_counit_embed_, part)
        _area2_register_bead_derivation!(registry, suite.equations[delta],
            (embed, :double_coproduct_coordinate_definition,
             :pack_unpack_D, part === :U ? :delta_unit_A : :delta_unit);
            reverse_final=(embed, embed))
        _area2_register_bead_derivation!(registry, suite.equations[epsilon],
            (embed, :double_counit_coordinate_definition,
             :pack_unpack_D, part === :U ? :epsilon_unit_A : :epsilon_unit))
    end
    _area2_double_inverse_coordinate_certificates!(registry)
    for side in (:right, :left)
        id = Symbol(:double_inverse_antipode_D_, side)
        _area2_register_bead_derivation!(registry, suite.equations[id],
            (:double_antipode_coordinate_definition,
             :double_inverse_antipode_coordinate_definition,
             :pack_unpack_D, Symbol(:double_inverse_antipode_coordinate_, side),
             :unpack_pack_D);
            assumptions=(:bijective_antipode,))
    end
    _register_definition_equation!(registry, suite.equations[:turn_transport_bead];
        assumptions=(:bijective_antipode,))
    return registry
end

"""The five diagrammatic clauses of the named pivotal-grouplike κ assumption.

These are assumptions, not equations asserted of a chosen double or finite
provider. In particular, κ is not identified with a ribbon element here.
"""
function area2_pivotal_assumption_suite()
    r = area2_tangle_registry()
    gen(op) = _area2_gen(r, op)
    mul = gen(:Mul_D)
    κ = gen(:Kappa_D)
    κinv = gen(:KappaInv_D)
    unit = gen(:Eta_D)
    x = identity_diagram([:D])
    conjugation = compose_diagrams(
        tensor_diagrams(κ, x), mul,
        tensor_diagrams(identity_diagram([:D]), κinv), mul)
    return OrderedDict{Symbol,Tuple{TensorDiagram,TensorDiagram}}(
        :pivotal_kappa_inverse_right =>
            (compose_diagrams(tensor_diagrams(κ, κinv), mul), unit),
        :pivotal_kappa_inverse_left =>
            (compose_diagrams(tensor_diagrams(κinv, κ), mul), unit),
        :pivotal_kappa_grouplike =>
            (compose_diagrams(κ, gen(:Delta_D)), tensor_diagrams(κ, κ)),
        :pivotal_kappa_counit =>
            (compose_diagrams(κ, gen(:Epsilon_D)), identity_diagram(Symbol[])),
        :pivotal_kappa_square_inner =>
            (compose_diagrams(gen(:Antipode_D), gen(:Antipode_D)), conjugation),
    )
end

function area2_register_pivotal_assumptions!(registry::ProofRuleRegistry)
    for (id, (lhs, rhs)) in area2_pivotal_assumption_suite()
        haskey(registry.rules, id) || register_assumption!(registry, id, lhs, rhs)
    end
    return registry
end

"""Replay the defining transpose pairing, including its S_D convention.

Kas95 XIV.2, Example 1 (2.7): ev(a.f, v) = ev(f, S_D(a).v).
This is a consequence of the conservative action definition and a left
triangle, not an additional module or duality axiom.
"""
function _area2_dual_action_evaluation_certificate!(registry::ProofRuleRegistry)
    r = area2_tangle_registry()
    gen(op) = _area2_gen(r, op)
    v = identity_diagram([:V])
    f = identity_diagram([:Vstar])
    lhs = compose_diagrams(tensor_diagrams(gen(:Action_Vstar), v), gen(:CapLeft_V))
    rhs = compose_diagrams(tensor_diagrams(gen(:Antipode_D), f, v),
        _area2_perm([2, 1, 3], [:D, :Vstar, :V]),
        tensor_diagrams(f, gen(:Action_V)), gen(:CapLeft_V))
    builder = ProofBuilder(:dual_action_Vstar_evaluation, lhs, rhs)
    _area2_apply_first!(builder, registry, :transpose_Action_Vstar)
    _area2_apply_first!(builder, registry, :left_dual_triangle_V)
    proof = certificate(builder)
    register_derived_rule!(registry, :dual_action_Vstar_evaluation, lhs, rhs, proof)
    return proof
end

"""Replay the two right-turn snake values using κ's inverse clauses."""
function area2_pivotal_snake_certificates(; registry=nothing)
    registry === nothing && (registry = area2_bead_registry())
    area2_register_pivotal_assumptions!(registry)
    relations = area2_kassel_relations()
    proofs = OrderedDict{String,ProofCertificate}()
    for (key, inverse_rule) in (("2.1b", :pivotal_kappa_inverse_right),
                                ("2.2a", :pivotal_kappa_inverse_left))
        relation = relations[key]
        lhs = universal_tangle_value(relation.source_program)
        rhs = universal_tangle_value(relation.target_program)
        lhs.connectivity == rhs.connectivity || error("$key connectivity differs")
        builder = ProofBuilder(Symbol(:universal_, replace(key, "." => "_")),
            lhs.beads, rhs.beads; assumptions=[inverse_rule])
        _area2_apply_first!(builder, registry, inverse_rule)
        proof = certificate(builder)
        result = replay_certificate(proof, registry)
        result.valid || error("$key failed: $(result.reason) $(result.message)")
        proofs[key] = proof
    end
    return registry, proofs
end

"""Whisker a replayed A/U-coordinate certificate with the vector-space
coordinate map to D bead wires, in the requested output order. No new
equality is registered by this lift.
"""
function area2_lift_coordinate_certificate(source::ProofCertificate,
                                           registry::ProofRuleRegistry;
                                            name::Symbol=Symbol(:bead_, source.theorem),
                                            separate_legs::Bool=false,
                                            bead_output_order::Union{Nothing,Vector{Int}}=nothing,
                                            coordinate_tail::Union{Nothing,TensorDiagram}=nothing)
    objects = last(diagram_boundary_objects(source.initial))
    first(diagram_boundary_objects(source.initial)) == Symbol[] ||
        throw(ArgumentError("bead lift needs a zero-input certificate"))
    objects == last(diagram_boundary_objects(source.expected_final)) ||
        throw(ArgumentError("bead lift source interfaces differ"))
    if separate_legs
        objects == [:U, :A] || throw(ArgumentError(
            "separate bead legs require U,A output"))
        r = area2_tangle_registry()
        context = tensor_diagrams(_area2_gen(r, :Embed_U),
                                  _area2_gen(r, :Embed_A))
    elseif objects == [:U, :A]
        order = [2, 1]
    elseif iseven(length(objects)) &&
           all(objects[(2 * i - 1):(2 * i)] == [:A, :U]
               for i in 1:(length(objects) ÷ 2))
        order = collect(eachindex(objects))
    else
        throw(ArgumentError("bead lift expects U,A or consecutive A,U pairs"))
    end
    if !separate_legs
        r = area2_tangle_registry()
        pack = tensor_diagrams([_area2_gen(r, :Pack_D)
            for _ in 1:(length(objects) ÷ 2)]...)
        context = compose_diagrams(_area2_perm(order, objects), pack)
    end
    if bead_output_order !== nothing
        bead_objects = last(diagram_boundary_objects(context))
        sort(bead_output_order) == collect(eachindex(bead_objects)) ||
            throw(ArgumentError("bead output order must permute every D wire"))
        context = compose_diagrams(context,
            _area2_perm(bead_output_order, bead_objects))
    end
    wrap(state) = coordinate_tail === nothing ?
        compose_diagrams(state, context) :
        compose_diagrams(state, coordinate_tail, context)
    replay = replay_certificate(source, registry)
    replay.valid || throw(ArgumentError("source certificate does not replay"))
    states = replay.states
    builder = ProofBuilder(name, wrap(first(states)), wrap(last(states));
        assumptions=collect(source.declared_assumptions))
    for (index, step) in enumerate(source.steps)
        _double_apply_to_target!(builder, registry, step.rule_id,
                                 step.direction, wrap(states[index + 1]))
    end
    lifted = with_certificate_metadata(certificate(builder);
        source_certificate=String(source.theorem),
        context=(separate_legs ? "U,A legs embedded separately as D beads" :
            "ordered A,U coordinate pairs packed into D bead wires") *
            (bead_output_order === nothing ? "" :
                "; D outputs permuted as $(bead_output_order)"))
    result = replay_certificate(lifted, registry)
    result.valid || error("bead lift failed: $(result.reason) $(result.message)")
    return lifted
end

"""Derive S_D∘i_U=i_U∘S_U and S_D∘i_A=i_A∘S_A⁻¹ from
the coordinate definition of S_D and the replayed cross-unit reductions.
"""
function area2_antipode_embedding_certificates(; registry=nothing)
    registry === nothing && (registry = area2_bead_registry(with_cross_units=true))
    r = area2_tangle_registry()
    gen(op) = _area2_gen(r, op)
    proofs = OrderedDict{Symbol,ProofCertificate}()
    for (part, embedding, inner, unit_rule, cross_rule, embed_rule) in (
        (:U, :Embed_U, :S, :sinv_unit_A, :cross_unit_U, :double_embed_U_bead),
        (:A, :Embed_A, :Sinv_A, :antipode_unit, :cross_unit_A,
         :double_embed_A_bead))
        initial = compose_diagrams(gen(embedding), gen(:Antipode_D))
        final = compose_diagrams(gen(inner), gen(embedding))
        builder = ProofBuilder(Symbol(:double_antipode_embed_, part),
            initial, final; assumptions=[:bijective_antipode])
        for rule in (embed_rule, :double_antipode_bead, unit_rule, cross_rule)
            _area2_apply_first!(builder, registry, rule)
        end
        _area2_apply_first!(builder, registry, embed_rule, :reverse)
        proof = certificate(builder)
        result = replay_certificate(proof, registry)
        result.valid || error("$(part) embedding proof failed: $(result.reason)")
        register_derived_rule!(registry, proof.theorem,
                               proof.initial, proof.expected_final, proof)
        proofs[part] = proof
    end
    return registry, proofs
end

"""The simultaneous upward transport of either canonical crossing bead pair
reduces to that pair, by the replayed (S⊗S)R=R coordinate certificate.
"""
function area2_r_transport_certificates(; registry=nothing)
    registry === nothing && (registry = first(area2_antipode_embedding_certificates()))
    _, sources = area2_universal_certificates()
    source = sources[:R_antipode_invariant]
    r = area2_tangle_registry()
    gen(op) = _area2_gen(r, op)
    proofs = OrderedDict{Symbol,ProofCertificate}()
    for inverse in (false, true)
        id = inverse ? :Rinv_upward_transport : :R_upward_transport
        raw = _rt_r_element(r; inverse=inverse)
        initial = compose_diagrams(raw,
            tensor_diagrams(gen(:TurnTransport_D), gen(:TurnTransport_D)))
        tail = inverse ? tensor_diagrams(gen(:S), identity_diagram([:A])) : nothing
        lifted = area2_lift_coordinate_certificate(source, registry;
            name=Symbol(id, :_coordinate), separate_legs=true,
            coordinate_tail=tail)
        builder = ProofBuilder(id, initial, raw;
            assumptions=[:bijective_antipode])
        for _ in 1:2
            _area2_apply_first!(builder, registry, :turn_transport_bead)
        end
        _area2_apply_first!(builder, registry, :double_antipode_embed_U)
        _area2_apply_first!(builder, registry, :double_antipode_embed_A)
        _double_follow_proof!(builder, registry, lifted)
        proof = certificate(builder)
        result = replay_certificate(proof, registry)
        result.valid || error("$(id) proof failed: $(result.reason)")
        register_derived_rule!(registry, id, proof.initial, proof.expected_final,
                               proof)
        proofs[id] = proof
    end
    return registry, proofs
end

"""Replay that the canonical U and A embeddings preserve products and units.
These are consequences of the double's coordinate product and cross-unit proofs.
"""
function area2_embedding_algebra_certificates(; registry=nothing)
    registry === nothing && (registry = area2_bead_registry(with_cross_units=true))
    r = area2_tangle_registry()
    gen(op) = _area2_gen(r, op)
    proofs = OrderedDict{Symbol,ProofCertificate}()
    for (part, embedding, product, unit, cross_rule, unit_rule, embed_rule) in (
        (:U, :Embed_U, :M, :Eta, :cross_unit_U, :left_unit_A,
         :double_embed_U_bead),
        (:A, :Embed_A, :M_A, :Eta_A, :cross_unit_A, :left_unit,
         :double_embed_A_bead))
        product_initial = compose_diagrams(
            tensor_diagrams(gen(embedding), gen(embedding)), gen(:Mul_D))
        product_final = compose_diagrams(gen(product), gen(embedding))
        builder = ProofBuilder(Symbol(:double_embed_product_, part),
            product_initial, product_final;
            assumptions=[:bijective_antipode])
        for _ in 1:2
            _area2_apply_first!(builder, registry, embed_rule)
        end
        for rule in (:double_product_bead, cross_rule, unit_rule)
            _area2_apply_first!(builder, registry, rule)
        end
        _area2_apply_first!(builder, registry, embed_rule, :reverse)
        proof = certificate(builder)
        replay_certificate(proof, registry).valid || error(
            "$(part) embedding product proof failed")
        register_derived_rule!(registry, proof.theorem,
                               proof.initial, proof.expected_final, proof)
        proofs[proof.theorem] = proof

        unit_initial = compose_diagrams(gen(unit), gen(embedding))
        unit_final = gen(:Eta_D)
        unit_builder = ProofBuilder(Symbol(:double_embed_unit_, part),
            unit_initial, unit_final)
        _area2_apply_first!(unit_builder, registry, embed_rule)
        _area2_apply_first!(unit_builder, registry, :double_unit_bead, :reverse)
        unit_proof = certificate(unit_builder)
        replay_certificate(unit_proof, registry).valid || error(
            "$(part) embedding unit proof failed")
        register_derived_rule!(registry, unit_proof.theorem,
                               unit_proof.initial, unit_proof.expected_final,
                               unit_proof)
        proofs[unit_proof.theorem] = unit_proof
    end
    return registry, proofs
end

"""Attempt both universal RII certificates using only the replayed R inverse
identities and general bead transport/embedding lemmas.
"""
function area2_rii_certificates(; registry=nothing)
    if registry === nothing
        registry, _ = area2_antipode_embedding_certificates()
        area2_r_transport_certificates(registry=registry)
        area2_embedding_algebra_certificates(registry=registry)
    end
    _, inverse_sources = area2_universal_certificates()
    relations = area2_kassel_relations()
    proofs = OrderedDict{String,ProofCertificate}()
    for key in ("2.4+", "2.4-")
        relation = relations[key]
        lhs = universal_tangle_value(relation.source_program)
        rhs = universal_tangle_value(relation.target_program)
        lhs.connectivity == rhs.connectivity || error("$key connectivity differs")
        builder = ProofBuilder(Symbol(:universal_, replace(key, "." => "_",
                                                  "+" => "plus", "-" => "minus")),
            lhs.beads, rhs.beads; assumptions=[:bijective_antipode])
        for rule in (:R_upward_transport, :Rinv_upward_transport,
                     :double_embed_product_U, :double_embed_product_A)
            _area2_apply_first!(builder, registry, rule)
        end
        candidates = ProofCertificate[]
        for source_id in (:R_inverse_left, :R_inverse_right),
            bead_output_order in (nothing, [2, 1])
            lifted = area2_lift_coordinate_certificate(inverse_sources[source_id],
                registry; separate_legs=true, bead_output_order,
                name=Symbol(:bead_, source_id,
                    bead_output_order === nothing ? :_ordered : :_swapped))
            diagram_isomorphic(builder.current, lifted.initial) &&
                push!(candidates, lifted)
        end
        length(candidates) == 1 || error(
            "$key does not reach a unique whiskered R inverse endpoint")
        lifted = only(candidates)
        haskey(registry.rules, lifted.theorem) || register_derived_rule!(
            registry, lifted.theorem, lifted.initial, lifted.expected_final,
            lifted)
        _area2_apply_first!(builder, registry, lifted.theorem)
        for rule in (:double_embed_unit_U, :double_embed_unit_A)
            _area2_apply_first!(builder, registry, rule)
        end
        proof = with_certificate_metadata(certificate(builder);
            source_certificate=String(lifted.metadata["source_certificate"]),
            creative_steps=[Dict(
                "step" => 5,
                "reason" => "identify the transported, embedded crossing pair with the whiskered canonical R inverse product",
                "source_certificate" => String(lifted.metadata["source_certificate"]))])
        result = replay_certificate(proof, registry)
        result.valid || error("$key failed: $(result.reason) $(result.message)")
        proofs[key] = proof
    end
    return registry, proofs
end

"""Expand a three-crossing upward bead word to D(U) normal coordinates.

All steps are ordinary crossing transport, embedding/product definitions, and
replayed structural unit reductions. The resulting word is compared with the
coordinate form of the existing, independently replayed YBE certificate.
"""
function _area2_ybe_bead_reduction(registry::ProofRuleRegistry,
                                   name::Symbol, program::RTProgram)
    beads = universal_tangle_value(program).beads
    builder = ProofBuilder(name, beads, beads;
        assumptions=[:bijective_antipode])
    for _ in 1:3
        _area2_apply_first!(builder, registry, :R_upward_transport)
    end
    for id in (:double_embed_U_bead, :double_embed_A_bead)
        while !isempty(find_matches(registry.rules[id].lhs, builder.current))
            _area2_apply_first!(builder, registry, id)
        end
    end
    for _ in 1:3
        _area2_apply_first!(builder, registry, :double_product_bead)
    end
    units = _double_reduce_units(registry, Symbol(name, :_units), builder.current)
    _double_follow_proof!(builder, registry, units; fast=true)
    builder.expected_final = clone_diagram(builder.current)
    proof = certificate(builder)
    replay_certificate(proof, registry).valid || error("$name failed to replay")
    return proof
end

"""Replay Kassel 2.5 on universal beads through the canonical YBE proof."""
function area2_riii_certificate(; registry=nothing, ybe_proof=nothing)
    registry === nothing && (registry = first(area2_r_transport_certificates()))
    if ybe_proof === nothing
        _, ybe_proof = double_ybe_certificate()
    end
    lifted = area2_lift_coordinate_certificate(ybe_proof, registry;
        name=:bead_double_YBE, bead_output_order=[3, 2, 1])
    register_derived_rule!(registry, lifted.theorem, lifted.initial,
        lifted.expected_final, lifted)
    relation = area2_kassel_relations()["2.5"]
    lhs = _area2_ybe_bead_reduction(registry, :bead_ybe_lhs,
                                     relation.source_program)
    rhs = _area2_ybe_bead_reduction(registry, :bead_ybe_rhs,
                                     relation.target_program)
    lhs_units = _double_reduce_units(registry, :bead_ybe_lhs_coordinate_units,
                                      lifted.expected_final)
    rhs_units = _double_reduce_units(registry, :bead_ybe_rhs_coordinate_units,
                                      lifted.initial)
    diagram_isomorphic(lhs.expected_final, lhs_units.expected_final) ||
        error("2.5 lhs bead word differs from canonical YBE word")
    diagram_isomorphic(rhs.expected_final, rhs_units.expected_final) ||
        error("2.5 rhs bead word differs from canonical YBE word")
    for lemma in (lhs_units, rhs_units, rhs)
        register_derived_rule!(registry, lemma.theorem, lemma.initial,
            lemma.expected_final, lemma)
    end
    builder = ProofBuilder(:universal_2_5, lhs.initial, rhs.initial;
        assumptions=[:bijective_antipode])
    _double_follow_proof!(builder, registry, lhs; fast=true)
    _area2_apply_first!(builder, registry, lhs_units.theorem, :reverse)
    _area2_apply_first!(builder, registry, lifted.theorem, :reverse)
    _area2_apply_first!(builder, registry, rhs_units.theorem)
    _area2_apply_first!(builder, registry, rhs.theorem, :reverse)
    proof = with_certificate_metadata(certificate(builder);
        source_certificate=String(ybe_proof.theorem),
        creative_steps=[Dict(
            "reason" => "identify the reduced three-strand bead products with the two normal-coordinate YBE words",
            "source_certificate" => String(ybe_proof.theorem))])
    result = replay_certificate(proof, registry)
    result.valid || error("2.5 failed: $(result.reason) $(result.message)")
    return registry, proof
end

"""Replay the universal-value relations that are strict diagram identities.

Connectivity is checked separately from the bead certificate, so an identity
and a virtual crossing cannot be conflated by their equal unit bead tensors.
"""
function area2_universal_structural_certificates(; registry=nothing)
    registry === nothing && (registry = area2_bead_registry())
    relations = area2_kassel_relations()
    proofs = OrderedDict{String,ProofCertificate}()
    for key in ("2.1a", "2.2b", "identity", "interchange")
        relation = relations[key]
        lhs = universal_tangle_value(relation.source_program)
        rhs = universal_tangle_value(relation.target_program)
        lhs.connectivity == rhs.connectivity || error("$key connectivity mismatch")
        proof = ProofCertificate(Symbol("universal_", replace(key, "." => "_")),
            lhs.beads, rhs.beads, (), ProofStep[])
        replay_certificate(proof, registry).valid || error(
            "$key universal bead identity failed kernel replay")
        proofs[key] = proof
    end
    return registry, proofs
end

"""Finite checks of Kassel VIII.4 (4.1)--(4.3) on designated providers.

The values are built from R/R⁻¹ and the concrete double antipodes, then
compared with the explicit `u` coordinates, inverse products and Ad_u.
These diagnostics cannot replace the missing kernel rewrite certificates.
"""
function area2_pivotal_numeric_checks(; providers=AbstractHopfAlgProvider[
        cyclic_group_algebra_provider(2), sweedler_h4_provider(),
        symmetric_group_algebra_provider()])
    rows = NamedTuple[]
    for provider in providers
        maps = _area2_double_numeric_maps(provider)
        (; product, antipode, inverse_antipode, index, n, N, S,
           Sinv_A, eta, epsilon) = maps
        T = eltype(eta)
        R = zeros(T, N, N)
        Rinv = zeros(T, N, N)
        for a in 1:n, u in 1:n, v in 1:n
            R[index(a, u), index(u, v)] += epsilon[a] * eta[v]
            for i in 1:n
                Rinv[index(a, u), index(i, v)] +=
                    epsilon[a] * S[i, u] * eta[v]
            end
        end
        u = zeros(T, N)
        uinv = zeros(T, N)
        for first in 1:N, second in 1:N
            if !iszero(R[first, second])
                for moved in 1:N, output in 1:N
                    u[output] += R[first, second] *
                        antipode[second, moved] * product[moved, first, output]
                end
            end
            if !iszero(Rinv[first, second])
                for moved in 1:N, output in 1:N
                    uinv[output] += Rinv[first, second] *
                        inverse_antipode[second, moved] *
                        product[moved, first, output]
                end
            end
        end
        explicit_u = zeros(T, N)
        for i in 1:n, a in 1:n
            explicit_u[index(a, i)] += Sinv_A[i, a]
        end
        right = zeros(T, N)
        left = zeros(T, N)
        for a in 1:N, b in 1:N, c in 1:N
            right[c] += u[a] * uinv[b] * product[a, b, c]
            left[c] += uinv[a] * u[b] * product[a, b, c]
        end
        L = zeros(T, N, N)
        Rmul = zeros(T, N, N)
        for x in 1:N, y in 1:N, z in 1:N
            L[x, z] += u[y] * product[y, x, z]
            Rmul[x, z] += uinv[y] * product[x, y, z]
        end
        push!(rows, (provider=basis_id(provider),
            u_coordinates=u == explicit_u,
            inverse_right=right == maps.unit,
            inverse_left=left == maps.unit,
            antipode_square_inner=antipode * antipode == L * Rmul,
            R_distinct_from_Rinv=R != Rinv,
            S_distinct_from_Sinv=antipode != inverse_antipode))
    end
    return rows
end
