module Area3Relative

import HopfDiagramAsCode
using LinearAlgebra: I
const H = HopfDiagramAsCode
const A3 = Main.Area3Heisenberg

# Area3 callers still request the cross/unit lemmas after building this registry.
# The quotient-coordinate certificates need them during registry construction.
function A3.cross_unit_certificates!(registry::H.ProofRuleRegistry)
    if haskey(registry.rules, :heisenberg_cross_unit_A)
        return Dict(id => registry.rules[id].certificate for id in
            (:heisenberg_cross_unit_U, :heisenberg_cross_unit_A))
    end
    invoke(A3.cross_unit_certificates!, Tuple{Any}, registry)
end

"""A semantic object; `coordinates` are its underlying ordinary Tensor-IR wires.

Hreg is A♯U. RelativeTensor is a quotient object, never identified with its
normal-coordinate space when defining a morphism.
"""
struct RelativeObject
    name::Symbol
    factors::Int
    coordinates::Vector{Symbol}
    quotient::Bool
end

const Hreg = RelativeObject(:Hreg, 1, [:A, :U], false)
const Hreg2 = RelativeObject(:Hreg2, 2, [:A, :U, :A, :U], true)
const Hreg3 = RelativeObject(:Hreg3, 3,
                          [:A, :U, :A, :U, :A, :U], true)

"""The quotient objects are single wires.  Pi2/Pi3 are coequalizer maps."""
function relative_registry()
    registry = A3.algebra_registry()
    for (name, inputs, outputs) in (
        (:Pack_Hreg, [:A, :U], [:Hreg]),
        (:Unpack_Hreg, [:Hreg], [:A, :U]),
        (:Mu_Hreg, [:Hreg, :Hreg], [:Hreg]),
        (:W_Hreg, Symbol[], [:Hreg, :Hreg]),
        (:Delta_Hreg, [:Hreg], [:Hreg, :Hreg]),
        (:Source_Hreg, [:A], [:Hreg]),
        (:Target_Hreg, [:A], [:Hreg]),
        (:Antipode_Hreg, [:Hreg], [:Hreg]),
        (:Pi2, [:Hreg, :Hreg], [:Hreg2]),
        (:Pi3, [:Hreg, :Hreg, :Hreg], [:Hreg3]),
        (:Coord2, [:Hreg2], [:Hreg, :U]),
        (:Coord3, [:Hreg3], [:Hreg, :U, :U]),
        (:Gamma_R, [:A], [:A, :U]),
        (:Source_L, [:A], [:A, :U]),
        (:Target_L, [:A], [:A, :U]),
        (:Antipode_H, [:A, :U], [:A, :U]),
        (:Antipode_H_inverse, [:A, :U], [:A, :U]),
    )
        H.register!(registry, H.OperatorSpec(name, length(inputs), length(outputs);
            input_objects=inputs, output_objects=outputs,
            leg_order_policy=:explicit_ports))
    end
    registry
end

gen(op::Symbol) = H.generator_diagram(op; registry=relative_registry())
ident(objects::Symbol...) = A3.ident(objects...)
perm(p, objects) = A3.perm(p, objects)
tensor(ds...) = H.tensor_diagrams(ds...)
compose(ds...) = H.compose_diagrams(ds...)
projection2() = gen(:Pi2)
projection3() = gen(:Pi3)
coordinate2() = gen(:Coord2)
coordinate3() = gen(:Coord3)
pack_Hreg() = gen(:Pack_Hreg)
unpack_Hreg() = gen(:Unpack_Hreg)

pack_pair() = tensor(pack_Hreg(), pack_Hreg())
unpack_pair() = tensor(unpack_Hreg(), unpack_Hreg())

"""Hreg-coordinate expansions of the declared regular-algebra operations."""
multiply_Hreg_coordinates() = compose(unpack_pair(), A3.normal_product(), pack_Hreg())
source_Hreg_coordinates() = compose(gen(:Source_L), pack_Hreg())
target_Hreg_coordinates() = compose(gen(:Target_L), pack_Hreg())
antipode_Hreg_coordinates() = compose(unpack_Hreg(), gen(:Antipode_H), pack_Hreg())
W_Hreg_coordinates() = compose(A3.W(), pack_pair())
coproduct_Hreg_coordinates() = compose(unpack_Hreg(), coproduct_L_representative(),
                                   pack_pair())

"""Representatives of the diagonal left H-action on Hreg tensor Hreg."""
function coproduct_L_representative()
    compose(tensor(ident(:A), gen(:Delta)),
        tensor(ident(:A), ident(:U), gen(:Eta_A), ident(:U)))
end

function diagonal_left_action_coordinate_representative()
    inputs = [:A, :U, :A, :U, :A, :U] # acting H, h, k
    compose(tensor(coproduct_L_representative(), ident(:A), ident(:U),
                   ident(:A), ident(:U)),
        perm([1, 2, 5, 6, 3, 4, 7, 8],
             [:A, :U, :A, :U, :A, :U, :A, :U]),
        tensor(A3.normal_product(), A3.normal_product()))
end

function diagonal_left_action_representative()
    compose(tensor(gen(:Delta_Hreg), ident(:Hreg), ident(:Hreg)),
        perm([1, 3, 2, 4], [:Hreg, :Hreg, :Hreg, :Hreg]),
        tensor(gen(:Mu_Hreg), gen(:Mu_Hreg)))
end

"""F(h tensor k)=sum h S_H(W1) tensor k S_H(W2), on raw representatives."""
function D2_coordinate_representative()
    compose(tensor(ident(:A), ident(:U), ident(:A), ident(:U), A3.W()),
        perm([1, 2, 5, 6, 3, 4, 7, 8], repeat([:A, :U], 4)),
        tensor(ident(:A), ident(:U), gen(:Antipode_H),
               ident(:A), ident(:U), gen(:Antipode_H)),
        tensor(A3.normal_product(), A3.normal_product()))
end

function D2_representative()
    compose(tensor(ident(:Hreg), ident(:Hreg), gen(:W_Hreg)),
        perm([1, 3, 2, 4], [:Hreg, :Hreg, :Hreg, :Hreg]),
        tensor(ident(:Hreg), gen(:Antipode_Hreg),
               ident(:Hreg), gen(:Antipode_Hreg)),
        tensor(gen(:Mu_Hreg), gen(:Mu_Hreg)))
end

"""Candidate inverse from the canonical W inverse, still on raw representatives."""
function D2_inverse_representative()
    inverse_W = compose(A3.W_inverse_candidate(), pack_pair())
    compose(tensor(ident(:Hreg), ident(:Hreg), inverse_W),
        perm([1, 3, 2, 4], [:Hreg, :Hreg, :Hreg, :Hreg]),
        tensor(ident(:Hreg), gen(:Antipode_Hreg),
               ident(:Hreg), gen(:Antipode_Hreg)),
        tensor(gen(:Mu_Hreg), gen(:Mu_Hreg)))
end

"""Both projected inverse targets; neither is a raw-tensor identity."""
function D2_inverse_equations()
    forward, backward = D2_representative(), D2_inverse_representative()
    ((:relative_D2_inverse_left, compose(forward, backward, projection2())),
     (:relative_D2_inverse_right, compose(backward, forward, projection2()))) .|>
        entry -> H.DiagramEquation(entry[1], H.document(entry[2]),
            H.document(projection2()); category=:relative_target, formula="",
            source="W inverse plus the fixed total antipode")
end

"""Right multiplication by S_H(y_i) on three raw regular factors."""
function D3_right_action_representative()
    compose(perm([1, 4, 2, 5, 3, 6], fill(:Hreg, 6)),
        tensor(ident(:Hreg), gen(:Antipode_Hreg),
               ident(:Hreg), gen(:Antipode_Hreg),
               ident(:Hreg), gen(:Antipode_Hreg)),
        tensor(gen(:Mu_Hreg), gen(:Mu_Hreg), gen(:Mu_Hreg)))
end

"""The two adjacent coequalizer tests for arbitrary three-component right action."""
function D3_right_action_descent_equations()
    left, right = balancing_representatives()
    tail = tensor(ident(:Hreg), ident(:Hreg), ident(:Hreg))
    action = D3_right_action_representative()
    first = H.DiagramEquation(:relative_D3_right_action_descent_12,
        H.document(compose(tensor(left, ident(:Hreg), tail), action,
                           projection3())),
        H.document(compose(tensor(right, ident(:Hreg), tail), action,
                           projection3())); category=:relative_target, formula="",
        source="first adjacent Pi3 coequalizer under componentwise right action")
    second = H.DiagramEquation(:relative_D3_right_action_descent_23,
        H.document(compose(tensor(ident(:Hreg), left, tail), action,
                           projection3())),
        H.document(compose(tensor(ident(:Hreg), right, tail), action,
                           projection3())); category=:relative_target, formula="",
        source="second adjacent Pi3 coequalizer under componentwise right action")
    first, second
end

"""Componentwise right action of S_H on three regular factors for a W word."""
function D3_word_representative(placements)
    word = compose(A3.W_word(placements),
        tensor(pack_Hreg(), pack_Hreg(), pack_Hreg()))
    compose(tensor(ident(:Hreg), ident(:Hreg), ident(:Hreg), word),
        D3_right_action_representative())
end

"""Projected contextual lift of W pentagon; composition law is separate."""
function D3_word_pentagon_equation()
    H.DiagramEquation(:relative_D3_word_pentagon,
        H.document(compose(D3_word_representative([(1, 2), (1, 3), (2, 3)]),
                           projection3())),
        H.document(compose(D3_word_representative([(2, 3), (1, 2)]),
                           projection3()));
        category=:relative_target, formula="",
        source="contextual lift of the universal Heisenberg W pentagon")
end

"""A single W-placement operator on three raw regular factors."""
D3_operator_representative(i::Int, j::Int) =
    D3_word_representative([(i, j)])

"""The actual operator-family pentagon, still projected from representatives.

The application order is reversed relative to W-word multiplication because
right multiplication by S_H(y), followed by right multiplication by S_H(z),
equals right multiplication by S_H(zy) once anti-multiplicativity is proved.
"""
function D3_operator_family_pentagon_equation()
    D(i, j) = D3_operator_representative(i, j)
    H.DiagramEquation(:relative_D3_operator_family_pentagon,
        H.document(compose(D(2, 3), D(1, 3), D(1, 2), projection3())),
        H.document(compose(D(1, 2), D(2, 3), projection3()));
        category=:relative_target, formula="",
        source="operator family, reduced by S_H anti-multiplicativity and the universal W pentagon")
end

"""The two open-input equations required for descent and H-linearity.
No equality of induced maps is asserted before these are replayed.
"""
function descent_equation()
    left, right = balancing_representatives()
    F = D2_representative()
    H.DiagramEquation(:relative_D2_descent,
        H.document(compose(left, F, projection2())),
        H.document(compose(right, F, projection2()));
        category=:relative_target, formula="",
        source="PJ260911 260922_mst-categorical-note.tex section 3")
end

function D2_inverse_descent_equation()
    left, right = balancing_representatives()
    inverse = D2_inverse_representative()
    H.DiagramEquation(:relative_D2_inverse_descent,
        H.document(compose(left, inverse, projection2())),
        H.document(compose(right, inverse, projection2()));
        category=:relative_target, formula="",
        source="componentwise right multiplication preserves the Pi2 coequalizer")
end

function diagonal_linearity_equation()
    F = D2_representative()
    action = diagonal_left_action_representative()
    H.DiagramEquation(:relative_D2_diagonal_linearity,
        H.document(compose(action, F, projection2())),
        H.document(compose(tensor(ident(:Hreg), F), action,
                           projection2()));
        category=:relative_target, formula="",
        source="PJ260911 260922_mst-categorical-note.tex section 3")
end

"""Takeuchi condition for the diagonal action to descend through Pi2.

The acting Hreg wire stays external. This target must be proved before an
Hreg-action on Hreg2 or an Hreg-linearity statement for the induced D2 exists.
"""
function diagonal_action_descent_equation()
    left, right = balancing_representatives()
    action = diagonal_left_action_representative()
    H.DiagramEquation(:relative_diagonal_action_descent,
        H.document(compose(tensor(ident(:Hreg), left), action, projection2())),
        H.document(compose(tensor(ident(:Hreg), right), action, projection2()));
        category=:relative_target, formula="",
        source="Takeuchi condition for the left bialgebroid coproduct")
end

"""γ_R(a)=Σ f² a S_A⁻¹(f¹) ⊗ e_i; cup outputs e_i,f^i."""
function gamma_R()
    cup = tensor(gen(:Coev_UA), ident(:A))
    delta = tensor(ident(:U), gen(:Delta_A), ident(:A))
    order = perm([3, 4, 2, 1], [:U, :A, :A, :A])
    inverse = tensor(ident(:A), ident(:A), gen(:Sinv_A), ident(:U))
    products = tensor(gen(:M_A), ident(:A), ident(:U))
    last_product = tensor(gen(:M_A), ident(:U))
    compose(cup, delta, order, inverse, products, last_product)
end

source_L() = tensor(ident(:A), gen(:Eta))
target_L() = gamma_R()

"""S_H(a♯u)=(1♯S(u)S²(a_[1]))(a_[0]♯1)."""
function antipode_H()
    coaction = tensor(gamma_R(), ident(:U))
    reorder = perm([1, 3, 2], [:A, :U, :U])
    maps = tensor(ident(:A), gen(:S), gen(:S))
    maps2 = tensor(ident(:A), ident(:U), gen(:S))
    multiply = tensor(ident(:A), gen(:M))
    cross = compose(perm([2, 1], [:A, :U]), gen(:Cross_H_UA))
    compose(coaction, reorder, maps, maps2, multiply, cross)
end

"""S_H⁻¹(a♯u)=(1♯S⁻¹(u))t_L(a)."""
function inverse_antipode_H()
    coaction = tensor(gamma_R(), gen(:Sinv))
    reorder = perm([3, 1, 2], [:A, :U, :U])
    multiplied = tensor(gen(:Cross_H_UA), ident(:U))
    compose(coaction, reorder, multiplied, tensor(ident(:A), gen(:M)))
end

"""h⋅a := t_L(a)h. The two outputs are raw representatives, not equal raw tensors."""
function balancing_coordinate_representatives()
    inputs = [:A, :U, :A, :A, :U] # h, a, k
    lhs_order = perm([3, 1, 2, 4, 5], inputs)
    lhs = compose(lhs_order,
        tensor(target_L(), ident(:A), ident(:U), ident(:A), ident(:U)),
        tensor(A3.normal_product(), ident(:A), ident(:U)))
    rhs = compose(
        tensor(ident(:A), ident(:U), source_L(), ident(:A), ident(:U)),
        tensor(ident(:A), ident(:U), A3.normal_product()))
    return lhs, rhs
end

function balancing_representatives()
    inputs = [:Hreg, :A, :Hreg]
    lhs = compose(perm([2, 1, 3], inputs),
        tensor(gen(:Target_Hreg), ident(:Hreg), ident(:Hreg)),
        tensor(gen(:Mu_Hreg), ident(:Hreg)))
    rhs = compose(tensor(ident(:Hreg), gen(:Source_Hreg), ident(:Hreg)),
        tensor(ident(:Hreg), gen(:Mu_Hreg)))
    lhs, rhs
end

"""Parallel raw representatives; equality is asserted only after Pi2."""
struct BalancingRelation
    object::RelativeObject
    lhs::H.TensorDiagram
    rhs::H.TensorDiagram
end
balancing_relation() = BalancingRelation(Hreg2, balancing_representatives()...)

"""A genuine Vect equation with codomain Hreg2, never a raw-tensor rewrite."""
function projected_balancing_equation()
    left, right = balancing_representatives()
    H.DiagramEquation(:relative_balancing,
        H.document(compose(left, projection2())),
        H.document(compose(right, projection2()));
        category=:relative_definition, formula="",
        source="coequalizer definition of Hreg tensor_A Hreg")
end

function projected_triple_balancing_equations()
    left, right = balancing_representatives()
    first = H.DiagramEquation(:relative_balancing3_12,
        H.document(compose(tensor(left, ident(:Hreg)), projection3())),
        H.document(compose(tensor(right, ident(:Hreg)), projection3()));
        category=:relative_definition, formula="",
        source="first adjacent coequalizer relation defining Hreg tensor_A Hreg tensor_A Hreg")
    second = H.DiagramEquation(:relative_balancing3_23,
        H.document(compose(tensor(ident(:Hreg), left), projection3())),
        H.document(compose(tensor(ident(:Hreg), right), projection3()));
        category=:relative_definition, formula="",
        source="second adjacent coequalizer relation defining Hreg tensor_A Hreg tensor_A Hreg")
    first, second
end

"""The formulas declared by the chosen Hopf-algebroid structure."""
function structure_definition_equations()
    entries = (
        (:relative_gamma_R, :Gamma_R, gamma_R(), "PJ260911 coaction formula"),
        (:relative_source_L, :Source_L, source_L(), "s_L(a)=a sharp 1"),
        (:relative_target_L, :Target_L, target_L(), "t_L(a)=gamma_R(a)"),
        (:relative_antipode_H, :Antipode_H, antipode_H(),
            "fixed S_H(a sharp u)=(1 sharp S(u)S^2(a_[1]))(a_[0] sharp 1)"),
        (:relative_antipode_H_inverse, :Antipode_H_inverse, inverse_antipode_H(),
            "fixed inverse antipode formula"),
        (:relative_multiply_Hreg, :Mu_Hreg, multiply_Hreg_coordinates(),
            "Hreg is the regular Heisenberg algebra A sharp U"),
        (:relative_W_Hreg, :W_Hreg, W_Hreg_coordinates(),
            "canonical W transported through the explicit Hreg coordinate pack"),
        (:relative_coproduct_Hreg, :Delta_Hreg, coproduct_Hreg_coordinates(),
            "left bialgebroid coproduct representative"),
        (:relative_source_Hreg, :Source_Hreg, source_Hreg_coordinates(),
            "source map followed by the explicit Hreg coordinate pack"),
        (:relative_target_Hreg, :Target_Hreg, target_Hreg_coordinates(),
            "target map followed by the explicit Hreg coordinate pack"),
        (:relative_antipode_Hreg, :Antipode_Hreg, antipode_Hreg_coordinates(),
            "fixed total antipode in the explicit Hreg coordinates"),
    )
    [H.DiagramEquation(name, H.document(gen(op)), H.document(rhs);
        category=:relative_definition, formula="", source=source)
     for (name, op, rhs, source) in entries]
end

function pack_equations()
    ((:relative_pack_unpack_Hreg, compose(pack_Hreg(), unpack_Hreg()), ident(:A, :U)),
     (:relative_unpack_pack_Hreg, compose(unpack_Hreg(), pack_Hreg()), ident(:Hreg))) .|>
        entry -> H.DiagramEquation(entry[1], H.document(entry[2]),
            H.document(entry[3]); category=:relative_definition, formula="",
            source="Hreg is A tensor U as a vector space")
end

function source_target_commutation_equation()
    left = compose(tensor(gen(:Target_Hreg), gen(:Source_Hreg)),
                   gen(:Mu_Hreg))
    right = compose(perm([2, 1], [:A, :A]),
                    tensor(gen(:Source_Hreg), gen(:Target_Hreg)),
                    gen(:Mu_Hreg))
    H.DiagramEquation(:relative_source_target_commute,
        H.document(left), H.document(right); category=:relative_target,
        formula="", source="commuting source and target images")
end

function source_target_coordinate_equation()
    left = compose(tensor(target_L(), source_L()), A3.normal_product())
    right = compose(perm([2, 1], [:A, :A]),
        tensor(source_L(), target_L()), A3.normal_product())
    H.DiagramEquation(:relative_source_target_coordinates,
        H.document(left), H.document(right);
        category=:relative_target, formula="",
        source="source and target commutation in A,U coordinates")
end

function antipode_target_equation()
    H.DiagramEquation(:relative_antipode_target,
        H.document(compose(gen(:Target_Hreg), gen(:Antipode_Hreg))),
        H.document(gen(:Source_Hreg)); category=:relative_target,
        formula="", source="S_H composed with t_L equals s_L")
end

function gamma_coaction_equations()
    gamma = gamma_R()
    coassociative = H.DiagramEquation(:relative_gamma_coassociative,
        H.document(compose(gamma, tensor(gamma, ident(:U)))),
        H.document(compose(gamma, tensor(ident(:A), gen(:Delta))));
        category=:relative_target, formula="", source="right U-coaction on A")
    counit = H.DiagramEquation(:relative_gamma_counit,
        H.document(compose(gamma, tensor(ident(:A), gen(:Epsilon)))),
        H.document(ident(:A));
        category=:relative_target, formula="", source="right U-coaction on A")
    coassociative, counit
end

function antipode_target_coordinate_equation()
    H.DiagramEquation(:relative_antipode_target_coordinates,
        H.document(compose(target_L(), antipode_H())),
        H.document(source_L()); category=:relative_target, formula="",
        source="S_H t_L=s_L in A,U coordinates")
end

function gamma_unit_equation()
    H.DiagramEquation(:relative_gamma_unit,
        H.document(compose(gen(:Eta_A), gamma_R())),
        H.document(tensor(gen(:Eta_A), gen(:Eta)));
        category=:relative_target, formula="", source="coaction on the A unit")
end

function gamma_op_product_equation()
    rhs = compose(tensor(gamma_R(), gamma_R()),
        perm([1, 3, 4, 2], [:A, :U, :A, :U]),
        tensor(gen(:M_A), gen(:M)))
    H.DiagramEquation(:relative_gamma_op_product,
        H.document(compose(gen(:M_A), gamma_R())), H.document(rhs);
        category=:relative_target, formula="",
        source="op-comodule algebra law for the adjoint coaction")
end

function antipode_U_generator_equation()
    H.DiagramEquation(:relative_antipode_U_generator,
        H.document(compose(tensor(gen(:Eta_A), ident(:U)), antipode_H())),
        H.document(tensor(gen(:Eta_A), gen(:S)));
        category=:relative_target, formula="", source="S_H(1 sharp u)=1 sharp S(u)")
end

function antipode_U_antiproduct_equation()
    generator = tensor(gen(:Eta_A), ident(:U))
    image = tensor(gen(:Eta_A), gen(:S))
    H.DiagramEquation(:relative_antipode_U_antiproduct_coordinates,
        H.document(compose(gen(:M), generator, antipode_H())),
        H.document(compose(perm([2, 1], [:U, :U]),
            tensor(image, image), A3.normal_product()));
        category=:relative_target, formula="",
        source="anti-product on the 1 sharp U generator subalgebra")
end

function S2_multiplicative_equation()
    H.DiagramEquation(:relative_S2_multiplicative_U,
        H.document(compose(gen(:M), gen(:S), gen(:S))),
        H.document(compose(tensor(gen(:S), gen(:S)),
            tensor(gen(:S), gen(:S)), gen(:M)));
        category=:relative_target, formula="",
        source="S_U squared preserves multiplication by two anti-product rewrites")
end

source_generator_Hreg() = gen(:Source_Hreg)
U_generator_Hreg() = compose(tensor(gen(:Eta_A), ident(:U)), pack_Hreg())

function antipode_source_antiproduct_equation()
    image = compose(source_generator_Hreg(), gen(:Antipode_Hreg))
    H.DiagramEquation(:relative_antipode_source_antiproduct,
        H.document(compose(gen(:M_A), image)),
        H.document(compose(perm([2, 1], [:A, :A]),
            tensor(image, image), gen(:Mu_Hreg)));
        category=:relative_target, formula="",
        source="A/A generator condition for S_H anti-multiplicativity")
end

function antipode_source_commutes_source_equation()
    image = compose(source_generator_Hreg(), gen(:Antipode_Hreg))
    source = source_generator_Hreg()
    H.DiagramEquation(:relative_antipode_source_commutes_source,
        H.document(compose(tensor(image, source), gen(:Mu_Hreg))),
        H.document(compose(perm([2, 1], [:A, :A]),
            tensor(source, image), gen(:Mu_Hreg)));
        category=:relative_target, formula="",
        source="right-source image centralizes the left-source image")
end

function antipode_cross_compatibility_equation()
    source_image = compose(source_generator_Hreg(), gen(:Antipode_Hreg))
    U_image = compose(U_generator_Hreg(), gen(:Antipode_Hreg))
    lhs = compose(tensor(U_generator_Hreg(), source_generator_Hreg()),
        gen(:Mu_Hreg), gen(:Antipode_Hreg))
    rhs = compose(perm([2, 1], [:U, :A]),
        tensor(source_image, U_image), gen(:Mu_Hreg))
    H.DiagramEquation(:relative_antipode_cross_compatibility,
        H.document(lhs), H.document(rhs); category=:relative_target,
        formula="", source="U/A cross-generator condition for S_H anti-multiplicativity")
end

"""The fixed total antipode must reverse the regular Heisenberg product.
This is a target, not a definition of Antipode_Hreg or a registered rule.
"""
function antipode_antimultiplicativity_equation()
    mu, sh = gen(:Mu_Hreg), gen(:Antipode_Hreg)
    H.DiagramEquation(:relative_antipode_antimultiplicative,
        H.document(compose(mu, sh)),
        H.document(compose(perm([2, 1], [:Hreg, :Hreg]),
                           tensor(sh, sh), mu));
        category=:relative_target, formula="",
        source="fixed S_H reverses multiplication in A sharp U")
end

"""Associativity target, derived below from the Heisenberg cross definition."""
function associative_Hreg_equation()
    mu = gen(:Mu_Hreg)
    H.DiagramEquation(:associative_Hreg,
        H.document(compose(tensor(mu, ident(:Hreg)), mu)),
        H.document(compose(tensor(ident(:Hreg), mu), mu));
        category=:relative_target, formula="",
        source="associativity of the Heisenberg smash product")
end

"""Two generic distributive-law targets for the declared Heisenberg cross."""
function heisenberg_cross_compatibility_equations()
    cross = gen(:Cross_H_UA)
    product_u = H.DiagramEquation(:relative_cross_product_U,
        H.document(compose(tensor(gen(:M), ident(:A)), cross)),
        H.document(compose(tensor(ident(:U), cross),
            tensor(cross, ident(:U)), tensor(ident(:A), gen(:M))));
        category=:relative_target, formula="",
        source="distributive law for U multiplication")
    product_a = H.DiagramEquation(:relative_cross_product_A,
        H.document(compose(tensor(ident(:U), gen(:M_A)), cross)),
        H.document(compose(tensor(cross, ident(:A)),
            tensor(ident(:A), cross), tensor(gen(:M_A), ident(:U))));
        category=:relative_target, formula="",
        source="distributive law for A multiplication")
    product_u, product_a
end

"""Replay both generic distributive laws from the cross definition and duality."""
function cross_compatibility_certificates!(registry)
    proofs = Dict{Symbol,H.ProofCertificate}()
    for (index, eq) in enumerate(heisenberg_cross_compatibility_equations())
        right = H.ProofBuilder(Symbol(eq.name, :_right_reduction),
            eq.rhs.diagram, eq.rhs.diagram)
        for _ in 1:2
            A3._apply_first!(right, registry, :heisenberg_cross)
        end
        coassoc = index == 1 ? :coassociativity_A : :coassociativity
        direction = index == 1 ? :forward : :reverse
        _apply_unique!(right, registry, coassoc, direction)

        left = H.ProofBuilder(eq.name, eq.lhs.diagram, eq.rhs.diagram)
        _apply_unique!(left, registry, :heisenberg_cross, :forward)
        _apply_unique!(left, registry,
            index == 1 ? :delta_multiplicativity :
                         :delta_multiplicativity_A, :forward)
        _apply_unique!(left, registry,
            index == 1 ? :pair_product_U : :pair_product_A, :forward)
        H.diagram_isomorphic(left.current, right.current) ||
            error("$(eq.name): reduced diagrams differ")
        for step_index in length(right.steps):-1:1
            step = right.steps[step_index]
            inverse = step.direction === :forward ? :reverse : :forward
            A3._apply_to_target_first!(left, registry, step.rule_id, inverse,
                right.states[step_index])
        end
        proof = H.with_certificate_metadata(H.certificate(left);
            creative_steps=[Dict("step" => 2,
                "reason" => "expand the coproduct of the input product before contracting the pairing")],
            source_lemmas=["heisenberg_cross", "delta_multiplicativity",
                "pair_product", "coassociativity"])
        replay = H.replay_certificate(proof, registry)
        replay.valid || error("$(eq.name): $(replay.reason) $(replay.message)")
        H.register_derived_rule!(registry, eq.name,
            eq.lhs.diagram, eq.rhs.diagram, proof)
        proofs[eq.name] = proof
    end
    proofs
end

function normal_product_associativity_equation()
    mu = A3.normal_product()
    unit = ident(:A, :U)
    H.DiagramEquation(:relative_normal_product_associativity,
        H.document(compose(tensor(mu, unit), mu)),
        H.document(compose(tensor(unit, mu), mu));
        category=:relative_target, formula="",
        source="associativity of the Heisenberg normal product")
end

function normal_product_associativity_certificate!(registry)
    eq = normal_product_associativity_equation()
    right = H.ProofBuilder(:normal_product_assoc_right_reduction,
        eq.rhs.diagram, eq.rhs.diagram)
    _apply_unique!(right, registry, :relative_cross_product_A, :forward)

    left = H.ProofBuilder(eq.name, eq.lhs.diagram, eq.rhs.diagram)
    for id in (:relative_cross_product_U, :associativity, :associativity_A)
        _apply_unique!(left, registry, id, :forward)
    end
    H.diagram_isomorphic(left.current, right.current) ||
        error("normal product associativity reductions differ")
    A3._apply_to_target_first!(left, registry, :relative_cross_product_A,
        :reverse, eq.rhs.diagram)
    proof = H.with_certificate_metadata(H.certificate(left);
        creative_steps=[Dict("step" => 1,
            "reason" => "distribute the U product through the second cross")],
        source_lemmas=["relative_cross_product_U",
            "relative_cross_product_A", "associativity", "associativity_A"])
    replay = H.replay_certificate(proof, registry)
    replay.valid || error("raw associativity: $(replay.reason) $(replay.message)")
    H.register_derived_rule!(registry, eq.name,
        eq.lhs.diagram, eq.rhs.diagram, proof)
    proof
end

function _reduce_Hreg_associativity_side(registry, name, diagram)
    builder = H.ProofBuilder(name, diagram, diagram)
    for _ in 1:2
        A3._apply_first!(builder, registry, :relative_multiply_Hreg)
    end
    _apply_unique!(builder, registry, :relative_pack_unpack_Hreg, :forward)
    builder
end

function associative_Hreg_certificate!(registry)
    eq = associative_Hreg_equation()
    lhs_reduced = _reduce_Hreg_associativity_side(registry,
        :associative_Hreg_lhs_reduction, eq.lhs.diagram)
    rhs_reduced = _reduce_Hreg_associativity_side(registry,
        :associative_Hreg_rhs_reduction, eq.rhs.diagram)
    wrapped(d) = compose(tensor(unpack_Hreg(), unpack_Hreg(), unpack_Hreg()), d,
                         pack_Hreg())
    raw = normal_product_associativity_equation()
    H.diagram_isomorphic(lhs_reduced.current, wrapped(raw.lhs.diagram)) ||
        error("Hreg associativity lhs coordinate reduction differs")
    H.diagram_isomorphic(rhs_reduced.current, wrapped(raw.rhs.diagram)) ||
        error("Hreg associativity rhs coordinate reduction differs")

    builder = H.ProofBuilder(eq.name, eq.lhs.diagram, eq.rhs.diagram)
    for step in lhs_reduced.steps
        H.apply_rule!(builder, registry, step.rule_id, step.direction, step.location)
    end
    _apply_unique!(builder, registry,
        :relative_normal_product_associativity, :forward)
    for index in length(rhs_reduced.steps):-1:1
        step = rhs_reduced.steps[index]
        direction = step.direction === :forward ? :reverse : :forward
        A3._apply_to_target_first!(builder, registry, step.rule_id,
            direction, rhs_reduced.states[index])
    end
    proof = H.with_certificate_metadata(H.certificate(builder);
        creative_steps=[Dict("step" => length(lhs_reduced.steps) + 1,
            "reason" => "lift the replayed normal-product associativity through explicit Hreg coordinates")],
        source_lemmas=["relative_normal_product_associativity"])
    replay = H.replay_certificate(proof, registry)
    replay.valid || error("Hreg associativity: $(replay.reason) $(replay.message)")
    H.register_derived_rule!(registry, eq.name,
        eq.lhs.diagram, eq.rhs.diagram, proof)
    proof
end

function _apply_unique!(builder, registry, id::Symbol, direction::Symbol)
    rule = registry.rules[id]
    side = direction === :forward ? rule.lhs : rule.rhs
    matches = H.find_matches(side, builder.current)
    length(matches) == 1 || error("$id/$direction: expected one match, found $(length(matches))")
    H.apply_rule!(builder, registry, id, direction, only(matches))
end

function _apply_nth!(builder, registry, id::Symbol, direction::Symbol,
                     index::Int, expected_count::Int)
    rule = registry.rules[id]
    side = direction === :forward ? rule.lhs : rule.rhs
    matches = H.find_matches(side, builder.current)
    length(matches) == expected_count ||
        error("$id/$direction: expected $expected_count matches, found $(length(matches))")
    H.apply_rule!(builder, registry, id, direction, matches[index])
end

"""Derive target/source commutation from the element-level dual-basis route.

The opposite-coproduct inverse-antipode contraction and inverse-antipode
anti-product are themselves replayed Area2 lemmas, never new base rules.
"""
function source_target_certificates!(registry)
    if haskey(registry.rules, :relative_source_target_commute)
        return (coordinates=registry.rules[:relative_source_target_coordinates].certificate,
            packed=registry.rules[:relative_source_target_commute].certificate,
            inverse_opposite=registry.rules[:inverse_opposite_antipode_right_A].certificate,
            inverse_antiproduct=registry.rules[:sinv_anti_multiplicative_A].certificate)
    end
    haskey(registry.rules, :antipode_anti_multiplicative_A) ||
        H._register_phase1_area2_lemmas!(registry)
    haskey(registry.rules, :sinv_unit_A) ||
        H._inverse_antipode_unit_counit_certificates!(registry)
    haskey(registry.rules, :inverse_opposite_antipode_right_A) ||
        H._inverse_opposite_antipode_certificates!(registry)
    H._area2_inverse_anti_multiplicative_A!(registry)
    haskey(registry.rules, :heisenberg_cross_unit_A) ||
        A3.cross_unit_certificates!(registry)

    eq = source_target_coordinate_equation()
    builder = H.ProofBuilder(eq.name, eq.lhs.diagram, eq.rhs.diagram;
        assumptions=[:bijective_antipode])
    for (id, direction) in ((:heisenberg_cross, :forward),
                            (:dual_delta_product, :forward),
                            (:delta_multiplicativity_A, :forward),
                            (:sinv_anti_multiplicative_A, :reverse),
                            (:snake_UA_A, :forward),
                            (:right_unit, :forward))
        _apply_unique!(builder, registry, id, direction)
    end
    _apply_nth!(builder, registry, :associativity_A, :forward, 2, 3)
    _apply_nth!(builder, registry, :associativity_A, :forward, 3, 3)
    _apply_unique!(builder, registry, :coassociativity_A, :reverse)
    for id in (:inverse_opposite_antipode_right_A,
               :left_counit_A, :right_unit_A)
        _apply_unique!(builder, registry, id, :forward)
    end
    _apply_nth!(builder, registry, :associativity_A, :forward, 2, 2)
    _apply_unique!(builder, registry, :associativity_A, :forward)

    right = H.ProofBuilder(:relative_source_target_right_reduction,
        eq.rhs.diagram, eq.rhs.diagram;
        assumptions=[:bijective_antipode])
    _apply_unique!(right, registry, :heisenberg_cross_unit_A, :forward)
    _apply_unique!(right, registry, :left_unit, :forward)
    H.diagram_isomorphic(builder.current, right.current) ||
        error("source-target coordinate reductions differ")
    for index in length(right.steps):-1:1
        step = right.steps[index]
        direction = step.direction === :forward ? :reverse : :forward
        A3._apply_to_target_first!(builder, registry, step.rule_id,
            direction, right.states[index])
    end
    coordinate = H.with_certificate_metadata(H.certificate(builder);
        creative_steps=[
            Dict("step" => 1, "reason" => "expand the smash cross"),
            Dict("step" => 2, "reason" => "split the dual-basis coproduct"),
            Dict("step" => 7, "reason" => "reassociate the A product to expose the antipode factor"),
            Dict("step" => 9, "reason" => "coassociate the A coproduct to expose the inverse opposite antipode contraction")],
        source_lemmas=["dual_delta_product", "sinv_anti_multiplicative_A",
            "inverse_opposite_antipode_right_A", "heisenberg_cross_unit_A"])
    replay = H.replay_certificate(coordinate, registry)
    replay.valid || error("source-target coordinates: $(replay.reason) $(replay.message)")
    H.register_derived_rule!(registry, eq.name,
        eq.lhs.diagram, eq.rhs.diagram, coordinate)

    packed_eq = source_target_commutation_equation()
    packed = H.ProofBuilder(packed_eq.name,
        packed_eq.lhs.diagram, packed_eq.rhs.diagram;
        assumptions=[:bijective_antipode])
    for id in (:relative_source_Hreg, :relative_target_Hreg,
               :relative_multiply_Hreg)
        _apply_unique!(packed, registry, id, :forward)
    end
    for _ in 1:2
        A3._apply_first!(packed, registry, :relative_pack_unpack_Hreg)
    end
    for id in (:relative_source_L, :relative_target_L,
               :relative_source_target_coordinates)
        _apply_unique!(packed, registry, id, :forward)
    end
    packed_right = H.ProofBuilder(:relative_source_target_packed_right_reduction,
        packed_eq.rhs.diagram, packed_eq.rhs.diagram;
        assumptions=[:bijective_antipode])
    for id in (:relative_source_Hreg, :relative_target_Hreg,
               :relative_multiply_Hreg)
        _apply_unique!(packed_right, registry, id, :forward)
    end
    for _ in 1:2
        A3._apply_first!(packed_right, registry, :relative_pack_unpack_Hreg)
    end
    for id in (:relative_source_L, :relative_target_L)
        _apply_unique!(packed_right, registry, id, :forward)
    end
    H.diagram_isomorphic(packed.current, packed_right.current) ||
        error("source-target packed reductions differ")
    for index in length(packed_right.steps):-1:1
        step = packed_right.steps[index]
        direction = step.direction === :forward ? :reverse : :forward
        A3._apply_to_target_first!(packed, registry, step.rule_id,
            direction, packed_right.states[index])
    end
    packed_proof = H.with_certificate_metadata(H.certificate(packed);
        creative_steps=[Dict("step" => 8,
            "reason" => "lift the coordinate certificate through explicit Hreg pack/unpack")],
        source_lemmas=["relative_source_target_coordinates"])
    replay = H.replay_certificate(packed_proof, registry)
    replay.valid || error("source-target packed: $(replay.reason) $(replay.message)")
    H.register_derived_rule!(registry, packed_eq.name,
        packed_eq.lhs.diagram, packed_eq.rhs.diagram, packed_proof)
    return (coordinates=coordinate, packed=packed_proof,
        inverse_opposite=registry.rules[:inverse_opposite_antipode_right_A].certificate,
        inverse_antiproduct=registry.rules[:sinv_anti_multiplicative_A].certificate)
end

"""Replay the right U-coaction laws for the fixed dual-basis gamma formula."""
function gamma_coaction_certificates!(registry)
    haskey(registry.rules, :antipode_anti_multiplicative_A) ||
        H._register_phase1_area2_lemmas!(registry)
    haskey(registry.rules, :sinv_unit_A) ||
        H._inverse_antipode_unit_counit_certificates!(registry)
    H._area2_inverse_anti_multiplicative_A!(registry)
    coeq, cueq = gamma_coaction_equations()

    counit = H.ProofBuilder(cueq.name, cueq.lhs.diagram, cueq.rhs.diagram;
        assumptions=[:bijective_antipode])
    for id in (:dual_counit_unit_A, :delta_unit_A, :sinv_unit_A,
               :left_unit_A, :right_unit_A)
        _apply_unique!(counit, registry, id, :forward)
    end
    counit_proof = H.with_certificate_metadata(H.certificate(counit);
        source_lemmas=["dual_counit_unit_A", "sinv_unit_A"])
    replay = H.replay_certificate(counit_proof, registry)
    replay.valid || error("gamma counit: $(replay.reason) $(replay.message)")
    H.register_derived_rule!(registry, cueq.name,
        cueq.lhs.diagram, cueq.rhs.diagram, counit_proof)

    right = H.ProofBuilder(:relative_gamma_coassoc_right_reduction,
        coeq.rhs.diagram, coeq.rhs.diagram;
        assumptions=[:bijective_antipode])
    for (id, direction) in ((:dual_delta_product, :forward),
                            (:delta_multiplicativity_A, :forward),
                            (:sinv_anti_multiplicative_A, :reverse),
                            (:associativity_A, :reverse))
        _apply_unique!(right, registry, id, direction)
    end
    _apply_nth!(right, registry, :associativity_A, :forward, 2, 3)
    _apply_nth!(right, registry, :associativity_A, :forward, 2, 2)
    builder = H.ProofBuilder(coeq.name, coeq.lhs.diagram, coeq.rhs.diagram;
        assumptions=[:bijective_antipode])
    H.diagram_isomorphic(builder.current, right.current) ||
        error("gamma coassociativity reductions differ")
    for index in length(right.steps):-1:1
        step = right.steps[index]
        direction = step.direction === :forward ? :reverse : :forward
        A3._apply_to_target_first!(builder, registry, step.rule_id,
            direction, right.states[index])
    end
    coassoc_proof = H.with_certificate_metadata(H.certificate(builder);
        creative_steps=[Dict("step" => 6,
            "reason" => "recognize the two dual-basis cups as a coproduct of the U leg after redistributing the A product")],
        source_lemmas=["dual_delta_product", "delta_multiplicativity_A",
            "sinv_anti_multiplicative_A"])
    replay = H.replay_certificate(coassoc_proof, registry)
    replay.valid || error("gamma coassociativity: $(replay.reason) $(replay.message)")
    H.register_derived_rule!(registry, coeq.name,
        coeq.lhs.diagram, coeq.rhs.diagram, coassoc_proof)
    return (coassociative=coassoc_proof, counit=counit_proof)
end

"""Use coaction, S anti-product, and the U antipode axiom for S_H t_L=s_L."""
function antipode_target_certificates!(registry)
    gamma = gamma_coaction_certificates!(registry)
    haskey(registry.rules, :heisenberg_cross_unit_A) ||
        A3.cross_unit_certificates!(registry)
    eq = antipode_target_coordinate_equation()
    builder = H.ProofBuilder(eq.name, eq.lhs.diagram, eq.rhs.diagram;
        assumptions=[:bijective_antipode])
    for id in (:relative_gamma_coassociative,
               :antipode_anti_multiplicative, :left_antipode,
               :relative_gamma_counit, :antipode_unit,
               :heisenberg_cross_unit_A)
        _apply_unique!(builder, registry, id,
            id === :antipode_anti_multiplicative ? :reverse : :forward)
    end
    coordinate = H.with_certificate_metadata(H.certificate(builder);
        creative_steps=[Dict("step" => 2,
            "reason" => "combine S(u_(2))S^2(u_(1)) as S(S(u_(1))u_(2))")],
        source_lemmas=["relative_gamma_coassociative",
            "antipode_anti_multiplicative", "left_antipode",
            "relative_gamma_counit", "heisenberg_cross_unit_A"])
    replay = H.replay_certificate(coordinate, registry)
    replay.valid || error("antipode target coordinates: $(replay.reason) $(replay.message)")
    H.register_derived_rule!(registry, eq.name,
        eq.lhs.diagram, eq.rhs.diagram, coordinate)

    packed_eq = antipode_target_equation()
    packed = H.ProofBuilder(packed_eq.name,
        packed_eq.lhs.diagram, packed_eq.rhs.diagram;
        assumptions=[:bijective_antipode])
    for id in (:relative_target_Hreg, :relative_antipode_Hreg,
               :relative_pack_unpack_Hreg, :relative_target_L,
               :relative_antipode_H, :relative_antipode_target_coordinates)
        _apply_unique!(packed, registry, id, :forward)
    end
    right = H.ProofBuilder(:relative_antipode_target_right_reduction,
        packed_eq.rhs.diagram, packed_eq.rhs.diagram;
        assumptions=[:bijective_antipode])
    for id in (:relative_source_Hreg, :relative_source_L)
        _apply_unique!(right, registry, id, :forward)
    end
    H.diagram_isomorphic(packed.current, right.current) ||
        error("antipode target packed reductions differ")
    for index in length(right.steps):-1:1
        step = right.steps[index]
        A3._apply_to_target_first!(packed, registry, step.rule_id,
            :reverse, right.states[index])
    end
    packed_proof = H.with_certificate_metadata(H.certificate(packed);
        creative_steps=[Dict("step" => 6,
            "reason" => "lift the coordinate target-antipode certificate through Hreg pack/unpack")],
        source_lemmas=["relative_antipode_target_coordinates"])
    replay = H.replay_certificate(packed_proof, registry)
    replay.valid || error("antipode target packed: $(replay.reason) $(replay.message)")
    H.register_derived_rule!(registry, packed_eq.name,
        packed_eq.lhs.diagram, packed_eq.rhs.diagram, packed_proof)
    return (coassociative=gamma.coassociative, counit=gamma.counit,
        coordinates=coordinate, packed=packed_proof)
end

"""Replay gamma(1)=1 tensor 1 and the U-generator restriction of S_H."""
function antipode_U_generator_certificates!(registry)
    haskey(registry.rules, :inverse_opposite_antipode_left_A) || begin
        haskey(registry.rules, :antipode_anti_multiplicative_A) ||
            H._register_phase1_area2_lemmas!(registry)
        haskey(registry.rules, :sinv_unit_A) ||
            H._inverse_antipode_unit_counit_certificates!(registry)
        H._inverse_opposite_antipode_certificates!(registry)
    end
    haskey(registry.rules, :heisenberg_cross_unit_U) ||
        A3.cross_unit_certificates!(registry)
    geq = gamma_unit_equation()
    gamma = H.ProofBuilder(geq.name, geq.lhs.diagram, geq.rhs.diagram;
        assumptions=[:bijective_antipode])
    for id in (:right_unit_A, :inverse_opposite_antipode_left_A,
               :dual_counit_unit_U)
        _apply_unique!(gamma, registry, id, :forward)
    end
    gamma_proof = H.with_certificate_metadata(H.certificate(gamma);
        source_lemmas=["inverse_opposite_antipode_left_A", "dual_counit_unit_U"])
    replay = H.replay_certificate(gamma_proof, registry)
    replay.valid || error("gamma unit: $(replay.reason) $(replay.message)")
    H.register_derived_rule!(registry, geq.name,
        geq.lhs.diagram, geq.rhs.diagram, gamma_proof)

    eq = antipode_U_generator_equation()
    builder = H.ProofBuilder(eq.name, eq.lhs.diagram, eq.rhs.diagram;
        assumptions=[:bijective_antipode])
    for id in (:relative_gamma_unit, :antipode_unit, :antipode_unit,
               :right_unit, :heisenberg_cross_unit_U)
        _apply_unique!(builder, registry, id, :forward)
    end
    proof = H.with_certificate_metadata(H.certificate(builder);
        source_lemmas=["relative_gamma_unit", "antipode_unit",
            "heisenberg_cross_unit_U"])
    replay = H.replay_certificate(proof, registry)
    replay.valid || error("antipode U generator: $(replay.reason) $(replay.message)")
    H.register_derived_rule!(registry, eq.name,
        eq.lhs.diagram, eq.rhs.diagram, proof)
    return (gamma_unit=gamma_proof, antipode_U=proof)
end

function antipode_U_antiproduct_certificate!(registry)
    haskey(registry.rules, :relative_antipode_U_generator) ||
        antipode_U_generator_certificates!(registry)
    eq = antipode_U_antiproduct_equation()
    builder = H.ProofBuilder(eq.name, eq.lhs.diagram, eq.rhs.diagram;
        assumptions=[:bijective_antipode])
    for id in (:relative_antipode_U_generator,
               :antipode_anti_multiplicative)
        _apply_unique!(builder, registry, id, :forward)
    end
    right = H.ProofBuilder(:relative_antipode_U_antiproduct_right_reduction,
        eq.rhs.diagram, eq.rhs.diagram;
        assumptions=[:bijective_antipode])
    for id in (:heisenberg_cross_unit_U, :left_unit_A)
        _apply_unique!(right, registry, id, :forward)
    end
    H.diagram_isomorphic(builder.current, right.current) ||
        error("U-generator anti-product reductions differ")
    for index in length(right.steps):-1:1
        step = right.steps[index]
        A3._apply_to_target_first!(builder, registry, step.rule_id,
            :reverse, right.states[index])
    end
    proof = H.with_certificate_metadata(H.certificate(builder);
        creative_steps=[Dict("step" => 2,
            "reason" => "apply replayed anti-product of the U antipode in the embedded U generator")],
        source_lemmas=["relative_antipode_U_generator",
            "antipode_anti_multiplicative", "heisenberg_cross_unit_U"])
    replay = H.replay_certificate(proof, registry)
    replay.valid || error("U-generator anti-product: $(replay.reason) $(replay.message)")
    H.register_derived_rule!(registry, eq.name,
        eq.lhs.diagram, eq.rhs.diagram, proof)
    proof
end

"""Prove gamma(ab)=a[0]b[0] tensor b[1]a[1] by inverse antipode contraction."""
function gamma_op_product_certificate!(registry)
    haskey(registry.rules, :relative_gamma_op_product) &&
        return registry.rules[:relative_gamma_op_product].certificate
    haskey(registry.rules, :inverse_opposite_antipode_right_A) || begin
        haskey(registry.rules, :antipode_anti_multiplicative_A) ||
            H._register_phase1_area2_lemmas!(registry)
        haskey(registry.rules, :sinv_unit_A) ||
            H._inverse_antipode_unit_counit_certificates!(registry)
        H._inverse_opposite_antipode_certificates!(registry)
    end
    eq = gamma_op_product_equation()
    right = H.ProofBuilder(:relative_gamma_op_product_right_reduction,
        eq.rhs.diagram, eq.rhs.diagram;
        assumptions=[:bijective_antipode])
    _apply_unique!(right, registry, :dual_product_delta, :reverse)
    _apply_unique!(right, registry, :coassociativity_A, :forward)
    _apply_nth!(right, registry, :coassociativity_A, :reverse, 2, 2)
    _apply_nth!(right, registry, :associativity_A, :forward, 2, 3)
    _apply_nth!(right, registry, :associativity_A, :reverse, 1, 2)
    _apply_nth!(right, registry, :associativity_A, :reverse, 1, 2)
    for id in (:inverse_opposite_antipode_right_A,
               :left_counit_A, :left_unit_A)
        _apply_unique!(right, registry, id, :forward)
    end
    _apply_unique!(right, registry, :associativity_A, :reverse)
    _apply_nth!(right, registry, :associativity_A, :forward, 1, 2)
    H.diagram_isomorphic(right.current, eq.lhs.diagram) ||
        error("gamma opposite product reduction differs from the defining formula")
    builder = H.ProofBuilder(eq.name, eq.lhs.diagram, eq.rhs.diagram;
        assumptions=[:bijective_antipode])
    for index in length(right.steps):-1:1
        step = right.steps[index]
        direction = step.direction === :forward ? :reverse : :forward
        A3._apply_to_target_first!(builder, registry, step.rule_id,
            direction, right.states[index])
    end
    proof = H.with_certificate_metadata(H.certificate(builder);
        creative_steps=[Dict("step" => 9,
            "reason" => "reassociate fourfold A coproduct so S_A^{-1}(r_(3))r_(2) is a registered contraction")],
        source_lemmas=["dual_product_delta", "coassociativity_A",
            "inverse_opposite_antipode_right_A"])
    replay = H.replay_certificate(proof, registry)
    replay.valid || error("gamma opposite product: $(replay.reason) $(replay.message)")
    H.register_derived_rule!(registry, eq.name,
        eq.lhs.diagram, eq.rhs.diagram, proof)
    proof
end

function S2_multiplicative_certificate!(registry)
    haskey(registry.rules, :antipode_anti_multiplicative) ||
        H._register_phase1_area2_lemmas!(registry)
    eq = S2_multiplicative_equation()
    builder = H.ProofBuilder(eq.name, eq.lhs.diagram, eq.rhs.diagram)
    for _ in 1:2
        _apply_unique!(builder, registry, :antipode_anti_multiplicative, :forward)
    end
    proof = H.with_certificate_metadata(H.certificate(builder);
        source_lemmas=["antipode_anti_multiplicative"])
    replay = H.replay_certificate(proof, registry)
    replay.valid || error("S squared multiplication: $(replay.reason) $(replay.message)")
    H.register_derived_rule!(registry, eq.name,
        eq.lhs.diagram, eq.rhs.diagram, proof)
    proof
end

"""Replay descent after the derived Hreg associativity and coequalizer relation."""
function descent_certificate!(registry)
    eq = descent_equation()
    builder = H.ProofBuilder(eq.name, eq.lhs.diagram, eq.rhs.diagram;
        assumptions=[:bijective_antipode])
    _apply_unique!(builder, registry, :associative_Hreg, :forward)
    _apply_unique!(builder, registry, :relative_balancing, :forward)
    _apply_unique!(builder, registry, :associative_Hreg, :reverse)
    proof = H.with_certificate_metadata(H.certificate(builder);
        creative_steps=[Dict("step" => 1,
            "reason" => "reassociate right multiplication to expose the quotient coequalizer")],
        source_lemmas=["associative_Hreg", "relative_balancing"])
    replay = H.replay_certificate(proof, registry)
    replay.valid || error("descent replay failed: $(replay.reason) $(replay.message)")
    H.register_derived_rule!(registry, eq.name, eq.lhs.diagram, eq.rhs.diagram, proof)
    proof
end

function D2_inverse_descent_certificate!(registry)
    eq = D2_inverse_descent_equation()
    builder = H.ProofBuilder(eq.name, eq.lhs.diagram, eq.rhs.diagram;
        assumptions=[:bijective_antipode])
    _apply_unique!(builder, registry, :associative_Hreg, :forward)
    _apply_unique!(builder, registry, :relative_balancing, :forward)
    _apply_unique!(builder, registry, :associative_Hreg, :reverse)
    proof = H.with_certificate_metadata(H.certificate(builder);
        creative_steps=[Dict("step" => 1,
            "reason" => "reassociate inverse-W right multiplication to expose the coequalizer")],
        source_lemmas=["associative_Hreg", "relative_balancing"])
    replay = H.replay_certificate(proof, registry)
    replay.valid || error("inverse D2 descent: $(replay.reason) $(replay.message)")
    H.register_derived_rule!(registry, eq.name,
        eq.lhs.diagram, eq.rhs.diagram, proof)
    proof
end

function linearity_certificate!(registry)
    eq = diagonal_linearity_equation()
    builder = H.ProofBuilder(eq.name, eq.lhs.diagram, eq.rhs.diagram;
        assumptions=Symbol[])
    for _ in 1:2
        rule = registry.rules[:associative_Hreg]
        matches = H.find_matches(rule.lhs, builder.current)
        isempty(matches) && error("missing associativity match in diagonal linearity")
        H.apply_rule!(builder, registry, :associative_Hreg, :forward, first(matches))
    end
    proof = H.with_certificate_metadata(H.certificate(builder);
        creative_steps=[Dict("step" => 1,
            "reason" => "apply associativity separately on the two regular factors")],
        source_lemmas=["associative_Hreg"])
    replay = H.replay_certificate(proof, registry)
    replay.valid || error("linearity replay failed: $(replay.reason) $(replay.message)")
    H.register_derived_rule!(registry, eq.name, eq.lhs.diagram, eq.rhs.diagram, proof)
    proof
end

function D3_word_pentagon_certificate!(registry)
    eq = D3_word_pentagon_equation()
    builder = H.ProofBuilder(eq.name, eq.lhs.diagram, eq.rhs.diagram)
    _apply_unique!(builder, registry, :heisenberg_pentagon, :reverse)
    proof = H.with_certificate_metadata(H.certificate(builder);
        creative_steps=[Dict("step" => 1,
            "reason" => "embed the replayed W pentagon in the three-factor right-action context before Pi3")],
        source_lemmas=["heisenberg_pentagon"])
    replay = H.replay_certificate(proof, registry)
    replay.valid || error("D3 word pentagon: $(replay.reason) $(replay.message)")
    H.register_derived_rule!(registry, eq.name,
        eq.lhs.diagram, eq.rhs.diagram, proof)
    proof
end

function D3_right_action_descent_certificates!(registry)
    proofs = Dict{Symbol,H.ProofCertificate}()
    for (index, eq) in enumerate(D3_right_action_descent_equations())
        builder = H.ProofBuilder(eq.name, eq.lhs.diagram, eq.rhs.diagram;
            assumptions=[:bijective_antipode])
        _apply_unique!(builder, registry, :associative_Hreg, :forward)
        _apply_unique!(builder, registry,
            index == 1 ? :relative_balancing3_12 : :relative_balancing3_23,
            :forward)
        _apply_unique!(builder, registry, :associative_Hreg, :reverse)
        proof = H.with_certificate_metadata(H.certificate(builder);
            creative_steps=[Dict("step" => 1,
                "reason" => "reassociate the affected regular factor to expose the adjacent Pi3 coequalizer")],
            source_lemmas=["associative_Hreg",
                index == 1 ? "relative_balancing3_12" : "relative_balancing3_23"])
        replay = H.replay_certificate(proof, registry)
        replay.valid || error("$(eq.name): $(replay.reason) $(replay.message)")
        H.register_derived_rule!(registry, eq.name,
            eq.lhs.diagram, eq.rhs.diagram, proof)
        proofs[eq.name] = proof
    end
    proofs
end

"""Register only declared-structure definitions.  The native numeric evaluator
does not interpret Hreg2, Hreg3, or the new atomic structure operators; its finite
checks are in `registration_diagnostics`, not silently counted as passing.
"""
function rule_registry()
    checks = registration_diagnostics()
    all(c -> c.holds, checks) || error("relative structure registration diagnostic failed")
    registry, reused, cross_checks = A3.rule_registry()
    needs_inverse(name) = name in (:relative_gamma_R, :relative_target_L,
        :relative_antipode_H, :relative_antipode_H_inverse,
        :relative_target_Hreg, :relative_antipode_Hreg,
        :relative_balancing, :relative_balancing3_12,
        :relative_balancing3_23, :relative_coordinate2,
        :relative_coordinate3) ? (:bijective_antipode,) : ()
    for eq in pack_equations()
        H.register_declared_equation!(registry, eq.name, eq.lhs.diagram,
            eq.rhs.diagram; role=:type_isomorphism)
    end
    for eq in structure_definition_equations()
        H.register_declared_equation!(registry, eq.name, eq.lhs.diagram,
            eq.rhs.diagram; assumptions=needs_inverse(eq.name))
    end
    left, right = balancing_representatives()
    for (name, projection, raw_left, raw_right) in (
            (:relative_balancing, :Pi2, left, right),
            (:relative_balancing3_12, :Pi3,
                tensor(left, ident(:Hreg)), tensor(right, ident(:Hreg))),
            (:relative_balancing3_23, :Pi3,
                tensor(ident(:Hreg), left), tensor(ident(:Hreg), right)))
        H.register_quotient_relation!(registry, name, projection, raw_left,
            raw_right; assumptions=needs_inverse(name))
    end
    cross_compatibility_certificates!(registry)
    normal_product_associativity_certificate!(registry)
    associative_Hreg_certificate!(registry)
    target_antiproduct_certificate!(registry)
    coordinate_quotient_definitions!(registry)
    return registry, reused, cross_checks
end

"""Exact finite diagnostics for the declared formulas and quotient relation.
The matrices below are an independent index implementation of the displayed
formulas. They detect convention errors; they are not universal proofs.
"""
const _REGISTRATION_DIAGNOSTICS_CACHE = Ref{Any}(nothing)

function registration_diagnostics(; providers=nothing,
        mutate_balancing::Bool=false, mutate_antipode::Bool=false)
    default = providers === nothing && !mutate_balancing && !mutate_antipode
    default && _REGISTRATION_DIAGNOSTICS_CACHE[] !== nothing &&
        return deepcopy(_REGISTRATION_DIAGNOSTICS_CACHE[])
    providers === nothing && (providers=(
        H.cyclic_group_algebra_provider(2), H.sweedler_h4_provider(),
        H.symmetric_group_algebra_provider()))
    reports = NamedTuple[]
    for provider in providers
        n = H.basis_dimension(provider)
        T = eltype(H.structure_tensor(provider, :M).data)
        ma = H._typed_operator_tensor(provider, :M_A)
        da = H._typed_operator_tensor(provider, :Delta_A)
        sa_inv = H._typed_operator_tensor(provider, :Sinv_A)
        mu = H._typed_operator_tensor(provider, :M)
        su = H._typed_operator_tensor(provider, :S)
        su_inv = H._typed_operator_tensor(provider, :Sinv)
        eta_u = H._typed_operator_tensor(provider, :Eta)
        eta_a = H._typed_operator_tensor(provider, :Eta_A)
        cross = A3.cross_tensor(provider)
        N = n^2
        ix(a, u) = (a - 1) * n + u

        product = zeros(T, N, N, N)
        for a in 1:n, u in 1:n, b in 1:n, v in 1:n,
            x in 1:n, y in 1:n, c in 1:n, w in 1:n
            product[ix(a,u), ix(b,v), ix(c,w)] +=
                cross[u,b,x,y] * ma[a,x,c] * mu[y,v,w]
        end
        source = zeros(T, n, N)
        target = zeros(T, n, N)
        for a in 1:n, c in 1:n, i in 1:n
            source[a,ix(c,i)] = (a == c ? one(T) : zero(T)) * eta_u[i]
            for f1 in 1:n, f2 in 1:n, x in 1:n, y in 1:n
                target[a,ix(c,i)] +=
                    da[i,f1,f2] * sa_inv[f1,x] * ma[f2,a,y] * ma[y,x,c]
            end
        end
        sh = zeros(T, N, N)
        sh_inv = zeros(T, N, N)
        s2 = mutate_antipode ? Matrix{T}(I, n, n) : su * su
        u_factor = zeros(T, n, n, n)
        for u in 1:n, i in 1:n, z in 1:n, x in 1:n, y in 1:n
            u_factor[u,i,z] += su[u,x] * s2[i,y] * mu[x,y,z]
        end
        for a in 1:n, u in 1:n, b in 1:n, i in 1:n,
            z in 1:n, c in 1:n, v in 1:n
            sh[ix(a,u),ix(c,v)] +=
                target[a,ix(b,i)] * u_factor[u,i,z] * cross[z,b,c,v]
        end
        inverse_prefactor = zeros(T, n, N, N)
        for u in 1:n, y in 1:N, z in 1:N, x in 1:n, e in 1:n
            inverse_prefactor[u,y,z] +=
                su_inv[u,x] * eta_a[e] * product[ix(e,x),y,z]
        end
        for a in 1:n, u in 1:n, y in 1:N, z in 1:N
            sh_inv[ix(a,u),z] += target[a,y] * inverse_prefactor[u,y,z]
        end
        left_t = [sum(target[a,x] .* product[x,:,:] for x in 1:N)
                  for a in 1:n]
        left_s = [sum(source[a,x] .* product[x,:,:] for x in 1:N)
                  for a in 1:n]
        source_target_ok = all(left_t[a] * left_s[b] ==
                               left_s[b] * left_t[a]
                               for a in 1:n, b in 1:n)
        balancing_ok = all((mutate_balancing ? left_t[b] * left_t[c] :
                           left_t[c] * left_t[b]) ==
                           sum(ma[c,b,d] .* left_t[d] for d in 1:n)
                           for b in 1:n, c in 1:n)
        anti_ok = true
        for i in 1:N, j in 1:N
            lhs = zeros(T, N)
            rhs = zeros(T, N)
            for z in 1:N
                c = product[i,j,z]
                iszero(c) || (lhs .+= c .* sh[z,:])
            end
            for p in 1:N, q in 1:N
                c = sh[j,p] * sh[i,q]
                iszero(c) || (rhs .+= c .* product[p,q,:])
            end
            if lhs != rhs
                anti_ok = false
                break
            end
        end
        tests = (
            (:source_target_commute, source_target_ok),
            (:antipode_target,
             all(vec(target[a,:]' * sh) == vec(source[a,:]') for a in 1:n)),
            (:antipode_antimultiplicative, anti_ok),
            (:balancing_coordinate, balancing_ok),
            (:balancing3_12_coordinate,
             source_target_ok && balancing_ok),
            (:balancing3_23_coordinate, balancing_ok),
            (:antipode_inverse,
             sh * sh_inv == Matrix{T}(I, N, N) &&
             sh_inv * sh == Matrix{T}(I, N, N)),
        )
        for (item, holds) in tests
            push!(reports, (item=item, provider=H.basis_id(provider),
                            holds=holds))
        end
    end
    default && (_REGISTRATION_DIAGNOSTICS_CACHE[] = deepcopy(reports))
    reports
end

"""One oriented move: h⊗_A(b♯v) ↦ (t_L(b)h)⊗_A(1♯v).

This is a coordinate reduction on the free left A-module Hreg. It is not used to
define D₂ and is not a rewrite equality in the ordinary tensor category.
"""
function normal_form_step()
    inputs = [:A, :U, :A, :U] # h, (b,v)
    order = perm([3, 1, 2, 4], inputs)
    compose(order,
        tensor(target_L(), ident(:A), ident(:U), ident(:U)),
        tensor(A3.normal_product(), gen(:Eta_A), ident(:U)))
end

"""Hreg⊗_A Hreg → Hreg⊗U coordinate map, after the oriented reduction."""
function normal_coordinates()
    first_part = compose(normal_form_step(),
        # Delete the explicit 1_A by the A-counit; valid only for the
        # normal-form image, not as a map on arbitrary representatives.
        tensor(ident(:A), ident(:U), gen(:Epsilon_A), ident(:U)))
    first_part
end

"""Reduce the third factor, then the resulting second factor."""
function normal_coordinates3()
    compose(tensor(ident(:A), ident(:U), normal_form_step()),
        tensor(normal_coordinates(), ident(:A), ident(:U)),
        tensor(ident(:A), ident(:U), ident(:U), gen(:Epsilon_A), ident(:U)))
end

"""Coordinate isomorphisms composed with the quotient projections.
These equations do not define D2 or the relative symmetry.
"""
function coordinate_equations()
    pair_coordinate = compose(unpack_pair(), normal_coordinates(),
        tensor(pack_Hreg(), ident(:U)))
    triple_coordinate = compose(tensor(unpack_Hreg(), unpack_Hreg(), unpack_Hreg()),
        normal_coordinates3(), tensor(pack_Hreg(), ident(:U), ident(:U)))
    ((:relative_coordinate2, compose(projection2(), coordinate2()),
      pair_coordinate),
     (:relative_coordinate3, compose(projection3(), coordinate3()),
      triple_coordinate)) .|> entry ->
        H.DiagramEquation(entry[1], H.document(entry[2]), H.document(entry[3]);
            category=:relative_coordinate_definition, formula="",
            source="free left A-module normal form for Hreg")
end

"""Replay L;F = R;F for one stored raw balancing pair.

For the first Pi3 relation, the middle factor must commute its source action
past the target action introduced while reducing the third factor.  Performing
the source/unit reduction first would hide that occurrence.
"""
function coordinate_well_definedness_certificate(registry, relation_id::Symbol,
        body::H.TensorDiagram)
    relation = registry.rules[relation_id]
    raw = relation.certificate
    initial = compose(raw.raw_lhs, body)
    final = compose(raw.raw_rhs, body)
    left = H.ProofBuilder(Symbol(relation_id, :_coordinate_left), initial, final;
        assumptions=[:bijective_antipode])
    right = H.ProofBuilder(Symbol(relation_id, :_coordinate_right), final, final;
        assumptions=[:bijective_antipode])
    expansions = (:relative_target_Hreg, :relative_source_Hreg,
        :relative_multiply_Hreg, :relative_target_L, :relative_source_L,
        :relative_pack_unpack_Hreg)
    for builder in (left, right), id in expansions
        while !isempty(H.find_matches(registry.rules[id].lhs, builder.current))
            A3._apply_first!(builder, registry, id)
        end
    end
    A3._remove_structural_units!(left, registry)
    _apply_unique!(left, registry, :relative_normal_product_associativity, :reverse)
    _apply_unique!(left, registry, :relative_target_antiproduct_coordinates, :reverse)
    if relation_id === :relative_balancing3_12
        _apply_unique!(right, registry, :relative_normal_product_associativity, :reverse)
        _apply_unique!(right, registry, :relative_source_target_coordinates, :forward)
        _apply_unique!(right, registry, :relative_normal_product_associativity, :forward)
    end
    A3._remove_structural_units!(right, registry)
    _join_relative!(left, right, registry)
    proof = H.with_certificate_metadata(H.certificate(left);
        source_lemmas=["relative_normal_product_associativity",
            "relative_target_antiproduct_coordinates",
            "relative_source_target_coordinates"])
    replay = H.replay_certificate(proof, registry)
    replay.valid || error("$(relation_id) coordinate well-definedness: " *
        "$(replay.reason) $(replay.message)")
    proof
end

function coordinate_quotient_definitions!(registry)
    equations = coordinate_equations()
    pair = coordinate_well_definedness_certificate(registry,
        :relative_balancing, equations[1].rhs.diagram)
    H.register_quotient_definition!(registry, :relative_coordinate2,
        :Pi2, :Coord2, equations[1].rhs.diagram, H.ProofCertificate[pair];
        assumptions=(:bijective_antipode,))
    triple = H.ProofCertificate[
        coordinate_well_definedness_certificate(registry, id,
            equations[2].rhs.diagram)
        for id in (:relative_balancing3_12, :relative_balancing3_23)]
    H.register_quotient_definition!(registry, :relative_coordinate3,
        :Pi3, :Coord3, equations[2].rhs.diagram, triple;
        assumptions=(:bijective_antipode,))
    (pair=pair, triple=triple)
end

"""Right coregular U action, with input order U,A; no new primitive."""
function coregular_action()
    compose(tensor(ident(:U), gen(:Delta_A)),
        perm([2, 3, 1], [:U, :A, :A]),
        tensor(ident(:A), gen(:Eval_AU)))
end

theta() = compose(gamma_R(), perm([2, 1], [:A, :U]), coregular_action())

function register_involutory_nakayama_assumptions!(registry)
    haskey(registry.rules, :involutory_U) || H.register_assumption!(registry,
        :involutory_U, compose(gen(:S), gen(:S)), ident(:U))
    haskey(registry.rules, :nakayama_trivial) || H.register_assumption!(registry,
        :nakayama_trivial, theta(), ident(:A))
    registry
end

function antipode_source_theta_equation()
    H.DiagramEquation(:relative_antipode_source_theta,
        H.document(compose(source_L(), antipode_H())),
        H.document(compose(gamma_R(), tensor(theta(), ident(:U))));
        category=:relative_target, formula="",
        source="coassociativity identifies the first cross output with theta(a_[0])")
end

function _finish_relative!(builder, registry; creative_steps=Any[], source_lemmas=String[])
    proof = H.with_certificate_metadata(H.certificate(builder);
        creative_steps=creative_steps, source_lemmas=source_lemmas)
    replay = H.replay_certificate(proof, registry)
    replay.valid || error("$(builder.theorem): $(replay.reason) $(replay.message)")
    H.register_derived_rule!(registry, proof.theorem, proof.initial,
        proof.expected_final, proof)
    proof
end

function antipode_source_theta_certificate!(registry)
    register_involutory_nakayama_assumptions!(registry)
    haskey(registry.rules, :relative_gamma_coassociative) ||
        gamma_coaction_certificates!(registry)
    eq = antipode_source_theta_equation()
    builder = H.ProofBuilder(eq.name, eq.lhs.diagram, eq.rhs.diagram;
        assumptions=[:bijective_antipode, :involutory_U])
    for (id, direction) in ((:antipode_unit, :forward),
            (:left_unit, :forward), (:involutory_U, :forward),
            (:heisenberg_cross, :forward),
            (:relative_gamma_coassociative, :reverse))
        _apply_unique!(builder, registry, id, direction)
    end
    _finish_relative!(builder, registry;
        creative_steps=[Dict("step" => 5,
            "reason" => "use coassociativity backwards to expose theta on the A leg")],
        source_lemmas=["relative_gamma_coassociative", "heisenberg_cross"])
end

function antipode_source_certificate!(registry)
    haskey(registry.rules, :relative_antipode_source_theta) ||
        antipode_source_theta_certificate!(registry)
    lhs = compose(source_L(), antipode_H())
    builder = H.ProofBuilder(:relative_antipode_source_coordinates,
        lhs, target_L(); assumptions=[:bijective_antipode,
            :involutory_U, :nakayama_trivial])
    _apply_unique!(builder, registry, :relative_antipode_source_theta, :forward)
    _apply_unique!(builder, registry, :nakayama_trivial, :forward)
    _finish_relative!(builder, registry;
        source_lemmas=["relative_antipode_source_theta", "nakayama_trivial"])
end

"""Join two reductions to the same diagram; all reverse occurrences are explicit."""
function _join_relative!(left, right, registry)
    H.diagram_isomorphic(left.current, right.current) ||
        error("$(left.theorem): endpoint reductions differ")
    for i in length(right.steps):-1:1
        step = right.steps[i]
        A3._apply_to_target_first!(left, registry, step.rule_id,
            step.direction === :forward ? :reverse : :forward, right.states[i])
    end
    left
end

function target_source_reduced_equation()
    lhs = compose(tensor(gamma_R(), ident(:A)),
        tensor(ident(:A), gen(:Cross_H_UA)), tensor(gen(:M_A), ident(:U)))
    rhs = compose(tensor(ident(:A), gamma_R()), tensor(gen(:M_A), ident(:U)))
    # Input order b,a on both sides: t(b)s(a)=a b_[0] sharp b_[1].
    rhs = compose(perm([2, 1], [:A, :A]), rhs)
    H.DiagramEquation(:relative_target_source_reduced, H.document(lhs),
        H.document(rhs); category=:relative_target, formula="", source="unit-free source-target commutation")
end

function target_source_reduced_certificate!(registry)
    haskey(registry.rules, :relative_target_source_reduced) &&
        return registry.rules[:relative_target_source_reduced].certificate
    haskey(registry.rules, :relative_source_target_coordinates) ||
        source_target_certificates!(registry)
    old = source_target_coordinate_equation()
    eq = target_source_reduced_equation()
    assumptions = [:bijective_antipode]
    lred = H.ProofBuilder(:target_source_lred, old.lhs.diagram, eq.lhs.diagram;
        assumptions=assumptions)
    A3._remove_structural_units!(lred, registry)
    rred = H.ProofBuilder(:target_source_rred, old.rhs.diagram, eq.rhs.diagram;
        assumptions=assumptions)
    A3._remove_structural_units!(rred, registry)
    H.diagram_isomorphic(lred.current, eq.lhs.diagram) || error("target-source left")
    H.diagram_isomorphic(rred.current, eq.rhs.diagram) || error("target-source right")
    b = H.ProofBuilder(eq.name, eq.lhs.diagram, eq.rhs.diagram; assumptions=assumptions)
    for i in length(lred.steps):-1:1
        step = lred.steps[i]
        A3._apply_to_target_first!(b, registry, step.rule_id, :reverse, lred.states[i])
    end
    _apply_unique!(b, registry, :relative_source_target_coordinates, :forward)
    A3._remove_structural_units!(b, registry)
    _finish_relative!(b, registry; source_lemmas=["relative_source_target_coordinates"])
end

function target_antiproduct_equation()
    H.DiagramEquation(:relative_target_antiproduct_coordinates,
        H.document(compose(gen(:M_A), gamma_R())),
        H.document(compose(perm([2, 1], [:A, :A]),
            tensor(gamma_R(), gamma_R()), A3.normal_product()));
        category=:relative_target, formula="", source="target is an anti-algebra map")
end

function target_antiproduct_certificate!(registry)
    haskey(registry.rules, :relative_target_antiproduct_coordinates) &&
        return registry.rules[:relative_target_antiproduct_coordinates].certificate
    haskey(registry.rules, :relative_target_source_reduced) ||
        target_source_reduced_certificate!(registry)
    haskey(registry.rules, :relative_gamma_op_product) || gamma_op_product_certificate!(registry)
    eq = target_antiproduct_equation()
    b = H.ProofBuilder(eq.name, eq.lhs.diagram, eq.rhs.diagram;
        assumptions=[:bijective_antipode])
    _apply_unique!(b, registry, :relative_gamma_op_product, :forward)
    right = H.ProofBuilder(:target_antiproduct_right, eq.rhs.diagram, eq.rhs.diagram;
        assumptions=[:bijective_antipode])
    _apply_unique!(right, registry, :relative_target_source_reduced, :forward)
    _join_relative!(b, right, registry)
    _finish_relative!(b, registry;
        creative_steps=[Dict("step" => 2, "reason" => "commute t(b) past s(a_[0]) leaving a_[1] external")],
        source_lemmas=["relative_gamma_op_product", "relative_target_source_reduced"])
end

"""Exact finite encoding guard; rows are inputs. It does not prove theta=nu."""
function theta_encoding_diagnostic(ma, da, sa_inv, su, lambda; characteristic=0, name="")
    n = size(ma, 1); T = eltype(ma)
    nf(x) = characteristic == 0 ? x : mod.(x, characteristic)
    gamma = zeros(T, n,n,n)
    for a in 1:n, b in 1:n, i in 1:n, j in 1:n, k in 1:n, l in 1:n, m in 1:n
        gamma[a,b,i] += da[i,j,k]*sa_inv[j,l]*ma[k,a,m]*ma[m,l,b]
    end
    gamma = nf(gamma)
    th = nf([sum(gamma[a,c,i]*da[c,b,i] for c in 1:n,i in 1:n) for a in 1:n,b in 1:n])
    s2 = nf(su*su)
    th2 = nf([sum(gamma[a,c,i]*s2[i,j]*da[c,b,j]
        for c in 1:n,i in 1:n,j in 1:n) for a in 1:n,b in 1:n])
    B = nf([sum(ma[a,b,c]*lambda[c] for c in 1:n) for a in 1:n,b in 1:n])
    # The reference char-2 fixture has a unimodular integral Gram matrix, so
    # its rational inverse reduced mod 2 is also its field inverse.
    nu = nf(transpose(inv(Rational{BigInt}.(B))*transpose(B)))
    identity = Matrix{T}(I,n,n)
    Dict("provider"=>name, "characteristic"=>characteristic,
        "involutory_U"=>s2==identity, "theta_equals_nu"=>th==nu,
        "theta_equals_identity"=>th==identity, "nu_equals_identity"=>nu==identity,
        "S2_corrected_theta_equals_nu"=>th2==nu,
        "theta"=>[string.(th[i,:]) for i in 1:n],
        "nu"=>[string.(nu[i,:]) for i in 1:n],
        "scope"=>"exact finite registration diagnostic only")
end

function theta_encoding_diagnostics()
    reports = Dict{String,Any}[]
    for p in (H.cyclic_group_algebra_provider(2), H.sweedler_h4_provider(),
              H.symmetric_group_algebra_provider())
        n = H.basis_dimension(p)
        ma = H._typed_operator_tensor(p, :M_A)
        da = H._typed_operator_tensor(p, :Delta_A)
        lambda = n == 4 ? eltype(ma)[0,0,1,-1] : ones(eltype(ma), n)
        push!(reports, theta_encoding_diagnostic(ma, da,
            H._typed_operator_tensor(p, :Sinv_A), H._typed_operator_tensor(p, :S),
            lambda; name=string(H.basis_id(p))))
    end
    reports
end

"""Yetter--Drinfeld compatibility without an inserted inverse antipode:
j(u)t(a)=t(u_(2) action a)j(u_(1)). This is a target, never a base rule.
"""
function target_covariance_equation()
    lhs = compose(tensor(ident(:U), gamma_R()),
        tensor(gen(:Cross_H_UA), ident(:U)), tensor(ident(:A), gen(:M)))
    rhs = compose(tensor(gen(:Delta), ident(:A)),
        perm([2, 3, 1], [:U, :U, :A]),
        tensor(coregular_action(), ident(:U)), tensor(gamma_R(), ident(:U)),
        tensor(ident(:A), gen(:M)))
    H.DiagramEquation(:relative_target_covariance, H.document(lhs), H.document(rhs);
        category=:relative_target, formula="", source="dual-basis adjoint coaction and coregular action")
end

function inverse_anticoproduct_A_certificate!(registry)
    if !haskey(registry.rules, :antipode_anti_comultiplicative_A)
        phase1 = H.phase1_registry()
        H._register_A_phase1_lemma!(registry, phase1, :antipode_anti_comultiplicative)
    end
    si, s, delta = gen(:Sinv_A), gen(:S_A), gen(:Delta_A)
    initial = compose(si, delta)
    final = compose(delta, perm([2,1], [:A,:A]), tensor(si,si))
    b = H.ProofBuilder(:relative_sinv_anticoproduct_A, initial, final;
        assumptions=[:bijective_antipode])
    inserted1 = compose(initial, tensor(compose(s,si),ident(:A)))
    inserted2 = compose(initial, tensor(s,s), tensor(si,si))
    H.apply_rule_to_target!(b,registry,:inverse_antipode_A_right,:reverse,inserted1)
    H.apply_rule_to_target!(b,registry,:inverse_antipode_A_right,:reverse,inserted2)
    _apply_unique!(b,registry,:antipode_anti_comultiplicative_A,:reverse)
    _apply_unique!(b,registry,:inverse_antipode_A_left,:forward)
    _finish_relative!(b,registry;
        creative_steps=[Dict("step"=>1,"reason"=>"insert S_A then its inverse on both coproduct outputs")],
        source_lemmas=["antipode_anti_comultiplicative_A", "inverse_antipode_A_left", "inverse_antipode_A_right"])
end

function inverse_pairing_certificate!(registry)
    initial = compose(tensor(gen(:Sinv_A),ident(:U)),gen(:Eval_AU))
    final = compose(tensor(ident(:A),gen(:Sinv)),gen(:Eval_AU))
    b = H.ProofBuilder(:relative_pair_inverse_antipode,initial,final;
        assumptions=[:bijective_antipode])
    inserted = compose(tensor(gen(:Sinv_A),compose(gen(:Sinv),gen(:S))),gen(:Eval_AU))
    H.apply_rule_to_target!(b,registry,:inverse_antipode_U_left,:reverse,inserted)
    _apply_unique!(b,registry,:pair_antipode,:reverse)
    _apply_unique!(b,registry,:inverse_antipode_A_left,:forward)
    _finish_relative!(b,registry;
        creative_steps=[Dict("step"=>1,"reason"=>"insert the inverse pair on the U argument before transposing S")],
        source_lemmas=["pair_antipode", "inverse_antipode_U_left", "inverse_antipode_A_left"])
end

function target_covariance_certificate!(registry)
    haskey(registry.rules,:relative_sinv_anticoproduct_A) || inverse_anticoproduct_A_certificate!(registry)
    haskey(registry.rules,:relative_pair_inverse_antipode) || inverse_pairing_certificate!(registry)
    haskey(registry.rules,:inverse_opposite_antipode_left) ||
        H._inverse_opposite_antipode_certificates!(registry)
    eq = target_covariance_equation()
    b = H.ProofBuilder(eq.name,eq.lhs.diagram,eq.rhs.diagram;assumptions=[:bijective_antipode])
    for (id,dir,index,count) in (
        (:heisenberg_cross,:forward,1,1),
        (:delta_multiplicativity_A,:forward,1,1),
        (:delta_multiplicativity_A,:forward,1,1),
        (:relative_sinv_anticoproduct_A,:forward,1,1),
        (:pair_product_A,:forward,1,1), (:pair_product_A,:forward,1,1),
        (:relative_pair_inverse_antipode,:forward,1,1),
        (:dual_product_delta,:forward,1,1), (:dual_product_delta,:forward,1,2),
        (:dual_product_delta,:forward,1,1),
        (:snake_UA_U,:forward,1,2), (:snake_UA_U,:forward,1,1),
        (:associativity,:forward,1,1), (:associativity,:reverse,3,3),
        (:coassociativity,:forward,1,2),
        (:inverse_opposite_antipode_left,:forward,1,1),
        (:right_counit,:forward,1,1), (:left_unit,:forward,1,1),
        (:associativity,:reverse,1,1), (:dual_product_delta,:reverse,1,1))
        _apply_nth!(b,registry,id,dir,index,count)
    end
    _finish_relative!(b,registry;
        creative_steps=[Dict("step"=>8,"reason"=>"split the adjoint-coaction cup into four cups and contract its two paired legs"),
            Dict("step"=>13,"reason"=>"expose u_(4) S_U^-1(u_(3)) using associativity and coassociativity")],
        source_lemmas=["relative_sinv_anticoproduct_A","relative_pair_inverse_antipode",
            "inverse_opposite_antipode_left","dual_product_delta","snake_UA_U"])
end

function coregular_module_certificate!(registry)
    initial = compose(tensor(gen(:M),ident(:A)),coregular_action())
    final = compose(tensor(ident(:U),coregular_action()),coregular_action())
    b = H.ProofBuilder(:relative_coregular_module,initial,final)
    _apply_unique!(b,registry,:pair_product_U,:forward)
    _apply_unique!(b,registry,:coassociativity_A,:reverse)
    _finish_relative!(b,registry;source_lemmas=["pair_product_U","coassociativity_A"])
end

function stable_gamma_certificate!(registry)
    register_involutory_nakayama_assumptions!(registry)
    haskey(registry.rules,:relative_gamma_coassociative) || gamma_coaction_certificates!(registry)
    initial = compose(gamma_R(),perm([2,1],[:A,:U]),gen(:Cross_H_UA))
    b = H.ProofBuilder(:relative_stable_gamma,initial,gamma_R();
        assumptions=[:bijective_antipode,:nakayama_trivial])
    _apply_unique!(b,registry,:heisenberg_cross,:forward)
    _apply_unique!(b,registry,:relative_gamma_coassociative,:reverse)
    _apply_unique!(b,registry,:nakayama_trivial,:forward)
    _finish_relative!(b,registry;source_lemmas=["relative_gamma_coassociative","nakayama_trivial"])
end

function target_antipodal_cross_equation()
    lhs = compose(perm([2,1],[:U,:A]),tensor(gamma_R(),gen(:S)),tensor(ident(:A),gen(:M)))
    rhs = compose(tensor(gen(:Delta),ident(:A)),perm([2,1,3],[:U,:U,:A]),
        tensor(gen(:S),coregular_action()),tensor(ident(:U),gamma_R()),
        tensor(gen(:Cross_H_UA),ident(:U)),tensor(ident(:A),gen(:M)))
    H.DiagramEquation(:relative_target_antipodal_cross,H.document(lhs),H.document(rhs);
        category=:relative_target,formula="",source="t(a)j(Su)=j(Su_(2))t(u_(1) action a) under S^2=id")
end

function involutory_inverse_certificate!(registry)
    register_involutory_nakayama_assumptions!(registry)
    b = H.ProofBuilder(:relative_involutory_inverse_U,gen(:Sinv),gen(:S);
        assumptions=[:bijective_antipode,:involutory_U])
    H.apply_rule_to_target!(b,registry,:involutory_U,:reverse,
        compose(gen(:Sinv),gen(:S),gen(:S)))
    _apply_unique!(b,registry,:inverse_antipode_U_left,:forward)
    _finish_relative!(b,registry;source_lemmas=["inverse_antipode_U_left","involutory_U"])
end

function involutory_opposite_contraction_certificate!(registry)
    haskey(registry.rules,:relative_involutory_inverse_U) || involutory_inverse_certificate!(registry)
    haskey(registry.rules,:inverse_opposite_antipode_right) ||
        H._inverse_opposite_antipode_certificates!(registry)
    initial = compose(gen(:Delta),perm([2,1],[:U,:U]),
        tensor(gen(:S),ident(:U)),gen(:M))
    b = H.ProofBuilder(:relative_involutory_opposite_contraction,initial,
        compose(gen(:Epsilon),gen(:Eta));assumptions=[:bijective_antipode,:involutory_U])
    _apply_unique!(b,registry,:relative_involutory_inverse_U,:reverse)
    _apply_unique!(b,registry,:inverse_opposite_antipode_right,:forward)
    _finish_relative!(b,registry;source_lemmas=["inverse_opposite_antipode_right","relative_involutory_inverse_U"])
end

function coregular_unit_certificate!(registry)
    b = H.ProofBuilder(:relative_coregular_unit,
        compose(tensor(gen(:Eta),ident(:A)),coregular_action()),ident(:A))
    _apply_unique!(b,registry,:pair_unit_U,:forward)
    _apply_unique!(b,registry,:right_counit_A,:forward)
    _finish_relative!(b,registry;source_lemmas=["pair_unit_U","right_counit_A"])
end

function target_antipodal_cross_certificate!(registry)
    haskey(registry.rules,:relative_target_covariance) || target_covariance_certificate!(registry)
    haskey(registry.rules,:relative_coregular_module) || coregular_module_certificate!(registry)
    haskey(registry.rules,:relative_coregular_unit) || coregular_unit_certificate!(registry)
    haskey(registry.rules,:relative_involutory_opposite_contraction) || involutory_opposite_contraction_certificate!(registry)
    if !haskey(registry.rules,:antipode_anti_comultiplicative)
        phase1 = H.phase1_registry()
        p = phase1.rules[:antipode_anti_comultiplicative].certificate
        H.register_derived_rule!(registry,p.theorem,p.initial,p.expected_final,p)
    end
    eq = target_antipodal_cross_equation()
    assumptions = [:bijective_antipode,:involutory_U]
    right = H.ProofBuilder(:antipodal_cross_right,eq.rhs.diagram,eq.lhs.diagram;assumptions=assumptions)
    for (id,dir) in ((:relative_target_covariance,:forward),
        (:antipode_anti_comultiplicative,:forward),(:relative_coregular_module,:reverse),
        (:coassociativity,:reverse),(:relative_involutory_opposite_contraction,:forward),
        (:left_counit,:forward),(:relative_coregular_unit,:forward))
        _apply_unique!(right,registry,id,dir)
    end
    b = H.ProofBuilder(eq.name,eq.lhs.diagram,eq.rhs.diagram;assumptions=assumptions)
    _join_relative!(b,right,registry)
    _finish_relative!(b,registry;
        creative_steps=[Dict("step"=>1,"reason"=>"reverse the reduction of j(Su_(2))t(u_(1) action a); the opposite contraction needs S^-1=S")],
        source_lemmas=["relative_target_covariance","antipode_anti_comultiplicative",
            "relative_coregular_module","relative_involutory_opposite_contraction"])
end

function antipode_normal_form()
    compose(tensor(gamma_R(),gen(:S)),perm([3,1,2],[:A,:U,:U]),
        tensor(gen(:Cross_H_UA),ident(:U)),tensor(ident(:A),gen(:M)))
end

function antipode_normal_certificate!(registry)
    haskey(registry.rules,:relative_stable_gamma) || stable_gamma_certificate!(registry)
    b = H.ProofBuilder(:relative_antipode_normal,antipode_H(),antipode_normal_form();
        assumptions=[:bijective_antipode,:involutory_U,:nakayama_trivial])
    _apply_unique!(b,registry,:involutory_U,:forward)
    _apply_unique!(b,registry,:relative_cross_product_U,:forward)
    _apply_unique!(b,registry,:relative_stable_gamma,:forward)
    _finish_relative!(b,registry;source_lemmas=["relative_cross_product_U","relative_stable_gamma"])
end

function antipode_antiproduct_coordinate_equation()
    H.DiagramEquation(:relative_antipode_antiproduct_coordinates,
        H.document(compose(A3.normal_product(),antipode_H())),
        H.document(compose(perm([3,4,1,2],[:A,:U,:A,:U]),
            tensor(antipode_H(),antipode_H()),A3.normal_product()));
        category=:relative_target,formula="",source="normal-form assembly of the generator anti-product identities")
end

function antipode_antiproduct_packed_certificate!(registry)
    haskey(registry.rules,:relative_antipode_antiproduct_coordinates) ||
        antipode_antiproduct_coordinate_certificate!(registry)
    eq = antipode_antimultiplicativity_equation()
    assumptions = [:bijective_antipode,:involutory_U,:nakayama_trivial]
    b = H.ProofBuilder(eq.name,eq.lhs.diagram,eq.rhs.diagram;assumptions=assumptions)
    for id in (:relative_multiply_Hreg,:relative_antipode_Hreg,
               :relative_pack_unpack_Hreg,:relative_antipode_H,
               :relative_antipode_antiproduct_coordinates)
        _apply_unique!(b,registry,id,:forward)
    end
    right = H.ProofBuilder(:antiproduct_packed_right,eq.rhs.diagram,eq.rhs.diagram;assumptions=assumptions)
    for (id,count) in ((:relative_antipode_Hreg,2),(:relative_multiply_Hreg,1),
                      (:relative_pack_unpack_Hreg,2),(:relative_antipode_H,2))
        for _ in 1:count; A3._apply_first!(right,registry,id); end
    end
    _join_relative!(b,right,registry)
    _finish_relative!(b,registry;source_lemmas=["relative_antipode_antiproduct_coordinates"])
end

"""Two-step structural lemma expansion, used only for declared Hreg coordinates."""
function _expand_regular_products!(b,registry)
    while !isempty(H.find_matches(registry.rules[:relative_multiply_Hreg].lhs,b.current))
        A3._apply_first!(b,registry,:relative_multiply_Hreg)
    end
    while !isempty(H.find_matches(registry.rules[:relative_pack_unpack_Hreg].lhs,b.current))
        A3._apply_first!(b,registry,:relative_pack_unpack_Hreg)
    end
    b
end

function antipode_unit_Hreg_certificate!(registry)
    haskey(registry.rules,:relative_antipode_U_generator) || antipode_U_generator_certificates!(registry)
    unit = compose(tensor(gen(:Eta_A),gen(:Eta)),pack_Hreg())
    b = H.ProofBuilder(:relative_antipode_unit_Hreg,compose(unit,gen(:Antipode_Hreg)),unit;
        assumptions=[:bijective_antipode])
    for id in (:relative_antipode_Hreg,:relative_pack_unpack_Hreg,
        :relative_antipode_H,:relative_antipode_U_generator,:antipode_unit)
        _apply_unique!(b,registry,id,:forward)
    end
    _finish_relative!(b,registry;source_lemmas=["relative_antipode_U_generator","antipode_unit"])
end

function regular_unit_certificates!(registry)
    haskey(registry.rules,:heisenberg_cross_unit_A) || A3.cross_unit_certificates!(registry)
    unit = compose(tensor(gen(:Eta_A),gen(:Eta)),pack_Hreg())
    proofs = H.ProofCertificate[]
    for left in (true,false)
        initial = compose(left ? tensor(unit,ident(:Hreg)) : tensor(ident(:Hreg),unit),gen(:Mu_Hreg))
        b = H.ProofBuilder(left ? :relative_left_unit_Hreg : :relative_right_unit_Hreg,initial,ident(:Hreg))
        _expand_regular_products!(b,registry)
        A3._remove_structural_units!(b,registry)
        _apply_unique!(b,registry,:relative_unpack_pack_Hreg,:forward)
        push!(proofs,_finish_relative!(b,registry;source_lemmas=["heisenberg_cross_unit_A","heisenberg_cross_unit_U"]))
    end
    proofs
end

function antipode_antiproduct_coordinate_certificate!(registry)
    haskey(registry.rules,:relative_antipode_normal) || antipode_normal_certificate!(registry)
    haskey(registry.rules,:relative_target_antiproduct_coordinates) || target_antiproduct_certificate!(registry)
    haskey(registry.rules,:relative_target_antipodal_cross) || target_antipodal_cross_certificate!(registry)
    eq = antipode_antiproduct_coordinate_equation()
    b = H.ProofBuilder(eq.name,eq.lhs.diagram,eq.rhs.diagram;
        assumptions=[:bijective_antipode,:involutory_U,:nakayama_trivial])
    for (id,dir,index,count) in (
        (:relative_antipode_normal,:forward,1,1),
        (:antipode_anti_multiplicative,:forward,1,1),
        (:relative_target_antiproduct_coordinates,:forward,1,1),
        (:relative_cross_product_U,:forward,1,1),
        (:relative_cross_product_A,:forward,2,2),
        (:associativity,:forward,1,1), (:associativity,:reverse,1,2),
        (:relative_cross_product_U,:reverse,1,1),
        (:heisenberg_cross,:forward,1,4),
        (:relative_target_antipodal_cross,:reverse,1,1),
        (:relative_cross_product_A,:forward,2,2),
        (:relative_cross_product_U,:forward,1,1),
        (:associativity,:forward,1,1), (:associativity,:reverse,2,2),
        (:relative_cross_product_U,:reverse,1,1),
        (:relative_antipode_normal,:reverse,1,2),
        (:relative_antipode_normal,:reverse,1,1))
        _apply_nth!(b,registry,id,dir,index,count)
    end
    _finish_relative!(b,registry;
        creative_steps=[Dict("step"=>5,"reason"=>"reassociate the three normal factors to expose j(Su_(2))t(u_(1) action b)"),
            Dict("step"=>10,"reason"=>"use the separately derived antipodal cross relation, then restore the two normal antipode factors")],
        source_lemmas=["relative_antipode_normal","relative_target_antiproduct_coordinates",
            "relative_target_antipodal_cross","relative_cross_product_A","relative_cross_product_U"])
end

function D2_inverse_certificates!(registry)
    haskey(registry.rules,:relative_antipode_antimultiplicative) || antipode_antiproduct_packed_certificate!(registry)
    haskey(registry.rules,:relative_antipode_unit_Hreg) || antipode_unit_Hreg_certificate!(registry)
    haskey(registry.rules,:relative_right_unit_Hreg) || regular_unit_certificates!(registry)
    proofs = H.ProofCertificate[]
    for (index,eq) in enumerate(D2_inverse_equations())
        b = H.ProofBuilder(eq.name,eq.lhs.diagram,eq.rhs.diagram;
            assumptions=[:bijective_antipode,:involutory_U,:nakayama_trivial])
        for _ in 1:2; A3._apply_first!(b,registry,:associative_Hreg); end
        for _ in 1:2; A3._apply_first!(b,registry,:relative_antipode_antimultiplicative;direction=:reverse); end
        _apply_unique!(b,registry,:relative_W_Hreg,:forward)
        # Expand only the two products within S_H, not the exterior regular actions.
        for _ in 1:2
            rule = registry.rules[:relative_multiply_Hreg]
            matches = H.find_matches(rule.lhs,b.current)
            chosen = findfirst(matches) do m
                d = H.rewrite_diagram(b.current,rule.lhs,rule.rhs,m)
                length(H.find_matches(registry.rules[:relative_pack_unpack_Hreg].lhs,d)) >= 2
            end
            chosen === nothing && error("inverse product has no packed bead product")
            H.apply_rule!(b,registry,rule.id,:forward,matches[chosen])
            for _ in 1:2; A3._apply_first!(b,registry,:relative_pack_unpack_Hreg); end
        end
        _apply_unique!(b,registry,index==1 ? :W_inverse_left : :W_inverse_right,:forward)
        for _ in 1:2; A3._apply_first!(b,registry,:relative_antipode_unit_Hreg); end
        for _ in 1:2; A3._apply_first!(b,registry,:relative_right_unit_Hreg); end
        push!(proofs,_finish_relative!(b,registry;
            creative_steps=[Dict("step"=>3,"reason"=>"reverse S_H anti-product on each regular factor before using W inverse")],
            source_lemmas=["relative_antipode_antimultiplicative",index==1 ? "W_inverse_left" : "W_inverse_right"]))
    end
    proofs
end

function D3_composition_equation()
    ids = tensor(ident(:Hreg),ident(:Hreg),ident(:Hreg))
    act = D3_right_action_representative()
    lhs = compose(tensor(act,ids),act,projection3())
    # Inputs h1,h2,h3,y1,y2,y3,z1,z2,z3; the coefficient word is z*y.
    rhs = compose(perm([1,2,3,7,4,8,5,9,6],fill(:Hreg,9)),
        tensor(ids,gen(:Mu_Hreg),gen(:Mu_Hreg),gen(:Mu_Hreg)),act,projection3())
    H.DiagramEquation(:relative_D3_composition,H.document(lhs),H.document(rhs);
        category=:relative_target,formula="",source="D3(z) after D3(y) equals D3(zy)")
end

function D3_composition_certificate!(registry)
    haskey(registry.rules,:relative_antipode_antimultiplicative) || antipode_antiproduct_packed_certificate!(registry)
    eq = D3_composition_equation()
    b = H.ProofBuilder(eq.name,eq.lhs.diagram,eq.rhs.diagram;
        assumptions=[:bijective_antipode,:involutory_U,:nakayama_trivial])
    for _ in 1:3; A3._apply_first!(b,registry,:associative_Hreg); end
    for _ in 1:3; A3._apply_first!(b,registry,:relative_antipode_antimultiplicative;direction=:reverse); end
    _finish_relative!(b,registry;
        creative_steps=[Dict("step"=>4,"reason"=>"reverse S_H anti-product separately on the three arbitrary coefficient wires")],
        source_lemmas=["associative_Hreg","relative_antipode_antimultiplicative"])
end

function _expand_packed_products!(b,registry)
    while true
        rule = registry.rules[:relative_multiply_Hreg]
        matches = H.find_matches(rule.lhs,b.current)
        chosen = findfirst(matches) do m
            d = H.rewrite_diagram(b.current,rule.lhs,rule.rhs,m)
            length(H.find_matches(registry.rules[:relative_pack_unpack_Hreg].lhs,d)) >= 2
        end
        chosen === nothing && return b
        H.apply_rule!(b,registry,rule.id,:forward,matches[chosen])
        for _ in 1:2; A3._apply_first!(b,registry,:relative_pack_unpack_Hreg); end
    end
end

function _combine_regular_actions!(b,registry)
    for id in (:associative_Hreg,:relative_antipode_antimultiplicative)
        direction = id === :associative_Hreg ? :forward : :reverse
        pattern = direction === :forward ? registry.rules[id].lhs : registry.rules[id].rhs
        while !isempty(H.find_matches(pattern,b.current))
            A3._apply_first!(b,registry,id;direction=direction)
        end
    end
    _expand_packed_products!(b,registry)
end

function D3_operator_pentagon_certificate!(registry)
    haskey(registry.rules,:relative_antipode_antimultiplicative) || antipode_antiproduct_packed_certificate!(registry)
    haskey(registry.rules,:heisenberg_pentagon) || A3.pentagon_certificate!(registry)
    haskey(registry.rules,:relative_D3_word_pentagon) || D3_word_pentagon_certificate!(registry)
    eq = D3_operator_family_pentagon_equation()
    assumptions = [:bijective_antipode,:involutory_U,:nakayama_trivial]
    b = H.ProofBuilder(eq.name,eq.lhs.diagram,eq.rhs.diagram;assumptions=assumptions)
    _combine_regular_actions!(b,registry)
    word_step = length(b.steps) + 1
    _apply_unique!(b,registry,:relative_D3_word_pentagon,:forward)
    right = H.ProofBuilder(:operator_pentagon_right,eq.rhs.diagram,eq.rhs.diagram;assumptions=assumptions)
    _combine_regular_actions!(right,registry)
    _join_relative!(b,right,registry)
    _finish_relative!(b,registry;
        creative_steps=[Dict("step"=>1,"reason"=>"combine the actual composed regular actions, reversing coefficient order via the total antipode"),
            Dict("step"=>word_step,"reason"=>"use the independently replayed W-word pentagon only after identifying the composed operators")],
        source_lemmas=["relative_antipode_antimultiplicative","relative_D3_word_pentagon"])
end

function _reduce_embeddings!(b,registry)
    for id in (:relative_source_Hreg,:relative_target_Hreg,:relative_multiply_Hreg,
               :relative_pack_unpack_Hreg,:relative_source_L,:relative_target_L)
        while !isempty(H.find_matches(registry.rules[id].lhs,b.current))
            A3._apply_first!(b,registry,id)
        end
    end
    A3._remove_structural_units!(b,registry)
end

function regular_factorization_certificate!(registry)
    haskey(registry.rules,:heisenberg_cross_unit_A) || A3.cross_unit_certificates!(registry)
    rhs = compose(tensor(gen(:Source_Hreg),U_generator_Hreg()),gen(:Mu_Hreg))
    right = H.ProofBuilder(:factorization_reduction,rhs,pack_Hreg())
    _reduce_embeddings!(right,registry)
    b = H.ProofBuilder(:relative_regular_factorization,pack_Hreg(),rhs)
    _join_relative!(b,right,registry)
    _finish_relative!(b,registry;source_lemmas=["heisenberg_cross_unit_A"])
end

function coproduct_factorization_certificate!(registry)
    haskey(registry.rules,:relative_regular_factorization) || regular_factorization_certificate!(registry)
    factor = registry.rules[:relative_regular_factorization].rhs
    final = compose(unpack_Hreg(),tensor(ident(:A),gen(:Delta)),tensor(factor,U_generator_Hreg()))
    b = H.ProofBuilder(:relative_coproduct_factorization,gen(:Delta_Hreg),final)
    _apply_unique!(b,registry,:relative_coproduct_Hreg,:forward)
    H.apply_rule_to_target!(b,registry,:relative_regular_factorization,:forward,final)
    _finish_relative!(b,registry;source_lemmas=["relative_regular_factorization"])
end

function packed_generator_cross_certificates!(registry)
    haskey(registry.rules,:relative_target_covariance) || target_covariance_certificate!(registry)
    proofs = H.ProofCertificate[]
    for target in (true,false)
        embed = gen(target ? :Target_Hreg : :Source_Hreg)
        lhs = compose(tensor(U_generator_Hreg(),embed),gen(:Mu_Hreg))
        rhs = compose(tensor(gen(:Delta),ident(:A)),
            perm(target ? [2,3,1] : [1,3,2],[:U,:U,:A]),
            tensor(coregular_action(),ident(:U)),
            tensor(embed,U_generator_Hreg()),gen(:Mu_Hreg))
        assumptions = target ? [:bijective_antipode] : Symbol[]
        b = H.ProofBuilder(target ? :relative_target_covariance_Hreg : :relative_source_cross_Hreg,
            lhs,rhs;assumptions=assumptions)
        _reduce_embeddings!(b,registry)
        _apply_unique!(b,registry,target ? :relative_target_covariance : :heisenberg_cross,:forward)
        right = H.ProofBuilder(:generator_cross_right,rhs,rhs;assumptions=assumptions)
        _reduce_embeddings!(right,registry)
        _join_relative!(b,right,registry)
        push!(proofs,_finish_relative!(b,registry;source_lemmas=[target ? "relative_target_covariance" : "heisenberg_cross"]))
    end
    proofs
end

function diagonal_action_descent_certificate!(registry)
    haskey(registry.rules,:relative_coproduct_factorization) || coproduct_factorization_certificate!(registry)
    haskey(registry.rules,:relative_source_cross_Hreg) || packed_generator_cross_certificates!(registry)
    haskey(registry.rules,:relative_source_target_commute) || source_target_certificates!(registry)
    eq = diagonal_action_descent_equation()
    b = H.ProofBuilder(eq.name,eq.lhs.diagram,eq.rhs.diagram;assumptions=[:bijective_antipode])
    for (id,dir,index,count) in (
        (:relative_coproduct_factorization,:forward,1,1),
        (:associative_Hreg,:forward,1,1), (:associative_Hreg,:reverse,1,2),
        (:relative_target_covariance_Hreg,:forward,1,1),
        (:associative_Hreg,:forward,1,1), (:associative_Hreg,:reverse,2,2),
        (:relative_source_target_commute,:reverse,1,1),
        (:associative_Hreg,:forward,1,1), (:relative_balancing,:forward,1,1),
        (:coassociativity,:forward,1,1),
        (:associative_Hreg,:reverse,1,2), (:associative_Hreg,:reverse,1,1),
        (:relative_source_cross_Hreg,:reverse,1,1),
        (:associative_Hreg,:forward,2,2), (:relative_coproduct_factorization,:reverse,1,1))
        _apply_nth!(b,registry,id,dir,index,count)
    end
    _finish_relative!(b,registry;
        creative_steps=[Dict("step"=>4,"reason"=>"move j(u_(1)) through t(a) using the dual-basis covariance"),
            Dict("step"=>9,"reason"=>"after commuting the source factor, expose the actual Pi2 coequalizer and balance")],
        source_lemmas=["relative_target_covariance_Hreg","relative_source_target_commute",
            "relative_balancing","relative_source_cross_Hreg","coassociativity"])
end

function source_product_certificate!(registry)
    lhs = compose(tensor(gen(:Source_Hreg),gen(:Source_Hreg)),gen(:Mu_Hreg))
    rhs = compose(gen(:M_A),gen(:Source_Hreg))
    b = H.ProofBuilder(:relative_source_product_Hreg,lhs,rhs)
    right = H.ProofBuilder(:source_product_right,rhs,rhs)
    _reduce_embeddings!(b,registry); _reduce_embeddings!(right,registry)
    # The U-unit product remains after structural unit removal only if both
    # units were represented independently; the common reduction checks this.
    _join_relative!(b,right,registry)
    _finish_relative!(b,registry;source_lemmas=["heisenberg_cross_unit_A"])
end

function antipode_generator_corollaries!(registry)
    haskey(registry.rules,:relative_antipode_antimultiplicative) || antipode_antiproduct_packed_certificate!(registry)
    haskey(registry.rules,:relative_source_product_Hreg) || source_product_certificate!(registry)
    proofs = H.ProofCertificate[]
    for (i,eq) in enumerate((antipode_source_antiproduct_equation(),antipode_cross_compatibility_equation()))
        b = H.ProofBuilder(eq.name,eq.lhs.diagram,eq.rhs.diagram;
            assumptions=[:bijective_antipode,:involutory_U,:nakayama_trivial])
        i==1 && _apply_unique!(b,registry,:relative_source_product_Hreg,:reverse)
        _apply_unique!(b,registry,:relative_antipode_antimultiplicative,:forward)
        push!(proofs,_finish_relative!(b,registry;source_lemmas=["relative_antipode_antimultiplicative"]))
    end
    proofs
end

end # module
