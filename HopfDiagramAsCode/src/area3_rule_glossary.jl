"""Source-located element statements; unlisted rules deliberately remain missing.
Variables are locally bound. No formula is guessed from a rule ID. Exact kernel
kinds are retained beside the five presentation kinds requested by the owner.
"""
module Area3RuleGlossary
const FORMULAS = Dict{Symbol,NamedTuple}()
function statement!(ids,tex,variables,source)
    for id in ids; FORMULAS[id]=(tex=tex,variables=variables,source=source); end
end
const ROOT="threads/PJ260902/code/HopfDiagramAsCode/src/"
const AXIOMS=ROOT*"axioms.jl"
const DUAL=ROOT*"area2_dual_basis.jl"
const FUNCTOR=ROOT*"area3_functor.jl"
const CLOSURE=ROOT*"area3_closure.jl"
const DOUBLING=ROOT*"heisenberg_doubling.jl"
const DOWN=ROOT*"relative_downward.jl"

for (suffix,obj,ant) in (("","U",raw"\hopfAntipode"),("_A","A",raw"\dualAntipode"))
    vars=raw"x,y,z\in"*(obj=="U" ? raw"\actingHopfAlgebra" : raw"\dualHopfAlgebra{\actingHopfAlgebra}")
    statement!([Symbol("associativity"*suffix)],raw"(xy)z=x(yz)",vars,AXIOMS*"#associativity_equation")
    statement!([Symbol("left_unit"*suffix)],raw"1x=x",vars,AXIOMS*"#left_unit_equation")
    statement!([Symbol("right_unit"*suffix)],raw"x1=x",vars,AXIOMS*"#right_unit_equation")
    statement!([Symbol("coassociativity"*suffix)],"(\\coproduct{$obj}\\otimes\\rtId)\\coproduct{$obj}(x)=(\\rtId\\otimes\\coproduct{$obj})\\coproduct{$obj}(x)",vars,AXIOMS*"#coassociativity_equation")
    statement!([Symbol("left_counit"*suffix)],"\\sum \\counit{$obj}(\\coproductLeg{x}{1})\\coproductLeg{x}{2}=x",vars,AXIOMS*"#left_counit_equation")
    statement!([Symbol("right_counit"*suffix)],"\\sum \\coproductLeg{x}{1}\\counit{$obj}(\\coproductLeg{x}{2})=x",vars,AXIOMS*"#right_counit_equation")
    statement!([Symbol("left_antipode"*suffix)],"\\sum $ant(\\coproductLeg{x}{1})\\coproductLeg{x}{2}=\\counit{$obj}(x)1",vars,AXIOMS*"#left_antipode_equation")
    statement!([Symbol("right_antipode"*suffix)],"\\sum \\coproductLeg{x}{1}$ant(\\coproductLeg{x}{2})=\\counit{$obj}(x)1",vars,AXIOMS*"#right_antipode_equation")
    statement!([Symbol("delta_multiplicativity"*suffix)],"\\coproduct{$obj}(xy)=\\sum\\coproductLeg{x}{1}\\coproductLeg{y}{1}\\otimes\\coproductLeg{x}{2}\\coproductLeg{y}{2}",vars,AXIOMS*"#delta_multiplicativity_equation")
    statement!([Symbol("delta_unit"*suffix)],"\\coproduct{$obj}(1)=1\\otimes1","the indicated Hopf algebra",AXIOMS*"#delta_unit_equation")
end
statement!([:dual_delta_product],raw"\sum_k\coproduct{U}(\areaThreePrimalBasis{k})\otimes\areaThreeDualBasis{k}=\sum_{i,j}\areaThreePrimalBasis{i}\otimes\areaThreePrimalBasis{j}\otimes\areaThreeDualBasis{i}\areaThreeDualBasis{j}","the registered primal and dual bases",DUAL*"#dual_pairing_axiom_suite")
statement!([:dual_product_delta],raw"\sum_k\areaThreePrimalBasis{k}\otimes\coproduct{A}(\areaThreeDualBasis{k})=\sum_{i,j}\areaThreePrimalBasis{i}\areaThreePrimalBasis{j}\otimes\areaThreeDualBasis{i}\otimes\areaThreeDualBasis{j}","the registered primal and dual bases",DUAL*"#dual_pairing_axiom_suite")
statement!([:dual_antipode],raw"\sum_i\hopfAntipode(\areaThreePrimalBasis{i})\otimes\areaThreeDualBasis{i}=\sum_i\areaThreePrimalBasis{i}\otimes\dualAntipode(\areaThreeDualBasis{i})","the registered primal and dual bases",DUAL*"#dual_pairing_axiom_suite")
statement!([:dual_counit_unit_A],raw"\sum_i\counit{U}(\areaThreePrimalBasis{i})\areaThreeDualBasis{i}=1","the registered dual basis in the dual Hopf algebra",DUAL*"#dual_pairing_axiom_suite")
statement!([:dual_counit_unit_U],raw"\sum_i\areaThreePrimalBasis{i}\counit{A}(\areaThreeDualBasis{i})=1","the registered primal basis in the acting Hopf algebra",DUAL*"#dual_pairing_axiom_suite")
for obj in ("U","A"), side in ("left","right")
    ant=obj=="U" ? raw"\hopfAntipode" : raw"\dualAntipode"
    tex=side=="left" ? "$ant(\\inverseAntipode{$obj}(x))=x" : "\\inverseAntipode{$obj}($ant(x))=x"
    vars=raw"x\in"*(obj=="U" ? raw"\actingHopfAlgebra" : raw"\dualHopfAlgebra{\actingHopfAlgebra}")
    statement!([Symbol("inverse_antipode_"*obj*"_"*side)],tex,vars,DUAL*"#inverse_antipode_definition_suite")
end
statement!([:involutory_U],raw"\hopfAntipode(\hopfAntipode(x))=x",raw"x\in\actingHopfAlgebra",ROOT*"area3_relative.jl#register_involutory_nakayama_assumptions!")
statement!([:bijective_antipode],raw"\hopfAntipode(\inverseAntipode{U}(x))=x=\inverseAntipode{U}(\hopfAntipode(x))",raw"x\in\actingHopfAlgebra\text{; the inverse belongs to the declared hypothesis}",DUAL*"#inverse_antipode_definition_suite")
statement!([:counimodular_U],raw"\leftIntegral{A}a=\counit{A}(a)\leftIntegral{A}",raw"a\in\dualHopfAlgebra{\actingHopfAlgebra}",ROOT*"area3_minimal.jl#integral_assumptions!")
statement!([:unimodular_U],raw"u\rightIntegral{U}=\counit{U}(u)\rightIntegral{U}",raw"u\in\actingHopfAlgebra",ROOT*"area3_minimal.jl#integral_assumptions!")
statement!([:minimal_nakayama_identity],raw"\nakayamaMap(a)=a",raw"a\in\dualHopfAlgebra{\actingHopfAlgebra}",ROOT*"area3_minimal.jl#integral_minimal_certificates!")
# In the older kernel nakayama_trivial is theta=id, rather than nu=id.
statement!([:nakayama_trivial],raw"\coactionActionComposite{L}(a)=a",raw"a\in\dualHopfAlgebra{\actingHopfAlgebra}",CLOSURE*"#nakayama_trivial_certificate")
statement!([:closure_G_identity],raw"\mstWeight=1","the total Heisenberg algebra",CLOSURE*"#G_identity_certificate")
statement!([:minimal_total_antipode_square,:symmetry_total_antipode_square],raw"\totalAntipode{L}^{2}(h)=h",raw"h\in\totalAlgebra{L}",ROOT*"relative_symmetry.jl#relative_antipode_involution_certificate!")
statement!([:heisenberg_pentagon,:doubling_compact_pentagon,:doubling_pentagon_from_inner_W],raw"\canonicalWLeg{1}{2}\canonicalWLeg{1}{3}\canonicalWLeg{2}{3}=\canonicalWLeg{2}{3}\canonicalWLeg{1}{2}","three tensor factors of the total Heisenberg algebra",DOUBLING*"#heisenberg_pentagon_from_inner_certificate!")
statement!([:doubling_W_white_quotient],raw"(\bialgebroidCoproduct{L}\otimes\rtId)(\canonicalW)=\canonicalWLeg{1}{3}\canonicalWLeg{2}{3}","the first two factors use the white relative quotient",DOUBLING*"#heisenberg_W_doubling_certificate!")
statement!([:doubling_inner_from_pentagon,:doubling_inner_W_law],raw"(\rtId\otimes\innerCoproduct)(\canonicalW)=\canonicalWLeg{1}{2}\canonicalWLeg{1}{3}","three ordinary tensor factors",DOUBLING*"#heisenberg_inner_W_certificate!")
statement!([:doubling_inner_source_coproduct],raw"\innerCoproduct(\sourceMap{L}(a))=\sum\sourceMap{L}(\coproductLeg{a}{1})\otimes\sourceMap{L}(\coproductLeg{a}{2})",raw"a\in\dualHopfAlgebra{\actingHopfAlgebra}",DOUBLING*"#heisenberg_inner_source_certificate!")
statement!([:associative_Hreg],raw"(hk)l=h(kl)",raw"h,k,l\in\totalAlgebra{L}",ROOT*"area3_relative.jl#associative_Hreg_certificate!")
statement!([:relative_balancing],raw"\targetMap{L}(a)h\relativeTensor{L}k=h\relativeTensor{L}\sourceMap{L}(a)k",raw"a\in\baseAlgebra{L};\ h,k\in\totalAlgebra{L}",ROOT*"area3_relative.jl#balancing_representatives")
statement!([:functor_two_output_reconstruction,:symmetry_two_output_reconstruction],raw"\sum_{i,j}\regularInsertion{\areaThreePrimalBasis{i}}\bigl(\fockRepresentation{L}(h)(\areaThreeDualBasis{i})\fockRepresentation{L}(k)(\areaThreeDualBasis{j})\bigr)\relativeTensor{L}\regularCoefficient{\areaThreePrimalBasis{j}}=h\relativeTensor{L}k",raw"h,k\in\totalAlgebra{L}",FUNCTOR*"#reconstruction2_certificate!")
statement!([:functor_symmetry_frame_coefficients],raw"\sum\fockRepresentation{L}(h')(z)\fockRepresentation{L}(k')(t)=ab\frobeniusBilinearForm{A}(y,z)\frobeniusBilinearForm{A}(x,t)",raw"a,b,x,y,z,t\in\baseAlgebra{L};\ \sum h'\relativeTensor{L}k'=\relativeSymmetry(\fockFrame{1}(a;x)\relativeTensor{L}\fockFrame{1}(b;y))",FUNCTOR*"#symmetry_frame_certificates!")
statement!([:functor_symmetry_frame],raw"\relativeSymmetry(\fockFrame{1}(a;x)\relativeTensor{L}\fockFrame{1}(b;y))=\fockFrame{2}(ab;y,x)",raw"a,b,x,y\in\baseAlgebra{L}",FUNCTOR*"#symmetry_frame_certificates!")
statement!([:closure_Hreg_Fock_frame_action],raw"\fockRepresentation{L}(\fockFrame{1}(a;x))(y)=a\frobeniusBilinearForm{A}(x,y)",raw"a,x,y\in\baseAlgebra{L}",CLOSURE*"#relative_fock_frame_certificates")
statement!([:closure_Hreg_I_tensor],raw"\regularInsertion{i}(a)\relativeTensor{L}\regularInsertion{j}(b)=\regularInsertion{i}(ab)\relativeTensor{L}\regularCoefficient{j}",raw"i,j\in\actingHopfAlgebra;\ a,b\in\baseAlgebra{L}",CLOSURE*"#relative_I_tensor_certificate")
statement!([:right_integral_U],raw"\rightIntegral{U}u=\counit{U}(u)\rightIntegral{U}",raw"u\in\actingHopfAlgebra",CLOSURE*"#frobenius_primitive_equations")
statement!([:frobenius_copairing_left],raw"\sum_l\frobeniusBilinearForm{A}(x,p_l)q_l=x",raw"x\in\baseAlgebra{L};\ \frobeniusCopairing{A}=\sum_l p_l\otimes q_l",CLOSURE*"#frobenius_primitive_equations")
statement!([:frobenius_copairing_right],raw"\sum_l p_l\frobeniusBilinearForm{A}(q_l,x)=x",raw"x\in\baseAlgebra{L};\ \frobeniusCopairing{A}=\sum_l p_l\otimes q_l",CLOSURE*"#frobenius_primitive_equations")
statement!([:closure_frobenius_B],raw"\frobeniusBilinearForm{A}(x,y)=\pairing{xy}{\rightIntegral{U}}",raw"x,y\in\baseAlgebra{L}",CLOSURE*"#frobenius_cap")
statement!([:closure_nakayama_A],raw"\nakayamaMap(x)=\sum_l p_l\frobeniusBilinearForm{A}(x,q_l)",raw"x\in\baseAlgebra{L};\ \frobeniusCopairing{A}=\sum_l p_l\otimes q_l",CLOSURE*"#nakayama")
statement!([:down_B_sharp],raw"\downwardSharp(d)=\totalAntipode{L}(d)",raw"d\in\downwardRegularObject{L}\text{ in the declared underlying regular coordinates}",DOWN*"#register_honest_downward_definitions!")
statement!([:down_B_flat],raw"\downwardFlat(h)=\totalAntipode{L}(h)",raw"h\in\totalAlgebra{L}\text{ with output in the declared downward coordinates}",DOWN*"#register_honest_downward_definitions!")
statement!([:functor_symmetry_square,:symmetry_square],raw"\relativeSymmetry(\relativeSymmetry(h\relativeTensor{L}k))=h\relativeTensor{L}k",raw"h,k\in\totalAlgebra{L}",FUNCTOR*"#symmetry_square_certificate!")
statement!([:functor_right_coupon_linearity],raw"(hk)\totalAntipode{L}(l)=h(k\totalAntipode{L}(l))",raw"h,k,l\in\totalAlgebra{L}",FUNCTOR*"#right_coupon_certificates!")
statement!([:functor_closed_trace_is_Fock_trace],raw"\relativeTrace\bigl(x\mapsto x\totalAntipode{L}(h)\bigr)=\fockTrace(\fockRepresentation{L}(h))\,\rtId_{\baseAlgebra{L}}",raw"h\in\totalAlgebra{L}",FUNCTOR*"#closed_trace_certificate!")
statement!([:functor_closed_scalar_extraction],raw"\counit{A}\bigl(\relativeTrace(x\mapsto x\totalAntipode{L}(h))(1)\bigr)=\fockTrace(\fockRepresentation{L}(h))",raw"h\in\totalAlgebra{L}",FUNCTOR*"#scalar_extraction_certificate!")
statement!([:down_B_linearity],raw"\downwardSharp(\areaThreeDownAction{h}{d})=h\downwardSharp(d)",raw"h\in\totalAlgebra{L};\ d\in\downwardRegularObject{L}",DOWN*"#honest_downward_B_linearity_certificate!")
statement!([:down_B_flat_linearity],raw"\areaThreeDownAction{h}{\downwardFlat(k)}=\downwardFlat(hk)",raw"h,k\in\totalAlgebra{L}",DOWN*"#honest_downward_B_inverse_linearity_certificate!")

formula(id)=get(FORMULAS,Symbol(id),nothing)
function presentation_kind(kind)
    kind in (:base,:axiom) && return "base"
    kind in (:definition,:type_isomorphism) && return "definition"
    kind in (:quotient_relation,:quotient_definition) && return "quotient"
    kind in (:derived,:assumption) && return string(kind)
    error("Unpresentable kernel kind: $kind")
end
end
