using Test, HopfDiagramAsCode
include("../src/area3_heisenberg.jl")
include("../src/area3_relative.jl")
include("../src/area3_closure.jl")
include("../src/area3_beads.jl")

const HD = HopfDiagramAsCode
const DR = Area3Relative
const DC = Area3Closure
const DB = Area3Beads

@testset "honest DOWN dual and intrinsic basic pieces" begin
    rules,_,_=DR.rule_registry()
    println("downward: relative registry ready"); flush(stdout)
    DR.register_involutory_nakayama_assumptions!(rules)
    DR.antipode_target_certificates!(rules)
    DC.relative_duality_certificates!(DB,rules)
    bends=intrinsic_bend_foundations(rules)
    requested=Set((:right_integral_U,:frobenius_copairing_left,
        :frobenius_copairing_right,:involutory_U,:nakayama_trivial))
    for id in (:closure_Hreg_evaluation_linearity,
               :closure_Hreg_coevaluation_linearity)
        @test bends[id].assumptions==(:bijective_antipode,)
        @test isempty(bends[id].foundation ∩ requested)
        @test isempty(bends[id].selected)
    end
    println("downward: cup and cap replayed"); flush(stdout)

    DR.antipode_antiproduct_packed_certificate!(rules)
    tau2=relative_antipode_involution_certificate!(rules,DR,DC,DB)
    @test replay_certificate(tau2,rules).valid
    DR.regular_unit_certificates!(rules)
    println("downward: antipode prerequisites ready"); flush(stdout)
    dual=register_honest_downward_definitions!(rules,DR,DC)
    @test dual.wire===:HregDown
    @test dual.action===:DownAction
    @test diagram_boundary_objects(rules.rules[:down_action].lhs)==
        ([:Hreg,:HregDown],[:HregDown])
    inverse=honest_downward_B_inverse_certificates!(rules,DR)
    linear=honest_downward_B_linearity_certificate!(rules,DR)
    flatlinear=honest_downward_B_inverse_linearity_certificate!(rules,DR)
    println("downward: B isomorphism replayed"); flush(stdout)
    module_laws=honest_downward_module_certificates!(rules,DR)
    @test all(p->replay_certificate(p,rules).valid,
        [inverse...;linear;flatlinear;module_laws...])
    for p in (linear,flatlinear,module_laws...)
        f=certificate_foundation(p,rules)
        @test :involutory_U in f
        @test :nakayama_trivial in f
        @test :counimodular_U ∉ f
    end
    @test rules.rules[:down_evaluation].kind===:definition
    @test :Closure_Ev in HD._diagram_operators(rules.rules[:down_evaluation].rhs)
    @test all(id->replay_certificate(rules.rules[id].certificate,rules).valid,
        (:closure_Hreg_triangle_left,:closure_Hreg_triangle_right))
    println("downward: B-linear H-module ready"); flush(stdout)

    DR.descent_certificate!(rules)
    DR.D2_inverse_descent_certificate!(rules)
    DR.linearity_certificate!(rules)
    typed=heisenberg_doubling_registry(DR)
    delta=heisenberg_takeuchi_certificate!(DR,typed).coproduct
    wire=TotalAlgebraWire(:A,:Hreg,:Source_Hreg,:Target_Hreg,
        :Mu_Hreg,DR.relative_registry())
    white=register_bimodule_actions!(rules,wire,White;
        left=:DownTestWhiteLeft,right=:DownTestWhiteRight)
    relative_symmetry_reconstruction_certificate!(rules,DR,DC)
    balance=relative_symmetry_balancing_certificates!(rules,DR,DC)
    relative_symmetry_white_identifications!(rules,DR,white)
    @test register_relative_symmetry!(rules,DR,DC,balance.white,white).kind===
        :quotient_definition
    relative_symmetry_diagonal_certificate!(rules,DR,DC)
    relative_symmetry_linearity_certificates!(rules,DR,DC,delta,typed.registry)
    mixed_balancing=honest_mixed_white_balancing_certificates!(rules,DR)
    @test all(p->replay_certificate(p,rules).valid,mixed_balancing)
    mixed=honest_mixed_symmetry_certificate!(rules,DR,DC)
    mixed_linear=honest_mixed_linearity_certificate!(rules,DR,DC)
    @test mixed.source===:HregUpDown2
    @test mixed.target===:HregDownUp2
    @test replay_certificate(mixed.certificate,rules).valid
    @test replay_certificate(mixed_linear,rules).valid
    @test :involutory_U in certificate_foundation(mixed_linear,rules)
    @test :nakayama_trivial in certificate_foundation(mixed_linear,rules)
    println("downward: mixed symmetry replayed"); flush(stdout)

    eval_linear=honest_downward_evaluation_linearity_certificate!(rules,DR,DC)
    @test replay_certificate(eval_linear,rules).valid
    duality=certify_honest_downward_duality(rules,DR,DC)
    @test duality.wire===:HregDown
    @test :frobenius_copairing_left in duality.foundation
    @test :frobenius_copairing_right in duality.foundation
    @test :involutory_U in duality.foundation
    @test :nakayama_trivial in duality.foundation
    @test :right_integral_U ∉ duality.foundation
    HD.relative_inverse_D2_linearity_certificate!(rules,DR)
    @test register_relative_D2!(rules,DR).kind===:quotient_definition
    @test register_relative_D2!(rules,DR;inverse=true).kind===:quotient_definition
    positive=relative_vertex_linearity_certificate!(rules,DR,DC,
        delta,typed.registry;sign=:positive)
    negative=relative_vertex_linearity_certificate!(rules,DR,DC,
        delta,typed.registry;sign=:negative)
    @test replay_certificate(positive,rules).valid
    @test replay_certificate(negative,rules).valid
    println("downward: signed vertices and evaluation ready"); flush(stdout)

    audit=audit_basic_piece_transport(rules)
    scope=Set((:right_integral_U,:frobenius_copairing_left,
        :frobenius_copairing_right,:bijective_antipode,
        :involutory_U,:nakayama_trivial))
    for (piece,result) in pairs(audit)
        println("transport audit ",piece," rules=",length(result.rules),
            " assumptions=",sort!(collect(result.rules ∩ scope)),
            " forbidden=",result.forbidden_rules,"/",result.forbidden_operators)
        @test result.ok
    end
    @test isempty(unproved_rules(rules))

    fake=ProofRuleRegistry(providers=AbstractHopfAlgProvider[])
    opreg=DR.relative_registry()
    for op in (:Fock_Iso,:Fock_Iso_Inverse,:Phi_n,:Comparison_J)
        register!(opreg,OperatorSpec(op,1,1;
            input_objects=[:Hreg],output_objects=[:Hreg],
            leg_order_policy=:explicit_ports))
        id=Symbol(:mock_,op)
        register_declared_equation!(fake,id,
            generator_diagram(op;registry=opreg),
            identity_diagram([:Hreg]);role=:definition)
        @test !audit_intrinsic_piece(fake,[id]).ok
    end
end
