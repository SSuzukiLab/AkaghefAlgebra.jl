using Test, HopfDiagramAsCode
include("../src/area3_heisenberg.jl")
include("../src/area3_relative.jl")
include("../src/area3_closure.jl")
include("../src/area3_beads.jl")
const RS = HopfDiagramAsCode
const RR = Area3Relative
const RC = Area3Closure
const RB = Area3Beads

@testset "bare flip is not WHITE-balanced" begin
    # A=Q[S3]. The two images of t(b) tensor 1 = 1 tensor s(b) under
    # the bare flip have Theta values x*y*b and b*x*y, respectively.
    compose_perm(p,q) = [p[q[i]] for i in 1:3]
    x = [1,2,3]
    y = [2,1,3]
    b = [1,3,2]
    @test compose_perm(compose_perm(x,y),b) !=
          compose_perm(b,compose_perm(x,y))
end

@testset "W7 signed physical leg order" begin
    B = RB
    for lower in ((:up,:up),(:up,:down),(:down,:up),(:down,:down))
        mixed = count(==(:down),lower)==1
        for sign in (:positive,:negative)
            data = RC.physical_vertex_data(B;lower,sign)
            expected = xor(sign===:positive,mixed) ? [2,1] : [1,2]
            @test data.lower_position_to_W_factor == expected
        end
    end
    expected_negative = RR.compose(RR.D2_inverse_representative(),
        relative_symmetry_raw(RR,RC))
    @test diagram_isomorphic(relative_W7_vertex_raw(RR,RC,B;
        lower=(:up,:up),sign=:negative),expected_negative)
end

@testset "intrinsic relative symmetry" begin
    rules,_,_ = RR.rule_registry()
    println("relative symmetry: fresh relative registry ready"); flush(stdout)
    RR.register_involutory_nakayama_assumptions!(rules)
    RR.antipode_target_certificates!(rules)
    RC.relative_duality_certificates!(RB,rules)
    println("relative symmetry: closure duality ready"); flush(stdout)
    RR.antipode_antiproduct_packed_certificate!(rules)
    RR.descent_certificate!(rules)
    RR.D2_inverse_descent_certificate!(rules)
    RR.linearity_certificate!(rules)
    println("relative symmetry: antipode anti-product ready"); flush(stdout)
    typed_setup = heisenberg_doubling_registry(RR)
    typed_delta = heisenberg_takeuchi_certificate!(RR,typed_setup).coproduct
    wire = TotalAlgebraWire(:A,:Hreg,:Source_Hreg,:Target_Hreg,
        :Mu_Hreg,RR.relative_registry())
    white = register_bimodule_actions!(rules,wire,White;
        left=:SymmetryWhiteLeft,right=:SymmetryWhiteRight)
    black = register_bimodule_actions!(rules,wire,Black;
        left=:SymmetryBlackLeft,right=:SymmetryBlackRight)
    source = relative_antipode_source_Hreg_certificate!(rules,RR)
    @test replay_certificate(source,rules).valid
    raw_colour = RS.relative_antipode_colour_raw_certificate!(rules,RR)
    @test replay_certificate(raw_colour,rules).valid
    println("relative symmetry: WHITE-BLACK raw certificate ready"); flush(stdout)
    untwisted = RS.relative_antipode_colour_certificate!(
        rules,RR,white,black)
    @test RS.replay_certificate(untwisted,rules).valid
    @test any(s->s.rule_id===:nakayama_trivial,
        rules.rules[:relative_antipode_source_coordinates].certificate.steps)
    @test :nakayama_trivial in certificate_foundation(untwisted,rules)
    @test_throws ArgumentError relative_antipode_colour_certificate!(
        rules,RR,white,black;twisted=true)
    @test !haskey(rules.rules,:symmetry_white_black_twisted)
    println("relative symmetry: WHITE-BLACK typed certificate ready"); flush(stdout)

    proofs = RS.ProofCertificate[]
    push!(proofs,relative_symmetry_reconstruction_certificate!(rules,RR,RC))
    println("relative symmetry: two-output reconstruction ready"); flush(stdout)
    balancing = relative_symmetry_balancing_certificates!(rules,RR,RC)
    println("relative symmetry: WHITE balancing ready"); flush(stdout)
    append!(proofs,(balancing.coefficient,balancing.white))
    append!(proofs,relative_symmetry_white_identifications!(rules,RR,white))
    @test register_relative_symmetry!(rules,RR,RC,balancing.white,white).kind === :quotient_definition
    println("relative symmetry: quotient c registered"); flush(stdout)
    @test_throws MethodError register_relative_symmetry!(rules,RR,RC,
        balancing.white,black;operator=:InvalidBlackSymmetry)
    bad = deepcopy(rules)
    flip_body = RR.compose(RR.perm([2,1],[:Hreg,:Hreg]),RR.projection2())
    register!(flip_body.registry,OperatorSpec(:InvalidBareFlip,1,1;
        input_objects=[:Hreg2],output_objects=[:Hreg2],
        leg_order_policy=:explicit_ports))
    @test_throws RuleRegistrationError register_quotient_definition!(bad,
        :invalid_bare_flip,:Pi2,:InvalidBareFlip,flip_body,
        [balancing.white];assumptions=(:bijective_antipode,))
    push!(proofs,relative_symmetry_diagonal_certificate!(rules,RR,RC))
    linear = relative_symmetry_linearity_certificates!(rules,RR,RC,
        typed_delta,typed_setup.registry)
    append!(proofs,(linear.coefficient,linear.white))
    println("relative symmetry: c H-linearity ready"); flush(stdout)
    square = relative_symmetry_square_certificates!(rules,RR,RC)
    append!(proofs,(square.coefficient,square.white))
    natural = relative_symmetry_naturality_certificates!(rules,RR,RC)
    append!(proofs,(natural.coefficient,natural.white))
    involution = relative_antipode_involution_certificate!(rules,RR,RC,RB)
    @test replay_certificate(involution,rules).valid
    all_right = relative_symmetry_all_right_naturality_certificate!(rules,RR,RC)
    @test replay_certificate(all_right,rules).valid
    push!(proofs,all_right)
    @test :involutory_U in certificate_foundation(all_right,rules)
    @test :nakayama_trivial in certificate_foundation(all_right,rules)
    println("relative symmetry: c square and coupon naturality ready"); flush(stdout)
    append!(proofs,(relative_W7_alignment_certificate!(rules,RR,RC,RB;
        sign=:positive),relative_W7_alignment_certificate!(rules,RR,RC,RB;
        sign=:negative)))
    inverse = relative_inverse_D2_linearity_certificate!(rules,RR)
    push!(proofs,inverse)
    @test register_relative_D2!(rules,RR).kind === :quotient_definition
    @test register_relative_D2!(rules,RR;inverse=true).kind === :quotient_definition
    positive = relative_vertex_linearity_certificate!(rules,RR,RC,
        typed_delta,typed_setup.registry;sign=:positive)
    negative = relative_vertex_linearity_certificate!(rules,RR,RC,
        typed_delta,typed_setup.registry;sign=:negative)
    append!(proofs,(positive,negative))
    println("relative symmetry: signed vertices ready"); flush(stdout)
    dual = certify_relative_downward_dual(rules)
    @test dual isa RelativeDownwardDual
    @test (dual.action,dual.turn,dual.colour_swap) ===
          (:Mu_Hreg,:Antipode_Hreg,:symmetry_white_black)
    @test replay_certificate(dual.linearity,rules).valid
    @test all(p->replay_certificate(p,rules).valid,dual.witnesses)
    @test :nakayama_trivial in certificate_foundation(dual.witnesses[end-1],rules)
    @test all(p->replay_certificate(p,rules).valid,proofs)
    @test all(p->:counimodular_U ∉ relative_symmetry_foundation(rules,p).foundation,proofs)
    @test isempty(unproved_rules(rules))
    for id in (:symmetry_white_black,:symmetry_balancing,
               :symmetry_linearity,:symmetry_square,:symmetry_coupon_naturality,
               :symmetry_coupon_naturality_all,
               :symmetry_positive_vertex_linearity,:symmetry_negative_vertex_linearity,
               :symmetry_up_down_linearity)
        p=rules.rules[id].certificate
        f=certificate_foundation(p,rules)
        println("foundation ",id," scope=",p.declared_assumptions,
            " leaves=",length(f)," minimal=",
            sort(collect(f ∩ Set([:involutory_U,:nakayama_trivial,:counimodular_U]))))
    end
end
