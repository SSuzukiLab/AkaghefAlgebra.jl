using Test
const NV = HopfDiagramAsCode

@testset "finite models: exact retained-axiom ledgers" begin
    c4=NV.cyclic_four_countermodel()
    v4=NV.klein_four_countermodel()
    for model in (c4,v4)
        checks=NV.finite_model_axioms(model)
        @test length(checks)>=30
        @test all(values(checks))
        @test all(haskey(checks,id) && checks[id] for id in
            (:right_integral_U,:frobenius_copairing_left,
             :frobenius_copairing_right,:involutory_U,:nakayama_trivial,
             :bijective_antipode,:target_formula_gamma_R,:fixed_antipode,
             :white_balancing,:black_Takeuchi,:canonical_W_definition,
             :W_inverse_left,:W_inverse_right))
    end
    # These exact tables include the chosen fixed antipode and coproduct,
    # after converting delta_i # g to E_(i,i+g).  Hence the reducts agree.
    @test NV.algebroid_tables(c4)==NV.algebroid_tables(v4)
    @test any(NV.canonical_W_action(c4,x,y)!=
              NV.canonical_W_action(v4,x,y) for x in 1:4,y in 1:4)
    @test NV.closed_lens_trace(c4)==2
    @test NV.closed_lens_trace(v4)==4
end

@testset "fixed total antipode weakenings on exact matrix units" begin
    c2=NV.cyclic_two_countermodel()
    c4=NV.cyclic_four_countermodel()
    for (model,mode) in ((c2,:fixed),(c2,:identity),(c4,:componentwise),
                         (c2,:inverse),(c2,:anti_wrong_target))
        audit=NV.antipode_weakening_audit(model,mode)
        @test all(values(audit.base_checks))
        @test all(values(audit.checks))
        @test audit.unit && audit.bijective && audit.square
        if mode in (:identity,:componentwise)
            @test !audit.anti
            @test audit.down_associativity_fault!==nothing
            @test audit.B_linearity_fault!==nothing
        else
            @test audit.anti
            @test audit.down_associativity_fault===nothing
            @test audit.B_linearity_fault===nothing
        end
        @test audit.target_exchange == (mode in (:fixed,:identity,:inverse))
    end
    @test all(NV.weakened_antipode(c4,:fixed,(i,j))==
              NV.weakened_antipode(c4,:inverse,(i,j)) for i in 1:4,j in 1:4)
    @test Set(keys(NV.ANTIPODE_WEAKENINGS))==
        Set((:identity,:componentwise,:inverse,:anti_wrong_target,
             :involutive_nonanti))
end

@testset "free invertible W: countermodel, not identity evidence" begin
    model=NV.free_W_scalar_countermodel(2//1)
    @test all(values(model.checks))
    @test !haskey(model.checks,:canonical_W_definition)
    @test !haskey(model.checks,:W_pentagon)
    @test all(haskey(model.checks,id) && model.checks[id] for id in
        (:right_integral_U,:frobenius_copairing_left,
         :frobenius_copairing_right,:involutory_U,:nakayama_trivial,
         :white_balancing,:black_Takeuchi,:fixed_antipode))
    @test model.pentagon==(8//1,4//1)
    @test model.MP==(8//1,4//1)
    @test model.pentagon[1]!=model.pentagon[2]
    @test model.MP[1]!=model.MP[2]
    @test_throws ArgumentError NV.free_W_scalar_countermodel(0//1)
end

if !isdefined(Main,:Area3Heisenberg)
    Core.eval(Main,:(const Area3Heisenberg=HopfDiagramAsCode.Area3Heisenberg))
end
include("../src/area3_relative.jl")
include("../src/area3_closure.jl")
include("../src/area3_beads.jl")
const NVR=Area3Relative
const NVC=Area3Closure
const NVB=Area3Beads

@testset "PS certificate foundations and invertibility boundary" begin
    rules,_,_=NVB.rule_registry()
    for id in (:PS_I,:PS_II,:PS_III,:PS_IV)
        proof=NVB.ps_certificate(id,rules).proof
        @test NV.replay_certificate(proof,rules).valid
        foundation=NV.certificate_foundation(proof,rules)
        @test isempty(intersect(foundation,Set((:relative_balancing,
            :relative_coproduct_Hreg,:bead_turn_involution,
            :symmetry_total_antipode_square,:right_integral_U,
            :frobenius_copairing_left,:frobenius_copairing_right))))
        @test !any(step.rule_id===:bead_turn_involution_packed for step in proof.steps)
        if id in (:PS_I,:PS_II)
            @test isempty(intersect(foundation,Set((:involutory_U,:nakayama_trivial))))
        else
            @test :bead_turn in foundation
            @test :bead_antipode_coordinates in foundation
            @test :involutory_U in foundation
            @test :nakayama_trivial in foundation
        end
    end
    # The actual PS-IV bead program fails with canonical W when the fixed
    # anti-map is replaced by a unit-preserving linear involution.
    ps4=NV.ps_antipode_countermodel(NVB,NVC;id=:PS_IV)
    @test all(values(ps4.checks))
    @test ps4.W_matrix===nothing
    @test ps4.lhs!=ps4.rhs
    @test ps4.first_fault!==nothing
    # Invertibility of an arbitrary W alone does not imply either mixed PS.
    for id in (:PS_III,:PS_IV)
        model=NV.ps_antipode_countermodel(NVB,NVC;id,free_W=true)
        @test all(values(model.checks))
        @test !haskey(model.checks,:canonical_W_definition)
        @test model.lhs!=model.rhs
        @test model.first_fault!==nothing
    end
end

@testset "deleted black coproduct and white quotient" begin
    zero=NV.zero_delta_scalar_countermodel()
    @test all(values(zero.checks))
    @test !haskey(zero.checks,:black_Takeuchi)
    @test zero.cup[1]!=zero.cup[2]
    @test zero.cap[1]!=zero.cap[2]
    raw=NV.raw_white_linearity_countermodel()
    @test length(raw.raw_left)==4
    @test length(raw.raw_right)==1
    @test raw.raw_left!=raw.raw_right
    @test raw.white_left==raw.white_right
    for sign in (:positive,:negative)
        vertex=NV.raw_vertex_linearity_countermodel(NV.cyclic_four_countermodel();sign)
        @test vertex.raw_left!=vertex.raw_right
        @test vertex.white_left==vertex.white_right
    end
end

@testset "complete status grid, no unsupported non-derivability claims" begin
    grid=NV.nonvacuity_grid()
    @test Set(keys(NV.NONVACUITY_T0))==Set(NV.NONVACUITY_REMOVALS)
    @test length(grid)==length(NV.NONVACUITY_THEOREMS)*
                        length(NV.NONVACUITY_REMOVALS)
    @test all(s in (:free_W_scalar,:raw_white_countermodel,
                    :involutive_nonanti_countermodel,
                    :zero_delta_scalar,:not_algebroid_function,:not_found)
              for s in values(grid))
    @test grid[:pentagon,:W_product_link]==:free_W_scalar
    @test grid[:MP,:W_product_link]==:free_W_scalar
    @test grid[:L_2_1,:canonical_W]==:not_algebroid_function
    @test grid[:PS_I,:W_product_link]==:not_found
    @test grid[:X_0,:white_balancing]==:raw_white_countermodel
    @test grid[:X_plus,:white_balancing]==:raw_white_countermodel
    @test grid[:cup,:black_coproduct]==:zero_delta_scalar
    @test grid[:PS_IV,:fixed_antipode]==:involutive_nonanti_countermodel
end
