@testset "Alg IR and structure-constant convention" begin
    provider = cyclic_group_algebra_provider(2)
    @test isempty(validate_provider(provider))

    suite = full_hopf_axioms()
    results = verify_axiom_suite(suite, provider)
    @test all(values(results))

    hg5 = equation(suite, :delta_multiplicativity)
    evaluation = evaluate_equation(hg5, provider)
    @test evaluation.holds
    @test size(evaluation.lhs) == (2, 2, 2, 2)
    @test size(evaluation.rhs) == (2, 2, 2, 2)

    lhs_ir = evaluation.lhs_ir
    @test lhs_ir.free_input_edges == [:x, :y]
    @test lhs_ir.free_output_edges == [:a, :b]
    @test lhs_ir.summed_edges == [:xy]
    @test occursin("M", alg_ir_latex(lhs_ir))
    @test occursin("\\Delta", alg_ir_latex(lhs_ir))

    # An actual invertible basis change modifies structure constants but never
    # the basis-independent Tensor IR hash.
    P = Rational{Int}[1 1; 0 1]
    changed = change_basis(provider, P, :sheared_basis)
    @test isempty(validate_provider(changed))
    @test structure_tensor(changed, :M).data != structure_tensor(provider, :M).data
    @test lower_to_alg_ir(hg5.lhs.diagram, changed).basis_id == :sheared_basis
    @test semantic_hash(hg5.lhs.diagram) == lhs_ir.tensor_ir_hash
    @test all(values(verify_axiom_suite(suite, changed)))
end
