@testset "Hopf axiom suite" begin
    reference = axiom_of_M_reference_suite()
    full = full_hopf_axioms()

    @test length(reference.equations) == 9
    @test length(full.equations) == 12
    @test isempty(validate_axiom_suite(reference))
    @test isempty(validate_axiom_suite(full))

    expected = Set([
        :associativity,
        :left_unit,
        :right_unit,
        :coassociativity,
        :left_counit,
        :right_counit,
        :delta_multiplicativity,
        :left_antipode,
        :right_antipode,
    ])
    @test Set(keys(reference.equations)) == expected

    for eq in values(full.equations)
        @test equation_boundary_signature(eq.lhs) ==
              equation_boundary_signature(eq.rhs)
    end
    hg5 = equation(reference, :delta_multiplicativity)
    hg5_signature = equation_boundary_signature(hg5.lhs)
    @test hg5_signature.boundary_flow == [:input, :input, :output, :output]

    # Equal input/output counts are insufficient when the open ends have a
    # different cyclic flow pattern.
    interleaved = clone_diagram(hg5.rhs.diagram)
    set_boundary_cycle!(interleaved, :outer,
        [from_end(:x), to_end(:b), from_end(:y), to_end(:a)])
    @test_throws ValidationFailure DiagramEquation(
        :bad_boundary_word,
        hg5.lhs,
        document(interleaved);
        category=:negative_test,
        formula="same counts but incompatible outer cycle",
    )

    # Equality signs and equation-chain placement belong to QMD/LaTeX composition.
    # Renderer APIs intentionally accept DiagramDocument, not DiagramEquation.
    @test !hasmethod(svg_string, Tuple{DiagramEquation})
    @test !hasmethod(tikz_string, Tuple{DiagramEquation})
end
