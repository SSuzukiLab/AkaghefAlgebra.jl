@testset "basis-independent tensor IR" begin
    eq = delta_multiplicativity_equation()
    lhs = eq.lhs.diagram
    rhs = eq.rhs.diagram

    @test isempty(validate_diagram(lhs))
    @test isempty(validate_diagram(rhs))
    @test length(lhs.vertices) == 2
    @test length(rhs.vertices) == 4
    @test length(lhs.edges) == 5
    @test length(rhs.edges) == 8

    @test vertex(lhs, :m).cyclic_incidence ==
        [from_end(:xy), to_end(:x), to_end(:y)]
    @test vertex(lhs, :d).cyclic_incidence ==
        [to_end(:xy), from_end(:a), from_end(:b)]
    @test boundary(lhs).cyclic_incidence ==
        [from_end(:x), from_end(:y), to_end(:b), to_end(:a)]

    bad = clone_diagram(lhs)
    bad.metadata["x"] = 4.2
    diagnostics = validate_diagram(bad)
    @test any(d -> d.code === :layout_data_in_tensor_ir, diagnostics)

    @test !occursin("out1", JSON3.write(semantic_dict(lhs)))
    @test !occursin("in1", JSON3.write(semantic_dict(lhs)))
end
