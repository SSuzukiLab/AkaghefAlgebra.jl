@testset "TOML round trip" begin
    doc = delta_multiplicativity_equation().rhs
    mktempdir() do dir
        path = joinpath(dir, "hg5.toml")
        save_toml(path, doc)
        loaded = load_toml(path)
        @test semantic_hash(loaded.diagram) == semantic_hash(doc.diagram)
        @test document_hash(loaded) == document_hash(doc)
        @test boundary(loaded.diagram).cyclic_incidence ==
              boundary(doc.diagram).cyclic_incidence
    end

    invalid = document(clone_diagram(doc.diagram))
    invalid.presentation.edge_labels[:missing] = "1"
    @test any(d -> d.code === :presentation_unknown_edge,
              validate_document(invalid))
end
