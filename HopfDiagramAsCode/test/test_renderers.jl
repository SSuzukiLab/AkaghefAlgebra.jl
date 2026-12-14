@testset "SVG and TikZ renderers" begin
    doc = delta_multiplicativity_equation().rhs
    geometry = layout_diagram(doc.diagram)

    svg1 = svg_string(doc, geometry)
    svg2 = svg_string(doc, geometry)
    @test svg1 == svg2
    @test occursin("GENERATED FILE", svg1)
    @test occursin(semantic_hash(doc.diagram), svg1)
    @test !occursin("PinHint", svg1)

    tikz1 = tikz_string(doc, geometry)
    tikz2 = tikz_string(doc, geometry)
    @test tikz1 == tikz2
    @test occursin("GENERATED FILE", tikz1)
    @test occursin(semantic_hash(doc.diagram), tikz1)
    @test occursin("\\Delta", tikz1)
    @test !occursin(raw"{$=$}", tikz1)

    stale = clone_diagram(doc.diagram)
    stale.metadata["semantic_note"] = "changed"
    @test_throws ArgumentError svg_string(document(stale), geometry)
end
