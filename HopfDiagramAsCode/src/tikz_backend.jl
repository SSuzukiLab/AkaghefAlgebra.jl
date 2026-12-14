_fmt(x::Real) = @sprintf("%.6f", Float64(x))

function _tikz_escape_text(value::AbstractString)
    return replace(String(value),
        "\\" => "\\textbackslash{}",
        "{" => "\\{",
        "}" => "\\}",
        "#" => "\\#",
        "\$" => "\\\$",
        "%" => "\\%",
        "&" => "\\&",
        "_" => "\\_",
    )
end

function _tikz_curve(diagram::TensorDiagram, geometry::DiagramGeometry,
                     edge_id::Symbol)
    p0, c1, c2, p3 = _edge_curve(diagram, geometry, edge_id)
    return "($(_fmt(p0.x)),$(_fmt(p0.y))) .. controls ($(_fmt(c1.x)),$(_fmt(c1.y))) and ($(_fmt(c2.x)),$(_fmt(c2.y))) .. ($(_fmt(p3.x)),$(_fmt(p3.y)))"
end

function tikz_string(doc::DiagramDocument,
                     geometry::DiagramGeometry=layout_diagram(doc.diagram);
                     highlight_vertices=Set{Symbol}(),
                     highlight_edges=Set{Symbol}())
    assert_valid(doc)
    geometry.tensor_ir_hash == semantic_hash(doc.diagram) || throw(ArgumentError(
        "geometry is stale: tensor IR hash changed"))

    io = IOBuffer()
    println(io, "% GENERATED FILE - DO NOT EDIT")
    println(io, "% tensor-ir-sha256: $(semantic_hash(doc.diagram))")
    println(io, "% document-sha256: $(document_hash(doc))")
    println(io, "% generator: HopfDiagramAsCode.jl $(PACKAGE_VERSION)")
    println(io, "\\begin{tikzpicture}[x=1cm,y=1cm,baseline=(current bounding box.center)]")

    for e in values(doc.diagram.edges)
        path = _tikz_curve(doc.diagram, geometry, e.id)
        label = haskey(doc.presentation.edge_labels, e.id) ?
            " node[midway,fill=white,inner sep=0.7pt,font=\\scriptsize] {$( _tikz_escape_text(doc.presentation.edge_labels[e.id]) )}" : ""
        style = e.id in highlight_edges ?
            "draw=red!75!black,line width=1.05pt" : "line width=0.42pt"
        println(io, "  \\draw[-{Stealth[length=1.4mm,width=1.0mm]},$style,line cap=round] $path$label;")
    end

    for v in values(doc.diagram.vertices)
        center = geometry.vertex_centers[v.id]
        label = _vertex_label(doc, v.id; latex=true)
        style = v.id in highlight_vertices ?
            "fill=red!8,draw=red!75!black,line width=0.8pt" : "fill=white"
        println(io, "  \\node[$style,inner sep=1.0pt,font=\\small] at ($(_fmt(center.x)),$(_fmt(center.y))) {\\($label\\)};")
    end

    println(io, "\\end{tikzpicture}")
    return String(take!(io))
end

function write_tikz(path::AbstractString, doc::DiagramDocument,
                    geometry::DiagramGeometry=layout_diagram(doc.diagram); kwargs...)
    mkpath(dirname(abspath(path)))
    open(path, "w") do io
        write(io, tikz_string(doc, geometry; kwargs...))
        write(io, "\n")
    end
    return abspath(path)
end

function write_standalone_tex(path::AbstractString, doc::DiagramDocument,
                              geometry::DiagramGeometry=layout_diagram(doc.diagram); kwargs...)
    mkpath(dirname(abspath(path)))
    body = tikz_string(doc, geometry; kwargs...)
    source = """
\\documentclass[tikz,border=2pt]{standalone}
\\usepackage{amsmath,amssymb}
\\usetikzlibrary{arrows.meta}
\\begin{document}
$body
\\end{document}
"""
    open(path, "w") do io
        write(io, source)
    end
    return abspath(path)
end

function compile_tikz(tex_path::AbstractString;
                      engine::AbstractString="lualatex",
                      output_directory::Union{Nothing,AbstractString}=nothing)
    executable = Sys.which(engine)
    isnothing(executable) && throw(ArgumentError("LaTeX engine $(engine) is unavailable"))
    tex = abspath(tex_path)
    outdir = isnothing(output_directory) ? dirname(tex) : abspath(output_directory)
    mkpath(outdir)
    run(`$executable -interaction=nonstopmode -halt-on-error -output-directory=$outdir $tex`)
    return joinpath(outdir, splitext(basename(tex))[1] * ".pdf")
end
