function _xml_escape(value::AbstractString)
    return replace(String(value),
        "&" => "&amp;",
        "<" => "&lt;",
        ">" => "&gt;",
        "\"" => "&quot;",
        "'" => "&apos;",
    )
end

function _svg_point(geometry::DiagramGeometry, p::Point2; scale::Float64=76.0)
    b = geometry.bounds
    x = (p.x - b.xmin) * scale
    y = (b.ymax - p.y) * scale
    return Point2(x, y)
end

function _edge_curve(diagram::TensorDiagram, geometry::DiagramGeometry,
                     edge_id::Symbol)
    e = edge(diagram, edge_id)
    p0 = geometry.edge_end_points[from_end(edge_id)]
    p3 = geometry.edge_end_points[to_end(edge_id)]
    dx = p3.x - p0.x
    dy = p3.y - p0.y

    if e.from.kind === BoundaryOwner && e.to.kind === BoundaryOwner
        c1 = Point2(p0.x + dx / 3, p0.y)
        c2 = Point2(p0.x + 2dx / 3, p3.y)
        return p0, c1, c2, p3
    end

    source_rank = e.from.kind === VertexOwner ? get(geometry.ranks, e.from.id, -1) : -1
    target_rank = e.to.kind === VertexOwner ? get(geometry.ranks, e.to.id, source_rank + 1) :
                  (isempty(geometry.ranks) ? 1 : maximum(values(geometry.ranks)) + 1)
    span = target_rank - source_rank

    if span > 1 && e.from.kind === VertexOwner && e.to.kind === VertexOwner
        sign_hint = (p0.y + p3.y) / 2 >= 0 ? 1.0 : -1.0
        bend = sign_hint * geometry.config.long_edge_bend * max(span - 1, 1)
        c1 = Point2(p0.x + 0.30 * dx, p0.y + bend)
        c2 = Point2(p0.x + 0.70 * dx, p3.y + bend)
    else
        c1 = Point2(p0.x + 0.42 * dx, p0.y)
        c2 = Point2(p0.x + 0.58 * dx, p3.y)
    end
    return p0, c1, c2, p3
end

function _vertex_label(doc::DiagramDocument, vertex_id::Symbol; latex::Bool=false)
    if haskey(doc.presentation.vertex_label_overrides, vertex_id)
        return doc.presentation.vertex_label_overrides[vertex_id]
    end
    v = vertex(doc.diagram, vertex_id)
    spec = operator_spec(doc.diagram.registry, v.operator)
    return latex ? spec.latex_label : spec.unicode_label
end

function svg_string(doc::DiagramDocument,
                    geometry::DiagramGeometry=layout_diagram(doc.diagram);
                    scale::Real=76.0,
                    font_size::Real=28.0,
                    highlight_vertices=Set{Symbol}(),
                    highlight_edges=Set{Symbol}(),
                    highlight_color::AbstractString="#d94841")
    assert_valid(doc)
    geometry.tensor_ir_hash == semantic_hash(doc.diagram) || throw(ArgumentError(
        "geometry is stale: tensor IR hash changed"))
    scale_f = Float64(scale)
    b = geometry.bounds
    width = (b.xmax - b.xmin) * scale_f
    height = (b.ymax - b.ymin) * scale_f

    io = IOBuffer()
    println(io, "<!-- GENERATED FILE - DO NOT EDIT -->")
    println(io, "<!-- tensor-ir-sha256: $(semantic_hash(doc.diagram)) -->")
    println(io, "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"$(round(width; digits=2))\" height=\"$(round(height; digits=2))\" viewBox=\"0 0 $(round(width; digits=2)) $(round(height; digits=2))\">")
    println(io, "  <defs>")
    println(io, "    <marker id=\"arrow\" markerWidth=\"8\" markerHeight=\"6\" refX=\"7\" refY=\"3\" orient=\"auto\" markerUnits=\"strokeWidth\"><path d=\"M0,0 L8,3 L0,6 z\" fill=\"#111\"/></marker>")
    println(io, "    <marker id=\"arrow-highlight\" markerWidth=\"8\" markerHeight=\"6\" refX=\"7\" refY=\"3\" orient=\"auto\" markerUnits=\"strokeWidth\"><path d=\"M0,0 L8,3 L0,6 z\" fill=\"$(_xml_escape(highlight_color))\"/></marker>")
    println(io, "  </defs>")
    println(io, "  <rect x=\"0\" y=\"0\" width=\"100%\" height=\"100%\" fill=\"white\"/>")

    for e in values(doc.diagram.edges)
        p0, c1, c2, p3 = _edge_curve(doc.diagram, geometry, e.id)
        q0 = _svg_point(geometry, p0; scale=scale_f)
        q1 = _svg_point(geometry, c1; scale=scale_f)
        q2 = _svg_point(geometry, c2; scale=scale_f)
        q3 = _svg_point(geometry, p3; scale=scale_f)
        path = @sprintf("M %.3f %.3f C %.3f %.3f, %.3f %.3f, %.3f %.3f",
                        q0.x, q0.y, q1.x, q1.y, q2.x, q2.y, q3.x, q3.y)
        highlighted = e.id in highlight_edges
        stroke = highlighted ? highlight_color : "#111"
        marker = highlighted ? "arrow-highlight" : "arrow"
        width_value = highlighted ? "3.4" : "1.55"
        println(io, "  <path d=\"$path\" fill=\"none\" stroke=\"$(_xml_escape(stroke))\" stroke-width=\"$width_value\" stroke-linecap=\"round\" marker-end=\"url(#$marker)\"/>")

        if haskey(doc.presentation.edge_labels, e.id)
            mid = Point2(
                0.125 * p0.x + 0.375 * c1.x + 0.375 * c2.x + 0.125 * p3.x,
                0.125 * p0.y + 0.375 * c1.y + 0.375 * c2.y + 0.125 * p3.y,
            )
            qm = _svg_point(geometry, mid; scale=scale_f)
            label = _xml_escape(doc.presentation.edge_labels[e.id])
            println(io, "  <text x=\"$(qm.x)\" y=\"$(qm.y - 7)\" text-anchor=\"middle\" font-family=\"Latin Modern Roman, serif\" font-size=\"$(0.58 * Float64(font_size))\">$label</text>")
        end
    end

    for v in values(doc.diagram.vertices)
        p = _svg_point(geometry, geometry.vertex_centers[v.id]; scale=scale_f)
        label = _xml_escape(_vertex_label(doc, v.id))
        highlighted = v.id in highlight_vertices
        stroke = highlighted ? " stroke=\"$(_xml_escape(highlight_color))\" stroke-width=\"3\"" : ""
        fill = highlighted ? "#fff1ef" : "white"
        println(io, "  <rect x=\"$(p.x - 21)\" y=\"$(p.y - 18)\" width=\"42\" height=\"36\" rx=\"4\" fill=\"$fill\" opacity=\"0.94\"$stroke/>")
        println(io, "  <text x=\"$(p.x)\" y=\"$(p.y + 9)\" text-anchor=\"middle\" font-family=\"Latin Modern Math, Latin Modern Roman, serif\" font-style=\"italic\" font-size=\"$(Float64(font_size))\">$label</text>")
    end

    println(io, "</svg>")
    return String(take!(io))
end

function write_svg(path::AbstractString, doc::DiagramDocument,
                   geometry::DiagramGeometry=layout_diagram(doc.diagram); kwargs...)
    mkpath(dirname(abspath(path)))
    open(path, "w") do io
        write(io, svg_string(doc, geometry; kwargs...))
    end
    return abspath(path)
end
