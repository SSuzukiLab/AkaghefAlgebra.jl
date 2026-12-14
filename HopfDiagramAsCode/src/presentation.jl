mutable struct DiagramPresentation
    edge_labels::OrderedDict{Symbol,String}
    vertex_label_overrides::OrderedDict{Symbol,String}
    metadata::Dict{String,Any}
end

function DiagramPresentation(; edge_labels=OrderedDict{Symbol,String}(),
                             vertex_label_overrides=OrderedDict{Symbol,String}(),
                             metadata=Dict{String,Any}())
    return DiagramPresentation(
        OrderedDict{Symbol,String}(Symbol(k) => String(v) for (k, v) in pairs(edge_labels)),
        OrderedDict{Symbol,String}(Symbol(k) => String(v) for (k, v) in pairs(vertex_label_overrides)),
        Dict{String,Any}(string(k) => v for (k, v) in pairs(metadata)),
    )
end

struct DiagramDocument
    diagram::TensorDiagram
    presentation::DiagramPresentation
end

document(diagram::TensorDiagram; presentation::DiagramPresentation=DiagramPresentation()) =
    DiagramDocument(diagram, presentation)

function annotate_edge!(doc::DiagramDocument, edge_id::Symbol, label::AbstractString)
    haskey(doc.diagram.edges, edge_id) || throw(KeyError(edge_id))
    doc.presentation.edge_labels[edge_id] = String(label)
    return doc
end

function override_vertex_label!(doc::DiagramDocument, vertex_id::Symbol,
                                label::AbstractString)
    haskey(doc.diagram.vertices, vertex_id) || throw(KeyError(vertex_id))
    doc.presentation.vertex_label_overrides[vertex_id] = String(label)
    return doc
end

_sorted_label_dict(d) =
    OrderedDict(String(k) => v for (k, v) in sort!(collect(pairs(d)); by=pair -> String(first(pair))))

function presentation_dict(p::DiagramPresentation)
    # Sorted by key, matching `_canonical_metadata`. These are mappings, not
    # sequences, so the hash must not depend on insertion order: `save_toml`
    # writes sorted tables and `load_toml` rebuilds them from an unordered
    # `Dict`, which would otherwise change `document_hash` across a round trip
    # while nothing semantic moved.
    return OrderedDict(
        "edge_labels" => _sorted_label_dict(p.edge_labels),
        "vertex_label_overrides" => _sorted_label_dict(p.vertex_label_overrides),
        "metadata" => _canonical_metadata(p.metadata),
    )
end

function document_hash(doc::DiagramDocument)
    payload = OrderedDict(
        "diagram" => semantic_dict(doc.diagram),
        "presentation" => presentation_dict(doc.presentation),
    )
    return bytes2hex(sha256(JSON3.write(payload)))
end


function validate_document(doc::DiagramDocument)
    diagnostics = validate_diagram(doc.diagram)
    for edge_id in keys(doc.presentation.edge_labels)
        haskey(doc.diagram.edges, edge_id) || push!(diagnostics, Diagnostic(
            :presentation_unknown_edge, :error,
            "presentation label references an unknown edge",
            location=String(edge_id),
        ))
    end
    for vertex_id in keys(doc.presentation.vertex_label_overrides)
        haskey(doc.diagram.vertices, vertex_id) || push!(diagnostics, Diagnostic(
            :presentation_unknown_vertex, :error,
            "presentation label references an unknown vertex",
            location=String(vertex_id),
        ))
    end
    return diagnostics
end

function assert_valid(doc::DiagramDocument)
    diagnostics = validate_document(doc)
    throw_if_errors(diagnostics)
    return doc
end
