function _owner_from_string(value::AbstractString)
    pieces = split(String(value), ':'; limit=2)
    length(pieces) == 2 || throw(ArgumentError("owner id must have form vertex:<id> or boundary:<id>"))
    kind = pieces[1] == "vertex" ? VertexOwner :
           pieces[1] == "boundary" ? BoundaryOwner :
           throw(ArgumentError("unknown owner kind $(pieces[1])"))
    return OwnerRef(kind, Symbol(pieces[2]))
end

function _toml_document_dict(doc::DiagramDocument)
    diagram = doc.diagram
    operators = Any[]
    for spec in values(diagram.registry.specs)
        push!(operators, Dict(
            "name" => String(spec.name),
            "nin" => spec.nin,
            "nout" => spec.nout,
            "input_objects" => String.(spec.input_objects),
            "output_objects" => String.(spec.output_objects),
            "latex_label" => spec.latex_label,
            "unicode_label" => spec.unicode_label,
            "component_symbol" => spec.component_symbol,
            "leg_order_policy" => String(spec.leg_order_policy),
            "metadata" => _canonical_metadata(spec.metadata),
        ))
    end

    vertices = Any[]
    for v in values(diagram.vertices)
        push!(vertices, Dict(
            "id" => String(v.id),
            "operator" => String(v.operator),
            "cyclic_incidence" => edge_end_string.(v.cyclic_incidence),
            "metadata" => _canonical_metadata(v.metadata),
        ))
    end

    boundaries = Any[]
    for b in values(diagram.boundaries)
        push!(boundaries, Dict(
            "id" => String(b.id),
            "cyclic_incidence" => edge_end_string.(b.cyclic_incidence),
            "metadata" => _canonical_metadata(b.metadata),
        ))
    end

    edges = Any[]
    for e in values(diagram.edges)
        push!(edges, Dict(
            "id" => String(e.id),
            "from" => owner_string(e.from),
            "to" => owner_string(e.to),
            "object" => String(e.object),
            "metadata" => _canonical_metadata(e.metadata),
        ))
    end

    return Dict(
        "format" => Dict(
            "schema" => "hopf-diagram-as-code/document/1",
            "package_version" => string(PACKAGE_VERSION),
        ),
        "diagram" => Dict(
            "id" => String(diagram.id),
            "cycle_orientation" => String(CYCLE_ORIENTATION),
            "tensor_ir_sha256" => semantic_hash(diagram),
            "metadata" => _canonical_metadata(diagram.metadata),
        ),
        "operator" => operators,
        "vertex" => vertices,
        "boundary" => boundaries,
        "edge" => edges,
        "presentation" => Dict(
            "edge_labels" => Dict(String(k) => v for (k, v) in doc.presentation.edge_labels),
            "vertex_label_overrides" => Dict(String(k) => v for (k, v) in doc.presentation.vertex_label_overrides),
            "metadata" => _canonical_metadata(doc.presentation.metadata),
        ),
    )
end

function save_toml(path::AbstractString, doc::DiagramDocument)
    assert_valid(doc)
    mkpath(dirname(abspath(path)))
    open(path, "w") do io
        println(io, "# GENERATED FROM DIAGRAM-AS-CODE SOURCE; EDIT ONLY IF THIS TOML IS THE CHOSEN AUTHORITATIVE SOURCE.")
        TOML.print(io, _toml_document_dict(doc); sorted=true)
        println(io)
    end
    return abspath(path)
end

function load_toml(path::AbstractString)
    raw = TOML.parsefile(path)
    raw["format"]["schema"] == "hopf-diagram-as-code/document/1" ||
        throw(ArgumentError("unsupported diagram TOML schema"))
    Symbol(raw["diagram"]["cycle_orientation"]) === CYCLE_ORIENTATION ||
        throw(ArgumentError("unsupported cyclic-incidence orientation"))

    registry = OperatorRegistry()
    for entry in get(raw, "operator", Any[])
        register!(registry, OperatorSpec(
            Symbol(entry["name"]),
            Int(entry["nin"]),
            Int(entry["nout"]);
            input_objects=Symbol.(get(entry, "input_objects", fill("U", Int(entry["nin"])))),
            output_objects=Symbol.(get(entry, "output_objects", fill("U", Int(entry["nout"])))),
            latex_label=entry["latex_label"],
            unicode_label=entry["unicode_label"],
            component_symbol=entry["component_symbol"],
            leg_order_policy=Symbol(entry["leg_order_policy"]),
            metadata=get(entry, "metadata", Dict{String,Any}()),
        ))
    end

    dmeta = get(raw["diagram"], "metadata", Dict{String,Any}())
    diagram = new_diagram(
        Symbol(raw["diagram"]["id"]);
        registry=registry,
        outer_boundary=false,
        metadata=dmeta,
    )

    for entry in get(raw, "boundary", Any[])
        add_boundary!(diagram, Symbol(entry["id"]); metadata=get(entry, "metadata", Dict{String,Any}()))
    end
    for entry in get(raw, "vertex", Any[])
        add_vertex!(diagram, Symbol(entry["id"]), Symbol(entry["operator"]);
                    metadata=get(entry, "metadata", Dict{String,Any}()))
    end
    for entry in get(raw, "edge", Any[])
        add_edge!(
            diagram,
            Symbol(entry["id"]),
            _owner_from_string(entry["from"]),
            _owner_from_string(entry["to"]);
            object=Symbol(get(entry, "object", "U")),
            metadata=get(entry, "metadata", Dict{String,Any}()),
        )
    end
    for entry in get(raw, "vertex", Any[])
        set_cyclic_incidence!(
            diagram,
            Symbol(entry["id"]),
            parse_edge_end.(entry["cyclic_incidence"]),
        )
    end
    for entry in get(raw, "boundary", Any[])
        set_boundary_cycle!(
            diagram,
            Symbol(entry["id"]),
            parse_edge_end.(entry["cyclic_incidence"]),
        )
    end

    presentation_raw = get(raw, "presentation", Dict{String,Any}())
    presentation = DiagramPresentation(
        edge_labels=OrderedDict(
            Symbol(k) => String(v) for (k, v) in pairs(get(presentation_raw, "edge_labels", Dict()))),
        vertex_label_overrides=OrderedDict(
            Symbol(k) => String(v) for (k, v) in pairs(get(presentation_raw, "vertex_label_overrides", Dict()))),
        metadata=get(presentation_raw, "metadata", Dict{String,Any}()),
    )
    doc = document(diagram; presentation=presentation)
    assert_valid(doc)

    expected_hash = get(raw["diagram"], "tensor_ir_sha256", "")
    if !isempty(expected_hash) && expected_hash != semantic_hash(diagram)
        throw(ArgumentError("stored tensor IR hash does not match loaded semantic data"))
    end
    return doc
end
