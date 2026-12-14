const _FORBIDDEN_LAYOUT_METADATA_KEYS = Set([
    "x", "y", "xy", "position", "positions", "coordinate", "coordinates",
    "angle", "angles", "pin", "pins", "waypoint", "waypoints", "via",
    "control_point", "control_points", "rank", "lane",
])

function _check_metadata_for_layout!(diagnostics::Vector{Diagnostic},
                                     metadata::AbstractDict,
                                     location::String)
    for (key, value) in pairs(metadata)
        normalized = lowercase(String(key))
        child_location = string(location, ".", key)
        if normalized in _FORBIDDEN_LAYOUT_METADATA_KEYS
            push!(diagnostics, Diagnostic(
                :layout_data_in_tensor_ir,
                :error,
                "tensor IR metadata contains geometry/layout key $(key)",
                location=child_location,
            ))
        end
        if value isa AbstractDict
            _check_metadata_for_layout!(diagnostics, value, child_location)
        elseif value isa AbstractVector
            for (index, item) in enumerate(value)
                item isa AbstractDict || continue
                _check_metadata_for_layout!(
                    diagnostics, item, string(child_location, "[", index, "]"))
            end
        end
    end
end

function validate_diagram(diagram::TensorDiagram;
                          require_leg_order::Bool=true,
                          require_single_outer_boundary::Bool=true)
    diagnostics = Diagnostic[]

    owner_ids = vcat(collect(keys(diagram.vertices)), collect(keys(diagram.boundaries)))
    if length(owner_ids) != length(unique(owner_ids))
        push!(diagnostics, Diagnostic(
            :duplicate_owner_id, :error,
            "vertex and boundary identifiers must share one collision-free namespace",
        ))
    end

    if require_single_outer_boundary && length(diagram.boundaries) > 1
        push!(diagnostics, Diagnostic(
            :multiple_boundaries_not_supported, :error,
            "v0.1 renderer supports at most one outer boundary",
        ))
    end

    for e in values(diagram.edges)
        _owner_exists(diagram, e.from) || push!(diagnostics, Diagnostic(
            :unknown_edge_source, :error, "edge source owner does not exist",
            location=String(e.id), context=Dict("owner" => owner_string(e.from)),
        ))
        _owner_exists(diagram, e.to) || push!(diagnostics, Diagnostic(
            :unknown_edge_target, :error, "edge target owner does not exist",
            location=String(e.id), context=Dict("owner" => owner_string(e.to)),
        ))
        _check_metadata_for_layout!(diagnostics, e.metadata, "edge:$(e.id)")
    end

    declared = Dict{EdgeEndRef,String}()
    function register_cycle!(owner::OwnerRef, cycle::Vector{EdgeEndRef})
        if length(cycle) != length(unique(cycle))
            push!(diagnostics, Diagnostic(
                :duplicate_edge_end_in_cycle, :error,
                "an owner cyclic incidence contains the same edge end more than once",
                location=owner_string(owner),
            ))
        end
        expected = Set(incident_ends(diagram, owner))
        actual = Set(cycle)
        if actual != expected
            push!(diagnostics, Diagnostic(
                :cyclic_incidence_mismatch, :error,
                "cyclic incidence must list exactly the edge ends incident to the owner",
                location=owner_string(owner),
                context=Dict(
                    "expected" => sort(edge_end_string.(collect(expected))),
                    "actual" => edge_end_string.(cycle),
                ),
            ))
        end
        for ref in cycle
            if haskey(declared, ref)
                push!(diagnostics, Diagnostic(
                    :edge_end_declared_twice, :error,
                    "edge end occurs in more than one owner cycle",
                    location=edge_end_string(ref),
                    context=Dict("first" => declared[ref], "second" => owner_string(owner)),
                ))
            else
                declared[ref] = owner_string(owner)
            end
            if haskey(diagram.edges, ref.edge)
                actual_owner = owner_of(diagram, ref)
                actual_owner == owner || push!(diagnostics, Diagnostic(
                    :edge_end_wrong_owner, :error,
                    "edge end is listed at an owner inconsistent with edge direction",
                    location=edge_end_string(ref),
                    context=Dict(
                        "listed" => owner_string(owner),
                        "actual" => owner_string(actual_owner),
                    ),
                ))
            else
                push!(diagnostics, Diagnostic(
                    :unknown_edge_end, :error,
                    "cyclic incidence references an unknown edge",
                    location=edge_end_string(ref),
                ))
            end
        end
    end

    for v in values(diagram.vertices)
        register_cycle!(vertex_owner(v.id), v.cyclic_incidence)
        _check_metadata_for_layout!(diagnostics, v.metadata, "vertex:$(v.id)")

        if !has_operator(diagram.registry, v.operator)
            push!(diagnostics, Diagnostic(
                :unknown_operator, :error,
                "vertex operator is not registered",
                location=String(v.id), context=Dict("operator" => String(v.operator)),
            ))
            continue
        end

        spec = operator_spec(diagram.registry, v.operator)
        known_refs = [ref for ref in v.cyclic_incidence if haskey(diagram.edges, ref.edge)]
        incoming = count(ref -> owner_of(diagram, ref) == vertex_owner(v.id) &&
                                ref.side === ToEnd, known_refs)
        outgoing = count(ref -> owner_of(diagram, ref) == vertex_owner(v.id) &&
                                ref.side === FromEnd, known_refs)
        has_unknown_ref = length(known_refs) != length(v.cyclic_incidence)
        if has_unknown_ref || incoming != spec.nin || outgoing != spec.nout
            push!(diagnostics, Diagnostic(
                :operator_degree_mismatch, :error,
                "edge directions around the vertex do not match the operator arity",
                location=String(v.id),
                context=Dict(
                    "operator" => String(v.operator),
                    "expected" => [spec.nin, spec.nout],
                    "actual" => [incoming, outgoing],
                ),
            ))
        elseif require_leg_order
            try
                order = local_leg_order(diagram, v.id)
                actual_inputs = [edge(diagram, ref.edge).object for ref in order.inputs]
                actual_outputs = [edge(diagram, ref.edge).object for ref in order.outputs]
                if actual_inputs != spec.input_objects || actual_outputs != spec.output_objects
                    push!(diagnostics, Diagnostic(
                        :operator_object_mismatch, :error,
                        "wire objects do not match the ordered operator signature",
                        location=String(v.id),
                        context=Dict(
                            "operator" => String(v.operator),
                            "expected_inputs" => String.(spec.input_objects),
                            "actual_inputs" => String.(actual_inputs),
                            "expected_outputs" => String.(spec.output_objects),
                            "actual_outputs" => String.(actual_outputs),
                        ),
                    ))
                end
            catch err
                if err isa AmbiguousLegOrderError
                    push!(diagnostics, Diagnostic(
                        :ambiguous_leg_order, :error,
                        sprint(showerror, err), location=String(v.id),
                    ))
                else
                    rethrow()
                end
            end
        end
    end

    for b in values(diagram.boundaries)
        register_cycle!(boundary_owner(b.id), b.cyclic_incidence)
        _check_metadata_for_layout!(diagnostics, b.metadata, "boundary:$(b.id)")
        if !isempty(b.cyclic_incidence)
            first_ref = first(b.cyclic_incidence)
            if haskey(diagram.edges, first_ref.edge)
                owner_of(diagram, first_ref) == boundary_owner(b.id) ||
                    push!(diagnostics, Diagnostic(
                        :invalid_boundary_anchor, :error,
                        "the first boundary edge end must be incident to that boundary",
                        location=String(b.id),
                    ))
            end
        end
    end

    for e in values(diagram.edges), ref in (from_end(e.id), to_end(e.id))
        haskey(declared, ref) || push!(diagnostics, Diagnostic(
            :undeclared_edge_end, :error,
            "each edge end must occur in exactly one cyclic incidence",
            location=edge_end_string(ref),
        ))
    end

    _check_metadata_for_layout!(diagnostics, diagram.metadata, "diagram:$(diagram.id)")
    return diagnostics
end

function assert_valid(diagram::TensorDiagram; kwargs...)
    diagnostics = validate_diagram(diagram; kwargs...)
    throw_if_errors(diagnostics)
    return diagram
end
