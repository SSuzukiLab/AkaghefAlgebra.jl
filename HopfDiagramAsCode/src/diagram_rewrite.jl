struct InterfaceBinding
    pattern_end::EdgeEndRef
    host_end::EdgeEndRef
end

Base.:(==)(a::InterfaceBinding, b::InterfaceBinding) =
    a.pattern_end == b.pattern_end && a.host_end == b.host_end

struct DiagramMatch
    vertex_map::Dict{Symbol,Symbol}
    edge_map::Dict{Symbol,Symbol}
    interface_map::Vector{InterfaceBinding}
end

function _interface_ends(diagram::TensorDiagram)
    isempty(diagram.boundaries) && return EdgeEndRef[]
    order = boundary_leg_order(diagram, first(keys(diagram.boundaries)))
    return vcat(order.inputs, order.outputs)
end

function _port_signature(diagram::TensorDiagram, vertex_id::Symbol)
    order = local_leg_order(diagram, vertex_id)
    return vcat([(:input, index, ref) for (index, ref) in enumerate(order.inputs)],
                [(:output, index, ref) for (index, ref) in enumerate(order.outputs)])
end

function _outside_owner(host::TensorDiagram, ref::EdgeEndRef,
                        selected::Set{Symbol})
    owner = owner_of(host, ref)
    owner.kind === VertexOwner && owner.id in selected && throw(ArgumentError(
        "interface endpoint unexpectedly belongs to the selected region"))
    return owner
end

"""Validate one explicit leg-order-preserving occurrence map."""
function validate_match(pattern::TensorDiagram, host::TensorDiagram,
                        match::DiagramMatch)
    assert_valid(pattern)
    assert_valid(host)
    Set(keys(match.vertex_map)) == Set(keys(pattern.vertices)) ||
        return (false, :vertex_map_domain)
    Set(keys(match.edge_map)) == Set(keys(pattern.edges)) ||
        return (false, :edge_map_domain)
    length(unique(values(match.vertex_map))) == length(match.vertex_map) ||
        return (false, :vertex_map_not_injective)
    length(unique(values(match.edge_map))) == length(match.edge_map) ||
        return (false, :edge_map_not_injective)
    all(haskey(host.vertices, value) for value in values(match.vertex_map)) ||
        return (false, :unknown_host_vertex)
    all(haskey(host.edges, value) for value in values(match.edge_map)) ||
        return (false, :unknown_host_edge)

    selected = Set(values(match.vertex_map))
    for (pattern_id, host_id) in match.vertex_map
        pattern.vertices[pattern_id].operator == host.vertices[host_id].operator ||
            return (false, :operator_mismatch)
        pattern_ports = _port_signature(pattern, pattern_id)
        host_ports = _port_signature(host, host_id)
        length(pattern_ports) == length(host_ports) || return (false, :port_count_mismatch)
        for ((pattern_kind, pattern_index, pattern_ref),
             (host_kind, host_index, host_ref)) in zip(pattern_ports, host_ports)
            (pattern_kind, pattern_index) == (host_kind, host_index) ||
                return (false, :port_order_mismatch)
            get(match.edge_map, pattern_ref.edge, nothing) == host_ref.edge ||
                return (false, :port_edge_mismatch)
        end
    end

    pattern_boundary = isempty(pattern.boundaries) ? nothing :
        boundary_owner(first(keys(pattern.boundaries)))
    for (pattern_edge_id, host_edge_id) in match.edge_map
        pattern_edge = pattern.edges[pattern_edge_id]
        host_edge = host.edges[host_edge_id]
        pattern_edge.object == host_edge.object || return (false, :object_mismatch)
        for (pattern_owner, host_owner) in
            ((pattern_edge.from, host_edge.from), (pattern_edge.to, host_edge.to))
            if pattern_owner.kind === VertexOwner
                get(match.vertex_map, pattern_owner.id, nothing) == host_owner.id &&
                    host_owner.kind === VertexOwner || return (false, :edge_endpoint_mismatch)
            else
                pattern_boundary === nothing && return (false, :unexpected_pattern_boundary)
                host_owner.kind === VertexOwner && host_owner.id in selected &&
                    return (false, :interface_enters_selected_region)
            end
        end
    end

    expected_interface = InterfaceBinding[]
    for pattern_ref in _interface_ends(pattern)
        host_edge_id = get(match.edge_map, pattern_ref.edge, nothing)
        host_edge_id === nothing && return (false, :interface_edge_missing)
        host_ref = EdgeEndRef(host_edge_id, pattern_ref.side)
        try
            _outside_owner(host, host_ref, selected)
        catch
            return (false, :interface_endpoint_selected)
        end
        push!(expected_interface, InterfaceBinding(pattern_ref, host_ref))
    end
    expected_interface == match.interface_map || return (false, :interface_map_mismatch)
    return (true, :matched)
end

function _for_candidate_vertex_map(pattern::TensorDiagram,
                                   host::TensorDiagram, callback)
    pattern_ids = collect(keys(pattern.vertices))
    candidates = Dict(id => [v.id for v in values(host.vertices)
                             if v.operator == pattern.vertices[id].operator]
                      for id in pattern_ids)
    any(isempty(candidates[id]) for id in pattern_ids) && return nothing
    pattern_signatures = Dict(id => _port_signature(pattern, id) for id in pattern_ids)
    host_signatures = Dict{Symbol,Any}()
    host_signature(id) = get!(() -> _port_signature(host, id), host_signatures, id)
    # Where each pattern edge end sits: owning vertex and port position.
    pattern_port_position = Dict{EdgeEndRef,Tuple{Symbol,Int}}()
    for id in pattern_ids, (position, (_, _, ref)) in enumerate(pattern_signatures[id])
        pattern_port_position[ref] = (id, position)
    end
    _opposite(side) = side === FromEnd ? ToEnd : FromEnd

    # Search order: each pattern component is traversed from one root, so
    # every later vertex has an already mapped neighbor.
    order = Symbol[]
    seen = Set{Symbol}()
    for root in pattern_ids
        root in seen && continue
        push!(seen, root)
        queue = [root]
        while !isempty(queue)
            id = popfirst!(queue)
            push!(order, id)
            for (_, _, ref) in pattern_signatures[id]
                e = pattern.edges[ref.edge]
                other = ref.side === FromEnd ? e.to : e.from
                other.kind === VertexOwner && !(other.id in seen) || continue
                push!(seen, other.id)
                push!(queue, other.id)
            end
        end
    end

    # A vertex with a mapped neighbor has at most one possible image: the
    # host vertex across the corresponding port of the neighbor's image.
    # Every leg-order-preserving occurrence satisfies this, so the
    # restriction removes only maps that `validate_match` would reject.
    function forced_candidates(pattern_id, mapping)
        for (_, _, ref) in pattern_signatures[pattern_id]
            e = pattern.edges[ref.edge]
            other = ref.side === FromEnd ? e.to : e.from
            other.kind === VertexOwner && other.id != pattern_id &&
                haskey(mapping, other.id) || continue
            neighbor, position = pattern_port_position[EdgeEndRef(ref.edge, _opposite(ref.side))]
            host_ports = host_signature(mapping[neighbor])
            position <= length(host_ports) || return Symbol[]
            host_ref = host_ports[position][3]
            host_edge = host.edges[host_ref.edge]
            host_other = host_ref.side === FromEnd ? host_edge.to : host_edge.from
            host_other.kind === VertexOwner || return Symbol[]
            return host_other.id in candidates[pattern_id] ? [host_other.id] : Symbol[]
        end
        return candidates[pattern_id]
    end

    function locally_consistent(pattern_id, host_id, mapping)
        pattern_ports = pattern_signatures[pattern_id]
        host_ports = host_signature(host_id)
        length(pattern_ports) == length(host_ports) || return false
        for ((pattern_kind, pattern_index, pattern_ref),
             (host_kind, host_index, host_ref)) in zip(pattern_ports, host_ports)
            (pattern_kind, pattern_index) == (host_kind, host_index) || return false
            pattern_ref.side == host_ref.side || return false
            pattern_edge = pattern.edges[pattern_ref.edge]
            host_edge = host.edges[host_ref.edge]
            pattern_edge.object == host_edge.object || return false
            pattern_other = pattern_ref.side === FromEnd ? pattern_edge.to : pattern_edge.from
            host_other = host_ref.side === FromEnd ? host_edge.to : host_edge.from
            if pattern_other.kind === BoundaryOwner
                continue
            else
                host_other.kind === VertexOwner || return false
                if haskey(mapping, pattern_other.id)
                    mapping[pattern_other.id] == host_other.id || return false
                else
                    pattern.vertices[pattern_other.id].operator ==
                        host.vertices[host_other.id].operator || return false
                end
            end
        end
        return true
    end
    leaves = Dict{Symbol,Symbol}[]
    function visit(index, mapping, used)
        if index > length(order)
            push!(leaves, copy(mapping))
            return
        end
        pattern_id = order[index]
        for host_id in forced_candidates(pattern_id, mapping)
            host_id in used && continue
            mapping[pattern_id] = host_id
            push!(used, host_id)
            locally_consistent(pattern_id, host_id, mapping) &&
                visit(index + 1, mapping, used)
            delete!(used, host_id)
            delete!(mapping, pattern_id)
        end
    end
    visit(1, Dict{Symbol,Symbol}(), Set{Symbol}())

    # Report maps in the order of the former search: lexicographic in the
    # candidate positions, taken over `pattern_ids`. Callers that keep the
    # first occurrence therefore choose the same one as before.
    rank = Dict(id => Dict(h => i for (i, h) in enumerate(candidates[id]))
                for id in pattern_ids)
    sort!(leaves; by=mapping -> [rank[id][mapping[id]] for id in pattern_ids])
    for mapping in leaves
        callback(mapping) || break
    end
    return nothing
end

function _derive_edge_map(pattern::TensorDiagram, host::TensorDiagram,
                          vertex_map::Dict{Symbol,Symbol})
    edge_map = Dict{Symbol,Symbol}()
    for pattern_id in keys(pattern.vertices)
        host_id = vertex_map[pattern_id]
        pattern_ports = _port_signature(pattern, pattern_id)
        host_ports = _port_signature(host, host_id)
        for ((_, _, pattern_ref), (_, _, host_ref)) in zip(pattern_ports, host_ports)
            if haskey(edge_map, pattern_ref.edge) && edge_map[pattern_ref.edge] != host_ref.edge
                return nothing
            end
            edge_map[pattern_ref.edge] = host_ref.edge
        end
    end
    return edge_map
end

"""Find explicit occurrences; equality ignores ribbon rotations but preserves tensor-leg order."""
function find_matches(pattern::TensorDiagram, host::TensorDiagram; limit::Int=typemax(Int))
    results = DiagramMatch[]
    selected_pattern_wires = [e.id for e in values(pattern.edges)
        if e.from.kind === BoundaryOwner && e.to.kind === BoundaryOwner]
    function inspect_vertex_map(vertex_map)
        partial = _derive_edge_map(pattern, host, vertex_map)
        partial === nothing && return true
        length(unique(values(partial))) == length(partial) || return true
        selected = Set(values(vertex_map))
        available = [e.id for e in values(host.edges)
            if !(e.id in values(partial)) &&
               !(e.from.kind === VertexOwner && e.from.id in selected) &&
               !(e.to.kind === VertexOwner && e.to.id in selected)]
        function assign_wires(index, edge_map, used)
            length(results) >= limit && return
            if index > length(selected_pattern_wires)
                length(edge_map) == length(pattern.edges) || return
                interface = InterfaceBinding[]
                for ref in _interface_ends(pattern)
                push!(interface, InterfaceBinding(ref,
                        EdgeEndRef(edge_map[ref.edge], ref.side)))
                end
                match = DiagramMatch(copy(vertex_map), copy(edge_map), interface)
                ok, _ = validate_match(pattern, host, match)
                ok && push!(results, match)
                return
            end
            pattern_edge = selected_pattern_wires[index]
            for host_edge in available
                host_edge in used && continue
                host.edges[host_edge].object == pattern.edges[pattern_edge].object || continue
                edge_map[pattern_edge] = host_edge
                push!(used, host_edge)
                assign_wires(index + 1, edge_map, used)
                delete!(used, host_edge)
                delete!(edge_map, pattern_edge)
            end
        end
        assign_wires(1, copy(partial), Set(values(partial)))
        return length(results) < limit
    end
    _for_candidate_vertex_map(pattern, host, inspect_vertex_map)
    return results
end

"""
Whole-diagram isomorphism that preserves the ordered external interface.

A match of `left` into `right` counts only if the k-th input (output) boundary
edge of `left` maps to the k-th input (output) boundary edge of `right`.
Without this check a match could permute external legs, so that for example
`M` and `M∘τ` would be judged equal.
"""
function diagram_isomorphic(left::TensorDiagram, right::TensorDiagram)
    diagram_arity(left) == diagram_arity(right) || return false
    length(left.vertices) == length(right.vertices) || return false
    length(left.edges) == length(right.edges) || return false
    length(left.boundaries) == length(right.boundaries) || return false
    left_inputs, left_outputs = diagram_boundary_edges(left)
    right_inputs, right_outputs = diagram_boundary_edges(right)
    length(left_inputs) == length(right_inputs) || return false
    length(left_outputs) == length(right_outputs) || return false
    for match in find_matches(left, right)
        all(get(match.edge_map, left_inputs[k], nothing) == right_inputs[k]
            for k in eachindex(left_inputs)) || continue
        all(get(match.edge_map, left_outputs[k], nothing) == right_outputs[k]
            for k in eachindex(left_outputs)) || continue
        return true
    end
    return false
end

function _edge_port(diagram::TensorDiagram, owner::OwnerRef, edge_id::Symbol)
    owner.kind === BoundaryOwner && begin
        inputs, outputs = diagram_boundary_edges(diagram)
        input_index = findfirst(==(edge_id), inputs)
        input_index !== nothing && return "I$(input_index)"
        output_index = findfirst(==(edge_id), outputs)
        output_index !== nothing && return "O$(output_index)"
        return "B"
    end
    order = local_leg_order(diagram, owner.id)
    index = findfirst(ref -> ref.edge == edge_id, order.inputs)
    index !== nothing && return "i$(index)"
    index = findfirst(ref -> ref.edge == edge_id, order.outputs)
    index !== nothing && return "o$(index)"
    throw(KeyError(edge_id))
end

"""A relabeling-invariant structural digest used for certificate tamper checks."""
function diagram_equivalence_hash(diagram::TensorDiagram)
    assert_valid(diagram)
    # The port labels and leg orders do not change between refinement rounds;
    # compute them once. The labels equal those of `_edge_port`.
    boundary_inputs, boundary_outputs = diagram_boundary_edges(diagram)
    boundary_label = Dict{Symbol,String}()
    # Filled from the back so that the first position wins and inputs take
    # precedence over outputs, as in `_edge_port`.
    for (index, id) in Iterators.reverse(collect(enumerate(boundary_outputs)))
        boundary_label[id] = "O$(index)"
    end
    for (index, id) in Iterators.reverse(collect(enumerate(boundary_inputs)))
        boundary_label[id] = "I$(index)"
    end
    signatures = Dict(v.id => _port_signature(diagram, v.id) for v in values(diagram.vertices))
    vertex_label = Dict{Tuple{Symbol,Symbol},String}()
    for (id, signature) in signatures
        for (kind, index, ref) in signature
            key = (id, ref.edge)
            if kind === :input
                haskey(vertex_label, key) && startswith(vertex_label[key], "i") && continue
                vertex_label[key] = "i$(index)"
            else
                haskey(vertex_label, key) || (vertex_label[key] = "o$(index)")
            end
        end
    end
    port(owner, edge_id) = owner.kind === BoundaryOwner ?
        get(boundary_label, edge_id, "B") :
        (haskey(vertex_label, (owner.id, edge_id)) ? vertex_label[(owner.id, edge_id)] :
            throw(KeyError(edge_id)))

    colors = Dict(v.id => String(v.operator) for v in values(diagram.vertices))
    for _ in 1:(length(diagram.vertices) + 2)
        next = Dict{Symbol,String}()
        for v in values(diagram.vertices)
            descriptors = String[]
            for (_, _, ref) in signatures[v.id]
                e = diagram.edges[ref.edge]
                other = ref.side === FromEnd ? e.to : e.from
                label = other.kind === BoundaryOwner ?
                    port(other, e.id) :
                    string(colors[other.id], ":", port(other, e.id))
                push!(descriptors, string(ref.side, "->", label))
            end
            next[v.id] = bytes2hex(sha256(string(v.operator, "|", join(descriptors, ";"))))
        end
        next == colors && break
        colors = next
    end
    edge_records = String[]
    for e in values(diagram.edges)
        function endpoint(owner, side)
            if owner.kind === BoundaryOwner
                # A through-wire has two distinct boundary ports. Preserve the
                # historical identity-wire digest while recording its actual
                # output position (the old code used its input at both ends).
                if side === ToEnd && e.from.kind === BoundaryOwner
                    return "I$(findfirst(==(e.id), boundary_outputs))"
                end
                return port(owner, e.id)
            end
            return string(colors[owner.id], ":", port(owner, e.id))
        end
        push!(edge_records, String(e.object) * ":" * endpoint(e.from, FromEnd) * "->" * endpoint(e.to, ToEnd))
    end
    payload = join((string(diagram_arity(diagram)),
                    join(sort!(collect(values(colors))), "|"),
                    join(sort!(edge_records), "|")), "\n")
    return bytes2hex(sha256(payload))
end

function _owner_cycle(diagram::TensorDiagram, owner::OwnerRef)
    owner.kind === VertexOwner ? diagram.vertices[owner.id].cyclic_incidence :
        diagram.boundaries[owner.id].cyclic_incidence
end

function _replace_cycle_ref!(diagram::TensorDiagram, owner::OwnerRef,
                             old_ref::EdgeEndRef, new_ref::EdgeEndRef)
    cycle = _owner_cycle(diagram, owner)
    index = findfirst(==(old_ref), cycle)
    index === nothing && throw(ArgumentError("outside interface end is absent from its owner cycle"))
    cycle[index] = new_ref
    if owner.kind === VertexOwner
        v = diagram.vertices[owner.id]
        spec = operator_spec(diagram.registry, v.operator)
        if spec.leg_order_policy === :explicit_ports
            old_value = edge_end_string(old_ref)
            new_value = edge_end_string(new_ref)
            for key in (_INPUT_PORT_ORDER_KEY, _OUTPUT_PORT_ORDER_KEY)
                haskey(v.metadata, key) || continue
                v.metadata[key] = [string(value) == old_value ? new_value : value
                                   for value in v.metadata[key]]
            end
        end
    end
end

"""Replace a checked occurrence and reconnect the ordered boundary interface."""
function rewrite_diagram(host::TensorDiagram, pattern::TensorDiagram,
                         replacement::TensorDiagram, match::DiagramMatch)
    ok, reason = validate_match(pattern, host, match)
    ok || throw(ArgumentError("invalid rewrite match: $(reason)"))
    diagram_arity(pattern) == diagram_arity(replacement) || throw(ArgumentError(
        "rewrite sides have different boundary arity"))
    diagram_boundary_objects(pattern) == diagram_boundary_objects(replacement) ||
        throw(ArgumentError("rewrite sides have different ordered boundary objects"))
    result = clone_diagram(host)
    selected = Set(values(match.vertex_map))
    interface = match.interface_map
    outside = [(owner_of(result, binding.host_end), binding.host_end)
               for binding in interface]

    for edge_id in unique(collect(values(match.edge_map)))
        delete!(result.edges, edge_id)
    end
    for vertex_id in selected
        delete!(result.vertices, vertex_id)
    end

    # Fresh names must avoid every host name, including the deleted interface
    # edges: the reconnection below looks up the old interface ends by name, so
    # reusing one would capture it and permute the ordered boundary.
    used_vertices = Set(keys(host.vertices))
    used_edges = Set(keys(host.edges))
    serial = 1
    prefix = "rw$(serial)_"
    while any(startswith(String(id), prefix) for id in union(used_vertices, used_edges))
        serial += 1
        prefix = "rw$(serial)_"
    end
    vertex_map = Dict{Symbol,Symbol}()
    for v in values(replacement.vertices)
        new_id = _fresh_symbol(used_vertices, prefix * String(v.id))
        vertex_map[v.id] = new_id
        add_vertex!(result, new_id, v.operator; metadata=deepcopy(v.metadata))
    end

    replacement_interface = _interface_ends(replacement)
    length(replacement_interface) == length(interface) || throw(ArgumentError(
        "replacement interface length differs from pattern"))
    outside_by_replacement = Dict(replacement_interface[index] => outside[index][1]
        for index in eachindex(replacement_interface))
    edge_map = Dict{Symbol,Symbol}()
    for e in values(replacement.edges)
        new_id = _fresh_symbol(used_edges, prefix * String(e.id))
        edge_map[e.id] = new_id
        map_owner(owner, side) = owner.kind === VertexOwner ?
            vertex_owner(vertex_map[owner.id]) :
            outside_by_replacement[EdgeEndRef(e.id, side)]
        add_edge!(result, new_id, map_owner(e.from, FromEnd), map_owner(e.to, ToEnd);
            object=e.object, metadata=deepcopy(e.metadata))
    end

    for v in values(replacement.vertices)
        mapped_cycle = [EdgeEndRef(edge_map[ref.edge], ref.side)
                        for ref in v.cyclic_incidence]
        set_cyclic_incidence!(result, vertex_map[v.id], mapped_cycle)
        spec = operator_spec(replacement.registry, v.operator)
        if spec.leg_order_policy === :explicit_ports
            order = local_leg_order(replacement, v.id)
            set_port_order!(result, vertex_map[v.id];
                inputs=[EdgeEndRef(edge_map[r.edge], r.side) for r in order.inputs],
                outputs=[EdgeEndRef(edge_map[r.edge], r.side) for r in order.outputs])
        end
    end

    for index in eachindex(interface)
        old_owner, old_ref = outside[index]
        replacement_ref = replacement_interface[index]
        new_ref = EdgeEndRef(edge_map[replacement_ref.edge], replacement_ref.side)
        _replace_cycle_ref!(result, old_owner, old_ref, new_ref)
    end
    result.id = Symbol(host.id, "_rw")
    assert_valid(result)
    return result
end
