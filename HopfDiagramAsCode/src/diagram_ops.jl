"""Return the ordered external input and output edge identifiers."""
function diagram_boundary_edges(diagram::TensorDiagram)
    isempty(diagram.boundaries) && return (Symbol[], Symbol[])
    length(diagram.boundaries) == 1 || throw(ArgumentError(
        "diagram operations require at most one outer boundary"))
    order = boundary_leg_order(diagram, first(keys(diagram.boundaries)))
    return (input_edges(order), output_edges(order))
end

diagram_arity(diagram::TensorDiagram) = begin
    inputs, outputs = diagram_boundary_edges(diagram)
    (length(inputs), length(outputs))
end

"""Return the ordered object labels on the external input and output wires."""
function diagram_boundary_objects(diagram::TensorDiagram)
    inputs, outputs = diagram_boundary_edges(diagram)
    return ([edge(diagram, id).object for id in inputs],
            [edge(diagram, id).object for id in outputs])
end

function _fresh_symbol(used, stem::AbstractString)
    candidate = Symbol(stem)
    index = 1
    while candidate in used
        candidate = Symbol(stem, "_", index)
        index += 1
    end
    push!(used, candidate)
    return candidate
end

function _copy_registry(registries)
    result = OperatorRegistry()
    for registry in registries, spec in values(registry.specs)
        if has_operator(result, spec.name)
            existing = operator_spec(result, spec.name)
            (existing.nin, existing.nout, existing.input_objects,
             existing.output_objects, existing.leg_order_policy) ==
                (spec.nin, spec.nout, spec.input_objects,
                 spec.output_objects, spec.leg_order_policy) ||
                throw(ArgumentError("incompatible operator specifications for $(spec.name)"))
        else
            register!(result, deepcopy(spec))
        end
    end
    return result
end

function _set_boundary_from_orders!(diagram::TensorDiagram,
                                    inputs::Vector{Symbol}, outputs::Vector{Symbol})
    isempty(inputs) && isempty(outputs) && return diagram
    haskey(diagram.boundaries, :outer) || add_boundary!(diagram, :outer)
    set_boundary_cycle!(diagram, :outer,
        vcat(from_end.(inputs), to_end.(reverse(outputs))))
    return diagram
end

"""The identity/permutation-free diagram on `n` ordered tensor factors."""
function identity_diagram(n::Integer; id::Symbol=:identity)
    n >= 0 || throw(ArgumentError("identity arity must be nonnegative"))
    diagram = new_diagram(id; outer_boundary=n > 0)
    edges = Symbol[]
    used = Set{Symbol}()
    for index in 1:n
        edge_id = _fresh_symbol(used, "w$(index)")
        add_edge!(diagram, edge_id, boundary_owner(), boundary_owner())
        push!(edges, edge_id)
    end
    _set_boundary_from_orders!(diagram, edges, edges)
    return assert_valid(diagram)
end

function identity_diagram(objects::AbstractVector{Symbol}; id::Symbol=:identity)
    diagram = new_diagram(id; outer_boundary=!isempty(objects))
    edges = Symbol[]
    used = Set{Symbol}()
    for (index, object) in enumerate(objects)
        edge_id = _fresh_symbol(used, "w$(index)")
        add_edge!(diagram, edge_id, boundary_owner(), boundary_owner(); object=object)
        push!(edges, edge_id)
    end
    _set_boundary_from_orders!(diagram, edges, edges)
    return assert_valid(diagram)
end

"""A wiring permutation. `outputs[j]` is connected to input `permutation[j]`."""
function permutation_diagram(permutation::AbstractVector{<:Integer};
                             id::Symbol=:permutation,
                             objects=fill(:U, length(permutation)))
    n = length(permutation)
    sort(Int.(permutation)) == collect(1:n) || throw(ArgumentError(
        "permutation must contain each integer 1:n exactly once"))
    diagram = new_diagram(id; outer_boundary=n > 0)
    edges = [Symbol("w", i) for i in 1:n]
    length(objects) == n || throw(ArgumentError("object count must equal permutation size"))
    for (edge_id, object) in zip(edges, Symbol.(collect(objects)))
        add_edge!(diagram, edge_id, boundary_owner(), boundary_owner(); object=object)
    end
    output_edges = [edges[Int(i)] for i in permutation]
    _set_boundary_from_orders!(diagram, edges, output_edges)
    return assert_valid(diagram)
end

"""Construct one standard generator as a valid open tensor diagram."""
function generator_diagram(operator::Symbol; id::Symbol=operator,
                           registry::OperatorRegistry=standard_hopf_registry())
    spec = operator_spec(registry, operator)
    diagram = new_diagram(id; registry=registry,
        outer_boundary=(spec.nin + spec.nout > 0))
    add_vertex!(diagram, :v, operator)
    inputs = [Symbol("i", i) for i in 1:spec.nin]
    outputs = [Symbol("o", i) for i in 1:spec.nout]
    for (edge_id, object) in zip(inputs, spec.input_objects)
        add_edge!(diagram, edge_id, boundary_owner(), vertex_owner(:v); object=object)
    end
    for (edge_id, object) in zip(outputs, spec.output_objects)
        add_edge!(diagram, edge_id, vertex_owner(:v), boundary_owner(); object=object)
    end
    if spec.leg_order_policy === :explicit_ports
        cycle = vcat(to_end.(inputs), from_end.(outputs))
        set_cyclic_incidence!(diagram, :v, cycle)
        set_port_order!(diagram, :v; inputs=to_end.(inputs), outputs=from_end.(outputs))
    elseif spec.nout == 1
        set_cyclic_incidence!(diagram, :v,
            vcat(from_end.(outputs), to_end.(inputs)))
    elseif spec.nin == 1
        set_cyclic_incidence!(diagram, :v,
            vcat(to_end.(inputs), from_end.(outputs)))
    elseif spec.nin + spec.nout <= 1
        set_cyclic_incidence!(diagram, :v,
            vcat(to_end.(inputs), from_end.(outputs)))
    else
        throw(AmbiguousLegOrderError(:v, operator, spec.nin, spec.nout,
            "generator construction needs an explicit port policy"))
    end
    _set_boundary_from_orders!(diagram, inputs, outputs)
    return assert_valid(diagram)
end

function _copy_piece!(target::TensorDiagram, source::TensorDiagram, prefix::String,
                      used_vertices::Set{Symbol}, used_edges::Set{Symbol})
    vertex_map = Dict{Symbol,Symbol}()
    edge_map = Dict{Symbol,Symbol}()
    for v in values(source.vertices)
        vertex_map[v.id] = _fresh_symbol(used_vertices, prefix * String(v.id))
        add_vertex!(target, vertex_map[v.id], v.operator; metadata=deepcopy(v.metadata))
    end
    for e in values(source.edges)
        edge_map[e.id] = _fresh_symbol(used_edges, prefix * String(e.id))
        map_owner(owner) = owner.kind === VertexOwner ?
            vertex_owner(vertex_map[owner.id]) : boundary_owner(:outer)
        add_edge!(target, edge_map[e.id], map_owner(e.from), map_owner(e.to);
            object=e.object, metadata=deepcopy(e.metadata))
    end
    for v in values(source.vertices)
        mapped = [EdgeEndRef(edge_map[ref.edge], ref.side) for ref in v.cyclic_incidence]
        set_cyclic_incidence!(target, vertex_map[v.id], mapped)
        spec = operator_spec(source.registry, v.operator)
        if spec.leg_order_policy === :explicit_ports
            order = local_leg_order(source, v.id)
            set_port_order!(target, vertex_map[v.id];
                inputs=[EdgeEndRef(edge_map[r.edge], r.side) for r in order.inputs],
                outputs=[EdgeEndRef(edge_map[r.edge], r.side) for r in order.outputs])
        end
    end
    return vertex_map, edge_map
end

"""Tensor product with external orders concatenated from left to right."""
function tensor_diagrams(diagrams::TensorDiagram...; id::Symbol=:tensor)
    isempty(diagrams) && return identity_diagram(0; id=id)
    arities = diagram_arity.(diagrams)
    has_boundary = any(a -> a != (0, 0), arities)
    registry = _copy_registry(d.registry for d in diagrams)
    result = new_diagram(id; registry=registry, outer_boundary=has_boundary)
    used_vertices, used_edges = Set{Symbol}(), Set{Symbol}()
    all_inputs, all_outputs = Symbol[], Symbol[]
    for (index, diagram) in enumerate(diagrams)
        _, edge_map = _copy_piece!(result, diagram, "t$(index)_",
            used_vertices, used_edges)
        inputs, outputs = diagram_boundary_edges(diagram)
        append!(all_inputs, [edge_map[e] for e in inputs])
        append!(all_outputs, [edge_map[e] for e in outputs])
    end
    _set_boundary_from_orders!(result, all_inputs, all_outputs)
    return assert_valid(result)
end

"""Compose `upper ∘ lower` by splicing corresponding external wires."""
function compose_diagrams(lower::TensorDiagram, upper::TensorDiagram;
                          id::Symbol=:compose)
    lower_inputs, lower_outputs = diagram_boundary_edges(lower)
    upper_inputs, upper_outputs = diagram_boundary_edges(upper)
    length(lower_outputs) == length(upper_inputs) || throw(ArgumentError(
        "composition arity mismatch: $(length(lower_outputs)) outputs and $(length(upper_inputs)) inputs"))
    lower_output_objects = [edge(lower, id).object for id in lower_outputs]
    upper_input_objects = [edge(upper, id).object for id in upper_inputs]
    lower_output_objects == upper_input_objects || throw(ArgumentError(
        "composition object mismatch: $(lower_output_objects) and $(upper_input_objects)"))
    has_boundary = !isempty(lower_inputs) || !isempty(upper_outputs)
    registry = _copy_registry((lower.registry, upper.registry))
    # A temporary boundary owner is needed while the two pieces are copied,
    # even when every external leg will be consumed and the composite is a
    # scalar.
    copy_boundary = !isempty(lower.boundaries) || !isempty(upper.boundaries)
    result = new_diagram(id; registry=registry, outer_boundary=copy_boundary)
    used_vertices, used_edges = Set{Symbol}(), Set{Symbol}()
    _, lower_edge_map = _copy_piece!(result, lower, "lo_", used_vertices, used_edges)
    _, upper_edge_map = _copy_piece!(result, upper, "up_", used_vertices, used_edges)

    replacement_edges = Dict{Symbol,Symbol}()
    for (index, (lower_edge, upper_edge)) in enumerate(zip(lower_outputs, upper_inputs))
        lower_id = lower_edge_map[lower_edge]
        upper_id = upper_edge_map[upper_edge]
        left = result.edges[lower_id]
        right = result.edges[upper_id]
        joined = _fresh_symbol(used_edges, "join$(index)")
        result.edges[joined] = DirectedEdge(joined, left.from, right.to;
            object=left.object)
        replacement_edges[lower_id] = joined
        replacement_edges[upper_id] = joined
        delete!(result.edges, lower_id)
        delete!(result.edges, upper_id)
    end

    for v in values(result.vertices)
        v.cyclic_incidence = [EdgeEndRef(get(replacement_edges, ref.edge, ref.edge), ref.side)
                              for ref in v.cyclic_incidence]
        spec = operator_spec(result.registry, v.operator)
        if spec.leg_order_policy === :explicit_ports
            for key in (_INPUT_PORT_ORDER_KEY, _OUTPUT_PORT_ORDER_KEY)
                haskey(v.metadata, key) || continue
                v.metadata[key] = [edge_end_string(EdgeEndRef(
                    get(replacement_edges, parse_edge_end(value).edge,
                        parse_edge_end(value).edge), parse_edge_end(value).side))
                    for value in v.metadata[key]]
            end
        end
    end

    final_inputs = [get(replacement_edges, lower_edge_map[e], lower_edge_map[e])
                    for e in lower_inputs]
    final_outputs = [get(replacement_edges, upper_edge_map[e], upper_edge_map[e])
                     for e in upper_outputs]
    _set_boundary_from_orders!(result, final_inputs, final_outputs)
    if !has_boundary
        delete!(result.boundaries, :outer)
    end
    return assert_valid(result)
end

"""Compose any number of diagrams from bottom/input to top/output."""
function compose_diagrams(diagrams::TensorDiagram...; id::Symbol=:compose)
    isempty(diagrams) && return identity_diagram(0; id=id)
    result = first(diagrams)
    for diagram in Iterators.drop(diagrams, 1)
        result = compose_diagrams(result, diagram; id=id)
    end
    result.id = id
    return result
end

const _DUAL_OPERATOR = Dict(
    :M => :Delta, :Delta => :M, :Eta => :Epsilon,
    :Epsilon => :Eta, :S => :S,
)

"""Reverse arrows and exchange algebra/coalgebra generators."""
function dual_diagram(diagram::TensorDiagram; id::Symbol=Symbol(diagram.id, "_dual"))
    registry = deepcopy(diagram.registry)
    result = new_diagram(id; registry=registry,
        outer_boundary=!isempty(diagram.boundaries))
    for v in values(diagram.vertices)
        haskey(_DUAL_OPERATOR, v.operator) || throw(ArgumentError(
            "no phase-1 dual operator for $(v.operator)"))
        add_vertex!(result, v.id, _DUAL_OPERATOR[v.operator]; metadata=deepcopy(v.metadata))
    end
    for e in values(diagram.edges)
        add_edge!(result, e.id, e.to, e.from;
            object=e.object, metadata=deepcopy(e.metadata))
    end
    swap_side(ref) = EdgeEndRef(ref.edge,
        ref.side === FromEnd ? ToEnd : FromEnd)
    for v in values(diagram.vertices)
        set_cyclic_incidence!(result, v.id, swap_side.(v.cyclic_incidence))
    end
    old_inputs, old_outputs = diagram_boundary_edges(diagram)
    _set_boundary_from_orders!(result, old_outputs, old_inputs)
    return assert_valid(result)
end
