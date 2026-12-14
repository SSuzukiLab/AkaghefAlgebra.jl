struct LocalLegOrder
    inputs::Vector{EdgeEndRef}
    outputs::Vector{EdgeEndRef}
end

struct BoundaryLegOrder
    inputs::Vector{EdgeEndRef}
    outputs::Vector{EdgeEndRef}
end

const _INPUT_PORT_ORDER_KEY = "input_port_order"
const _OUTPUT_PORT_ORDER_KEY = "output_port_order"

"""
    set_port_order!(diagram, vertex_id; inputs, outputs)

Attach an explicit semantic tensor-port order to a vertex whose operator uses
the `:explicit_ports` policy. Values are stored as stable edge-end strings so
the order survives TOML round trips.
"""
function set_port_order!(diagram::TensorDiagram, vertex_id::Symbol;
                         inputs::AbstractVector{EdgeEndRef}=EdgeEndRef[],
                         outputs::AbstractVector{EdgeEndRef}=EdgeEndRef[])
    v = vertex(diagram, vertex_id)
    spec = operator_spec(diagram.registry, v.operator)
    spec.leg_order_policy === :explicit_ports || throw(ArgumentError(
        "operator $(v.operator) does not use the :explicit_ports policy"))
    v.metadata[_INPUT_PORT_ORDER_KEY] = edge_end_string.(collect(inputs))
    v.metadata[_OUTPUT_PORT_ORDER_KEY] = edge_end_string.(collect(outputs))
    return diagram
end

function _explicit_leg_order(diagram::TensorDiagram, vertex_id::Symbol,
                             spec::OperatorSpec,
                             incoming::Vector{EdgeEndRef},
                             outgoing::Vector{EdgeEndRef})
    v = vertex(diagram, vertex_id)
    fail(reason) = throw(AmbiguousLegOrderError(
        vertex_id, v.operator, spec.nin, spec.nout, reason))
    haskey(v.metadata, _INPUT_PORT_ORDER_KEY) || fail("missing explicit input port order")
    haskey(v.metadata, _OUTPUT_PORT_ORDER_KEY) || fail("missing explicit output port order")
    raw_inputs = v.metadata[_INPUT_PORT_ORDER_KEY]
    raw_outputs = v.metadata[_OUTPUT_PORT_ORDER_KEY]
    raw_inputs isa AbstractVector || fail("explicit input port order must be a vector")
    raw_outputs isa AbstractVector || fail("explicit output port order must be a vector")
    inputs = try
        [value isa EdgeEndRef ? value : parse_edge_end(string(value)) for value in raw_inputs]
    catch err
        fail("invalid explicit input port order: $(sprint(showerror, err))")
    end
    outputs = try
        [value isa EdgeEndRef ? value : parse_edge_end(string(value)) for value in raw_outputs]
    catch err
        fail("invalid explicit output port order: $(sprint(showerror, err))")
    end
    length(inputs) == spec.nin || fail("explicit input port count does not match operator arity")
    length(outputs) == spec.nout || fail("explicit output port count does not match operator arity")
    length(unique(inputs)) == length(inputs) || fail("explicit input port order contains a duplicate")
    length(unique(outputs)) == length(outputs) || fail("explicit output port order contains a duplicate")
    Set(inputs) == Set(incoming) || fail("explicit input ports do not match incoming edge ends")
    Set(outputs) == Set(outgoing) || fail("explicit output ports do not match outgoing edge ends")
    return LocalLegOrder(inputs, outputs)
end

function _is_incoming_at(diagram::TensorDiagram, vertex_id::Symbol, ref::EdgeEndRef)
    e = edge(diagram, ref.edge)
    return ref.side === ToEnd && e.to == vertex_owner(vertex_id)
end

function _is_outgoing_at(diagram::TensorDiagram, vertex_id::Symbol, ref::EdgeEndRef)
    e = edge(diagram, ref.edge)
    return ref.side === FromEnd && e.from == vertex_owner(vertex_id)
end

function _cycle_after(cycle::Vector{EdgeEndRef}, anchor::EdgeEndRef)
    index = findfirst(==(anchor), cycle)
    isnothing(index) && throw(ArgumentError("anchor does not occur in cyclic incidence"))
    n = length(cycle)
    return [cycle[mod1(index + offset, n)] for offset in 1:(n - 1)]
end

"""
    local_leg_order(diagram, vertex_id) -> LocalLegOrder

Derive ordered tensor legs without named ports.

The rule is intentionally restricted to the Hopf primitives used by the axiom
benchmark:

- one output anchors a multi-input operator such as `M`;
- one input anchors a multi-output operator such as `Delta`;
- unary and nullary-to-unary operators are trivial.

For an operator `0 -> n`, `n -> 0` with `n > 1`, or `m -> n` with both
`m,n > 1`, cyclic incidence and edge direction do not select a first
tensorand. Version 0.1 raises `AmbiguousLegOrderError` rather than inventing a
port label or a distinguished flag.
"""
function local_leg_order(diagram::TensorDiagram, vertex_id::Symbol)
    v = vertex(diagram, vertex_id)
    spec = operator_spec(diagram.registry, v.operator)
    cycle = v.cyclic_incidence

    incoming = [ref for ref in cycle if _is_incoming_at(diagram, vertex_id, ref)]
    outgoing = [ref for ref in cycle if _is_outgoing_at(diagram, vertex_id, ref)]

    length(incoming) == spec.nin || throw(ArgumentError(
        "incoming degree does not match operator specification for $(vertex_id)"))
    length(outgoing) == spec.nout || throw(ArgumentError(
        "outgoing degree does not match operator specification for $(vertex_id)"))

    if spec.leg_order_policy === :explicit_ports
        return _explicit_leg_order(diagram, vertex_id, spec, incoming, outgoing)
    end
    spec.leg_order_policy === :singleton_anchor || throw(AmbiguousLegOrderError(
        vertex_id, v.operator, spec.nin, spec.nout,
        "unsupported leg-order policy $(spec.leg_order_policy)",
    ))

    if spec.nin == 0 && spec.nout == 0
        return LocalLegOrder(EdgeEndRef[], EdgeEndRef[])
    elseif spec.nin == 0
        spec.nout <= 1 || throw(AmbiguousLegOrderError(
            vertex_id, v.operator, spec.nin, spec.nout,
            "all incident legs point outward; a cyclic order has no direction-derived anchor",
        ))
        return LocalLegOrder(EdgeEndRef[], outgoing)
    elseif spec.nout == 0
        spec.nin <= 1 || throw(AmbiguousLegOrderError(
            vertex_id, v.operator, spec.nin, spec.nout,
            "all incident legs point inward; a cyclic order has no direction-derived anchor",
        ))
        return LocalLegOrder(incoming, EdgeEndRef[])
    elseif spec.nout == 1
        anchor = only(outgoing)
        ordered = _cycle_after(cycle, anchor)
        ordered_inputs = [ref for ref in ordered if _is_incoming_at(diagram, vertex_id, ref)]
        return LocalLegOrder(ordered_inputs, [anchor])
    elseif spec.nin == 1
        anchor = only(incoming)
        ordered = _cycle_after(cycle, anchor)
        ordered_outputs = [ref for ref in ordered if _is_outgoing_at(diagram, vertex_id, ref)]
        return LocalLegOrder([anchor], ordered_outputs)
    end

    throw(AmbiguousLegOrderError(
        vertex_id, v.operator, spec.nin, spec.nout,
        "both input and output sides have multiple legs; v0.1 requires a future explicit resolver",
    ))
end

"""
    boundary_leg_order(diagram, boundary_id=:outer)

Return the external domain and codomain order derived from one rooted cyclic
boundary list. The first boundary edge end is the drawing normalization anchor
(the true-left open edge). It is not a claim that the corresponding tensorand
is mathematically first in every external convention.

Input open edges are those directed from the boundary into the diagram and are
read in stored cyclic order. Output open edges are those directed from the
diagram into the boundary and are read in reverse cyclic order, matching the
standard left-to-right string-diagram convention around an oriented outer
boundary.
"""
function boundary_leg_order(diagram::TensorDiagram, boundary_id::Symbol=:outer)
    b = boundary(diagram, boundary_id)
    input_ends = EdgeEndRef[]
    output_ends_ccw = EdgeEndRef[]
    owner = boundary_owner(boundary_id)

    for ref in b.cyclic_incidence
        e = edge(diagram, ref.edge)
        if ref.side === FromEnd && e.from == owner
            push!(input_ends, ref)
        elseif ref.side === ToEnd && e.to == owner
            push!(output_ends_ccw, ref)
        else
            throw(ArgumentError("boundary incidence is inconsistent with edge direction"))
        end
    end
    return BoundaryLegOrder(input_ends, reverse(output_ends_ccw))
end

input_edges(order::LocalLegOrder) = [ref.edge for ref in order.inputs]
output_edges(order::LocalLegOrder) = [ref.edge for ref in order.outputs]
input_edges(order::BoundaryLegOrder) = [ref.edge for ref in order.inputs]
output_edges(order::BoundaryLegOrder) = [ref.edge for ref in order.outputs]


"""
    boundary_flow_pattern(diagram, boundary_id=:outer)

Return the directed open-edge pattern in the stored outer-boundary cycle.
Each entry is `:input` when the edge is directed from the boundary into the
diagram and `:output` when it is directed from the diagram to the boundary.
Unlike input/output counts, this word preserves whether the two classes are
interleaved around the boundary.
"""
function boundary_flow_pattern(diagram::TensorDiagram, boundary_id::Symbol=:outer)
    b = boundary(diagram, boundary_id)
    owner = boundary_owner(boundary_id)
    pattern = Symbol[]
    for ref in b.cyclic_incidence
        e = edge(diagram, ref.edge)
        if ref.side === FromEnd && e.from == owner
            push!(pattern, :input)
        elseif ref.side === ToEnd && e.to == owner
            push!(pattern, :output)
        else
            throw(ArgumentError("boundary incidence is inconsistent with edge direction"))
        end
    end
    return pattern
end
