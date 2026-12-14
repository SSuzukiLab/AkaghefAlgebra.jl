struct SymbolicAlgIR
    diagram_id::Symbol
    tensor_ir_hash::String
    factors::Vector{VertexFactor}
    summed_edges::Vector{Symbol}
    free_input_edges::Vector{Symbol}
    free_output_edges::Vector{Symbol}
end

"""Lower to abstract-index factors without choosing a basis or dimension."""
function lower_to_symbolic_alg_ir(diagram::TensorDiagram; boundary_id::Symbol=:outer)
    assert_valid(diagram)
    factors = VertexFactor[]
    for v in values(diagram.vertices)
        order = local_leg_order(diagram, v.id)
        spec = operator_spec(diagram.registry, v.operator)
        push!(factors, VertexFactor(v.id, v.operator, spec.component_symbol,
            input_edges(order), output_edges(order)))
    end
    free_inputs, free_outputs = Symbol[], Symbol[]
    if !isempty(diagram.boundaries)
        order = boundary_leg_order(diagram, boundary_id)
        free_inputs = input_edges(order)
        free_outputs = output_edges(order)
    end
    free = Set(vcat(free_inputs, free_outputs))
    summed = [e.id for e in values(diagram.edges) if !(e.id in free)]
    return SymbolicAlgIR(diagram.id, semantic_hash(diagram), factors, summed,
        free_inputs, free_outputs)
end

function symbolic_alg_latex(ir::SymbolicAlgIR)
    input_indices = Dict(edge => "i_{$index}"
        for (index, edge) in enumerate(ir.free_input_edges))
    output_indices = Dict(edge => "i_{$(length(ir.free_input_edges) + index)}"
        for (index, edge) in enumerate(ir.free_output_edges))
    direct_wires = intersect(Set(ir.free_input_edges), Set(ir.free_output_edges))
    summed_indices = Dict(edge =>
        "i_{$(length(ir.free_input_edges) + length(ir.free_output_edges) + index)}"
        for (index, edge) in enumerate(ir.summed_edges))
    function index(edge)
        edge in direct_wires && throw(ArgumentError(
            "a direct boundary wire cannot also be incident to a factor"))
        haskey(input_indices, edge) && return input_indices[edge]
        haskey(output_indices, edge) && return output_indices[edge]
        return summed_indices[edge]
    end
    factors = String[]
    for factor in ir.factors
        inputs = index.(factor.input_edges)
        outputs = index.(factor.output_edges)
        subscript = isempty(inputs) ? "" : "_{" * join(inputs, ",") * "}"
        superscript = isempty(outputs) ? "" : "^{" * join(outputs, ",") * "}"
        push!(factors, "{$(factor.component_symbol)}$(superscript)$(subscript)")
    end
    for edge in ir.free_input_edges
        edge in direct_wires || continue
        push!(factors, "{\\delta}^{$(output_indices[edge])}_{$(input_indices[edge])}")
    end
    prefix = isempty(ir.summed_edges) ? "" :
        "\\sum_{" * join([summed_indices[edge] for edge in ir.summed_edges], ",") * "} "
    return prefix * (isempty(factors) ? "1" : join(factors, "\\,"))
end

symbolic_component_latex(diagram::TensorDiagram) =
    symbolic_alg_latex(lower_to_symbolic_alg_ir(diagram))
