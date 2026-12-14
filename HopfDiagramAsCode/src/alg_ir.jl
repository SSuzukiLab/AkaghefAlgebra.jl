struct VertexFactor
    vertex::Symbol
    operator::Symbol
    component_symbol::String
    input_edges::Vector{Symbol}
    output_edges::Vector{Symbol}
end

struct AlgIR
    diagram_id::Symbol
    tensor_ir_hash::String
    basis_id::Symbol
    dimension::Int
    factors::Vector{VertexFactor}
    summed_edges::Vector{Symbol}
    free_input_edges::Vector{Symbol}
    free_output_edges::Vector{Symbol}
    metadata::Dict{String,Any}
end

function lower_to_alg_ir(diagram::TensorDiagram,
                         provider::AbstractHopfAlgProvider;
                         boundary_id::Symbol=:outer)
    assert_valid(diagram)
    throw_if_errors(validate_provider(provider, diagram.registry))

    factors = VertexFactor[]
    for v in values(diagram.vertices)
        has_structure_tensor(provider, v.operator) || throw(KeyError(
            "provider does not supply $(v.operator) required by vertex $(v.id)"))
        order = local_leg_order(diagram, v.id)
        spec = operator_spec(diagram.registry, v.operator)
        push!(factors, VertexFactor(
            v.id,
            v.operator,
            spec.component_symbol,
            input_edges(order),
            output_edges(order),
        ))
    end

    free_inputs = Symbol[]
    free_outputs = Symbol[]
    if !isempty(diagram.boundaries)
        haskey(diagram.boundaries, boundary_id) || throw(KeyError(boundary_id))
        boundary_order = boundary_leg_order(diagram, boundary_id)
        free_inputs = input_edges(boundary_order)
        free_outputs = output_edges(boundary_order)
    end

    free_set = Set(vcat(free_inputs, free_outputs))
    summed = [e.id for e in values(diagram.edges) if !(e.id in free_set)]

    return AlgIR(
        diagram.id,
        semantic_hash(diagram),
        basis_id(provider),
        basis_dimension(provider),
        factors,
        summed,
        free_inputs,
        free_outputs,
        Dict{String,Any}(
            "component_convention" => "inputs_then_outputs",
            "tensor_ir_basis_independent" => true,
            "alg_ir_basis_dependent" => true,
        ),
    )
end

function _index_name(edge_id::Symbol, all_edges::Vector{Symbol})
    index = findfirst(==(edge_id), all_edges)
    isnothing(index) && throw(KeyError(edge_id))
    return "i_{$(index)}"
end

function alg_ir_latex(ir::AlgIR)
    all_edges = unique(vcat(
        ir.free_input_edges,
        ir.free_output_edges,
        ir.summed_edges,
        [e for factor in ir.factors for e in vcat(factor.input_edges, factor.output_edges)],
    ))

    factors = String[]
    for factor in ir.factors
        inputs = [_index_name(e, all_edges) for e in factor.input_edges]
        outputs = [_index_name(e, all_edges) for e in factor.output_edges]
        sub = isempty(inputs) ? "" : "_{" * join(inputs, ",") * "}"
        sup = isempty(outputs) ? "" : "^{" * join(outputs, ",") * "}"
        push!(factors, "{$(factor.component_symbol)}$(sup)$(sub)")
    end

    sum_prefix = isempty(ir.summed_edges) ? "" :
        "\\sum_{" * join([_index_name(e, all_edges) for e in ir.summed_edges], ",") * "} "
    product = isempty(factors) ? "1" : join(factors, "\\,")
    return sum_prefix * product
end

function _result_eltype(provider::AbstractHopfAlgProvider, factors::Vector{VertexFactor})
    types = DataType[]
    for factor in factors
        push!(types, eltype(structure_tensor(provider, factor.operator).data))
    end
    return isempty(types) ? Int : foldl(promote_type, types)
end

function evaluate_alg_ir(ir::AlgIR, provider::AbstractHopfAlgProvider)
    basis_id(provider) == ir.basis_id || throw(ArgumentError(
        "AlgIR basis $(ir.basis_id) differs from provider basis $(basis_id(provider))"))
    basis_dimension(provider) == ir.dimension || throw(ArgumentError(
        "AlgIR dimension differs from provider dimension"))

    all_edges = unique(vcat(
        ir.free_input_edges,
        ir.free_output_edges,
        ir.summed_edges,
        [e for factor in ir.factors for e in vcat(factor.input_edges, factor.output_edges)],
    ))
    d = ir.dimension
    free_axes = vcat(ir.free_input_edges, ir.free_output_edges)
    result_shape = ntuple(_ -> d, length(free_axes))
    T = _result_eltype(provider, ir.factors)
    result = isempty(result_shape) ? zero(T) : zeros(T, result_shape)

    for values in Iterators.product((1:d for _ in all_edges)...)
        assignment = Dict(all_edges[i] => values[i] for i in eachindex(all_edges))
        coefficient = one(T)
        for factor in ir.factors
            tensor = structure_tensor(provider, factor.operator)
            ins = [assignment[e] for e in factor.input_edges]
            outs = [assignment[e] for e in factor.output_edges]
            coefficient *= component(tensor, ins, outs)
        end

        if isempty(free_axes)
            result += coefficient
        else
            target = Tuple(assignment[e] for e in free_axes)
            result[target...] += coefficient
        end
    end
    return result
end


function evaluate_equation(eq::DiagramEquation, provider::AbstractHopfAlgProvider)
    lhs_ir = lower_to_alg_ir(eq.lhs.diagram, provider)
    rhs_ir = lower_to_alg_ir(eq.rhs.diagram, provider)
    lhs_value = evaluate_alg_ir(lhs_ir, provider)
    rhs_value = evaluate_alg_ir(rhs_ir, provider)
    return (
        equation=eq.name,
        lhs_ir=lhs_ir,
        rhs_ir=rhs_ir,
        lhs=lhs_value,
        rhs=rhs_value,
        holds=lhs_value == rhs_value,
    )
end

function verify_axiom_suite(suite::AxiomSuite, provider::AbstractHopfAlgProvider)
    throw_if_errors(validate_axiom_suite(suite))
    results = OrderedDict{Symbol,Bool}()
    for eq in values(suite.equations)
        results[eq.name] = evaluate_equation(eq, provider).holds
    end
    return results
end
