using HopfDiagramAsCode
using JSON3

# Export existing semantic fixtures; geometry is owned by the ELK backend.
function export_elk(target=joinpath(@__DIR__, "..", "web", "fixtures.json"))
suite = full_hopf_axioms()
provider = cyclic_group_algebra_provider(2)
fixtures = Any[]
for eq in values(suite.equations), side in (:lhs, :rhs)
    doc = getproperty(eq, side)
    assert_valid(doc)
    projection = to_catlab(doc.diagram)
    throw_if_errors(validate_catlab_projection(doc.diagram, projection))
    ir = lower_to_alg_ir(doc.diagram, provider)
    push!(fixtures, Dict(
        "id" => "$(eq.name)_$(side)", "title" => String(eq.name),
        "side" => String(side), "formula" => eq.formula,
        "diagram" => semantic_dict(doc.diagram),
        "semantic_hash" => semantic_hash(doc.diagram),
        "components" => Dict(
            "basis_id" => String(ir.basis_id), "latex" => alg_ir_latex(ir),
            "factors" => [Dict("vertex" => String(f.vertex),
                "operator" => String(f.operator), "symbol" => f.component_symbol,
                "inputs" => String.(f.input_edges), "outputs" => String.(f.output_edges)) for f in ir.factors],
            "summed_edges" => String.(ir.summed_edges),
            "free_inputs" => String.(ir.free_input_edges),
            "free_outputs" => String.(ir.free_output_edges))))
end
mkpath(dirname(abspath(target)))
open(target, "w") do io
    JSON3.pretty(io, fixtures)
end
println("Exported $(length(fixtures)) existing axiom sides to $(abspath(target))")
return abspath(target)
end

if abspath(PROGRAM_FILE) == @__FILE__
    isempty(ARGS) ? export_elk() : export_elk(ARGS[1])
end
