using HopfDiagramAsCode

length(ARGS) == 2 || error("usage: replay_area2_proof.jl <layer_u|layer_u_double_hopf|layer_t|layer_t_universal> <certificate.json>")
layer = Symbol(ARGS[1])
proof = load_certificate_json(ARGS[2])
registry = if layer === :layer_u
    first(area2_cross_unit_certificates())
elseif layer === :layer_u_double_hopf
    first(area2_drinfeld_mixed_antiproduct_certificates())
elseif layer === :layer_t
    first(area2_isotopy_certificates())
elseif layer === :layer_t_universal
    if proof.theorem in (:universal_2_4plus, :universal_2_4minus)
        first(area2_rii_certificates())
    elseif proof.theorem === :universal_2_5
        first(area2_riii_certificate())
    elseif proof.theorem in (:universal_2_1b, :universal_2_2a)
        first(area2_pivotal_snake_certificates())
    else
        first(area2_universal_structural_certificates())
    end
else
    error("layer must be layer_u, layer_u_double_hopf, layer_t, or layer_t_universal")
end

result = replay_certificate(proof, registry)
println("theorem=$(proof.theorem)")
println("steps=$(length(proof.steps))")
println("assumptions=$(join(String.(proof.declared_assumptions), ','))")
println("result=$(result.reason)")
result.valid || error(result.message)
