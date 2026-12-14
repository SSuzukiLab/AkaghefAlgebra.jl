using HopfDiagramAsCode

length(ARGS) == 1 || error("usage: replay_proof.jl <certificate.json>")
registry = phase1_registry()
proof = load_certificate_json(ARGS[1])
result = replay_certificate(proof, registry)
println("theorem=$(proof.theorem)")
println("steps=$(length(proof.steps))")
println("assumptions=$(join(String.(proof.declared_assumptions), ','))")
println("result=$(result.reason)")
result.valid || error(result.message)

