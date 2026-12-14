using Pkg

root = normpath(joinpath(@__DIR__, ".."))
Pkg.activate(root)
Pkg.instantiate()
Pkg.precompile()

println("HopfDiagramAsCode environment is ready.")
println("Project: ", root)
println("Julia:   ", VERSION)
println("Run the complete local gate with:")
println("  julia --startup-file=no --project=. scripts/validate_local.jl --render-qmd")
