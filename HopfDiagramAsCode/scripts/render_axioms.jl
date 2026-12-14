using Pkg
using Dates
using SHA
using TOML

root = normpath(joinpath(@__DIR__, ".."))
Pkg.activate(root)

using HopfDiagramAsCode

function option_value(prefix::String)
    for arg in ARGS
        startswith(arg, prefix * "=") && return split(arg, '='; limit=2)[2]
    end
    return nothing
end

function fresh_output_directory()
    explicit = option_value("--out")
    if !isnothing(explicit)
        path = abspath(explicit)
        ispath(path) && error("refusing to reuse existing output path: $(path)")
        return path
    end
    stamp = Dates.format(now(), dateformat"yyyymmdd_HHMMSS_sss")
    return joinpath(root, "generated", "axioms_$(stamp)")
end

out = fresh_output_directory()
mkpath(out)

suite = "--full" in ARGS ? full_hopf_axioms() : axiom_of_M_reference_suite()
throw_if_errors(validate_axiom_suite(suite))

artifacts = Dict{String,Any}[]
for eq in values(suite.equations)
    for (side, doc) in ((:lhs, eq.lhs), (:rhs, eq.rhs))
        geometry = layout_diagram(doc.diagram, LayoutConfig(boundary_mode=:flow))
        throw_if_errors(validate_geometry(doc.diagram, geometry))
        stem = "$(eq.name)__$(side)"

        paths = Dict(
            "toml" => save_toml(joinpath(out, stem * ".toml"), doc),
            "svg" => write_svg(joinpath(out, stem * ".svg"), doc, geometry),
            "tikz" => write_tikz(joinpath(out, stem * ".tikz"), doc, geometry),
            "tex" => write_standalone_tex(joinpath(out, stem * ".tex"), doc, geometry),
        )

        if "--compile" in ARGS && !isnothing(Sys.which("lualatex"))
            paths["pdf"] = compile_tikz(paths["tex"])
        end

        push!(artifacts, Dict(
            "equation" => String(eq.name),
            "side" => String(side),
            "formula" => eq.formula,
            "tensor_ir_sha256" => semantic_hash(doc.diagram),
            "document_sha256" => document_hash(doc),
            "paths" => Dict(k => relpath(v, out) for (k, v) in paths),
            "sha256" => Dict(k => bytes2hex(sha256(read(v))) for (k, v) in paths),
        ))
    end
end

function package_version(name::String)
    matches = [info for info in values(Pkg.dependencies()) if info.name == name]
    isempty(matches) && return "unavailable"
    return string(only(matches).version)
end

function executable_version(command::String)
    executable = Sys.which(command)
    isnothing(executable) && return "unavailable"
    if command == "lualatex"
        return first(split(read(`$executable --version`, String), '\n'))
    end
    return "available: $(executable)"
end

manifest = Dict(
    "format" => "hopf-diagram-as-code/render-manifest/1",
    "generated_at" => string(now()),
    "suite" => String(suite.name),
    "julia_version" => string(VERSION),
    "package_version" => string(PACKAGE_VERSION),
    "catlab_version" => package_version("Catlab"),
    "lualatex_version" => executable_version("lualatex"),
    "equality_rendering" => "out_of_scope",
    "artifacts" => artifacts,
)
open(joinpath(out, "manifest.toml"), "w") do io
    TOML.print(io, manifest; sorted=true)
    println(io)
end

open(joinpath(out, "README.md"), "w") do io
    println(io, "# Generated Hopf axiom diagrams")
    println(io)
    println(io, "- Suite: `$(suite.name)`")
    println(io, "- Equality signs are intentionally absent.")
    println(io, "- Every geometry passed `validate_geometry` before export.")
    println(io, "- See `manifest.toml` for hashes and tool versions.")
end

println(out)
