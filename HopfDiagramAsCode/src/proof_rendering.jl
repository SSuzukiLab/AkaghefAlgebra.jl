function _proof_highlight(step::ProofStep)
    return Set(values(step.location.vertex_map)), Set(values(step.location.edge_map))
end

function _svg_dimensions(svg::AbstractString)
    found = match(r"<svg[^>]*width=\"([0-9.]+)\"[^>]*height=\"([0-9.]+)\"", svg)
    found === nothing && throw(ArgumentError("could not read generated SVG dimensions"))
    return parse(Float64, found.captures[1]), parse(Float64, found.captures[2])
end

function _write_master_proof_svg(path, state_files, dimensions, proof::ProofCertificate)
    margin = 28.0
    label_height = 44.0
    width = maximum(first.(dimensions)) + 2margin
    height = sum(last.(dimensions)) + label_height * (length(state_files) - 1) + 2margin
    io = IOBuffer()
    println(io, "<!-- GENERATED FILE - DO NOT EDIT -->")
    println(io, "<svg xmlns=\"http://www.w3.org/2000/svg\" xmlns:xlink=\"http://www.w3.org/1999/xlink\" width=\"$(round(width; digits=2))\" height=\"$(round(height; digits=2))\" viewBox=\"0 0 $(round(width; digits=2)) $(round(height; digits=2))\">")
    println(io, "<rect width=\"100%\" height=\"100%\" fill=\"white\"/>")
    y = margin
    for (index, (file, (state_width, state_height))) in enumerate(zip(state_files, dimensions))
        x = (width - state_width) / 2
        href = _xml_escape(basename(file))
        println(io, "<image x=\"$x\" y=\"$y\" width=\"$state_width\" height=\"$state_height\" href=\"$href\" xlink:href=\"$href\"/>")
        y += state_height
        if index <= length(proof.steps)
            step = proof.steps[index]
            label = _xml_escape("=  $(step.rule_id) / $(step.direction)  ⇒")
            println(io, "<text x=\"$(width/2)\" y=\"$(y + 27)\" text-anchor=\"middle\" font-family=\"system-ui,sans-serif\" font-size=\"15\" fill=\"#7a2e2a\">$label</text>")
            y += label_height
        end
    end
    println(io, "</svg>")
    open(path, "w") do output
        write(output, String(take!(io)))
    end
    return abspath(path)
end

function _write_master_proof_tex(path, tikz_bodies, proof::ProofCertificate)
    io = IOBuffer()
    println(io, "\\documentclass{article}")
    println(io, "\\usepackage[margin=12mm]{geometry}")
    println(io, "\\usepackage{amsmath,amssymb,tikz}")
    println(io, "\\usetikzlibrary{arrows.meta}")
    println(io, "\\pagestyle{empty}")
    println(io, "\\begin{document}")
    println(io, "\\begin{center}")
    println(io, "\\texttt{$(_tikz_escape_text(String(proof.theorem)))}\\par\\medskip")
    for (index, body) in enumerate(tikz_bodies)
        println(io, body)
        if index <= length(proof.steps)
            step = proof.steps[index]
            label = _tikz_escape_text("$(step.rule_id) / $(step.direction)")
            println(io, "\\par\\smallskip\\(\\Downarrow\\;\\texttt{$label}\\)\\par\\smallskip")
        end
    end
    println(io, "\\end{center}")
    println(io, "\\end{document}")
    open(path, "w") do output
        write(output, String(take!(io)))
    end
    return abspath(path)
end

"""Replay and export every state, a master SVG, and a standalone TikZ document."""
function write_proof_artifacts(directory::AbstractString, proof::ProofCertificate,
                               registry::ProofRuleRegistry)
    replay = replay_certificate(proof, registry)
    replay.valid || throw(ArgumentError(
        "cannot render invalid proof: $(replay.reason): $(replay.message)"))
    output = abspath(directory)
    mkpath(output)
    state_svgs = String[]
    state_tikz = String[]
    dimensions = Tuple{Float64,Float64}[]
    for (index, state) in enumerate(replay.states)
        vertices, edges = index <= length(proof.steps) ?
            _proof_highlight(proof.steps[index]) : (Set{Symbol}(), Set{Symbol}())
        doc = document(state)
        geometry = layout_diagram(state)
        throw_if_errors(validate_geometry(state, geometry))
        svg = svg_string(doc, geometry; highlight_vertices=vertices,
            highlight_edges=edges)
        svg_path = joinpath(output, @sprintf("state_%03d.svg", index - 1))
        open(svg_path, "w") do io
            write(io, svg)
        end
        push!(state_svgs, svg_path)
        push!(dimensions, _svg_dimensions(svg))
        push!(state_tikz, tikz_string(doc, geometry;
            highlight_vertices=vertices, highlight_edges=edges))
    end
    master_svg = _write_master_proof_svg(joinpath(output, "proof.svg"),
        state_svgs, dimensions, proof)
    master_tex = _write_master_proof_tex(joinpath(output, "proof.tex"),
        state_tikz, proof)
    certificate_path = save_certificate_json(joinpath(output, "certificate.json"), proof)
    components_path = joinpath(output, "symbolic-components.tex")
    open(components_path, "w") do io
        for (index, state) in enumerate(replay.states)
            println(io, "% state $(index - 1)")
            println(io, "\\[", symbolic_component_latex(state), "\\]")
        end
    end
    return (directory=output, svg=master_svg, tex=master_tex,
        certificate=certificate_path, components=abspath(components_path),
        states=abspath.(state_svgs))
end
