using Pkg
using Dates
using SHA
using TOML

root = normpath(joinpath(@__DIR__, ".."))
Pkg.activate(root)

render_qmd = "--render-qmd" in ARGS
stamp = Dates.format(now(), dateformat"yyyymmdd_HHMMSS_sss")
run_dir = joinpath(root, "validation", "run_$(stamp)")
ispath(run_dir) && error("validation output path already exists: $(run_dir)")
mkpath(run_dir)

records = Dict{String,Any}[]

function record(f::Function, name::String, requirement::String)
    started = now()
    try
        detail = f()
        push!(records, Dict(
            "name" => name,
            "status" => "PASS",
            "requirement" => requirement,
            "detail" => string(detail),
            "started_at" => string(started),
            "finished_at" => string(now()),
        ))
        return true
    catch err
        push!(records, Dict(
            "name" => name,
            "status" => "FAIL",
            "requirement" => requirement,
            "detail" => sprint(showerror, err, catch_backtrace()),
            "started_at" => string(started),
            "finished_at" => string(now()),
        ))
        return false
    end
end

function skip(name::String, requirement::String, detail::String)
    push!(records, Dict(
        "name" => name,
        "status" => "SKIP",
        "requirement" => requirement,
        "detail" => detail,
        "started_at" => string(now()),
        "finished_at" => string(now()),
    ))
end

record("environment", "mandatory") do
    io = IOBuffer()
    Pkg.status(io=io)
    open(joinpath(run_dir, "pkg_status.txt"), "w") do out
        write(out, String(take!(io)))
    end
    "Julia $(VERSION), executable $(joinpath(Sys.BINDIR, Base.julia_exename())), $(Sys.KERNEL)/$(Sys.ARCH)"
end

record("instantiate", "mandatory") do
    Pkg.instantiate()
    Pkg.precompile()
    "project instantiated and precompiled"
end

python = Sys.which("python3")
isnothing(python) && (python = Sys.which("python"))
if isnothing(python)
    skip("static validation", "mandatory", "Python executable unavailable")
else
    record("static validation", "mandatory") do
        run(`$python $(joinpath(root, "scripts", "static_validate.py")) $root`)
        "static validator passed"
    end
end

record("dependency versions", "mandatory") do
    dependencies = Pkg.dependencies()
    catlab = only(info for info in values(dependencies) if info.name == "Catlab")
    "Catlab $(catlab.version)"
end

record("golden reference hashes", "mandatory") do
    expected = Dict(
        "axiom_of_M.reference.pdf" => "034d3de3298a4972cb6cb438a3d1c52f1f45aae6f79449365d4181f080bf4b53",
        "axiom_of_M.reference.png" => "169820694c050daa563988f375c79786becab9f8374d928986616a90bbcffb2b",
    )
    for (name, digest) in expected
        path = joinpath(root, "golden", name)
        bytes2hex(sha256(read(path))) == digest || error("golden hash mismatch: $(name)")
    end
    "exact user-supplied PDF and review PNG verified"
end

record("Pkg.test", "mandatory") do
    Pkg.test()
    "all Julia tests passed"
end

record("render axiom artifacts", "mandatory") do
    output = joinpath(run_dir, "axioms")
    julia = joinpath(Sys.BINDIR, Base.julia_exename())
    arguments = String[
        julia,
        "--startup-file=no",
        "--project=$(root)",
        joinpath(root, "scripts", "render_axioms.jl"),
        "--out=$(output)",
    ]
    !isnothing(Sys.which("lualatex")) && push!(arguments, "--compile")
    run(Cmd(arguments))
    "artifacts written to $(output)"
end

if isnothing(Sys.which("lualatex"))
    skip("LuaLaTeX availability", "release", "lualatex unavailable; PDF publication gate remains open")
else
    record("LuaLaTeX version", "release") do
        first(split(read(`$(Sys.which("lualatex")) --version`, String), '\n'))
    end
end

dot = Sys.which("dot")
if isnothing(dot)
    skip("Graphviz version", "informational", "dot unavailable; native renderer does not require it")
else
    record("Graphviz version", "informational") do
        path, io = mktemp()
        close(io)
        run(pipeline(`$dot -V`; stdout=devnull, stderr=path))
        version = strip(read(path, String))
        rm(path; force=true)
        version
    end
end

if render_qmd
    quarto = Sys.which("quarto")
    if isnothing(quarto)
        skip("Quarto clients", "release", "--render-qmd requested but quarto is unavailable")
    else
        record("Quarto version", "release") do
            strip(read(`$quarto --version`, String))
        end
        qmd_out = joinpath(run_dir, "qmd")
        mkpath(qmd_out)
        for qmd in sort(filter(p -> endswith(p, ".qmd"), readdir(joinpath(root, "clients"); join=true)))
            record("render $(basename(qmd))", "release") do
                run(Cmd(`$quarto render $qmd --output-dir $qmd_out`; dir=root))
                "rendered"
            end
        end
    end
end

report = Dict(
    "format" => "hopf-diagram-as-code/local-validation/1",
    "generated_at" => string(now()),
    "root" => root,
    "records" => records,
)
open(joinpath(run_dir, "report.toml"), "w") do io
    TOML.print(io, report; sorted=true)
    println(io)
end

open(joinpath(run_dir, "report.md"), "w") do io
    println(io, "# Local validation report")
    println(io)
    println(io, "- Root: `$(root)`")
    println(io, "- Run directory: `$(run_dir)`")
    println(io)
    println(io, "| Check | Requirement | Status | Detail |")
    println(io, "|---|---|---|---|")
    for item in records
        detail = replace(item["detail"], "\n" => "<br>", "|" => "\\|")
        println(io, "| $(item["name"]) | $(item["requirement"]) | $(item["status"]) | $(detail) |")
    end
end

println("Validation report: ", joinpath(run_dir, "report.md"))
mandatory_failed = any(r -> r["requirement"] == "mandatory" && r["status"] != "PASS", records)
release_open = any(r -> r["requirement"] == "release" && r["status"] != "PASS", records)
mandatory_failed && exit(1)
release_open && exit(2)
