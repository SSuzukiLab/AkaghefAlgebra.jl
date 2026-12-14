struct Diagnostic
    code::Symbol
    severity::Symbol
    message::String
    location::String
    context::Dict{String,Any}
end

function Diagnostic(code::Symbol, severity::Symbol, message::AbstractString;
                    location::AbstractString="",
                    context=Dict{String,Any}())
    severity in (:info, :warning, :error) ||
        throw(ArgumentError("severity must be :info, :warning, or :error"))
    return Diagnostic(
        code,
        severity,
        String(message),
        String(location),
        Dict{String,Any}(string(k) => v for (k, v) in pairs(context)),
    )
end

has_errors(ds::AbstractVector{Diagnostic}) = any(d -> d.severity === :error, ds)

function Base.show(io::IO, d::Diagnostic)
    location = isempty(d.location) ? "" : " @ " * d.location
    print(io, uppercase(String(d.severity)), " [", d.code, "]", location, ": ", d.message)
end

abstract type DiagramError <: Exception end

struct ValidationFailure <: DiagramError
    diagnostics::Vector{Diagnostic}
end

function Base.showerror(io::IO, err::ValidationFailure)
    errors = filter(d -> d.severity === :error, err.diagnostics)
    println(io, "diagram validation failed with $(length(errors)) error(s)")
    for d in errors
        println(io, "  ", d)
    end
end

struct AmbiguousLegOrderError <: DiagramError
    vertex::Symbol
    operation::Symbol
    nin::Int
    nout::Int
    reason::String
end

function Base.showerror(io::IO, err::AmbiguousLegOrderError)
    print(
        io,
        "cannot derive tensorand order for vertex ", err.vertex,
        " (", err.operation, ": ", err.nin, " -> ", err.nout, "): ",
        err.reason,
    )
end

function throw_if_errors(ds::AbstractVector{Diagnostic})
    has_errors(ds) && throw(ValidationFailure(collect(ds)))
    return ds
end
