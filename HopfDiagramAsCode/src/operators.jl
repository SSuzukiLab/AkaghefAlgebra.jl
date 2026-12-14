struct OperatorSpec
    name::Symbol
    nin::Int
    nout::Int
    input_objects::Vector{Symbol}
    output_objects::Vector{Symbol}
    latex_label::String
    unicode_label::String
    component_symbol::String
    leg_order_policy::Symbol
    metadata::Dict{String,Any}
end

function OperatorSpec(name::Symbol, nin::Integer, nout::Integer;
                      input_objects=fill(:U, Int(nin)),
                      output_objects=fill(:U, Int(nout)),
                      latex_label::AbstractString=String(name),
                      unicode_label::AbstractString=String(name),
                      component_symbol::AbstractString=String(name),
                      leg_order_policy::Symbol=:singleton_anchor,
                      metadata=Dict{String,Any}())
    nin >= 0 || throw(ArgumentError("nin must be nonnegative"))
    nout >= 0 || throw(ArgumentError("nout must be nonnegative"))
    inputs = Symbol.(collect(input_objects))
    outputs = Symbol.(collect(output_objects))
    length(inputs) == nin || throw(ArgumentError(
        "input object count must equal nin"))
    length(outputs) == nout || throw(ArgumentError(
        "output object count must equal nout"))
    return OperatorSpec(
        name,
        Int(nin),
        Int(nout),
        inputs,
        outputs,
        String(latex_label),
        String(unicode_label),
        String(component_symbol),
        leg_order_policy,
        Dict{String,Any}(string(k) => v for (k, v) in pairs(metadata)),
    )
end

mutable struct OperatorRegistry
    specs::OrderedDict{Symbol,OperatorSpec}
end

OperatorRegistry() = OperatorRegistry(OrderedDict{Symbol,OperatorSpec}())

function register!(registry::OperatorRegistry, spec::OperatorSpec; replace::Bool=false)
    if haskey(registry.specs, spec.name) && !replace
        throw(ArgumentError("operator $(spec.name) is already registered"))
    end
    registry.specs[spec.name] = spec
    return registry
end

has_operator(registry::OperatorRegistry, name::Symbol) = haskey(registry.specs, name)

function operator_spec(registry::OperatorRegistry, name::Symbol)
    has_operator(registry, name) || throw(KeyError(name))
    return registry.specs[name]
end

function standard_hopf_registry()
    registry = OperatorRegistry()

    register!(registry, OperatorSpec(
        :M, 2, 1;
        latex_label="M",
        unicode_label="M",
        component_symbol="M",
    ))
    register!(registry, OperatorSpec(
        :Delta, 1, 2;
        latex_label="\\Delta",
        unicode_label="Δ",
        component_symbol="\\Delta",
    ))
    register!(registry, OperatorSpec(
        :S, 1, 1;
        latex_label="S",
        unicode_label="S",
        component_symbol="S",
    ))
    register!(registry, OperatorSpec(
        :Eta, 0, 1;
        latex_label="1",
        unicode_label="1",
        component_symbol="\\eta",
    ))
    register!(registry, OperatorSpec(
        :Epsilon, 1, 0;
        latex_label="\\varepsilon",
        unicode_label="ε",
        component_symbol="\\varepsilon",
    ))

    # 0 -> n and n -> 0 with n > 1 are intentionally not registered in v0.1.
    # Their tensorand order cannot be recovered from direction plus a cyclic order
    # without an additional distinguished flag or scalar-to-tensor convention.
    return registry
end

"""
    register_rigid_duality!(registry)

Register the four oriented cup/cap operators used by the typed tangle adapter.
Their tensorand order is semantic data, so these operators require explicit
ordered ports rather than the direction-derived singleton anchor.
"""
function register_rigid_duality!(registry::OperatorRegistry)
    specs = (
        OperatorSpec(:CupLeft, 0, 2;
            latex_label="u^{\\leftarrow}", unicode_label="u←",
            component_symbol="u^{\\leftarrow}", leg_order_policy=:explicit_ports),
        OperatorSpec(:CupRight, 0, 2;
            latex_label="u^{\\rightarrow}", unicode_label="u→",
            component_symbol="u^{\\rightarrow}", leg_order_policy=:explicit_ports),
        OperatorSpec(:CapLeft, 2, 0;
            latex_label="n^{\\leftarrow}", unicode_label="n←",
            component_symbol="n^{\\leftarrow}", leg_order_policy=:explicit_ports),
        OperatorSpec(:CapRight, 2, 0;
            latex_label="n^{\\rightarrow}", unicode_label="n→",
            component_symbol="n^{\\rightarrow}", leg_order_policy=:explicit_ports),
    )
    for spec in specs
        register!(registry, spec)
    end
    return registry
end

rigid_hopf_registry() = register_rigid_duality!(standard_hopf_registry())
