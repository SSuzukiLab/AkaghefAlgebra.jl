# Public API

## Construct a diagram

```julia
d = new_diagram(:example)
add_vertex!(d, :m, :M)
add_edge!(d, :x, boundary_owner(), vertex_owner(:m))
add_edge!(d, :y, boundary_owner(), vertex_owner(:m))
add_edge!(d, :o, vertex_owner(:m), boundary_owner())
set_cyclic_incidence!(d, :m,
    [from_end(:o), to_end(:x), to_end(:y)])
set_boundary_cycle!(d, :outer,
    [from_end(:x), from_end(:y), to_end(:o)])
assert_valid(d)
```

## Reference theory

```julia
reference = axiom_of_M_reference_suite()
full = full_hopf_axioms()
hg5 = equation(full, :delta_multiplicativity)
```

Validation:

```julia
validate_equation(hg5)
validate_axiom_suite(full)
```

## Inspect leg order

```julia
local_leg_order(hg5.rhs.diagram, :dx)
boundary_flow_pattern(hg5.rhs.diagram)
boundary_leg_order(hg5.rhs.diagram)
geometric_boundary_cycle(hg5.rhs.diagram, cyclic_geometry)
```

Use `input_edges` and `output_edges` to return edge IDs.

## Render one diagram

```julia
doc = hg5.rhs
geometry = layout_diagram(doc.diagram, LayoutConfig(boundary_mode=:flow))
throw_if_errors(validate_geometry(doc.diagram, geometry))
write_svg("out/hg5_rhs.svg", doc, geometry)
write_tikz("out/hg5_rhs.tikz", doc, geometry)
write_standalone_tex("out/hg5_rhs.tex", doc, geometry)
```

No equation-rendering API is supplied.

## Presentation annotation

```julia
doc = document(clone_diagram(hg5.lhs.diagram))
annotate_edge!(doc, :xy, "1")
override_vertex_label!(doc, :m, "M")
```

Presentation changes affect `document_hash` but not `semantic_hash`.
`validate_document` rejects labels that refer to missing edges or vertices.

## Persistence

```julia
save_toml("out/hg5_rhs.toml", hg5.rhs)
loaded = load_toml("out/hg5_rhs.toml")
@assert semantic_hash(loaded.diagram) == semantic_hash(hg5.rhs.diagram)
```

## Alg provider and lowering

```julia
provider = cyclic_group_algebra_provider(2)
P = Rational{Int}[1 1; 0 1]
changed = change_basis(provider, P, :sheared_basis)
ir = lower_to_alg_ir(hg5.rhs.diagram, provider)
println(alg_ir_latex(ir))
value = evaluate_alg_ir(ir, provider)
```

Verify the complete suite:

```julia
results = verify_axiom_suite(full_hopf_axioms(), provider)
@assert all(values(results))
```

## Catlab projection

```julia
projection = to_catlab(hg5.rhs.diagram)
diagnostics = validate_catlab_projection(hg5.rhs.diagram, projection)
throw_if_errors(diagnostics)
```

Stable identifiers remain in the dictionaries of `CatlabProjection`; ACSet part numbers are transient.
