# Validation strategy and verification organization

## Verification objective

The primary question is not whether a generated image resembles a paper screenshot. It is whether every generated and lowered artifact is a faithful derivation of the same Tensor IR.

The validation matrix crosses five representations:

| Representation | Required invariant |
|---|---|
| Tensor IR | connectivity, direction, owner cycles, boundary cycle |
| Catlab ACSet | owner/edge/end incidence, source/target, mate, successor |
| Geometry | Tensor-IR hash, vertex cyclic incidence, boundary convention |
| SVG/TikZ | current hashes, deterministic source, readable labels |
| Alg IR | local leg order, free/summed edges, basis/provider convention |

## Static validation

`scripts/static_validate.py` checks without Julia:

- required files and formats;
- `Project.toml` syntax;
- source include closure;
- QMD front matter and `engine: julia`;
- absence of LaTeX-native math delimiters in exported Markdown/QMD;
- absence of legacy named-port and layout-hint tokens in `src/`;
- presence and hashes of golden reference files;
- approximate Julia lexical balance;
- ZIP-ready source manifest.

Static success does not imply that Julia code has loaded or tests have run.

## Julia unit tests

The test suite covers:

- edge-end parsing and owner distinction;
- HG5 exact connectivity and cycles;
- rejection of geometry keys in Tensor IR metadata;
- all reference/full axiom equations and external-arity equality;
- open-boundary input/output derivation and exact boundary flow word;
- west anchor and complete boundary-cycle realization in cyclic-circle view;
- local leg order for $M$ and $\Delta$;
- explicit rejection of $0\to2$ ambiguity;
- exact verification of every Hopf law on $\mathbb C[C_2]$-style integer structure tables;
- actual invertible basis transformation, changed component arrays, unchanged Tensor-IR hash;
- deterministic geometry;
- geometric realization of vertex cyclic incidence;
- deterministic SVG/TikZ and stale-geometry rejection;
- TOML round-trip;
- Catlab ACSet direction, mate, and successor preservation.

## Golden reference

The exact uploaded reference is preserved in `golden/axiom_of_M.reference.pdf`; PNG and panel crops are derived for review. Their SHA-256 values are checked.

The golden image supplies the correct operator diagrams. It is not used for a pixel-distance pass/fail threshold. A local review contact sheet may place generated diagrams beside crops so a human can detect missing operators, reversed cyclic order, or unreadable routes.

## Algebraic cross-check

`cyclic_group_algebra_provider(2)` supplies exact integer structure tensors. For every equation, the evaluator computes both sides in the same ordered external component space and requires exact equality.

This catches a mismatch between:

- a vertex’s stored cycle;
- `local_leg_order`;
- provider array axes;
- boundary free-index order.

It is stronger than merely checking array shapes.

## Renderer semantic gate

For every rendered reference diagram:

```julia
geometry = layout_diagram(diagram)
throw_if_errors(validate_geometry(diagram, geometry))
```

The gate verifies every vertex cycle. A cleanly compiled PDF that fails this check is rejected.

## Dynamic local validation

Run:

```bash
julia --startup-file=no --project=. scripts/validate_local.jl --render-qmd
```

The script must create a fresh `validation/run_<timestamp>/` directory and record:

- Julia executable and version;
- OS and architecture;
- `Pkg.status()`;
- Catlab version through the Manifest;
- Quarto version or explicit `SKIP`;
- LuaLaTeX version or explicit `SKIP`;
- `Pkg.test()` exit status;
- QMD render status;
- generated artifact hashes.

A missing external tool is a `SKIP`, never a pass.

## Verification roles

### Package maintainer

Owns Julia loadability, dependency resolution, serialization migration, deterministic output, and release reports.

### Diagram-semantics reviewer

Owns operator identity, edge connectivity, direction, vertex cyclic incidence, and outer-boundary cycle. Reviews code or TOML, not only pictures.

### Algebra reviewer

Owns provider axis order, basis ordering, structure constants, coefficient ring, and exact component equalities.

### Publication reviewer

Owns readability at final scale, clipping, label placement, arrow visibility, and parent-document integration. Does not alter semantic source to improve aesthetics.

### Topology integration reviewer

Becomes active only after the Hopf benchmark passes. Owns o-data-to-Tensor-IR lowering and ensures topology data are not reconstructed from diagrams.

## Release gate

A release is blocked by any of:

- unrun `Pkg.test()`;
- failed cyclic-incidence geometry checks;
- stale artifact hashes;
- missing exact algebra regression;
- legacy named-port fields in authoritative source;
- per-diagram geometry embedded in Tensor IR;
- an undocumented provider axis permutation;
- claiming successful Quarto/LaTeX validation when the tool was absent;
- reusing an old output directory without proving all reviewed files were replaced.
