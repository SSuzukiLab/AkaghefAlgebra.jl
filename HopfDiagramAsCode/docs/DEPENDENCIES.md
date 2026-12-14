# Dependencies

## Julia dependencies

| Package | Project compatibility | Role |
|---|---:|---|
| Julia | `1.10` | language and package runtime; compatibility admits later Julia 1.x releases |
| Catlab.jl | `0.17` | custom ACSet projection for owners, edges, ends, mate, direction, and cyclic successor |
| JSON3.jl | `1` | canonical semantic hashing |
| LinearAlgebra | standard library | exact/general change-of-basis matrix inversion |
| OrderedCollections.jl | `1` | deterministic insertion and export order |
| SHA | standard library | semantic and document fingerprints |
| TOML | standard library | human-readable persistence |
| UUIDs | standard library | available for future external IDs; core fixtures use stable symbols |
| Printf | standard library | deterministic numeric formatting |
| Dates | standard library | validation and artifact timestamps |

The official Catlab release checked at specification time is 0.17.6, and the project accepts the 0.17 series; and the project isolates Catlab-specific code in `catlab_adapter.jl`. A local `Manifest.toml` must be generated and committed only after dynamic validation.

## External tools

| Tool | Requirement | Role |
|---|---|---|
| Quarto | required for client-document validation | executes `.qmd` using `engine: julia` |
| LuaLaTeX | required for publication validation | compiles standalone TikZ |
| TeX packages `tikz`, `amsmath`, `amssymb`, `standalone` | required with LuaLaTeX | vector figure output |
| `pdftoppm` | recommended | review rasterization and contact sheets |
| Graphviz | optional | comparison/debug tooling only; core renderer is native |
| Git | recommended | source history and clean-worktree release evidence |

Quarto’s native Julia engine is chosen instead of an IJulia-kernel dependency. The client explicitly activates the package environment.

## Dependency policy

- No plotting framework is required for core preview; SVG is emitted directly.
- No Catlab part number is persisted.
- No Graphviz geometry is authoritative.
- No external tool absence is hidden by a pass status.
- Version changes require rerunning semantic, geometry, serialization, and publication tests.
