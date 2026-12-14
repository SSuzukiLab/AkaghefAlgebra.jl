# Fixed design decisions

This file is a compact, normative decision ledger. Items listed here are not implementation options for the local worker.

## Scope and benchmark

- The first benchmark is the supplied Hopf-algebra axiom sheet.
- A full o-graph is not the first implementation target.
- Each side of each law is rendered independently.
- Equality signs and whole-page equation composition are outside the core renderer.
- The exact reference PDF is preserved under `golden/` and is never reconstructed from screenshots.

## Language and client

- Reusable implementation language: Julia.
- Research/client layer: Quarto `.qmd` with `engine: julia`.
- Human-authored reusable algorithms do not live in QMD code cells.
- Catlab is an adapter/interoperability dependency, not the owner of persistent identifiers.

## Tensor IR

- Canonical edge-end identifiers are exactly `<edge>.from` and `<edge>.to`.
- Authoritative named ports such as `in1`, `in2`, `out1`, and `out2` are forbidden.
- Tensor IR stores abstract operators, directed connectivity, local CCW cyclic incidence, and outer-boundary CCW cyclic incidence.
- The boundary is a non-drawn owner, not a drawable virtual vertex.
- Per-diagram coordinates, rank hints, pins, waypoints, and control points are forbidden in Tensor IR and metadata.
- Diagram isomorphism/canonical relabeling is not a release requirement.

## Local tensor-leg order

- `M:2->1`: the unique output anchors the cyclic order; following incoming ends define input order.
- `Delta:1->2`: the unique input anchors the cyclic order; following outgoing ends define output order.
- `S:1->1`, `Eta:0->1`, and `Epsilon:1->0` are unambiguous.
- `0->n` and `n->0` for `n>1`, and `m->n` with both sides greater than one, are rejected with `AmbiguousLegOrderError`.
- The deferred case is not solved by edge-ID sorting, geometry, or reintroduced port names.
- bug: (2026-12-14) The line above on `0->n` and `n->0` contradicts the behaviour. Commit "Implement Selinger right-duality checkpoint" (2026-09-15) added the `:explicit_ports` policy and `set_port_order!` (`src/leg_order.jl`), which register such operators with an explicit edge-end order; PJ260911 and PJ260922 rely on it. `SPECIFICATION.md` and `SPECIFICATION_JA.md` state the same rejection. The policy is not yet recorded as a decision.
- bug: (2026-12-14) `set_port_order!` stores the explicit order as edge-end strings in untyped vertex `metadata`, and `_explicit_leg_order` parses them back with `parse_edge_end` in operational code. `SPECIFICATION_JA.md` restricts text parsing to serialization boundaries and requires typed `EdgeEndRef` and `OwnerRef` at runtime.

## Open boundary

- The stored outer cycle is rooted for rendering by its first edge end.
- Cyclic debug view places that first end at true left.
- Standard flow view places inputs left and outputs right.
- Input order is the input subsequence in stored order.
- Output order is the reverse of the output subsequence.
- An equation boundary match requires equal arity and equal input/output flow word around the stored cycle.
- Exact external angles and strict tensorand placement beyond this convention are not source data.

## IR boundary

- The primary test is: does a datum change under basis change?
- Basis-independent diagram data belongs to Tensor IR.
- Structure constants, component indices, and basis identifiers belong to Alg IR.
- Coordinates and paths belong to Geometry IR.
- Labels, edge annotations, font, and line style belong to Presentation IR.
- Tensor-IR leg order and provider array-axis order must match exactly.

## Algebra provider

- Array axes are always all inputs followed by all outputs.
- `M[i,j,k] = M^k_ij`.
- `Delta[k,i,j] = Delta^ij_k`.
- `S[i,j] = S^j_i`.
- `Eta[j] = eta^j` and `Epsilon[i] = epsilon_i`.
- Existing Hopf-algebra code remains authoritative; one adapter normalizes its arrays.
- The bundle includes a C2 exact fixture and an actual rational basis-change implementation for validation.

## Rendering

- Layout is deterministic and mechanically derived.
- Only global renderer parameters are allowed.
- Hard semantic acceptance is connectivity, direction, and cyclic-incidence preservation.
- Pixel similarity, drawing genus, observed crossings, planarity, and Tutte output are not hard semantic gates.
- Graphviz is optional debug/comparison tooling; the core preview is native SVG.
- Generated TikZ is a derived artifact and must not be edited directly.

## Validation and release

- Static validation and an independent exact Python/Fraction algebra cross-check run in the bundle-creation environment.
- Julia package loading, `Pkg.test`, Catlab execution, QMD execution, and generated TikZ compilation are local dynamic gates.
- PASS, FAIL, and SKIP are distinct; a skipped release tool is not a pass.
- Every validation run writes to a fresh timestamped directory and records commands, versions, paths, and hashes.
- Integration into the existing repository begins only after the standalone benchmark is green.
