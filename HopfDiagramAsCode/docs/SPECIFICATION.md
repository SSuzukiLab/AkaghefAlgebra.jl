# Hopf Diagram as Code — Normative Specification

## Status and scope

This document specifies version 0.1 of a Julia implementation for encoding, validating, plotting, publishing, and algebraically interpreting Hopf-algebra string diagrams.

The first acceptance target is the user-supplied Hopf-axiom figure in `golden/axiom_of_M.reference.pdf`. The system generates each diagram appearing on either side of an equality. Drawing equality signs, arranging an equality chain, and general page composition are document-layout tasks and are explicitly outside the core renderer.

Version 0.1 is deliberately narrower than the eventual o-graph pipeline. It validates the representation and renderer on small diagrams with a known answer before any o-data-to-TN compiler is accepted.

## Design objective

The source of truth is neither TikZ nor Cartesian geometry. It is a basis-independent directed tensor diagram carrying the cyclic incidence of actual edge ends.

$$
D=(V,E,s,t,C_V,C_{\partial},\Omega).
$$

Here:

- $V$ is the finite set of operator vertices;
- $E$ is the finite set of directed edges;
- $s,t:E\to V\sqcup\partial V$ are source and target owners;
- $C_V(v)$ is the counterclockwise cyclic incidence of the edge ends owned by $v$;
- $C_{\partial}$ is the counterclockwise cyclic incidence of open edge ends on the outer boundary;
- $\Omega$ maps each vertex to an abstract operator such as $M$, $\Delta$, $S$, $\eta$, or $\varepsilon$.

An edge end is identified by the pair consisting of an edge ID and one of the two roles `from` or `to`. The canonical notation is therefore `w.from` or `w.to`. A loop contributes both ends to the same owner and is still unambiguous.

## Layer boundary

The first classification question for every datum is:

> Does this datum change when the basis of the Hopf algebra is changed?

If yes, it belongs to Alg IR. If no, a second question is asked:

> Is it required to determine the abstract tensor contraction or external cyclic order?

If yes, it belongs to Tensor IR. Otherwise it belongs to Geometry or Presentation IR.

| Datum | Basis change | Needed for abstract diagram | Layer |
|---|---|---|---|
| $M,\Delta,S,\eta,\varepsilon$ | invariant | yes | Tensor theory |
| directed edge connectivity | invariant | yes | Tensor IR |
| edge-end cyclic incidence at a vertex | invariant | yes | Tensor IR |
| cyclic incidence of open edge ends | invariant | yes | Tensor IR |
| structure constants $M^k_{ij}$ | changes | yes after basis selection | Alg IR |
| structure constants $\Delta^{ij}_k$ | changes | yes after basis selection | Alg IR |
| component index assignment | changes as representation | yes after lowering | Alg IR |
| vertex coordinates | invariant | no | Geometry IR |
| curve control points | invariant | no | Geometry IR |
| edge labels such as `1` | invariant | no | Presentation IR |
| equality signs between diagrams | invariant | no | document composition |

The criterion is a responsibility boundary, not a claim that every final scalar changes under a basis change. A contracted scalar may be basis-invariant while its component-level derivation remains an Alg-IR artifact.

## Canonical Tensor IR

### Owners

There are two owner kinds:

- `VertexOwner(id)` for an operator vertex;
- `BoundaryOwner(id)` for a non-drawn boundary component.

A boundary owner is not a geometric vertex. It exists only to own open edge ends and their cyclic incidence.

### Directed edges

A `DirectedEdge` stores:

- a stable symbolic ID;
- source owner;
- target owner;
- basis-independent metadata only.

It stores no ports, no coordinates, and no path.

### Vertex cyclic incidence

A `TensorVertex` stores an operator and a vector of `EdgeEndRef` values. The vector is a rooted serialization of a counterclockwise cyclic order. It is not an angle list.

For example, the multiplication vertex in HG5 is represented by:

```julia
set_cyclic_incidence!(diagram, :m,
    [from_end(:xy), to_end(:x), to_end(:y)])
```

This says that, when read counterclockwise starting at the output edge end, the two inputs occur in the order `x`, `y`. There is no `in1`, `in2`, `out1`, or `out2` namespace.

### Outer boundary

The outer boundary stores the counterclockwise cyclic incidence of open edge ends. For HG5:

```julia
set_boundary_cycle!(diagram, :outer,
    [from_end(:x), from_end(:y), to_end(:b), to_end(:a)])
```

The first edge end is the rendering normalization anchor. In cyclic-boundary debug view, it is placed at the true-left point of the boundary. It does not assert that the corresponding tensorand must occupy one precise angle in every presentation.

Input and output roles are derived from edge direction:

- boundary source to internal owner: open input;
- internal owner to boundary target: open output.

For the standard left-to-right flow view, input order is the input subsequence in stored order, while output order is the reversed output subsequence. Thus the HG5 boundary cycle above derives:

```text
inputs  = [x, y]
outputs = [a, b]
```

### No named ports

Named ports are prohibited in the authoritative Tensor IR. They duplicate information that is already determined by actual edge connectivity and cyclic incidence. This prohibition applies to serialization, adapters, tests, and acceptance fixtures.

Allowed:

```text
w7.from
w7.to
```

Prohibited as canonical identifiers:

```text
Delta.out1
Delta.out2
M.in1
M.in2
```

A rendering or algebra adapter may use temporary local arrays of ordered legs after calling `local_leg_order`, but these temporary positions are not serialized back into Tensor IR.

## Operator registry and leg-order derivation

The registry stores operator arity and labels. Version 0.1 includes:

| Operator | Arity |
|---|---:|
| $M$ | $2\to1$ |
| $\Delta$ | $1\to2$ |
| $S$ | $1\to1$ |
| $\eta$ | $0\to1$ |
| $\varepsilon$ | $1\to0$ |

For the supported primitives, ordered tensor legs are derived mechanically:

- for $m\to1$, the unique outgoing end anchors the cycle, and the incoming ends following it counterclockwise are the input order;
- for $1\to n$, the unique incoming end anchors the cycle, and the outgoing ends following it counterclockwise are the output order;
- unary and nullary-to-unary cases are trivial.

The structure-constant provider must use exactly this order.

### Deferred ambiguity

For $0\to n$ or $n\to0$ with $n>1$, and for $m\to n$ with both $m,n>1$, direction plus an unflagged cyclic order does not determine a first tensorand. Some diagrammatic traditions use a dotted scalar-to-tensor stem or another distinguished flag, but version 0.1 does not decide this convention.

The implementation must throw `AmbiguousLegOrderError`. It must not invent a named port, silently rotate the cycle, or read a tensorand order from coordinates.

## Hopf axioms as code

A diagrammatic law is represented as `DiagramEquation(name, lhs, rhs, ...)`, where both sides are independently valid `DiagramDocument` values with the same external arity and the same input/output word around the stored outer-boundary cycle.

The reference suite contains the diagrams explicitly visible in the supplied reference:

- associativity;
- left and right unit;
- coassociativity;
- left and right counit;
- multiplicativity of $\Delta$;
- left and right antipode.

The full suite additionally contains:

- $\Delta\circ\eta=\eta\otimes\eta$;
- $\varepsilon\circ M=\varepsilon\otimes\varepsilon$;
- $\varepsilon\circ\eta=\operatorname{id}_{\mathbf 1}$.

These additional bialgebra laws are kept in the theory data even though they are not separately drawn in the supplied one-page reference.

### HG5: multiplicativity of the coproduct

The law is:

$$
\Delta\circ M
=
(M\otimes M)\circ
(\operatorname{id}\otimes\tau\otimes\operatorname{id})\circ
(\Delta\otimes\Delta).
$$

The LHS contains `M -> Delta`. The RHS contains two `Delta` vertices and two `M` vertices, with crossed connectivity:

```text
x -> Delta_x -> x1 -> M_a -> a
             -> x2 -> M_b -> b

y -> Delta_y -> y1 -> M_a
             -> y2 -> M_b
```

The symmetry is encoded by which edge connects to which vertex. It is not a command saying where two curves must cross on the page. The renderer is free to produce another mechanically determined embedding as long as connectivity, direction, and cyclic incidence are preserved.

## Alg provider contract

`AbstractHopfAlgProvider` supplies basis-dependent structure tensors only after a basis has been selected. `change_basis` supplies a reference exact transformation whose columns are new basis vectors in the old basis. It transforms input axes by the change-of-basis matrix and output axes by its inverse, then re-verifies the same diagram equations without changing any Tensor-IR hash.

The hard axis convention is `inputs_then_outputs`:

$$
M[i,j,k]=M^k_{ij},
$$

$$
\Delta[k,i,j]=\Delta^{ij}_k,
$$

$$
S[i,j]=S^j_i,
$$

$$
\eta[j]=\eta^j,
\qquad
\varepsilon[i]=\varepsilon_i.
$$

This convention must agree exactly with `local_leg_order`. A pre-existing Hopf algebra implementation with a different array convention must transpose or permute its arrays once in an adapter. The core convention is not configurable per call, because that would make silent mismatches possible.

`cyclic_group_algebra_provider(n)` is included as an exact integer regression fixture. It is not intended to replace the existing algebra library.

## Alg IR

Lowering assigns one component index to each directed edge. Internal edges become summed indices. Open edges become free indices ordered by the outer-boundary convention.

For HG5 LHS:

$$
\sum_m M^m_{ij}\Delta^{kl}_m.
$$

For HG5 RHS:

$$
\sum_{p,q,r,s}
\Delta^{pq}_i\Delta^{rs}_j
M^k_{pr}M^l_{qs}.
$$

`AlgIR` stores factors and edge identities rather than eagerly converting them to one string. The brute-force evaluator exists for low-dimensional regression only. It is exponential in the number of distinct edge indices and is not a production contraction engine.

## Mechanical layout

### Prohibited inputs

The Tensor IR and its metadata may not contain:

- `x`, `y`, `position`, or coordinates;
- rank or lane assignments;
- pins;
- waypoints;
- Bézier control points;
- per-wire manual routes.

No AI or human is allowed to specify per-diagram geometry in version 0.1.

### Layout algorithm

The version 0.1 renderer handles directed-acyclic internal graphs, which covers the Hopf-axiom benchmark. It performs:

1. deterministic topological ranking;
2. forward and backward barycentric vertical estimation;
3. deterministic within-rank separation using stable IDs as the final tie-breaker;
4. boundary placement from the stored outer cyclic incidence;
5. vertex-leg endpoint placement that realizes the stored counterclockwise incidence;
6. deterministic cubic Bézier routing.

Trace and cycle layout is intentionally deferred until the axiom benchmark is green. The core must fail explicitly on a directed internal cycle rather than silently drawing a misleading feedback track.

### Boundary views

Two global modes are available:

- `:flow`: open inputs on the left and outputs on the right; used for Hopf axioms;
- `:cyclic_circle`: first open edge end at true left and all open ends placed around an ellipse in stored cyclic order; used to debug the boundary semantics.

These are global rendering policies, not per-diagram hints.

### Geometric semantic validation

`validate_geometry` checks that generated edge-end positions realize every stored vertex cyclic incidence. In flow view it also checks left-to-right input/output separation and boundary order. In cyclic-circle view it checks the west anchor.

This is the renderer’s hard semantic acceptance gate. It tests the generated geometry against the Tensor IR, not against the reference image’s pixel coordinates.

## SVG and TikZ

Both backends consume `DiagramDocument + DiagramGeometry` and verify the Tensor-IR hash before export. A stale geometry is rejected.

Generated files include:

- a direct-edit prohibition;
- Tensor-IR SHA-256;
- document SHA-256 where supported;
- package version.

The operators are rendered as labels on the strands, matching the semantic role of the reference figure. They are not forced into circuit-style boxes or a triangular $\Delta$ glyph.

Equality signs are absent from both core backends by design.

## Catlab integration

The package-owned model is projected to a custom Catlab ACSet containing:

- owner parts;
- edge parts;
- edge-end parts;
- owner and edge incidence;
- explicit source and target edge ends;
- the mate involution;
- the cyclic-successor map.

Stable IDs remain in side maps held by `CatlabProjection`. Catlab part numbers are transient and may not be serialized as research identifiers.

Catlab is used for categorical/combinatorial interoperability and future graph algorithms. The package does not delegate the authoritative schema, basis-dependent algebra, or publication contract to Catlab internals.

## Persistence

`save_toml` writes a human-readable document containing operators, vertices, directed edges, edge-end cycles, presentation labels, and a Tensor-IR hash. `load_toml` revalidates the document and rejects a mismatched stored hash.

A TOML file can be chosen as a project-level source of truth, but generated TikZ, SVG, PDF, and layout geometry remain derived artifacts.

## Validation profiles and release gates

A diagram is valid only when:

- owner IDs are collision-free;
- all edge owners exist;
- every edge end occurs exactly once in the cycle of its owner;
- every cycle contains exactly the incident edge ends of that owner;
- edge-end side agrees with edge direction;
- each operator’s incoming/outgoing degree matches the registry;
- `local_leg_order` is unambiguous for every vertex;
- Tensor-IR metadata contains no layout keys.

An equation is valid only when both diagrams are valid and their external input/output arities match.

A local release is accepted only when:

- `Pkg.test()` passes;
- every reference and full-suite equation validates;
- exact evaluation on the cyclic-group algebra fixture verifies all Hopf laws;
- generated geometry passes `validate_geometry`;
- TOML round-trip preserves semantic and document hashes;
- Catlab projection preserves owner, edge, end, source, target, mate, and successor maps;
- SVG and TikZ generation are byte-deterministic under a fixed environment;
- standalone TikZ compiles locally;
- all QMD clients render top-to-bottom;
- generated artifacts are written into a fresh run directory with tool versions and hashes.

The supplied correct image remains a human-readable ground truth for operator vocabulary and semantics. Pixel resemblance is not a hard gate. Readability is reviewed separately: labels must not be occluded, arrows must remain legible, and unrelated lines must not look joined.

## Non-goals of version 0.1

- rendering equality signs or whole equation chains;
- exact reproduction of the paper’s Cartesian coordinates;
- generic o-graph lowering;
- directed-cycle and trace layout;
- $0\to n$ or $n\to0$ tensorand disambiguation for $n>1$;
- generic diagram-isomorphism canonicalization;
- automatic proof of Hopf laws;
- production-scale tensor contraction;
- use of genus, planarity, or Tutte embedding as an acceptance gate.

These are explicit scope boundaries, not undecided implementation details. The only deliberately open mathematical convention is the deferred multi-leg all-in/all-out tensorand problem.
