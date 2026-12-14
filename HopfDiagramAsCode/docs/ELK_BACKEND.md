# ELK preview backend

## Scope and recovered requirements

This backend draws the existing Hopf axiom Tensor IR, with structure-constant
factors supplied by its Julia Alg IR. It does not reconstruct a tensor network
from an o-graph. Each equation side is an independent diagram.

Source conversations: [CatlabでのTN実装](https://chatgpt.com/c/6a979531-857c-83e8-8a9f-8bae5b35b2a5)
and [CatLab可视化方法](https://chatgpt.com/c/6a9e3f23-61b4-83ee-8204-361521104098).
The owner's September 3 statements distinguish Tensor IR from Alg IR by basis
dependence, require the outer cyclic incidence, and permit a true-left rendering
anchor without requiring exact tensorand coordinates. Later discussion requests
reuse of a mature layout engine. Historical assistant proposals are design
background, not independently verified implementation claims.

The existing `DECISIONS.md` and `OPEN_BOUNDARY_CONVENTION.md` remain authoritative
for the data model. Canonical identities are actual `edge.from` / `edge.to` ends.
Named ELK ports are disposable rendering addresses, not new mathematical data.
Coordinates, port sides and routing points belong only to the backend.

## Acceptance

- Preserve directed connectivity, exact edge-end ownership, operator arity,
  and local CCW cyclic incidence.
- An open edge ends on an undrawn outer boundary, not a tensor vertex. Preserve
  distinct external endpoints and their rooted CCW cycle. The first boundary
  end is the true-left anchor. HG5 has `[x.from,y.from,b.to,a.to]`, giving
  input order `[x,y]` and output order `[a,b]`.
- Boundary-to-boundary identity wires remain wires, with two external ends.
  The empty scalar diagram is a different case. An identity wire denotes a
  Kronecker constraint between external indices, not an unconstrained scalar 1.
- Structure-constant axes remain `(inputs..., outputs...)`; contraction sums
  only internal edges. Free indices remain visible on open edges.
- ELK owns node placement and wire routes. SVG presentation paints returned
  coordinates and routes. Crossings do not introduce tensor vertices.
- Recover cyclic orders and endpoints from returned geometry; do not certify a
  drawing merely by checking the unchanged input JSON. Negative checks must
  reject missing boundary ends, reversed/swapped local order and wrong routes.

The initial finite benchmark is the 24 sides of `full_hopf_axioms()`, including
identity wires, disconnected unit/counit diagrams and the crossed HG5 network.
This does not certify arbitrary directed ribbon graphs, global planar embedding,
or mathematical truth of general Hopf identities by finite numerical examples.

## Engine contract

ELK's [port constraints](https://eclipse.dev/elk/reference/options/org-eclipse-elk-portConstraints.html)
and [JSON model](https://eclipse.dev/elk/documentation/tooldevelopers/graphdatastructure/jsonformat.html)
provide the external geometry interface. The backend pins its npm dependency in
`web/package-lock.json`. The Julia exporter uses the existing package environment
and existing axiom constructors rather than duplicating fixtures in JavaScript.
