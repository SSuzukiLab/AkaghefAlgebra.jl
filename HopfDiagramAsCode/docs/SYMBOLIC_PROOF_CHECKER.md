# Symbolic proof checker: phase 1

## Trust boundary

The proof kernel rewrites `TensorDiagram` values.  A rule is identified by two
diagrams; prose and formula strings are not part of the rule and are never
consulted during replay.

The only phase-1 base rules are the twelve equations returned by
`full_hopf_axioms()`.  `cocommutative` and `commutative` are named assumptions,
not base rules.  Every reusable lemma is a derived rule whose certificate is
replayed before registration and again when the rule is consumed.

Exact finite-dimensional evaluation is a registration diagnostic.  It can
reject a bad rule but cannot establish a theorem.  The default gate uses the
group algebra of `C2` and Sweedler's four-dimensional Hopf algebra `H4`; the
latter is noncommutative and has `S^2(x)=-x`.  Rules with assumptions are tested
only on providers satisfying those assumptions, and non-applicable providers
remain explicit in the report.

## Equality and matching semantics

Matching uses **leg-order-preserving directed port-graph isomorphism**, not
ribbon-graph isomorphism.

- Vertex labels and directed connectivity must agree.
- Input and output tensor-leg positions derived by `local_leg_order` must
  agree.
- The ordered external input/output interface must agree.
- Vertex identifiers, edge identifiers, Cartesian geometry, and the rooted
  serialization of a cyclic incidence are not equality data once the same
  tensor-leg order has been derived.

This is the appropriate phase-1 equality for diagrams in the symmetric
monoidal category `Vect`: a drawn crossing records symmetry through
connectivity, not an over/under or ribbon feature.  Requiring the full cyclic
rotation system would incorrectly make drawing embeddings part of an
algebraic equality.  The original cyclic incidences remain authoritative in
`TensorDiagram` for deterministic drawing and the existing combinatorial
rendering acceptance gate; rewriting reconstructs a valid cyclic incidence for
new vertices and preserves all incidences outside the rewritten region.

An occurrence is recorded by explicit pattern-to-host vertex and edge maps and
an ordered boundary-interface map.  Replacement removes exactly that region,
copies the opposite rule side with fresh deterministic identifiers, reconnects
the ordered interface, and must pass `validate_diagram`.  A wire-only side is
supported, so unit/counit rules can splice a subgraph into one edge or contract
it back to one edge.

## Certificates and replay

Each `ProofStep` records:

- registered rule identifier;
- forward or reverse direction;
- explicit occurrence location;
- ordered interface map;
- relabeling-invariant before/after digests.

`replay_certificate` independently checks rule registration, declared
assumptions, derived-rule certificates, the occurrence and interface, the
result digest, diagram validity, and the final endpoint up to the equality
semantics above.  JSON uses schema `hopf-diagram-proof/1` and contains the
initial and expected-final diagrams plus all steps.

Run one saved certificate in a fresh Julia process with:

```powershell
C:/Users/Akaghef/.julia/juliaup/julia-1.12.6+0.x64.w64.mingw32/bin/julia.exe `
  --startup-file=no --pkgimages=no `
  --project=threads/PJ260902/code/HopfDiagramAsCode `
  threads/PJ260902/code/HopfDiagramAsCode/scripts/replay_proof.jl `
  threads/PJ260902/code/HopfDiagramAsCode/generated/phase1/antipode_unit/certificate.json
```

## Symbolic components and proof rendering

`lower_to_symbolic_alg_ir` does not accept a provider or dimension.  It emits
abstract contractions in the package convention using `M`, `\Delta`, `S`,
`\eta`, and `\varepsilon`.  Numeric substitution remains a separate Alg-IR
operation.

`write_proof_artifacts` first replays the certificate, then writes highlighted
per-state SVGs, a master equality-sequence SVG, a standalone TikZ/LaTeX proof
document, symbolic component LaTeX, and the certificate.  Highlighting is
presentation data only.  Every state still goes through the ordinary layout
and cyclic-incidence validation path.

Generate all phase-1 artifacts with:

```powershell
C:/Users/Akaghef/.julia/juliaup/julia-1.12.6+0.x64.w64.mingw32/bin/julia.exe `
  --startup-file=no --pkgimages=no `
  --project=threads/PJ260902/code/HopfDiagramAsCode `
  threads/PJ260902/code/HopfDiagramAsCode/scripts/generate_phase1_calibrations.jl
```

## Historical phase-2 extension boundary

The paragraph below describes the phase-1 state. Typed `U`, `A`, `D`,
`V`, and `Vstar` wires and the Area2 universal bead construction are now
implemented; current replay scope and limitations are recorded in
[`AREA2_RT_MACHINE_VERIFICATION.md`](AREA2_RT_MACHINE_VERIFICATION.md).
The relative tensor product `tensor_A` remains outside this package's
current matcher.

The kernel and certificate schema can already carry additional registered
operators and rules.  Phase 2 still needs explicit design and implementation
for:

- typed object labels distinguishing `U`, `A=U^*`, and tensor products;
- ordered ports and structure tensors for pairing/evaluation and coevaluation;
- the smash-product operator and source/target maps;
- a representation of the canonical element `W` that does not insert a basis
  into Tensor IR;
- a deliberate choice between quotient-aware matching for `tensor_A` and
  explicit balancing rewrites.

The current matcher assumes one untyped wire object and at most one outer
boundary.  It must not encode `tensor_A` by silently treating it as the ordinary
tensor product.  No completeness, termination, decidability, or automated
proof-search claim is made.
