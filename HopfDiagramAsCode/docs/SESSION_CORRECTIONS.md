# Claude session: failure analysis and corrective doctrine

## Purpose

This document records the design errors exposed by the supplied Claude Code session export and turns them into enforceable engineering rules. The purpose is not to blame one model or worker. The failure arose because the task mixed several layers and because earlier specifications rewarded self-consistency without first fixing the correct semantic target.

## Initial task was too large

The session began by asking an unvalidated system to reproduce a full MST/o-graph-derived tensor network. That task simultaneously required:

- identifying whether the target was the o-graph or the post-replacement tensor network;
- decoding local MST replacement rules;
- preserving edge order at operators;
- laying out cycles and crossings;
- matching glyph conventions;
- compiling TikZ;
- numerically evaluating an invariant.

Several numerical tests passed while the drawing was still conceptually wrong. The problem was not merely a weak renderer. The benchmark did not isolate the layer that had failed.

The correction is a staged progression:

$$
\text{Hopf axiom diagrams}
\to
\text{local MST replacement}
\to
\text{small composed TN}
\to
\text{o-data lowering}.
$$

The first stage has a small, supplied, correct figure and exercises the necessary primitives without the topology compiler.

## Confusion between o-graph and tensor network

At one point the generated object was judged as though drawing the original o-graph were sufficient. The actual target was the tensor network obtained after replacing crossings by Hopf-algebra operations. The correction is an explicit authority chain:

```text
o-data / o-graph source
  -> local replacement compiler
  -> Tensor IR
  -> geometry
  -> SVG/TikZ
```

Each artifact records its source layer. A topology view and a tensor view may not share an ambiguous `diagram` label in tests or filenames.

## Named-port debt

The session introduced labels such as `in1`, `out1`, and `out2`, then tried to infer or standardize them by inspecting angles in generated images. This created contradictions between instances of the same operator and turned a connection problem into an artificial port-naming problem.

The user’s correction was decisive: the intended order is determined by the actual connected edges. The canonical representation therefore stores:

```text
edge_id.from
edge_id.to
```

and the cyclic order of those ends at each owner. Named ports are deleted from the authoritative model.

This is more robust for loops and parallel edges, because both ends remain distinct even when their owners are equal.

## Boundary represented as a drawable vertex

The previous model collapsed all open edge ends to one virtual boundary vertex and then accidentally exposed that computational vertex to layout. The result was tear-shaped loops and closed polygons where the intended diagram had open strands.

The correction is to model the boundary as a non-drawn owner with its own cyclic incidence. Geometry is assigned to each boundary edge end, never to one shared boundary point.

## Reference-image fidelity became the wrong acceptance criterion

In response to poor drawings, the session drifted toward the rule that a generated figure must visually reproduce the paper. This invited measured angles, manually specified control points, and eventually a proposal to let a human or AI write coordinates. That directly contradicted the original goal: remove AI from layout decisions.

The corrected hard criterion is:

$$
\text{connectivity preserved}
\land
\text{direction preserved}
\land
\text{cyclic incidence preserved}.
$$

The reference image remains useful for reading the intended combinatorial data and for checking human readability. It is not an oracle for Cartesian coordinates.

## Rotation, genus, planarity, and Tutte were overinterpreted

The session explored rotation systems, face traces, genus, and Tutte-style planar embedding. These concepts can be useful diagnostics, but several invalid implications entered the discussion.

In particular:

- genus zero means that a crossing-free embedding exists;
- it does not imply that every drawing produced from the same combinatorics is crossing-free;
- observing crossings in one drawing does not imply positive genus;
- a Tutte embedding has connectivity and convexity preconditions and is not a universal string-diagram layout algorithm.

The correction is to remove genus and planarity from acceptance. Version 0.1 validates whether the generated local edge-end geometry realizes the stored cyclic incidence. It does not infer semantic failure from a visually observed crossing.

## Circuit-diagram geometry was mistaken for string-diagram geometry

The earlier bundle emphasized rectangular boxes, fixed ports on box boundaries, orthogonal routing, and feedback tracks. The reference mathematics uses label-only operators on curved strands. Even when the graph data were valid, this geometry presented a different diagram language.

The corrected renderer:

- displays $M$, $\Delta$, $S$, $1$, and $\varepsilon$ as labels rather than circuit boxes;
- uses deterministic smooth curves;
- places edge ends to realize cyclic incidence;
- does not insert a triangular outline around $\Delta$;
- does not treat a crossing as an over/under crossing unless the Tensor IR explicitly contains such semantics.

## Completion claims outran available runtime evidence

The exported session included points where Julia was unavailable on `PATH`, tests were not yet run, or a PDF viewed by the operator was stale because output replacement had failed. These are process failures even when the code change is reasonable.

The corrective release discipline is:

1. probe the actual Julia executable rather than assuming `PATH`;
2. use a fresh timestamped output directory for every validation run;
3. record the exact command, exit code, tool version, and artifact hash;
4. never overwrite a reviewed PDF in place and then assume the viewer refreshed;
5. distinguish `PASS`, `FAIL`, and `SKIP`; a skipped dynamic test is not a pass;
6. state explicitly when only static validation has been performed.

## Equality-chain scope correction

The reference page places several diagrams around equality signs. The session recognized that whole-page composition is a separate problem. The user chose to exclude equality drawing from this implementation session.

Accordingly, `DiagramEquation` stores mathematical pairing and metadata, while SVG/TikZ backends render one `DiagramDocument` at a time. Quarto or the parent LaTeX document decides how to place `=` between outputs.

## Basis-dependent boundary correction

A later design discussion supplied a robust IR boundary:

> If the information changes under a basis change, it belongs to Alg IR.

This prevents structure constants from leaking into the diagram model and prevents presentation details from contaminating the algebra model. The existing Hopf algebra library is expected to supply structure tensors through a narrow provider adapter.

## Deferred problem acknowledged rather than hidden

For a vertex such as $W:\mathbf 1\to A\otimes A$, all incident edges point outward. Direction and cyclic incidence alone do not distinguish the first tensorand. The session discussed a dotted scalar-to-tensor convention, but the user explicitly deferred it.

The implementation therefore rejects the case. It does not silently reintroduce `out1/out2` or choose the first edge by ID.

## Enforceable rules resulting from the session

- Do not begin integration with a full o-graph benchmark.
- Do not infer semantic leg order from rendered angles.
- Do not serialize named ports for current Hopf primitives.
- Do not draw a boundary owner.
- Do not allow AI-authored coordinates or per-diagram routing hints.
- Do not use pixel resemblance, genus, planarity, or Tutte output as the semantic gate.
- Do validate generated cyclic incidence mechanically.
- Do make Tensor-IR and Alg-IR conventions meet at one explicit provider contract.
- Do use fresh output directories and record hashes.
- Do stop on the deferred all-in/all-out ambiguity.
