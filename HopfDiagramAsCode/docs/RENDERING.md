# Rendering contract

## Renderer input and output

The renderer receives a validated `DiagramDocument`. It computes `DiagramGeometry` mechanically and emits either SVG or TikZ. Geometry never flows back into Tensor IR.

```text
TensorDiagram + Presentation
  -> layout_diagram
  -> validate_geometry
  -> SVG/TikZ
```

## Global configuration only

`LayoutConfig` contains global numerical parameters such as rank spacing, lane spacing, boundary spacing, node dimensions and curve bend. It contains no vertex IDs and no edge IDs.

A single config may be chosen for a document class or publication. There are no per-diagram pins, ranks, ports, waypoints, or measured paper angles.

## Supported graph class

Version 0.1 supports directed-acyclic internal graphs. This includes all diagrams in the Hopf-axiom benchmark. Internal directed cycles raise an error. That limitation is intentional: trace layout is not needed to validate the corrected IR and should not be improvised before the simpler benchmark passes.

## Cyclic incidence realization

All operator edge ends are placed on the left or right side of a label-only node according to direction. The ordering differs by side because the global convention is counterclockwise:

- input ends on the left occur top-to-bottom in CCW order;
- output ends on the right occur bottom-to-top in CCW order.

This side reversal is required. Assigning outputs top-to-bottom would reverse $\Delta$’s stored cyclic incidence even though its arity remained correct.

`validate_geometry` reconstructs the angular order of edge endpoints around each vertex and checks cyclic equivalence with the Tensor IR.

## Open-boundary placement

In `:flow` mode:

- inputs are placed on the left, top-to-bottom in derived input order;
- outputs are placed on the right, top-to-bottom in derived output order.

In `:cyclic_circle` mode:

- the first stored boundary edge end is placed at the west point;
- subsequent ends follow the stored CCW cycle.

The circle mode is a semantic debug view. The flow mode is the standard Hopf-axiom publication view.

## Curves and crossings

Edges are deterministic cubic Bézier curves. The presence or location of a crossing is not itself semantic in the current Tensor IR. HG5’s categorical symmetry is represented by crossed connectivity; a particular rendering may or may not display a visual crossing.

The renderer must not add a white bridge that would suggest over/under information. It must not create a junction at an unmarked crossing.

## Glyph policy

The correct reference uses operator labels on strands. Therefore:

- $M$, $\Delta$, and $S$ are label-only operators;
- $\Delta$ is not enclosed in a triangle;
- $\eta$ is displayed as `1` in the reference-style presentation;
- $\varepsilon$ is displayed by epsilon;
- edge annotation `1` belongs to Presentation IR.

A small white background behind a label is permitted to keep the character readable, but it is not a semantic box.

## Equality signs

No backend function accepts a `DiagramEquation` for whole-equation drawing. `svg_string`, `tikz_string`, and their file-writing variants accept one diagram document. Equality signs are ordinary typesetting in QMD or the parent LaTeX document.

## Determinism and stale-artifact prevention

Geometry is bound to `semantic_hash(diagram)`. Export rejects stale geometry. Generated output includes hashes and package version. Local validation writes into a fresh timestamped directory, avoiding a stale PDF being mistaken for a new one.

## Visual review

Visual review is required but separate from semantic correctness. Reviewers inspect:

- label occlusion;
- arrowhead visibility;
- accidental junction appearance;
- clipped curves;
- adequate spacing at final paper scale;
- distinguishability of parallel strands;
- correspondence between open-edge order and labels.

No reviewer is asked to reproduce the exact source-image coordinates.
