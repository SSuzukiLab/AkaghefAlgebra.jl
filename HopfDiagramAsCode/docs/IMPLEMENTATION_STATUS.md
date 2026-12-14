# Implementation status

## Implemented in this bundle

- package-owned basis-independent Tensor IR;
- stable edge-end identifiers `edge.from` and `edge.to`;
- operator registry for $M,\Delta,S,\eta,\varepsilon$;
- owner and cyclic-incidence validation;
- explicit rejection of layout metadata in Tensor IR;
- local leg-order derivation for current Hopf primitives;
- open-boundary input/output derivation and two global layout views;
- complete reference and full Hopf axiom suites as code;
- equation external-arity and boundary-flow-word validation;
- Hopf Alg provider interface and fixed component convention;
- exact cyclic group algebra fixture;
- exact rational change-of-basis reference implementation;
- independent Python/Fraction cross-check before and after basis change;
- Alg IR lowering and low-dimensional brute-force evaluator;
- deterministic DAG layout;
- geometric cyclic-incidence validation;
- native SVG and TikZ backends;
- presentation-reference validation;
- TOML persistence and hashes;
- Catlab ACSet projection preserving edge direction and cyclic successor;
- QMD clients;
- Julia tests, static validator, local validation scripts;
- exact uploaded golden PDF, rendered PNG, and panel crops;
- Claude-session corrective doctrine and local handoff instructions.

## Deliberately deferred

- generic o-data compiler;
- trace/directed-cycle layout;
- multi-boundary publication layout;
- multi-leg all-in/all-out tensorand convention;
- generic diagram-isomorphism canonicalization;
- equality-chain renderer;
- production Taft symbolic simplifier;
- GUI editor;
- automated pixel-similarity acceptance.

## Verification state at bundle creation

The creation environment does not contain Julia or Quarto. The Julia source, QMD, TOML, golden hashes, include graph, and prohibited-token rules are statically checked. LuaLaTeX and auxiliary PDF tools are available, but package-generated TikZ cannot be dynamically produced without Julia.

No claim is made that `Pkg.test()` or QMD execution passed here. The local handoff requires those results before integration into the main repository.
