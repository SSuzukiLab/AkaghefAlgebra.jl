# Hopf-algebra axioms encoded as diagrams

## Theory object

`full_hopf_axioms()` returns a machine-readable suite of diagram equations. Each law consists of two basis-independent directed diagrams, a formula string for documentation, a category, and provenance.

The reference subset is `axiom_of_M_reference_suite()`. It corresponds to the laws visibly represented in `golden/axiom_of_M.reference.pdf`.

## Algebra laws

### Associativity

$$
M\circ(M\otimes\operatorname{id})
=
M\circ(\operatorname{id}\otimes M).
$$

Both diagrams have external arity $3\to1$.

### Unit

$$
M\circ(\eta\otimes\operatorname{id})=\operatorname{id},
\qquad
M\circ(\operatorname{id}\otimes\eta)=\operatorname{id}.
$$

The identity is an edge whose two ends are both owned by the outer boundary. It contains no fake identity vertex.

## Coalgebra laws

### Coassociativity

$$
(\Delta\otimes\operatorname{id})\circ\Delta
=
(\operatorname{id}\otimes\Delta)\circ\Delta.
$$

Both diagrams have external arity $1\to3$.

### Counit

$$
(\varepsilon\otimes\operatorname{id})\circ\Delta=\operatorname{id},
\qquad
(\operatorname{id}\otimes\varepsilon)\circ\Delta=\operatorname{id}.
$$

## Bialgebra laws

### Multiplicativity of the coproduct

$$
\Delta\circ M
=
(M\otimes M)
\circ(\operatorname{id}\otimes\tau\otimes\operatorname{id})
\circ(\Delta\otimes\Delta).
$$

This is the HG5 benchmark. The edge IDs and cycles are visible directly in `delta_multiplicativity_equation()`.

The component equation under the fixed provider convention is:

$$
\sum_m M^m_{ij}\Delta^{kl}_m
=
\sum_{p,q,r,s}
\Delta^{pq}_i\Delta^{rs}_jM^k_{pr}M^l_{qs}.
$$

### Unit, multiplication, and counit compatibility

The full theory also stores:

$$
\Delta\eta=\eta\otimes\eta,
\qquad
\varepsilon M=\varepsilon\otimes\varepsilon,
\qquad
\varepsilon\eta=\operatorname{id}_{\mathbf1}.
$$

These are not individually visible in the supplied one-page figure, so they are not members of the reference-sheet subset.

## Antipode laws

$$
M(S\otimes\operatorname{id})\Delta
=
\eta\varepsilon
=
M(\operatorname{id}\otimes S)\Delta.
$$

`eta_epsilon` contains two disconnected operator components because the tensor-unit wire is not drawn. This is not an accidental disconnection.

## DiagramEquation versus page composition

The code stores left and right diagrams and verifies both boundary arity and the boundary input/output flow word. It does not render `=`. To publish an equation, the client document may place separately generated snippets around ordinary LaTeX mathematics:

```tex
\input{associativity__lhs.tikz}
\quad = \quad
\input{associativity__rhs.tikz}
```

This document-level operation does not enter Tensor IR.
