# Golden semantic expectations

The exact PDF and PNG in this directory are the correct visual source. Equality signs and whole-page arrangement are outside the core renderer. The following table states the semantic expectations extracted from the page.

| Group | Laws represented by code |
|---|---|
| Associativity | `associativity_equation()` |
| Unit | `left_unit_equation()`, `right_unit_equation()` |
| Coassociativity | `coassociativity_equation()` |
| Counit | `left_counit_equation()`, `right_counit_equation()` |
| Bialgebra compatibility | `delta_multiplicativity_equation()` |
| Antipode | `left_antipode_equation()`, `right_antipode_equation()` |

## HG5 hard fixture

Outer boundary cycle:

```text
[x.from, y.from, b.to, a.to]
```

Derived flow word:

```text
[input, input, output, output]
```

Derived domain/codomain order:

```text
inputs  = [x, y]
outputs = [a, b]
```

RHS connectivity:

```text
x  : outer -> dx
y  : outer -> dy
x1 : dx -> ma
x2 : dx -> mb
y1 : dy -> ma
y2 : dy -> mb
a  : ma -> outer
b  : mb -> outer
```

Local CCW incidences:

```text
dx = [x.to,  x1.from, x2.from]
dy = [y.to,  y1.from, y2.from]
ma = [a.from, x1.to,   y1.to]
mb = [b.from, x2.to,   y2.to]
```

There is no explicit crossing node and no layout command requiring a crossing. The middle exchange in the conventional formula is represented by the connectivity above.

## Acceptance

A generated diagram passes the hard semantic gate only when it preserves:

```text
operator identity
edge connectivity
edge direction
vertex cyclic incidence
outer-boundary cyclic incidence
```

Pixel similarity to the PDF is review evidence, not a semantic theorem.
