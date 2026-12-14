# AkaghefAlgebra (Julia port)

MATLAB `AkaghefAlgebra` の Julia 移植。AlgLibMove プロジェクトの成果物。

Status: Phase C/D 進行中 (skeleton only)

共通の責務・出力・等価性の契約は [インターフェース設計方針](docs/260909_interface_design.md) を参照。

## Symbolic Taft calculus

`SymbolicTaft` keeps N, bound indices, structure constants and finite sums
symbolic. `TaftExact` supplies sparse right-coproduct Taft arithmetic over exact
cyclotomic coefficients. These are available through the ordinary package import:

```julia
using AkaghefAlgebra.SymbolicTaft
N, a = integer(:N), integer(:a)
ctx = TaftContext(N)
f = finite_sum(:s, 0, N-1) do s
    phase(ctx, a*s)
end
result = normalize(f, ctx)  # N * moddelta(N, a), without enumerating s
evaluate_exact(result.expression, ctx, Dict(:N=>6, :a=>0)) # 6
```

See [the specification](docs/260908_symbolic_taft_spec.md),
[executable example](examples/260908_symbolic_taft.jl), and
[validation scope](docs/260908_symbolic_taft_validation.md).
The numerical `TaftAlg` retains its existing convention and dense-array API;
the new modules explicitly use `KE=ζEK`, `Δ(E)=1⊗E+E⊗K`.

Public rooted values retain the chosen primitive root while storing canonical
ζ_N coefficients:

```julia
using AkaghefAlgebra
base = TaftExact.zeta(9)^(-64) # internal Cyclotomic{9}
z = normalize_root(base, RootSpec(9,2)) # public Cyclotomic{9,2}
coefficients(z) # [0, -1, 0, 0, -1, 0], rational coefficients
@assert normalize_root(z, RootSpec(9,11)) === z
```

`canonical_value(z)` copies the internal value, `specified_root(z)` returns
ζ_N^M, and `ComplexF64(z)` approximates the stored canonical value. `==` and
`isequal` compare rooted values across M for the same N; hashes agree.
Cross-domain comparisons to scalars/internal values use mathematical `==`,
while `isequal` remains restricted to the public rooted domain. Arithmetic
requires matching N and M; `with_root(z, RootSpec(N,M))` explicitly changes
metadata while preserving the value. Changing the Galois conjugate instead
requires `normalize_root(base, new_spec)` on the unfinalized base value.

## Usage

```sh
julia --project=. -e 'using Pkg; Pkg.test()'
```

## CAS boundary (Sage / groups)

Exact cochain constructors widen integer/rational coefficients (including complex
ones) to `BigInt` rationals. `mode=:exact` uses `==`; with floating input this
means machine equality, not a mathematical exact-arithmetic certificate.

Plot/layout は pure Julia を維持する。群など成熟した汎用 CAS 演算は
再実装せず、薄い境界 `tools/sage`（永続 Sage セッション HTTP）経由で流用する。

```sh
julia --project=tools/sage -e 'using Pkg; Pkg.instantiate()'
julia --project=tools/sage tools/sage/scripts/verify_groups.jl
```

See [`tools/sage/README.md`](tools/sage/README.md).

## Finite-group cochains

`Cochain1`, `Cochain2`, and `Cochain3` store multiplicative cochains over a
supplied finite multiplication table. `is_normalized` and `is_cocycle` use
exact equality by default (`mode=:approx` enables tolerance-based checks), and
`coboundary2`/`coboundary3` implement the multiplicative differentials. The
coefficient type is generic over `Number`; `Rational` and
`Complex{<:Rational}` therefore remain available for exact finite checks.

## Finite-presentation word-map certificates

`AkaghefAlgebra.Groups.PresentationCertificates` provides a small, exact
certificate path for finite presentations.  `reduce_presentation` records only
elementary Tietze eliminations whose selected relator contains one generator
exactly once; `verify_certificate` replays every step and can bind it to the
original caller presentation.  `compare_reductions` composes the resulting word
maps when canonical finals agree, and has a bounded fallback for relator
products of at most two signed cyclic conjugates.  The fallback exposes both
directions in `comparison.witnesses` and is deliberately not a normal-closure
search or a general CAS.  Failure is reported as unresolved; it is not a
non-isomorphism proof.

## HopfDiagramAsCode

[`HopfDiagramAsCode/`](HopfDiagramAsCode/) is a separate Julia package in this
repository: string diagrams of a symmetric monoidal category presented by typed
generators and relations, kept as data (operators, directed edges, cyclic
incidence) without coordinates; rewriting with replayable proof certificates;
and deterministic SVG/TikZ rendering. Hopf algebras are one presentation. It is
not loaded by `using AkaghefAlgebra`; use its own environment
(`--project=HopfDiagramAsCode`) or a `path` dependency.

## Docs

See [`dev-docs/projects/AlgLibMove/`](../dev-docs/projects/AlgLibMove/).

## License

Copyright (c) 2026 Akaghef

Released under the MIT License; see [LICENSE](LICENSE).
