# Tensor IR / Alg IR / Geometry IR の責務境界

## 判定規則

ある情報 $x$ について、最初に次を問う。

> Hopf 代数の基底を変えたとき $x$ は変わるか。

変わるなら Alg IR である。変わらないなら Tensor IR または Geometry / Presentation IR である。次に、contraction と diagram semantics に必要かを問う。

| 情報 | 基底変更 | diagram semantics | 層 |
|---|---|---|---|
| operator $M,\Delta,S$ | 不変 | 必要 | Tensor IR |
| directed edge | 不変 | 必要 | Tensor IR |
| vertex cyclic incidence | 不変 | 必要 | Tensor IR |
| outer-boundary cyclic incidence | 不変 | 必要 | Tensor IR |
| operator arity | 不変 | 必要 | Tensor theory / registry |
| edge annotation `1` | 不変 | contraction には不要 | Presentation IR |
| vertex coordinate | 不変 | 不要 | Geometry IR |
| curve control point | 不変 | 不要 | Geometry IR |
| basis identifier | 変化 | component 計算に必要 | Alg IR |
| $M^k_{ij}$ | 変化 | component 計算に必要 | Alg IR |
| dummy index | 変化する表現 | component 計算に必要 | Alg IR |
| exact scalar evaluation | 基底不変な場合もある | Alg lowering の結果 | Result artifact |

## Tensor IR の不変量

`TensorDiagram` は次だけを authoritative に保持する。

```julia
TensorDiagram(
    vertices,
    edges,
    boundaries,
    registry,
)
```

vertex は abstract operator と cyclic incidence を持つ。edge は owner 間の direction を持つ。boundary は open edge-end の cyclic incidence を持つ。

## Alg IR の hard contract

structure tensor の axis convention は `inputs_then_outputs` に固定する。

- `M[i,j,k] = M^k_{ij}`
- `Delta[k,i,j] = Delta^{ij}_k`
- `S[i,j] = S^j_i`
- `Eta[j] = eta^j`
- `Epsilon[i] = epsilon_i`

Tensor IR から `local_leg_order` が導いた edge order と provider array axis は完全に一致しなければならない。この規約を adapter が変更してはならない。

既存 Hopf algebra 実装の array convention が異なる場合、core を変更せず `StructureTensor` へ transpose / permutedims する adapter を一箇所に置く。
