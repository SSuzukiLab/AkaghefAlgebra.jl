# Open-edge / outer-boundary convention

## 1. Data model

open edge は ordinary directed edge の片端が `BoundaryOwner` に incident する場合である。boundary は vertex ではなく、描画されない外周 component である。

```julia
add_edge!(diagram, :x,
    boundary_owner(:outer),
    vertex_owner(:m))
```

外周側の edge-end は `x.from` である。

```julia
set_boundary_cycle!(diagram, :outer,
    [from_end(:x), from_end(:y), to_end(:b), to_end(:a)])
```

この vector は CCW の cyclic incidence を、第一要素で rooted serialization したものである。

## 2. 第一要素の意味

第一 edge-end は renderer の向きを正規化する anchor である。`cyclic_circle` view では真左に配置する。これは exact tensorand coordinate の指定ではない。

$$
(h_1,h_2,\ldots,h_n)
$$

について、$h_1$ を west anchor とし、残りを CCW 順で配置する。

## 3. Input / output derivation

- boundary が edge source なら open input
- boundary が edge target なら open output

入力 order は stored cycle での出現順、出力 order は stored cycle 内の出力 subsequence を反転した順とする。これは左から右へ流れる string diagram の outer-boundary orientation と整合する。

HG5 の boundary cycle

```julia
[x.from, y.from, b.to, a.to]
```

から

```text
inputs  = [x, y]
outputs = [a, b]
```

を導く。

## 4. Renderer views

`LayoutConfig(boundary_mode=:flow)` は input を左、output を右へ配置する。これは Hopf 公理の標準 client に使う。

`LayoutConfig(boundary_mode=:cyclic_circle)` は第一 edge-end を真左へ置き、全 open end を円周へ等角配置する。これは boundary cycle 自体の debug に使う。

どちらの view も source data に座標を書き戻さない。

## 5. Scope

v0.1 は outer boundary を高々1個扱う。複数 boundary component は data model では表現可能だが renderer の release gate 外である。
