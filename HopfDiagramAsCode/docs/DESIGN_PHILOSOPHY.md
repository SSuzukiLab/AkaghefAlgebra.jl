# Diagram as Code の思想

## 1. 図を描画命令として保存しない

手書き TikZ は最終出力としては優れているが、研究用の正本として弱い。`
\draw` と座標の列からは、線がどの tensor leg を表すか、頂点が積か余積か、どの edge がどの順で頂点へ接続するかを機械的に確定できない。

本システムでは、図の正本を次の組合せデータとする。

$$
D=(V,E,s,t,C_V,C_{\partial}).
$$

- $V$: operator vertex
- $E$: directed edge
- $s,t$: edge の source / target owner
- $C_V(v)$: vertex $v$ に incident する edge-end の巡回順
- $C_{\partial}$: open edge-end の外周巡回順

TikZ、SVG、座標、Bézier control point は、このデータから機械的に生成する派生物である。

## 2. AI の責務を topology / combinatorics で止める

AI が指定してよいのは次までである。

- vertex の operator
- directed edge connectivity
- vertex ごとの cyclic incidence
- outer boundary の cyclic incidence
- basis-independent な annotation

AI が指定してはいけないものは次である。

- vertex coordinates
- rank
- pin
- waypoint
- curve control point
- 「この図だけ」の手動 routing
- generated TikZ の path

配置は deterministic algorithm が決める。AI が図を見て座標を修正する loop を排除することが、今回の設計の主目的である。

## 3. `in1`, `out1`, `out2` を正本にしない

Claude セッションでは `M.in1`, `Delta.out2` のような port 名が導入され、同じ operator の instance 間で順序が食い違った。これらは接続先から導かれる情報を重複して持つため、矛盾の源になった。

本システムでは半辺を

```text
w1.from
w1.to
```

で識別する。各 vertex はこれらの巡回順だけを持つ。

```julia
set_cyclic_incidence!(diagram, :delta,
    [to_end(:x), from_end(:upper), from_end(:lower)])
```

`upper` や `lower` という抽象 port ではなく、実際にどこへ接続する edge がその位置にあるかを記述する。

## 4. Tensor IR と Alg IR の境界は基底変更で判定する

基底 $B$ から $B'$ へ変更したとき、diagram の operator と wiring は変わらない。しかし構造定数は変わる。

$$
M(e_i\otimes e_j)=\sum_k M^k_{ij}e_k,
$$

$$
\Delta(e_k)=\sum_{i,j}\Delta^{ij}_k e_i\otimes e_j.
$$

よって、

- abstract operator と wiring は Tensor IR
- component array と index formula は Alg IR

とする。

ただし「基底を変えても変わらない」だけでは Tensor IR と Geometry IR を分けられない。そこで第二判定を使う。

- contraction / leg order / open-boundary order の意味に必要なら Tensor IR
- 見た目だけに必要なら Geometry / Presentation IR

## 5. open edge は仮想境界頂点として描かない

Claude セッションでは open leg を一つの仮想境界頂点 `b` に接続し、埋め込み計算用の点をそのまま幾何的な一点として描いた。その結果、逐次図が涙滴形や閉多角形になった。

修正後のモデルでは boundary は vertex ではない。外周上の open edge-end の巡回順を持つ別種の owner である。renderer は boundary owner を描かず、各 edge-end を外周上へ配置する。

## 6. 外周の第一 edge-end は描画正規化 anchor

outer boundary の `cyclic_incidence[1]` を真左側の基準とする。これは厳密な tensorand 第1成分を宣言するものではない。新しい TN 流儀の目的は外周での巡回的位置を保持することであり、論文図と同じ角度を保存することではない。

入力は boundary から diagram へ向かう edge、出力は diagram から boundary へ向かう edge として direction から導く。通常の flow view では入力を左、出力を右へ機械配置する。

## 7. 0 -> n の tensorand 順序問題は保留する

$W:\mathbf 1\to A\otimes A$ のように全 edge が同方向で複数本ある vertex は、direction と cyclic incidence だけでは「第1出力」を選べない。scalar から tensor への点線表記など別の流儀もあるが、今回の benchmark では扱わない。

v0.1 は次だけを保証する。

- $M:2\to1$
- $\Delta:1\to2$
- $S:1\to1$
- $\eta:0\to1$
- $\varepsilon:1\to0$

曖昧な operator を暗黙規約で処理せず、`AmbiguousLegOrderError` を投げる。

## 8. reference figure の役割

正解図は次の用途に使う。

- operator の種類
- edge connectivity
- cyclic incidence
- edge direction
- annotation と glyph
- readable output の人間評価

正解図と同じ絶対座標を hard requirement にしない。Claude セッションでは「見た目を論文へ一致させる」ことが受入基準へ混入し、AI が座標を手動指定する方向へ逆流した。これは session goal と反対だった。

hard acceptance は

$$
\text{same connectivity}
\land
\text{same cyclic incidence}
\land
\text{same edge direction}.
$$

可読性は別 gate とする。

## 9. genus / planarity は acceptance gate ではない

rotation system から genus を計算できても、

- genus $0$ は交差なしの描画が存在することを意味するだけ
- 現在の描画に交差があることから genus $>0$ は従わない

したがって genus や Tutte embedding を図の正否判定へ使わない。これらは将来の診断・埋め込み選択には利用できるが、今回の公理図 benchmark の core contract ではない。

## 10. まず公理図、最後に o-graph

本番 o-graph の TN lowering は次の問題を同時に含む。

- o-data decoding
- local replacement rule
- edge-end order
- open-boundary convention
- layout
- glyph
- algebra evaluation

未検証の状態で全てを要求したため、故障箇所の切り分けができなかった。まず正解のある小さい Hopf 公理図で core を完成させる。

$$
\text{Hopf axiom benchmark}
\to
\text{local MST replacement}
\to
\text{small composed TN}
\to
\text{o-graph lowering}.
$$
