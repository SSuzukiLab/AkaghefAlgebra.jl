# Hopf Diagram as Code — 仕様・設計思想・実装規約

## 文書の位置づけ

本書は `HopfDiagramAsCode.jl` version 0.1 の規範仕様である。対象は、Hopf 代数の string diagram をコードとして保持し、同一の意味データから次を生成・検証する研究基盤である。

- 即時確認用 SVG
- 論文用 TikZ / standalone PDF
- Catlab.jl 上の組合せ的表現
- 基底選択後の構造定数表示
- Hopf 代数公理の機械検証用成分式
- 将来の o-data / o-graph compiler が出力する Tensor IR

最初の正解付き benchmark は `golden/axiom_of_M.reference.pdf` に保存した Hopf 代数の公理図である。等号そのものと複数の図を一列へ並べるページ組版は単純な文書処理であり、core renderer の実装対象外とする。core は等式の各辺を独立した diagram として生成する。

version 0.1 は意図的に狭い。いきなり完全な o-graph から tensor network を復元せず、正解が明確で小さい Hopf 公理図によって、意味表現・配置・発行・代数 lowering を分離して検証する。

---

## 目的

従来の手書き TikZ では、図の意味と描画命令が同じ source に混在する。AI に TikZ を直接編集させると、次の問題が生じる。

- operator と線の対応を理解せず座標だけ変更する
- 入出力の順序を `in1`, `out1` などの人工的な port 名で補う
- open edge を一つの仮想 node に束ね、閉曲線や涙型を生成する
- reference 画像の座標を測って場当たり的に再現する
- crossing、genus、planarity を意味判定へ誤用する
- 数値試験が通ったことを図の意味的正しさと誤認する
- 古い PDF を再表示して新しい生成物だと誤認する

本システムでは、TikZ を source of truth にしない。正本は基底非依存な directed tensor diagram であり、geometry と TikZ はそこから再生成する。

$$
\text{Tensor IR}
\xrightarrow{\text{deterministic layout}}
\text{Geometry IR}
\xrightarrow{\text{renderer}}
\{\text{SVG},\text{TikZ},\text{PDF}\}.
$$

同じ Tensor IR は、基底を指定したときだけ Alg IR に lower される。

$$
\text{Tensor IR}
+\text{Hopf Alg provider}
+\text{basis}
\longrightarrow
\text{Alg IR}.
$$

---

## IR を分ける一次判定

Alg IR と Tensor IR の責務は、次の判定で決める。

> 基底を変えたとき、その情報は変わるか。

基底変更で変わる情報は Alg IR に置く。基底変更で変わらず、抽象的な tensor contraction または open edge の巡回順を決める情報は Tensor IR に置く。それ以外の見た目は Geometry / Presentation IR に置く。

| 情報 | 基底変更 | 抽象 diagram に必要か | 所属 |
|---|---:|---:|---|
| operator $M,\Delta,S,\eta,\varepsilon$ | 不変 | 必要 | Tensor theory |
| directed edge connectivity | 不変 | 必要 | Tensor IR |
| edge direction | 不変 | 必要 | Tensor IR |
| vertex 周りの edge-end 巡回順 | 不変 | 必要 | Tensor IR |
| outer boundary 上の open edge-end 巡回順 | 不変 | 必要 | Tensor IR |
| $M^k_{ij}$ | 変化 | 基底選択後に必要 | Alg IR |
| $\Delta^{ij}_k$ | 変化 | 基底選択後に必要 | Alg IR |
| $S^j_i$ | 変化 | 基底選択後に必要 | Alg IR |
| component index assignment | 変化 | 基底選択後に必要 | Alg IR |
| vertex 座標 | 不変 | 不要 | Geometry IR |
| Bézier control point | 不変 | 不要 | Geometry IR |
| font、線幅、余白 | 不変 | 不要 | Presentation IR |
| edge 上の表示用 `1` | 不変 | 不要 | Presentation IR |
| diagram 間の `=` | 不変 | 不要 | 親文書の組版 |

完全 contraction 後の scalar が基底不変であっても、その成分表示は Alg IR である。この判定は最終結果の不変性ではなく、表現の責務を判定する。

---

## Tensor IR の数学的モデル

Tensor diagram を次の有限データとして扱う。

$$
D=(V,\partial V,E,s,t,C_V,C_{\partial},\Omega).
$$

- $V$: operator vertex の有限集合
- $\partial V$: 非描画の boundary owner の有限集合
- $E$: directed edge の有限集合
- $s,t:E\to V\sqcup\partial V$: source owner と target owner
- $C_V(v)$: vertex $v$ に incident な actual edge-end の反時計回り巡回順
- $C_{\partial}(b)$: boundary owner $b$ に incident な open edge-end の反時計回り巡回順
- $\Omega:V\to\mathrm{Operator}$: 各 vertex の抽象 operator

edge $e$ は必ず二つの edge-end を持つ。

- `e.from`: source owner に incident する end
- `e.to`: target owner に incident する end

loop の source と target が同じ owner でも `e.from` と `e.to` は区別される。多重辺も edge ID によって区別される。

### Canonical identifier

canonical identifier は actual edge-end だけである。

```text
w1.from
w1.to
```

次のような named port は authoritative data として禁止する。

```text
M.in1
M.in2
Delta.out1
Delta.out2
```

renderer や Alg lowering が一時的な ordered leg 配列を作ることは許可するが、それを Tensor IR に逆輸入・永続化してはならない。

### Owner

owner は次の二種類である。

```julia
VertexOwner(id)
BoundaryOwner(id)
```

boundary owner は open edge-end の所属と巡回順を表すための組合せ的対象であり、描画 node ではない。すべての open edge を同じ画面座標へ束ねてはならない。

### Vertex

`TensorVertex` は次だけを持つ。

- stable vertex ID
- operator ID
- `Vector{EdgeEndRef}` としての `cyclic_incidence`
- basis-independent metadata

`cyclic_incidence` は角度列ではない。反時計回りの巡回順を deterministic に直列化したものとする。

### Edge

`DirectedEdge` は次だけを持つ。

- stable edge ID
- source owner
- target owner
- basis-independent metadata

座標、path、rank、port 名は持たない。

### Boundary

`OuterBoundary` は open edge-end の `cyclic_incidence` を持つ。version 0.1 の renderer は outer boundary を高々一つ扱う。複数 boundary component は IR 上では表現可能だが、publication layout は保留する。

---

## Open edge の規約

### 保存する情報

open edge について Tensor IR が保存するのは、outer boundary 上の巡回順である。

HG5 では次を保存する。

```julia
set_boundary_cycle!(diagram, :outer, [
    from_end(:x),
    from_end(:y),
    to_end(:b),
    to_end(:a),
])
```

すなわち、保存される反時計回りの cycle は

$$
(x.\mathrm{from},y.\mathrm{from},b.\mathrm{to},a.\mathrm{to})
$$

である。

### 第1 edge-end の意味

cycle の第1 edge-end は描画を一意化する normalization anchor とする。`cyclic_circle` debug view では第1 edge-end を真左に置く。

この第1要素は、すべての数学的文脈で厳密な第1 tensorand を主張するものではない。本研究で採用する新しい tensor-network 表記では、open edge の厳密な角度配置を source に保存せず、巡回的位置が正しければよい。

### 標準 flow view

標準的な Hopf string diagram では、入力を左、出力を右へ機械配置する。

- boundary から内部へ向かう edge は input
- 内部から boundary へ向かう edge は output
- input order は boundary cycle 中の input end の出現順
- output order は boundary cycle 中の output end の逆順

HG5 の cycle から次が導かれる。

```text
inputs  = [x, y]
outputs = [a, b]
```

この規約によって、左から入力し右へ出力する暗黙の了解と、outer boundary の巡回順を両立する。

### 座標として保存しない

Tensor IR に保存しない情報は次である。

- 左上、右下などの絶対位置
- boundary の円・矩形・楕円形状
- open strand の長さ
- paper 画像から測定した角度

これらは renderer の決定事項である。

---

## Operator registry と tensor leg order

version 0.1 の標準 registry は次を持つ。

| Operator | Arity | 表示 |
|---|---:|---|
| `M` | $2\to1$ | $M$ |
| `Delta` | $1\to2$ | $\Delta$ |
| `S` | $1\to1$ | $S$ |
| `Eta` | $0\to1$ | reference style では $1$ |
| `Epsilon` | $1\to0$ | $\varepsilon$ |

### 現在対応する leg-order 導出

named port を使わず、edge direction と vertex cycle から tensor leg order を導出する。

#### $m\to1$

unique outgoing end を anchor とし、その後に反時計回りで現れる incoming end を input order とする。`M:2->1` が該当する。

例えば

```text
[z.from, x.to, y.to]
```

から

```text
inputs  = [x, y]
outputs = [z]
```

を得る。

#### $1\to n$

unique incoming end を anchor とし、その後に反時計回りで現れる outgoing end を output order とする。`Delta:1->2` が該当する。

例えば

```text
[x.to, a.from, b.from]
```

から

```text
inputs  = [x]
outputs = [a, b]
```

を得る。

#### unary / nullary-to-unary

`S:1->1`, `Eta:0->1`, `Epsilon:1->0` は自明に導出できる。

### 意図的に保留する曖昧性

次の場合、direction と非 flag 付き cycle だけでは第1 tensorand を選べない。

- $0\to n$, $n>1$
- $n\to0$, $n>1$
- $m\to n$ で $m,n>1$

例えば $W:\mathbf1\to A\otimes A$ の二本の出力には direction-derived anchor がない。係数 scalar から tensor への斜線を点線で示す流儀などは存在するが、今回の実装では決めない。

この場合、`local_leg_order` は `AmbiguousLegOrderError` を投げる。次を禁止する。

- edge ID の辞書順で勝手に第1 leg を選ぶ
- 座標の上側を第1 leg にする
- `out1`, `out2` を追加する
- reference 画像から角度を測って決める

この問題は明示的な研究・設計保留事項であり、未実装バグではない。

---

## Hopf 代数公理を code として保持する

公理は文字列ではなく、同じ external arity と同じ outer-boundary input/output 巡回パターンを持つ二つの `DiagramDocument` の組として保存する。単なる入出力本数だけでは、外周での interleaving の違いを見落とすためである。

```julia
struct DiagramEquation
    name::Symbol
    lhs::DiagramDocument
    rhs::DiagramDocument
    category::Symbol
    formula::String
    source::String
    metadata::Dict{String,Any}
end
```

`formula` は人間向け説明であり、公理の意味的正本は `lhs.diagram` と `rhs.diagram` である。

### Reference suite

`axiom_of_M_reference_suite()` は正解 PDF に明示された diagram を収録する。

- associativity
- left unit
- right unit
- coassociativity
- left counit
- right counit
- multiplicativity of coproduct
- left antipode
- right antipode

### Full suite

`full_hopf_axioms()` は reference suite に次を追加する。

$$
\Delta\eta=\eta\otimes\eta,
$$

$$
\varepsilon M=\varepsilon\otimes\varepsilon,
$$

$$
\varepsilon\eta=\operatorname{id}_{\mathbf1}.
$$

これらは標準 bialgebra compatibility だが、添付された一枚の正解図では独立項目として描かれていない。そのため theory data と presentation subset を分ける。

### 等号描画の scope

core の `svg_string`、`tikz_string` は一つの `DiagramDocument` だけを受け取る。`DiagramEquation` 全体を一枚へ配置する renderer は提供しない。

論文または QMD は生成 snippet を通常の組版で配置する。

```tex
\input{associativity__lhs.tikz}
\quad = \quad
\input{associativity__rhs.tikz}
```

`=` は Tensor IR に入らない。

---

## HG5 — coproduct の乗法保存

非自明な第一 acceptance fixture は次である。

$$
\Delta\circ M
=
(M\otimes M)
\circ(\operatorname{id}\otimes\tau\otimes\operatorname{id})
\circ(\Delta\otimes\Delta).
$$

### LHS

LHS は `M -> Delta` の合成である。

```text
x --\
     M --xy--> Delta --a
 y --/                  --b
```

canonical Tensor IR では `M` と `Delta` の local cycles、および outer boundary cycle を保存する。

### RHS connectivity

RHS は次の directed connectivity を持つ。

```text
x -> dx
  dx -> ma by x1
  dx -> mb by x2

y -> dy
  dy -> ma by y1
  dy -> mb by y2

ma -> a
mb -> b
```

local cycles は次である。

```text
dx = [x.to,  x1.from, x2.from]
dy = [y.to,  y1.from, y2.from]
ma = [a.from, x1.to,   y1.to]
mb = [b.from, x2.to,   y2.to]
```

outer boundary cycle は次である。

```text
[x.from, y.from, b.to, a.to]
```

### $\tau$ の扱い

式には $\operatorname{id}\otimes\tau\otimes\operatorname{id}$ が現れる。しかし version 0.1 の Tensor IR では、これを「この座標で二本の線を交差させる」という描画命令にしない。

categorical symmetry がどの factor をどの multiplication へ渡すかは、`x1 -> ma`, `x2 -> mb`, `y1 -> ma`, `y2 -> mb` という connectivity に含まれる。生成図に crossing が見えるか、その crossing がどこにあるかは geometry の帰結であり、semantic acceptance criterion ではない。

crossing 部に over/under を示す白抜き bridge や junction を勝手に追加しない。

### Alg IR への lowering

基底 $B=\{e_i\}$ を選ぶと、LHS は

$$
\sum_m M^m_{ij}\Delta^{kl}_m
$$

へ lower される。RHS は

$$
\sum_{p,q,r,s}
\Delta^{pq}_i\Delta^{rs}_j
M^k_{pr}M^l_{qs}
$$

へ lower される。

この成分式は基底依存なので Alg IR である。connectivity、direction、local cycle、boundary cycle は基底変更で変わらないため Tensor IR である。

---

## Hopf Alg provider

既存の Hopf 代数クラスを再実装しない。既存実装を `AbstractHopfAlgProvider` へ適合させる。

### 必須 interface

provider は少なくとも次を実装する。

```julia
basis_id(provider)::Symbol
basis_dimension(provider)::Int
has_structure_tensor(provider, op::Symbol)::Bool
structure_tensor(provider, op::Symbol)::StructureTensor
```

### Hard axis convention

Tensor IR の leg order と structure tensor の axis order は完全に一致しなければならない。この一致は optional setting ではなく system-wide contract とする。

```text
M[i,j,k]       = M^k_{ij}
Delta[k,i,j]   = Delta^{ij}_k
S[i,j]         = S^j_i
Eta[j]         = eta^j
Epsilon[i]     = epsilon_i
```

すなわち array axis は常に

```text
all inputs, then all outputs
```

である。

既存 Hopf 実装が別 convention を持つ場合、provider adapter で一度だけ `permutedims` または明示変換を行う。core convention を呼出しごとに指定可能にしてはならない。可変 convention は silent failure を招く。

### 検証 fixture

`cyclic_group_algebra_provider(n)` は cyclic group $C_n$ の group algebra を ordered group-element basis で与える exact integer fixture である。

- multiplication
- coproduct
- antipode
- unit
- counit

の全 structure tensor を hard convention で供給する。これは既存代数 library の代替ではなく、pipeline 全体の回帰検証用である。

### 実基底変更による境界検証

`change_basis(provider, P, new_basis_id)` は、列に新基底を旧基底で表した可逆行列 $P$ を受け取る。

$$
f_a=\sum_i e_iP_{ia}.
$$

$T:V^{\otimes m}\to V^{\otimes n}$ に対し、入力 axis は $P$、出力 axis は $P^{-1}$ で変換する。array の並びは変換後も `inputs_then_outputs` である。実装は検証用の全添字列挙であり、大次元の本番 basis transform を置換するものではない。

回帰試験では cyclic group algebra fixture に有理数係数の shear を実際に施し、構造定数が変化する一方で Tensor IR hash が不変であり、全 Hopf 公理が変換後も exact に成立することを確認する。basis ID だけを付け替えた table は基底変更試験として認めない。

---

## Alg IR

`lower_to_alg_ir` は Tensor diagram と provider から `AlgIR` を生成する。

### lowering rule

- 各 directed edge に一つの index を割り当てる
- internal edge は summed index
- open input edge は free input index
- open output edge は free output index
- 各 vertex は `VertexFactor` になる
- factor の input/output edge order は `local_leg_order` で決める

### Brute-force evaluator

`evaluate_alg_ir` は全 edge index を列挙する。これは low-dimensional regression 専用であり、計算量は edge index 数に対して指数的である。本番の Taft 代数計算や大規模 MST tensor network には使わない。

本番 backend は `AlgIR` を受け取り、次を行う設計とする。

- sparse structure constant 展開
- Kronecker delta 消去
- modular index constraint の解消
- root-of-unity exponent の正規化
- 有限和の elimination
- 正規形または exact scalar への評価

---

## Geometry IR と layout

### 原則

AI と人間は diagram ごとの座標を入力しない。geometry は Tensor IR から deterministic に計算する。

禁止する source data:

- vertex ID ごとの coordinate
- pin
- rank hint
- lane hint
- waypoint
- Bézier control point
- reference 画像から測定した angle
- edge ごとの manual bend

許可するのは entity ID を含まない global renderer parameter だけである。

- rank gap
- lane gap
- boundary gap
- node size
- long-edge bend scale
- font size

### Version 0.1 layout

Hopf 公理 benchmark の internal graph は directed acyclic graph として配置する。

1. internal vertex graph を構築
2. topological order と rank を計算
3. boundary open ends から vertical evidence を与える
4. 前向き・後向き平均で初期 lane を決める
5. 同 rank の vertex を stable ID で deterministic に分離
6. operator の leg order から local endpoint を配置
7. cubic Bézier curve を生成

trace や directed cycle を持つ大規模 TN の layout は version 0.1 では保留する。意味 IR は cycle を表現できるが、publication renderer は明示 error で停止する。

### Geometry semantic validation

`validate_geometry` は生成された vertex endpoint の角度を反時計回りに読み直し、元の `cyclic_incidence` と cyclic equality で比較する。

$$
C_V^{\mathrm{source}}(v)
\sim_{\mathrm{cyclic}}
C_V^{\mathrm{geometry}}(v).
$$

これに失敗した geometry は、SVG/PDF が見た目上綺麗でも reject する。

### Boundary views

`LayoutConfig(boundary_mode=:flow)`:

- input を左
- output を右
- derived order を上から下

`LayoutConfig(boundary_mode=:cyclic_circle)`:

- cycle 第1 edge-end を真左
- 後続を保存された反時計回り順に配置

`cyclic_circle` は boundary semantics の debug view、`:flow` は公理図の標準表示である。

---

## SVG / TikZ renderer

### 表示言語

正解図は circuit box ではなく、strand 上に operator label を置く string-diagram 言語である。

- $M$ は label-only
- $\Delta$ は Greek glyph 自体を表示し、三角形 container を追加しない
- $S$ は label-only
- $\eta$ は reference presentation で `1`
- $\varepsilon$ は epsilon
- edge 上の `1` は Presentation IR annotation

label 背後に小さい白背景を置くことは可読性確保のため許すが、意味的 box ではない。

### Determinism

同じ Tensor IR、global config、package version から同じ SVG/TikZ source を生成する。出力に次を埋め込む。

- generated-file warning
- Tensor IR SHA-256
- document hash
- package version

`DiagramGeometry.tensor_ir_hash` と current `semantic_hash(diagram)` が一致しない場合、renderer は stale geometry として停止する。

### Generated artifact policy

生成 TikZ、SVG、PDF は derived artifact である。直接編集しない。

見た目の修正先は次である。

- operator/edge が間違い: Tensor IR
- global spacing が悪い: `LayoutConfig`
- glyph/font/line が悪い: renderer / Presentation IR
- reference document 内の `=` や並び: QMD / parent LaTeX

---

## Catlab.jl adapter

Catlab.jl は categorical/combinatorial representation として利用する。package-owned Tensor IR を Catlab internal structure に従属させない。

custom ACSet は次を表す。

- `Owner`
- `Edge`
- `End`
- `owner : End -> Owner`
- `edge : End -> Edge`
- `source_end : Edge -> End`
- `target_end : Edge -> End`
- `mate : End -> End`
- `next : End -> End`

ここで `mate` は同一 edge の反対 end、`next` は同一 owner の cycle successor である。

`CatlabProjection` は stable domain ID と transient Catlab part number の対応を保持する。Catlab part number を serialization や topology database の正本 ID に使わない。

Catlab の責務:

- incidence の categorical representation
- direction/mate/next の機械検証
- 将来の AlgebraicJulia ecosystem との接続
- graph rewrite backend への拡張点

Catlab の責務ではないもの:

- topology IR の正本
- Hopf algebra structure constants
- algebra-specific symbolic simplification
- publication TikZ style の最終決定
- reference-image matching
- Hopf 公理の数学的証明

Catlab API の version migration は `src/catlab_adapter.jl` に隔離する。

---

## Persistence と provenance

### TOML

`save_toml` / `load_toml` は次を保存する。

- schema version
- package version
- diagram ID
- Tensor IR hash
- operator registry
- vertex/operator/cycle
- boundary cycle
- directed edges
- basis-independent metadata
- Presentation IR

text parsing は serialization boundary に限定する。runtime logic では `w1.from` という文字列を parse して owner を推定せず、typed `EdgeEndRef` と `OwnerRef` を使う。

### Hash

`semantic_hash(diagram)` は Tensor IR と operator registry の意味データに対する SHA-256 である。

`document_hash(doc)` は Tensor IR と Presentation IR を含む。

geometry は semantic hash に binding される。生成 artifact manifest は source hash、output hash、tool version、path を記録する。

### Fresh output

validation と publication は毎回新しい timestamped directory を作る。既存出力 directory を暗黙に再利用しない。review 済み PDF を in-place overwrite して viewer refresh に依存しない。

---

## Validation

### Semantic validation

`validate_diagram` は次を検査する。

- vertex/boundary ID namespace collision
- source/target owner の存在
- 各 edge が exactly two ends を持つこと
- 各 end が exactly one owner cycle に現れること
- cycle に重複 end がないこと
- cycle owner と edge direction の整合
- operator arity と incoming/outgoing degree の一致
- supported operator で leg order が導出可能であること
- Tensor IR metadata に geometry key がないこと
- version 0.1 の boundary 数制限

### Equation validation

`validate_equation` は LHS/RHS の diagram validation に加え、external input/output arity の一致を検査する。general diagram isomorphism は core requirement にしない。

### Catlab projection validation

`validate_catlab_projection` は次を比較する。

- owner count
- edge count
- end count
- source/target end
- mate involution のデータ
- vertex cycle successor
- boundary cycle successor

### Geometry validation

`validate_geometry` は次を検査する。

- geometry hash freshness
- local geometric cyclic incidence
- flow view の input-left/output-right
- input/output vertical order
- cyclic-circle view の west anchor

### Algebra validation

`verify_axiom_suite` は exact structure tensors で全公理の LHS/RHS component arrays を比較する。$C_2$ group algebra fixture を最低 gate とする。

この検証は、次の四層の convention mismatch をまとめて検出する。

- source vertex cycle
- `local_leg_order`
- provider axis order
- boundary free-index order

### Visual review

正解 PDF と panel crops は human review の ground truth とする。hard gate は pixel distance ではない。reviewer は次を確認する。

- operator の欠落・取り違え
- arrow direction
- open strand が閉じていないこと
- label occlusion
- accidental junction
- curve clipping
- parallel strand の可読性
- reference の diagrammatic convention と大きく異ならないこと

---

## 検証体制

### Package maintainer

- Julia loadability
- dependency resolution
- serialization migration
- deterministic output
- release manifest

### Diagram-semantics reviewer

- operator identity
- edge connectivity
- direction
- vertex cyclic incidence
- outer boundary cycle

画像だけではなく code/TOML を確認する。

### Algebra reviewer

- basis order
- provider axis convention
- structure constants
- coefficient ring
- exact component equality

### Publication reviewer

- final paper scale の可読性
- font/glyph
- clipping
- arrowhead
- parent LaTeX integration

美観改善のため Tensor IR を変更しない。

### Topology integration reviewer

Hopf benchmark 完了後に参加する。

- o-data から local fragment への lowering
- crossing/edge UID provenance
- topology move と non-topological normalization の区別
- Tensor IR から topology source を逆構成しないこと

---

## Claude セッションから得た訂正原則

### いきなり本番 o-graph を benchmark にしない

先行セッションでは、未検証の renderer に完全な o-graph 由来 TN の再現を要求した。その課題は次を同時に含んでいた。

- o-graph と post-replacement TN の識別
- MST local replacement の読解
- operator leg order
- open boundary
- crossing と routing
- glyph
- TikZ compile
- invariant calculation

数値試験が通っても図の意味が誤っている状態が発生した。訂正後の順序は次である。

$$
\text{Hopf axioms}
\to
\text{local MST replacement}
\to
\text{small composed TN}
\to
\text{full o-data lowering}.
$$

### o-graph と TN を混同しない

正しい authority chain は次である。

```text
o-data / o-graph
  -> local replacement compiler
  -> Tensor IR
  -> Geometry IR
  -> SVG/TikZ
```

各 artifact 名と provenance で層を明示する。

### named port を導入しない

`in1/out1/out2` を operator ごとに付け、その意味を画像角度から推定したことが矛盾を生んだ。actual edge-end と owner cycle を正本にする。

### boundary を drawable virtual node にしない

全 open ends を一座標へ collapse すると、閉 polygon、tear loop、偽 junction が生じる。boundary は non-drawn owner とし、各 end に独立な anchor point を与える。

### reference-image 座標再現を hard gate にしない

reference は正しい diagram と記号法を読む資料である。paper angle を測って source に埋め込まない。hard gate は次である。

```text
same connectivity
same direction
same cyclic incidence
```

### genus / planarity / Tutte を acceptance に使わない

- genus zero は crossing-free embedding の存在を意味する
- 任意の出力 drawing が crossing-free であることは意味しない
- ある drawing に crossing が見えることから positive genus は従わない
- Tutte embedding は前提条件を持ち、万能 string-diagram layout ではない

これらは独立 diagnostic にはなり得るが、Hopf diagram renderer の意味的合否を決めない。

### circuit diagram の言語へ退化させない

box、固定 port、orthogonal route を中心とする circuit representation は正解図の string-diagram 言語と異なる。operator label と smooth strand を用いる。

### runtime evidence なしに完了を宣言しない

Julia が `PATH` にない、test 未実行、古い PDF が開かれている、output overwrite に失敗している、といった状態で完了を宣言しない。

- Julia executable を複数経路で探索
- fresh output directory
- exact command/exit code/tool version/hash
- `PASS`, `FAIL`, `SKIP` を区別
- static-only の場合は明示

### 保留問題を隠さない

$0\to n$ の tensorand ambiguity を named port で隠さず、明示的な error と stop condition にする。

---

## 実装モジュール

| File | Responsibility |
|---|---|
| `identifiers.jl` | typed owner / edge-end ID |
| `operators.jl` | operator registry and arity |
| `tensor_ir.jl` | basis-independent directed ribbon Tensor IR |
| `validation.jl` | semantic consistency and scope enforcement |
| `leg_order.jl` | direction + cycle からの leg order |
| `presentation.jl` | edge labels and display overrides |
| `axioms.jl` | Hopf axiom diagrams and suites |
| `alg_provider.jl` | basis-dependent structure tensor contract |
| `examples.jl` | exact cyclic-group fixture |
| `alg_ir.jl` | component lowering and exact small evaluator |
| `layout.jl` | deterministic geometry and cycle validation |
| `svg_backend.jl` | immediate vector preview |
| `tikz_backend.jl` | publication source and PDF compile helper |
| `serialization.jl` | TOML and hashes |
| `catlab_adapter.jl` | ACSet projection |

---

## Public function inventory

### Tensor IR construction

```julia
new_diagram
add_vertex!
add_boundary!
add_edge!
set_cyclic_incidence!
set_boundary_cycle!
vertex
boundary
edge
incident_ends
owner_of
semantic_dict
semantic_hash
clone_diagram
```

### Validation and order derivation

```julia
validate_diagram
assert_valid
local_leg_order
boundary_flow_pattern
boundary_leg_order
input_edges
output_edges
```

### Presentation

```julia
document
annotate_edge!
override_vertex_label!
presentation_dict
validate_document
document_hash
```

### Hopf axioms

```julia
full_hopf_axioms
axiom_of_M_reference_suite
equation
validate_equation
validate_axiom_suite
associativity_equation
left_unit_equation
right_unit_equation
coassociativity_equation
left_counit_equation
right_counit_equation
delta_multiplicativity_equation
delta_unit_equation
epsilon_multiplicativity_equation
epsilon_unit_equation
left_antipode_equation
right_antipode_equation
```

### Algebra provider and lowering

```julia
basis_id
basis_dimension
structure_tensor
has_structure_tensor
component
validate_provider
change_basis
cyclic_group_algebra_provider
lower_to_alg_ir
alg_ir_latex
evaluate_alg_ir
evaluate_equation
verify_axiom_suite
```

### Geometry and rendering

```julia
LayoutConfig
layout_diagram
boundary_anchor_points
cyclically_equal
geometric_cyclic_incidence
validate_geometry
svg_string
write_svg
tikz_string
write_tikz
write_standalone_tex
compile_tikz
```

### Persistence and Catlab

```julia
save_toml
load_toml
to_catlab
validate_catlab_projection
```

---

## Dependencies

### Julia packages

- Julia 1.10 以上の 1.x
- Catlab.jl 0.17.x
- JSON3.jl 1.x
- OrderedCollections.jl 1.x
- standard libraries: Dates, Printf, SHA, TOML, UUIDs

Catlab の 0.17 系では breaking migration があり得るため、Catlab 依存コードを adapter 一枚へ隔離する。version 0.1 release 時点では 0.17.x を対象とする。

### External tools

- Quarto: `.qmd` の Julia engine 実行
- Graphviz `dot`: 任意。比較・診断用。core SVG renderer は native
- LuaLaTeX: standalone TikZ PDF compile
- `pdftoppm`: golden/reference PDF の raster review
- Git: source/history と clean integration

Quarto client は `engine: julia` を用いる。Quarto の Julia engine は project root の `Project.toml` を探索し、その環境で code cell を実行する。

---

## QMD client の責務

`.qmd` は researcher-facing client とする。各 client は問い、構築、validation、preview、publish、interpretation を一つの executable document にまとめる。

- `01_hopf_axioms_as_code.qmd`: reference/full suite の構築と一括生成
- `02_hg5_bialgebra_compatibility.qmd`: HG5 connectivity、cycle、Alg IR
- `03_alg_ir_basis_contract.qmd`: 基底境界と provider convention
- `04_open_boundary_convention.qmd`: flow/cyclic boundary view
- `05_golden_reference_validation.qmd`: correct reference と acceptance policy

再利用可能な実装は `.jl` に置き、QMD 内へ複製しない。QMD の生成物は fresh timestamped directory に書く。

---

## Local dynamic validation

bundle 作成環境には Julia と Quarto がないため、動的成功はローカルで確定する。

```bash
julia --startup-file=no --project=. scripts/bootstrap.jl
julia --startup-file=no --project=. scripts/validate_local.jl --render-qmd
```

exit code:

- `0`: mandatory と release check がすべて PASS
- `1`: mandatory check に FAIL
- `2`: mandatory は PASS だが release check に FAIL または SKIP

`SKIP` を `PASS` と報告しない。

validation report は fresh `validation/run_<timestamp>/` に作る。少なくとも次を記録する。

- Julia executable/version
- OS/architecture
- `Pkg.status()`
- resolved Manifest
- Catlab version
- static validation
- `Pkg.test()`
- exact $C_2$ axiom verification
- geometry cycle validation
- SVG/TikZ/PDF paths and hashes
- Quarto version/render status
- LuaLaTeX version/status
- remaining blockers

---

## Development sequence

本番 o-graph へ進む順序を固定する。

1. Hopf axiom reference suite の semantic validation
2. HG5 の boundary/local cycles の exact fixture
3. $C_2$ provider で full suite exact equality
4. SVG/TikZ/PDF generation と human review
5. 既存 Hopf algebra class の read-only provider adapter
6. 一つの local MST replacement
7. 二つ程度の local fragment composition
8. 一つの小さい既存 o-data fixture
9. complete o-graph lowering
10. cyclic/trace network layout と Taft symbolic backend

前段が green になる前に後段へ進まない。

---

## Stop conditions

次の場合、実装者は推測で進めず数学的判断を求める。

- current rule で operator tensorand order が一意に導出できない
- 既存 Hopf structure constants の axis convention が code/test から特定できない
- topology source が edge-end cycle を復元する情報を持たない
- 修正に per-diagram coordinate が必要になる
- reference と declared Tensor IR の connectivity/cycle が食い違う
- unrelated dirty worktree を変更する必要がある
- dynamic test を実行できないのに成功報告を要求される

---

## Release gate

次のいずれかが未達なら release 完了としない。

- `Pkg.test()` が実行され PASS
- reference/full axiom suite の semantic validation が PASS
- HG5 の exact connectivity/cycle test が PASS
- `cyclic_group_algebra_provider(2)` による full suite が exact PASS
- Catlab projection が direction/mate/next を保存
- geometry cycle validation が全 reference side で PASS
- generated TikZ が LuaLaTeX で compile
- QMD clients が top-to-bottom render
- output directory が fresh
- artifact hash と tool version が report にある
- authoritative source に named ports がない
- Tensor IR に per-diagram geometry がない
- provider permutation が文書化・test されている

---

## 成果物の authority map

```text
o-data / Gauss code        topology source of truth
Hopf Alg implementation    algebra source of truth
TensorDiagram              diagram semantics source of truth
StructureTensor / AlgIR     basis-dependent component representation
DiagramGeometry            mechanically derived placement
SVG / TikZ / PDF            generated publication artifacts
QMD                         executable experiment and publication orchestration
Git                         revision history
```

この境界を維持することが `diagram as a code` の中心である。論文図、CAS、Catlab projection、検証 fixture が同じ Tensor IR を参照することで、「図は正しいが計算が別物」「計算は通るが図の意味が違う」という分裂を防ぐ。
