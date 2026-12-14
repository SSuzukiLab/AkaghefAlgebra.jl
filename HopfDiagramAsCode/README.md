# HopfDiagramAsCode.jl

HopfDiagramAsCode.jl は、Hopf 代数の string diagram を **座標付き TikZ ではなく、基底非依存な directed ribbon tensor diagram としてコード化する**ための Julia パッケージである。

初期 benchmark は、添付された正解図 `golden/axiom_of_M.reference.pdf` に含まれる Hopf 代数の公理図である。いきなり本番の o-graph から TN を復元せず、まず小さく正解のある公理図で、次を独立に検証する。

- edge connectivity
- 各 vertex の incident edge-end の巡回順
- open edge の外周巡回順
- edge direction
- operator arity
- Tensor IR から Alg IR への構造定数 lowering
- 決定的 SVG / TikZ 生成

`=` を図の間に置く処理は単純な文書組版であり、core renderer の実装対象外である。各等式の左辺と右辺は独立した `DiagramDocument` として生成される。

## 最重要の境界

$$
\text{Tensor IR}
\xrightarrow[\text{basis selection}]{\text{Hopf Alg provider}}
\text{Alg IR}.
$$

基底を変えても変わらないものは Tensor IR に置く。

- operator $M,\Delta,S,\eta,\varepsilon$
- edge connectivity
- edge direction
- vertex の cyclic incidence
- outer boundary の cyclic incidence

基底を変えると変わるものは Alg IR に置く。

- $M^k_{ij}$
- $\Delta^{ij}_k$
- $S^j_i$
- index assignment
- component expression

座標・曲線・font・線幅はどちらでもなく Geometry / Presentation IR に置く。

## 規範仕様

設計判断の短い規範台帳は [`docs/DECISIONS.md`](docs/DECISIONS.md)、一次文書は [`docs/SPECIFICATION_JA.md`](docs/SPECIFICATION_JA.md) である。英語版の詳細仕様は [`docs/SPECIFICATION.md`](docs/SPECIFICATION.md)、Claude セッションで生じた設計債務と訂正原則は [`docs/CLAUDE_SESSION_CORRECTIONS.md`](docs/CLAUDE_SESSION_CORRECTIONS.md) に分離している。入力 transcript の provenance と SHA-256 は [`docs/CLAUDE_SESSION_SOURCE.md`](docs/CLAUDE_SESSION_SOURCE.md) に記録した。

## Quick start

```bash
cd HopfDiagramAsCode
julia --project=. scripts/bootstrap.jl
julia --project=. scripts/validate_local.jl --render-qmd
```

Quarto client の入口は次である。

```bash
quarto render clients/01_hopf_axioms_as_code.qmd
```

## Directory map

```text
src/       reusable Julia implementation
clients/   .qmd executable clients
docs/      architecture, specification, validation and handoff
scripts/   bootstrap, rendering and local validation
test/      semantic, renderer, Catlab and Alg IR tests
golden/    user-supplied correct figure and derived visual crops
examples/  serialized diagram examples
generated/ derived artifacts; not authoritative
```

## Symbolic proof checking

Phase-1 proof replay, derived-rule registration, abstract-index output, and
highlighted proof export are specified in
[`docs/SYMBOLIC_PROOF_CHECKER.md`](docs/SYMBOLIC_PROOF_CHECKER.md).  Rules are
diagram pairs; formula strings are documentation only.

## 検証状態

作成環境には Julia / Quarto runtime がないため、`Pkg.test()` と QMD 実行はローカル gate に委ねる。一方、source-tree 検査と、C2 group algebra の構造定数を実際に有理基底変換した前後で12個の Hopf 公理を確認する独立 Python/Fraction cross-check は実行済みである。

- [`STATIC_VALIDATION_REPORT.md`](STATIC_VALIDATION_REPORT.md)
- [`MATH_CROSSCHECK_REPORT.md`](MATH_CROSSCHECK_REPORT.md)

これらは Julia package の動的成功を代用しない。最終 gate は `scripts/validate_local.jl --render-qmd` である。

## Golden figure

- `golden/axiom_of_M.reference.pdf`: 添付された正解図そのもの
- `golden/axiom_of_M.reference.png`: 250 dpi render
- `golden/panels/*.png`: visual review 用 crop

正解図は、意味構造と表記慣習を読み取る ground truth である。pixel-level な同一性は hard acceptance gate ではない。hard gate は connectivity と cyclic incidence の一致である。

## Location

このパッケージは研究リポジトリのスレッド PJ260902 で作られ、2026-12-14 に `lib/algebra.jl/HopfDiagramAsCode` へ移された。AkaghefAlgebra 本体のモジュールには含めず、同じリポジトリの中の別パッケージとして置く。本体に入れると、AkaghefAlgebra を読み込むすべての環境の Manifest を解き直す必要が生じるからである。

- `src/area3_closure.jl`、`area3_relative.jl`、`area3_beads.jl`、`area3_kashaev.jl` はパッケージのモジュールに含まれない独立のモジュールで、利用側が `Main` に `include` する。
- スレッドの `data/` に保存した証明を再生する Area3 のモジュール（`area3_na2.jl`、`area3_minimal.jl`、`area3_functor.jl`）、証明書を生成するスクリプト、保存した証明との照合試験は、研究リポジトリの `threads/PJ260902/code/drivers/` に残した。
- `data/260922_crossing-quarter-turn.json` は `area2_kassel_relations` が読む凍結済みの入力で、来歴は `data/README.md` にある。
