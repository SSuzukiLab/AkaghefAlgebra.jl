# Area2 RT machine verification

## Current boundary

This package now distinguishes the wire objects `U`, `A=U*`, `D`, `V`, and
`Vstar` in the Tensor IR. Object labels participate in validation, matching,
composition, rewriting, semantic hashes, and JSON/TOML certificate round trips.
The earlier phase-1 diagrams remain `U`-typed by default.

The implemented double convention is Kassel's
`D(U)=(U^op)^* bowtie U = U^{*cop} bowtie U`, with vector-space normal order
`A tensor U`. The straightening rule is Kassel IX.4 (4.5). The canonical
element is represented by the `Coev_UA` cup, and

```text
R = sum_i (1_A tensor e_i) tensor (f^i tensor 1_U).
```

This is a construction in the IR, not a named assumption. The source boundary
is [Kas95, Definition IX.4.1, Lemma IX.4.2, (4.5), Theorem IX.4.4,
`^kas95-sec-0881`--`^kas95-sec-0888`]. The local Work is degraded because its
full OCR is unchecked; the cited original pages were visually checked in the
owning PJ260911 record `2026-09-22-210313-area2-rt-proof-checkpoint`.

## Replayed scope

The proof kernel replays the two canonical-element coproduct reductions, the
antipode transpose identity, both inverse products `R^{-1}R` and `RR^{-1}`, and
the simultaneous-antipode invariance. It also replays quasitriangularity on
the `U` and `A` generator subalgebras separately: 20 and 21 steps,
respectively. Both certificates declare `bijective_antipode`; the `U`
certificate runs from `Delta^op(x) R` to `R Delta(x)`, while the `A`
certificate runs in the displayed direction. The finite-dimensional
bijectivity input is named ([Larson–Sweedler, *When Hopf Algebras are Frobenius
Algebras*, 1969](https://epub.ub.uni-muenchen.de/7111/1/7111.pdf);
[Radford, *The Order of the Antipode of a Finite Dimensional Hopf Algebra is
Finite*, 1976](https://www.math.uic.edu/persisting_utilities/people/publications?netid=radford)).

YBE replays in 62 steps, from `R23 R13 R12` to `R12 R13 R23`.
The certificate uses the independently replayed U-generator
quasitriangularity proof at the first leg of the canonical R cup, the
`(Delta tensor id)R` dual-basis identity, and structural unit reductions.
Its metadata marks the reversed coproduct identity and whiskering as
creative steps. It declares `bijective_antipode` through that U proof.

For tangles, the four typed snake identities, strict identity insertion, and
height interchange replay. All 15 Kassel XII.2.2 pairs plus the frozen
quarter-turn are translated programmatically into typed Tensor IR. A positive
crossing expands to `tau compose (rho tensor rho)(R)`; a negative crossing
expands using `R^{-1}=(S tensor id)(R)` and the inverse order.

The Drinfeld element is constructed as a typed diagram,
`u=sum_i S_A^{-1}(f^i) tensor e_i`. The generator targets
`u x=S_D^2(x) u` are typed and rendered, but no inverse or innerness
certificate has been replayed. Two prerequisites do replay: transposing
`S^{-1}` across `Coev_UA` (3 steps) and anti-multiplicativity of `S_U^{-1}`
(4 steps), both derived from earlier rules under `bijective_antipode`.
The U-side innerness target still needs antipode/coproduct and product
rearrangements after the cross and dual-basis expansions. At the universal
bead level, RII and RIII now replay independently of that target, as detailed
below. The remaining mate and curl certificates are not implemented. The
ribbon element and trivial twist on the selected color remain separate named
assumptions. Kassel XII.2.2 is the literature presentation theorem; the
package does not attempt to prove it.

## Quasitriangularity proof and historical rule obstruction

`double_normal_product` constructs the double multiplication on `A,U,A,U`
coordinates using `Cross_UA` once, followed by `M_A` and `M`. The canonical
`R` is `Eta_A tensor Coev_UA tensor Eta`, and the coproduct of each generator
uses `Delta_U` or the flipped `Delta_A` of `A^cop`. These constructions give
typed diagrams for both sides of `R Delta(x)=Delta^op(x)R`, separately for
`x in U` and `x in A`. The resulting certificates and endpoint SVG/TikZ paths
are in the evidence JSON. Neither identity is registered as a base rule.

The original 19-rule registry had a concrete obstruction to the standard
cross-relation reduction. Every rule in that original registry preserves
the integer
`2 * #(Cross_UA) + #(Eval_AU)`: the sole cross rule replaces one `Cross_UA`
with two `Eval_AU` vertices, and every other rule has zero of both on each
side. But `Cross_UA(x tensor 1_A)=1_A tensor x` and
`Cross_UA(1_U tensor f)=f tensor 1_U` have weight 2 on the left and 0 on the
right. An earlier lead decision authorized seven defining equations of `A=U*`,
initially recorded as base rules:
pairing with both units, pairing with the products of `A` and `U`, pairing
with antipodes, and the two `Coev_UA`/`Eval_AU` snakes. The product pairing
orders are `(f,x_1),(g,x_2)` and `(f_1,x),(f_2,y)`. The five earlier
dual-basis identities remain base rules used by the existing R certificates.
They are mathematically recoverable from the pairing equations by the two
snake identities, but that derivation has not itself been replayed; their
original base status and the dependent certificates are retained as authorized.
The seven pairing equations, Kassel's cross equation, four two-sided
inverse-map equations, and twelve structural equations of the declared dual
Hopf algebra `A` are now `definition`-kind rules. Each is typechecked and
registration-checked on `C2`, `H4`, and `Q[S3]`: 87 exact diagnostics, not
proofs. The earlier dual-basis identities retain their authorized base
status. The former weight obstruction is removed.

The expanded crossing exposed a second *formal* gap: the `Sinv` operator on
`U` occurs in the cross formula, but no registered equation states that it is
inverse to `S` in the former registry. In particular, its
`invertible_antipode_A` assumption constrained `Sinv_A` only. Interpreting
`Sinv_U` as `S_U` on Sweedler `H4`
and interpret `Cross_UA` by the registered cross formula with that choice.
All other base diagrams retain their usual interpretation, and the cross
equation holds by construction. Under this interpretation the typed
`R Delta(x)=Delta^op(x) R` target fails for U basis element 3 in four output
coefficients; with the genuine inverse antipode the same exact calculation
passes. The countermodel is reproduced by
`area2_quasitriangular_gap_witness()` and checked in the package tests.
It was a countermodel to derivability from the *former* registry, not a
counterexample to the Drinfeld-double theorem. The lead's later schema
authorized two-sided inverse-map definitions on `U` and `A`, conditional on
`bijective_antipode`. The mutant now violates those definitions and is not a
model of the current registry. Quasitriangularity on both generator
subalgebras and YBE now replay; Drinfeld innerness and the remaining
Layer-T certificates remain open.

The canonical `Coev_UA` as a finite tensor also requires finite-dimensional
`U` (or a separately specified restricted dual); the current machine target
is understood in that finite-dimensional setting.

## Universal bead Layer T (2026-09-27 continuation)

`universal_tangle_value` now constructs the pair `(P_Γ,J_R)` directly from a
typed `RTProgram`. `P_Γ` records each oriented interval's incoming and
outgoing boundary endpoints. `J_R` is a zero-input Tensor-IR diagram with one
`D` output per interval. Positive and negative crossings emit the two D-typed
legs of the canonical `R` and `(S_U⊗id)R`, respectively. The graph traversal
routes each bead to its interval and multiplies in the reverse of the
orientation traversal, following Habiro's left-to-right word convention.
Upward strands apply `S_D` through the declared `TurnTransport_D` operation.
The right cup/cap places `κ` / `κ⁻¹`; left turns place the unit. Here `κ` is a
named assumption: a pivotal grouplike element of `D(U)` with
`Δκ=κ⊗κ`, `εκ=1`, `κ` invertible, and `S_D²=Ad_κ`. Only the curl relations
2.6± additionally assume a ribbon element `v` with `κ=u v⁻¹` and the
specified trivial twist. The bead placement follows
[Hab06, §7.3, Eq. (48), Figs. placing3--placing5], checked
against the admitted source's original TeX and figure PDFs. Habiro's universal
invariant also assigns a quantum-trace value to closed components; the
current constructor rejects those and covers interval components only.

The `definition`-kind equations name the two embeddings, D unit,
product, antipode, inverse antipode, coproduct, counit, their restrictions to
both generator embeddings, the two-sided inverse-map identities of the
declared `S_D^{-1}`, and upward-bead transport. The coalgebra formulas use
`Δ_D(a⊗x)=Σ(a₂⊗x₁)⊗(a₁⊗x₂)` and
`ε_D(a⊗x)=ε_A(a)ε_U(x)` in Kassel IX.4's `A^cop⊗U` convention. The
transport equation names Habiro's upward-antipode placement.
Each is checked structurally and by exact coordinate evaluation on `C2`,
`H4`, and `Q[S3]` before registration. These are finite registration
diagnostics, not universal proofs. `κ` and `κ⁻¹` remain formal pivotal
symbols; no ribbon element was selected for the three providers.

All 18 catalog pairs have typed universal values and equal connectivity. The
kernel replays strict bead identities for 2.1a, 2.2b, identity insertion, and
height interchange (zero steps). The pivotal inverse clauses replay 2.1b and
2.2a (one step each). The canonical inverse-R certificates, lifted through the
two double embeddings and upward bead transport, replay 2.4± (seven steps
each); step 5 records the identification with the whiskered inverse-R word as
the creative step. The independently replayed 62-step YBE certificate is lifted to three
D-bead wires; structural unit reductions identify its endpoints with the bead
products, giving a 23-step certificate for 2.5. These are proofs conditional
on their recorded assumptions, not consequences of the old V/V* certificates.

After the boundary-order soundness fix, the old 2.4- endpoint was found to
match the left inverse-R word only with its two D output legs exchanged:
strand 1 carries the A-side product and strand 2 the U-side product, whereas
the coordinate inverse certificate outputs U then A. The corrected lift
whiskers every replayed inverse step by the typed output permutation `[2,1]`.
The 2.4+ lift keeps its U,A order. Both reduced 2.5 bead words require the
same reversal `[3,2,1]` of the three D output legs relative to the canonical
YBE coordinate word; the YBE lift applies that permutation to every step.
The target bead identities and the underlying R-inverse and YBE certificates
are unchanged. The exact diagnostic and replay outcomes are recorded in
`../../../data/260927_area2-rii-kernel-repair.json`.
All 18 package test files passed 631/631 when run once each in four commands;
the single-process suite exceeded the 25-minute per-command limit.

The pivotal assumption is registered as five diagrammatic clauses: left and
right inverse of `κ`, `Δ_D(κ)=κ⊗κ`, `ε_D(κ)=1`, and
`S_D²(x)=κxκ⁻¹`. Each rule has assumption kind. No finite provider chooses a
`κ`, so finite diagnostics do not certify these clauses. The remaining
relations 2.3±, 2.6±, 2.7±, 2.8±, and quarter-turn are typed but not replayed.
For 2.7±/2.8±, applying the two crossing transport lemmas leaves a product
of the form `κ⁻¹ a κ b` (or its reversed order) on one bead wire. The available
pivotal inverse clauses do not apply across `a`; proving the needed general
conjugation reduction requires further D-algebra and antipode compatibility
certificates. This is an obstruction in the current rule registry, not a
counterexample to the tangle relation.

The 2.6± catalog has the identity as its colored-tangle target. Its universal
curl bead need not equal `1_D`; the ribbon specialization must first identify
the curl with the appropriate ribbon twist, and triviality must then be applied
on the selected color. Accordingly, a direct certificate from its present
`D`-valued curl endpoint to `1_D` would cross the universal-to-colored boundary.
The current source words are, with `R=Σ e_i⊗f^i` and `i_U,i_A` the two double
embeddings, `Σ S_D(i_U(e_i)) κ⁻¹ S_D(i_A(f^i))` for 2.6+ and
`Σ S_D(i_A(f^i)) κ⁻¹ S_D(i_U(S_U(e_i)))` for 2.6−. These are constructed
endpoints, not curl reductions.
The ribbon reduction remains unproved here, and no ribbon-specific equality is
registered as a base or definition rule.

Kassel VIII.4 Proposition 4.1, equations (4.1)--(4.3), supplies the typed
candidate `u⁻¹=Σ S_D⁻¹(\bar t_i)\bar s_i` and the target `S_D²=Ad_u`.
The three finite providers satisfy the explicit u-coordinate formula,
both inverse products, and innerness in the concrete double matrices. No
kernel certificate for these statements exists yet. The Kassel Work's OCR is
degraded; the locator was checked against its PDF page 189 / printed page 180.

The D coproduct and counit definitions are registered on the packed `A⊗U`
coordinates and separately on the `U` and `A` generators. Exact checks on
`C2`, `H4`, and `Q[S3]` detect registration mistakes; they do not derive the
general D Hopf identities. Both `S_D` and `S_D^{-1}` reverse products on the
`U/U`, `A/A`, and normal-order `A/U` embedded generator pairs by replayed
certificates. The reverse mixed `U/A` product and unrestricted D law remain
open. In particular, D associativity, unit, and antipode convolution have no
replayed certificates, so the pivotal conjugation direction cannot yet be
used in the outstanding mixed-turn and Drinfeld-u proofs. The new proof
artifacts and their exact scope are listed in
`../../../data/260927_area2-hopf-structure.json`.

Adversarial placement diagnostics reject replacing an upward `S_D` transport
by `S_D⁻¹`, removing a right-turn `κ`, and flipping one crossing sign. Replaying
the 2.4± and 2.5 certificates with a sign-flipped source crossing fails; the
2.1b and 2.2a certificates fail when the source `κ` is replaced by the unit. The
sign faults are first distinguishable at the crossing-transport lemmas:
2.4+ has two `R` pairs and no `R⁻¹` pair, 2.4− the reverse, and 2.5 has two
`R` pairs and one `R⁻¹` pair instead of three `R` pairs. The κ faults remove
the occurrence of the relevant pivotal inverse clause. The
`H4` matrices distinguish `S_D` from `S_D⁻¹` and `R` from `R⁻¹`.
Finite checks detect mis-registration of the bead convention; they do not
establish move invariance. A forged strict-snake certificate is rejected by replay.

Remaining proof work: derive the general D-algebra/turn reductions, replay
2.3±, 2.7±, 2.8±, and quarter-turn under the named pivotal assumption, then
replay 2.6± under the separate ribbon and trivial-twist assumption. The
Drinfeld-u proof is a separate work item. The source's tangle-presentation
theorem remains a separate literature dependency.

Regenerate the interval-bead evidence and replay a saved strict certificate
from the repository root with:

```powershell
C:/Users/Akaghef/.julia/juliaup/julia-1.12.6+0.x64.w64.mingw32/bin/julia.exe `
  --startup-file=no --pkgimages=no `
  --project=threads/PJ260902/code/HopfDiagramAsCode `
  threads/PJ260902/code/HopfDiagramAsCode/scripts/generate_area2_universal.jl

C:/Users/Akaghef/.julia/juliaup/julia-1.12.6+0.x64.w64.mingw32/bin/julia.exe `
  --startup-file=no --pkgimages=no `
  --project=threads/PJ260902/code/HopfDiagramAsCode `
  threads/PJ260902/code/HopfDiagramAsCode/scripts/replay_area2_proof.jl `
  layer_t_universal `
  threads/PJ260902/code/HopfDiagramAsCode/generated/area2_rt/layer_t_universal/2_1a/certificate.json

C:/Users/Akaghef/.julia/juliaup/julia-1.12.6+0.x64.w64.mingw32/bin/julia.exe `
  --startup-file=no --pkgimages=no `
  --project=threads/PJ260902/code/HopfDiagramAsCode `
  threads/PJ260902/code/HopfDiagramAsCode/scripts/generate_area2_w1_progress.jl rii

C:/Users/Akaghef/.julia/juliaup/julia-1.12.6+0.x64.w64.mingw32/bin/julia.exe `
  --startup-file=no --pkgimages=no `
  --project=threads/PJ260902/code/HopfDiagramAsCode `
  threads/PJ260902/code/HopfDiagramAsCode/scripts/generate_area2_w1_progress.jl riii

C:/Users/Akaghef/.julia/juliaup/julia-1.12.6+0.x64.w64.mingw32/bin/julia.exe `
  --startup-file=no --pkgimages=no `
  --project=threads/PJ260902/code/HopfDiagramAsCode `
  threads/PJ260902/code/HopfDiagramAsCode/scripts/generate_area2_w1_progress.jl snakes
```

## Reproduction

From the repository root:

```powershell
C:/Users/Akaghef/.julia/juliaup/julia-1.12.6+0.x64.w64.mingw32/bin/julia.exe `
  --startup-file=no --pkgimages=no `
  --project=threads/PJ260902/code/HopfDiagramAsCode `
  threads/PJ260902/code/HopfDiagramAsCode/test/runtests.jl

C:/Users/Akaghef/.julia/juliaup/julia-1.12.6+0.x64.w64.mingw32/bin/julia.exe `
  --startup-file=no --pkgimages=no `
  --project=threads/PJ260902/code/HopfDiagramAsCode `
  threads/PJ260902/code/HopfDiagramAsCode/scripts/generate_area2_rt.jl

C:/Users/Akaghef/.julia/juliaup/julia-1.12.6+0.x64.w64.mingw32/bin/julia.exe `
  --startup-file=no --pkgimages=no `
  --project=threads/PJ260902/code/HopfDiagramAsCode `
  threads/PJ260902/code/HopfDiagramAsCode/scripts/replay_area2_proof.jl `
  layer_u `
  threads/PJ260902/code/HopfDiagramAsCode/generated/area2_rt/layer_u/double_YBE/certificate.json
```

The durable summary is
`threads/PJ260902/data/260927_area2-machine-verification.json`; generated SVG,
TikZ, component formulas, and replayable certificates are under
`generated/area2_rt/`.
