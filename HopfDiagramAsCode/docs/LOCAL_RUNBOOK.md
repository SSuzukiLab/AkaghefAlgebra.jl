# Local runbook

## This Windows machine

Windows Application Control blocks Julia package-image DLLs under the user
depot.  On this machine, add `--pkgimages=no` to every Julia command (fallback:
`--compiled-modules=no`).  Do not use `Pkg.test()`; invoke `test/runtests.jl`
directly:

```powershell
C:/Users/Akaghef/.julia/juliaup/julia-1.12.6+0.x64.w64.mingw32/bin/julia.exe `
  --startup-file=no --pkgimages=no --project=. test/runtests.jl
```

## Bootstrap

```bash
cd HopfDiagramAsCode
julia --startup-file=no --project=. scripts/bootstrap.jl
```

This instantiates and precompiles the project. It does not install a global Jupyter kernel because the QMD clients use Quarto’s native Julia engine.

## Unit and integration validation

```bash
julia --startup-file=no --project=. scripts/validate_local.jl
```

Add QMD rendering:

```bash
julia --startup-file=no --project=. scripts/validate_local.jl --render-qmd
```

Every run creates a new timestamped directory under `validation/`.

## Generate the reference suite

```bash
julia --startup-file=no --project=. scripts/render_axioms.jl
```

## Generate and replay phase-1 symbolic proofs

```powershell
julia --startup-file=no --pkgimages=no --project=. scripts/generate_phase1_calibrations.jl
julia --startup-file=no --pkgimages=no --project=. scripts/replay_proof.jl `
  generated/phase1/antipode_unit/certificate.json
```

The script writes separate LHS/RHS artifacts for every equation. It never writes equality signs.

## Render one client

```bash
quarto render clients/01_hopf_axioms_as_code.qmd
```

## Inspect HG5

```bash
quarto render clients/02_hg5_bialgebra_compatibility.qmd
```

The client prints the exact vertex and boundary cycles, lowers both sides to Alg IR, and checks them on the cyclic group algebra fixture.

## Compile standalone TikZ manually

```bash
lualatex -interaction=nonstopmode -halt-on-error generated/<run>/delta_multiplicativity__rhs.tex
```

Use the run-specific path; do not overwrite and reopen a previously reviewed PDF under the same filename.

## Integrate an existing Hopf algebra implementation

Implement `AbstractHopfAlgProvider` in a separate adapter file or package. Normalize array axes once to the documented convention, then run all full-suite algebra tests before using the provider on MST networks.

## Troubleshooting

### Julia not found

Probe rather than assuming `PATH`:

```powershell
where.exe julia
juliaup status
```

Then invoke the discovered executable explicitly.

### Catlab API error

Confine compatibility edits to `src/catlab_adapter.jl` and its tests. Do not change Tensor IR serialization to mirror a Catlab internal migration.

### Geometry cycle mismatch

Inspect the stored edge-end cycle and the left/right endpoint ordering. Do not fix it with coordinates or control points.

### Ambiguous leg order

Stop. The encountered operator is outside version 0.1, most likely a multi-leg all-in or all-out tensor. Do not invent named ports. Record the blocked operator and return to the deferred convention discussion.

### Diagram differs from the paper

First run semantic and geometric validation. If they pass, visual difference alone is not a defect. Reject only unreadable or misleading output, not a different mechanically chosen embedding.
