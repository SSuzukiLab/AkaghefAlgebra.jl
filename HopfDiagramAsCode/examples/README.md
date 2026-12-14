# Examples

The authoritative examples are constructed in `clients/*.qmd` and `src/axioms.jl`.

Run:

```bash
julia --startup-file=no --project=. scripts/render_axioms.jl
```

A fresh output directory will contain TOML semantic documents, SVG previews, TikZ snippets, standalone TeX, optional PDFs, and a hash manifest. Generated examples are intentionally not checked in as an alternative source of truth.
