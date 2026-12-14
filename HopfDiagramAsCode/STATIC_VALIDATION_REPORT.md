# Static validation report

This report covers checks available without a Julia runtime.
It does not claim that package loading, `Pkg.test()`, Catlab execution, QMD execution, or package-generated TikZ compilation succeeded.

| Check | Result | Detail |
|---|---|---|
| required:Project.toml | PASS | present |
| required:README.md | PASS | present |
| required:CLAUDE_LOCAL_WORK_INSTRUCTIONS.md | PASS | present |
| required:src/HopfDiagramAsCode.jl | PASS | present |
| required:src/tensor_ir.jl | PASS | present |
| required:src/axioms.jl | PASS | present |
| required:src/alg_ir.jl | PASS | present |
| required:src/catlab_adapter.jl | PASS | present |
| required:docs/SPECIFICATION_JA.md | PASS | present |
| required:docs/DECISIONS.md | PASS | present |
| required:docs/API.md | PASS | present |
| required:docs/ALG_PROVIDER_CONTRACT.md | PASS | present |
| required:docs/OPEN_BOUNDARY_CONVENTION.md | PASS | present |
| required:docs/CLAUDE_SESSION_CORRECTIONS.md | PASS | present |
| required:docs/CLAUDE_SESSION_SOURCE.md | PASS | present |
| required:docs/VALIDATION.md | PASS | present |
| required:golden/MANIFEST.md | PASS | present |
| required:golden/SEMANTIC_EXPECTATIONS.md | PASS | present |
| required:clients/01_hopf_axioms_as_code.qmd | PASS | present |
| required:clients/02_hg5_bialgebra_compatibility.qmd | PASS | present |
| required:clients/03_alg_ir_basis_contract.qmd | PASS | present |
| required:clients/04_open_boundary_convention.qmd | PASS | present |
| required:clients/05_golden_reference_validation.qmd | PASS | present |
| required:test/runtests.jl | PASS | present |
| required:scripts/python_math_crosscheck.py | PASS | present |
| required:MATH_CROSSCHECK_REPORT.md | PASS | present |
| required:golden/axiom_of_M.reference.pdf | PASS | present |
| required:golden/axiom_of_M.reference.png | PASS | present |
| Project.toml | PASS | 0.1.0 |
| include closure | PASS | complete |
| Pandoc math delimiters | PASS | clean |
| QMD front matter | PASS | clean |
| legacy debt absent from src | PASS | clean |
| required corrective implementations | PASS | present |
| no geometry fields in semantic source | PASS | clean |
| golden hash:golden/axiom_of_M.reference.pdf | PASS | 034d3de3298a4972cb6cb438a3d1c52f1f45aae6f79449365d4181f080bf4b53 |
| golden hash:golden/axiom_of_M.reference.png | PASS | 169820694c050daa563988f375c79786becab9f8374d928986616a90bbcffb2b |
| exact Python/Fraction mathematical cross-check | PASS | {"report": "C:\\Users\\Akaghef\\data\\21_研究\\_handoff\\HopfDiagramAsCode\\MATH_CROSSCHECK_REPORT.md", "json": "C:\\Users\\Akaghef\\data\\21_研究\\_handoff\\HopfDiagramAsCode\\MATH_CROSSCHECK_REPORT.json", "laws": 12} |
| Julia lexical balance | PASS | balanced |
| QMD Julia lexical balance | PASS | balanced |
| contains .md | PASS | , .aux, .css, .html, .jl, .js, .json, .log, .md, .pdf, .png, .py, .qmd, .svg, .tex, .tikz, .toml, .txt, .woff |
| contains .jl | PASS | , .aux, .css, .html, .jl, .js, .json, .log, .md, .pdf, .png, .py, .qmd, .svg, .tex, .tikz, .toml, .txt, .woff |
| contains .qmd | PASS | , .aux, .css, .html, .jl, .js, .json, .log, .md, .pdf, .png, .py, .qmd, .svg, .tex, .tikz, .toml, .txt, .woff |
| contains .pdf | PASS | , .aux, .css, .html, .jl, .js, .json, .log, .md, .pdf, .png, .py, .qmd, .svg, .tex, .tikz, .toml, .txt, .woff |
| contains .png | PASS | , .aux, .css, .html, .jl, .js, .json, .log, .md, .pdf, .png, .py, .qmd, .svg, .tex, .tikz, .toml, .txt, .woff |
