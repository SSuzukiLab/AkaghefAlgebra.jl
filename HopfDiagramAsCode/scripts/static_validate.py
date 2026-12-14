from __future__ import annotations

import hashlib
import json
import re
import subprocess
import sys
import tomllib
from pathlib import Path

ROOT = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else Path(__file__).resolve().parents[1]
CHECKS: list[tuple[str, bool, str]] = []


def check(name: str, condition: bool, detail: str) -> None:
    CHECKS.append((name, bool(condition), detail))


REQUIRED = [
    "Project.toml",
    "README.md",
    "CLAUDE_LOCAL_WORK_INSTRUCTIONS.md",
    "src/HopfDiagramAsCode.jl",
    "src/tensor_ir.jl",
    "src/axioms.jl",
    "src/alg_ir.jl",
    "src/catlab_adapter.jl",
    "docs/SPECIFICATION_JA.md",
    "docs/DECISIONS.md",
    "docs/API.md",
    "docs/ALG_PROVIDER_CONTRACT.md",
    "docs/OPEN_BOUNDARY_CONVENTION.md",
    "docs/CLAUDE_SESSION_CORRECTIONS.md",
    "docs/CLAUDE_SESSION_SOURCE.md",
    "docs/VALIDATION.md",
    "golden/MANIFEST.md",
    "golden/SEMANTIC_EXPECTATIONS.md",
    "clients/01_hopf_axioms_as_code.qmd",
    "clients/02_hg5_bialgebra_compatibility.qmd",
    "clients/03_alg_ir_basis_contract.qmd",
    "clients/04_open_boundary_convention.qmd",
    "clients/05_golden_reference_validation.qmd",
    "test/runtests.jl",
    "scripts/python_math_crosscheck.py",
    "MATH_CROSSCHECK_REPORT.md",
    "golden/axiom_of_M.reference.pdf",
    "golden/axiom_of_M.reference.png",
]
for rel in REQUIRED:
    check(f"required:{rel}", (ROOT / rel).is_file(), "present" if (ROOT / rel).is_file() else "missing")

try:
    project = tomllib.loads((ROOT / "Project.toml").read_text(encoding="utf-8"))
    check("Project.toml", project.get("name") == "HopfDiagramAsCode", str(project.get("version")))
except Exception as exc:
    check("Project.toml", False, repr(exc))

main = (ROOT / "src" / "HopfDiagramAsCode.jl").read_text(encoding="utf-8")
includes = re.findall(r'include\("([^"]+)"\)', main)
missing_includes = [name for name in includes if not (ROOT / "src" / name).is_file()]
check("include closure", not missing_includes, str(missing_includes or "complete"))

bad_delimiters = []
for path in list(ROOT.rglob("*.md")) + list(ROOT.rglob("*.qmd")):
    text = path.read_text(encoding="utf-8")
    prose = re.sub(r"```.*?```", "", text, flags=re.DOTALL)
    if any(token in prose for token in (r"\(", r"\)", r"\[", r"\]")):
        bad_delimiters.append(str(path.relative_to(ROOT)))
check("Pandoc math delimiters", not bad_delimiters, str(bad_delimiters or "clean"))

qmd_errors = []
for path in ROOT.rglob("*.qmd"):
    text = path.read_text(encoding="utf-8")
    if not text.startswith("---\n") or "\n---\n" not in text[4:]:
        qmd_errors.append(f"{path.name}: front matter")
    front = text.split("\n---\n", 1)[0]
    if not re.search(r"(?m)^engine:\s*julia\s*$", front):
        qmd_errors.append(f"{path.name}: engine is not julia")
check("QMD front matter", not qmd_errors, str(qmd_errors or "clean"))

src_text = "\n".join(path.read_text(encoding="utf-8") for path in sorted((ROOT / "src").glob("*.jl")))
legacy_patterns = {
    "named port in1": r"\bin1\b",
    "named port in2": r"\bin2\b",
    "named port out1": r"\bout1\b",
    "named port out2": r"\bout2\b",
    "PinHint": r"\bPinHint\b",
    "ViaHint": r"\bViaHint\b",
    "WayPoint": r"\bWayPoint\b",
    "RankHint": r"\bRankHint\b",
}
legacy_hits = [name for name, pattern in legacy_patterns.items() if re.search(pattern, src_text)]
check("legacy debt absent from src", not legacy_hits, str(legacy_hits or "clean"))

required_source_patterns = {
    "actual basis-change implementation": r"function\s+change_basis\(",
    "boundary flow word": r"function\s+boundary_flow_pattern\(",
    "geometric boundary-cycle validation": r"function\s+geometric_boundary_cycle\(",
    "ambiguous all-out rejection": r"AmbiguousLegOrderError",
    "presentation validation": r"function\s+validate_document\(",
}
missing_source_patterns = [
    name for name, pattern in required_source_patterns.items()
    if not re.search(pattern, src_text)
]
check("required corrective implementations", not missing_source_patterns,
      str(missing_source_patterns or "present"))

semantic_sources = [ROOT / "src" / name for name in ("tensor_ir.jl", "operators.jl", "axioms.jl")]
layout_tokens = re.compile(r"\b(Pin|Waypoint|control_points|vertex_coordinates|edge_path)\b")
layout_hits = [str(path.relative_to(ROOT)) for path in semantic_sources if layout_tokens.search(path.read_text(encoding="utf-8"))]
check("no geometry fields in semantic source", not layout_hits, str(layout_hits or "clean"))

expected_hashes = {
    "golden/axiom_of_M.reference.pdf": "034d3de3298a4972cb6cb438a3d1c52f1f45aae6f79449365d4181f080bf4b53",
    "golden/axiom_of_M.reference.png": "169820694c050daa563988f375c79786becab9f8374d928986616a90bbcffb2b",
}
for rel, expected in expected_hashes.items():
    path = ROOT / rel
    actual = hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else "missing"
    check(f"golden hash:{rel}", actual == expected, actual)

math_process = subprocess.run(
    [sys.executable, str(ROOT / "scripts" / "python_math_crosscheck.py")],
    cwd=ROOT,
    text=True,
    capture_output=True,
)
check(
    "exact Python/Fraction mathematical cross-check",
    math_process.returncode == 0,
    (math_process.stdout + math_process.stderr).strip() or "completed",
)

# Lightweight delimiter scan. It does not claim to replace Julia parsing.
def balanced_julia(path: Path) -> tuple[bool, str]:
    text = path.read_text(encoding="utf-8")
    stack: list[tuple[str, int]] = []
    pairs = {')': '(', ']': '[', '}': '{'}
    openers = set(pairs.values())
    i = 0
    state = "code"
    block_depth = 0
    while i < len(text):
        c = text[i]
        n = text[i + 1] if i + 1 < len(text) else ""
        if state == "code":
            if c == '#' and n == '=':
                state = "block_comment"; block_depth = 1; i += 2; continue
            if c == '#':
                state = "line_comment"; i += 1; continue
            if text.startswith('"""', i):
                state = "triple"; i += 3; continue
            if c == '"':
                state = "string"; i += 1; continue
            if c in openers:
                stack.append((c, i))
            elif c in pairs:
                if not stack or stack[-1][0] != pairs[c]:
                    return False, f"unmatched {c} at {i}"
                stack.pop()
            i += 1; continue
        if state == "line_comment":
            if c == '\n': state = "code"
            i += 1; continue
        if state == "block_comment":
            if c == '#' and n == '=':
                block_depth += 1; i += 2; continue
            if c == '=' and n == '#':
                block_depth -= 1; i += 2
                if block_depth == 0: state = "code"
                continue
            i += 1; continue
        if state == "string":
            if c == '\\': i += 2; continue
            if c == '"': state = "code"
            i += 1; continue
        if state == "triple":
            if text.startswith('"""', i): state = "code"; i += 3; continue
            if c == '\\': i += 2; continue
            i += 1; continue
    if state in {"string", "triple", "block_comment"}:
        return False, f"unterminated {state}"
    if stack:
        return False, f"unclosed {stack[-1]}"
    return True, "balanced"

julia_failures = []
for path in sorted(ROOT.rglob("*.jl")):
    ok, detail = balanced_julia(path)
    if not ok:
        julia_failures.append(f"{path.relative_to(ROOT)}: {detail}")
check("Julia lexical balance", not julia_failures, str(julia_failures or "balanced"))

qmd_julia_failures = []
for path in sorted(ROOT.rglob("*.qmd")):
    text = path.read_text(encoding="utf-8")
    for index, match in enumerate(re.finditer(r"```\{julia\}\s*\n(.*?)```", text, flags=re.DOTALL), start=1):
        scratch = ROOT / ".static_qmd_chunk.jl"
        scratch.write_text(match.group(1), encoding="utf-8")
        ok, detail = balanced_julia(scratch)
        scratch.unlink(missing_ok=True)
        if not ok:
            qmd_julia_failures.append(f"{path.relative_to(ROOT)} chunk {index}: {detail}")
check("QMD Julia lexical balance", not qmd_julia_failures,
      str(qmd_julia_failures or "balanced"))

extensions = {path.suffix for path in ROOT.rglob("*") if path.is_file()}
for ext in (".md", ".jl", ".qmd", ".pdf", ".png"):
    check(f"contains {ext}", ext in extensions, ", ".join(sorted(extensions)))

report = ROOT / "STATIC_VALIDATION_REPORT.md"
lines = [
    "# Static validation report",
    "",
    "This report covers checks available without a Julia runtime.",
    "It does not claim that package loading, `Pkg.test()`, Catlab execution, QMD execution, or package-generated TikZ compilation succeeded.",
    "",
    "| Check | Result | Detail |",
    "|---|---|---|",
]
for name, ok, detail in CHECKS:
    lines.append(f"| {name} | {'PASS' if ok else 'FAIL'} | {detail.replace('|', r'\|')} |")
report.write_text("\n".join(lines) + "\n", encoding="utf-8")

failures = [item for item in CHECKS if not item[1]]
print(json.dumps({"checks": len(CHECKS), "failures": len(failures), "report": str(report)}, ensure_ascii=False))
if failures:
    for item in failures:
        print("FAIL", item)
    raise SystemExit(1)
