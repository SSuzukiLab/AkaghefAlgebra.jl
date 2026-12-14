from __future__ import annotations

from fractions import Fraction
from itertools import product
from pathlib import Path
import hashlib
import json

D = 2
R = range(D)


def zeros(rank: int):
    return {idx: Fraction(0) for idx in product(R, repeat=rank)}


M = zeros(3)
Delta = zeros(3)
S = zeros(2)
Eta = zeros(1)
Epsilon = zeros(1)

for i, j in product(R, repeat=2):
    M[i, j, (i + j) % D] = Fraction(1)
for k in R:
    Delta[k, k, k] = Fraction(1)
    S[k, (-k) % D] = Fraction(1)
    Epsilon[(k,)] = Fraction(1)
Eta[(0,)] = Fraction(1)

OLD = {"M": M, "Delta": Delta, "S": S, "Eta": Eta, "Epsilon": Epsilon}
ARITY = {"M": (2, 1), "Delta": (1, 2), "S": (1, 1), "Eta": (0, 1), "Epsilon": (1, 0)}
P = [[Fraction(1), Fraction(1)], [Fraction(0), Fraction(1)]]
Pinv = [[Fraction(1), Fraction(-1)], [Fraction(0), Fraction(1)]]


def transform(data, nin: int, nout: int):
    rank = nin + nout
    out = zeros(rank)
    for new_idx in product(R, repeat=rank):
        value = Fraction(0)
        for old_idx in product(R, repeat=rank):
            coefficient = data[old_idx]
            for axis in range(nin):
                coefficient *= P[old_idx[axis]][new_idx[axis]]
            for output_number in range(nout):
                axis = nin + output_number
                coefficient *= Pinv[new_idx[axis]][old_idx[axis]]
            value += coefficient
        out[new_idx] = value
    return out


NEW = {name: transform(OLD[name], *ARITY[name]) for name in OLD}


def delta(i: int, j: int) -> Fraction:
    return Fraction(int(i == j))


def verify(T):
    m = T["M"]
    co = T["Delta"]
    s = T["S"]
    eta = T["Eta"]
    eps = T["Epsilon"]
    laws: dict[str, bool] = {}

    laws["associativity"] = all(
        sum(m[i, j, p] * m[p, k, o] for p in R)
        == sum(m[j, k, p] * m[i, p, o] for p in R)
        for i, j, k, o in product(R, repeat=4)
    )
    laws["left_unit"] = all(
        sum(eta[(u,)] * m[u, i, o] for u in R) == delta(i, o)
        for i, o in product(R, repeat=2)
    )
    laws["right_unit"] = all(
        sum(eta[(u,)] * m[i, u, o] for u in R) == delta(i, o)
        for i, o in product(R, repeat=2)
    )
    laws["coassociativity"] = all(
        sum(co[k, p, c] * co[p, a, b] for p in R)
        == sum(co[k, a, p] * co[p, b, c] for p in R)
        for k, a, b, c in product(R, repeat=4)
    )
    laws["left_counit"] = all(
        sum(eps[(a,)] * co[k, a, o] for a in R) == delta(k, o)
        for k, o in product(R, repeat=2)
    )
    laws["right_counit"] = all(
        sum(co[k, o, b] * eps[(b,)] for b in R) == delta(k, o)
        for k, o in product(R, repeat=2)
    )
    laws["delta_multiplicativity"] = all(
        sum(m[x, y, z] * co[z, a, b] for z in R)
        == sum(
            co[x, p, q] * co[y, r, u] * m[p, r, a] * m[q, u, b]
            for p, q, r, u in product(R, repeat=4)
        )
        for x, y, a, b in product(R, repeat=4)
    )
    laws["delta_unit"] = all(
        sum(eta[(k,)] * co[k, a, b] for k in R) == eta[(a,)] * eta[(b,)]
        for a, b in product(R, repeat=2)
    )
    laws["epsilon_multiplicativity"] = all(
        sum(m[x, y, z] * eps[(z,)] for z in R) == eps[(x,)] * eps[(y,)]
        for x, y in product(R, repeat=2)
    )
    laws["epsilon_unit"] = sum(eta[(k,)] * eps[(k,)] for k in R) == 1
    laws["left_antipode"] = all(
        sum(co[x, p, q] * s[p, r] * m[r, q, o] for p, q, r in product(R, repeat=3))
        == eps[(x,)] * eta[(o,)]
        for x, o in product(R, repeat=2)
    )
    laws["right_antipode"] = all(
        sum(co[x, p, q] * s[q, r] * m[p, r, o] for p, q, r in product(R, repeat=3))
        == eps[(x,)] * eta[(o,)]
        for x, o in product(R, repeat=2)
    )
    return laws


old_laws = verify(OLD)
new_laws = verify(NEW)
changed = {name: OLD[name] != NEW[name] for name in OLD}

result = {
    "format": "hopf-diagram-as-code/python-math-crosscheck/1",
    "dimension": D,
    "basis_change": [[str(x) for x in row] for row in P],
    "old_laws": old_laws,
    "new_laws": new_laws,
    "structure_tensors_changed": changed,
}

if not all(old_laws.values()):
    raise SystemExit("original C2 structure tensors failed a Hopf law")
if not all(new_laws.values()):
    raise SystemExit("basis-transformed C2 structure tensors failed a Hopf law")
if not any(changed.values()):
    raise SystemExit("basis transformation did not change any structure tensor")

root = Path(__file__).resolve().parents[1]
json_path = root / "MATH_CROSSCHECK_REPORT.json"
md_path = root / "MATH_CROSSCHECK_REPORT.md"
json_path.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")

lines = [
    "# Exact mathematical cross-check",
    "",
    "This report was generated without a Julia runtime by an independent Python/Fraction implementation.",
    "It checks the mathematical axis convention and change-of-basis formula; it does not claim that the Julia package loaded or its tests ran.",
    "",
    "- Fixture: group algebra of the cyclic group C2",
    "- Coefficients: exact rational numbers",
    "- Change-of-basis columns: `[[1,1],[0,1]]` in the old basis",
    "",
    "| Hopf law | Original basis | Sheared basis |",
    "|---|---|---|",
]
for name in old_laws:
    lines.append(f"| `{name}` | {'PASS' if old_laws[name] else 'FAIL'} | {'PASS' if new_laws[name] else 'FAIL'} |")
lines += [
    "",
    "## Component change",
    "",
    "| Structure tensor | Components changed |",
    "|---|---|",
]
for name, value in changed.items():
    lines.append(f"| `{name}` | {'yes' if value else 'no'} |")
lines += [
    "",
    "All twelve Hopf-algebra laws passed before and after the actual basis transformation.",
    "The Tensor IR is not involved in this script and therefore remains basis-independent by construction.",
    "",
    f"JSON SHA-256 after write: `{hashlib.sha256(json_path.read_bytes()).hexdigest()}`",
]
md_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
print(json.dumps({"report": str(md_path), "json": str(json_path), "laws": len(old_laws)}, ensure_ascii=False))
