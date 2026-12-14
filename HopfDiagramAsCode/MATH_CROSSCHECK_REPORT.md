# Exact mathematical cross-check

This report was generated without a Julia runtime by an independent Python/Fraction implementation.
It checks the mathematical axis convention and change-of-basis formula; it does not claim that the Julia package loaded or its tests ran.

- Fixture: group algebra of the cyclic group C2
- Coefficients: exact rational numbers
- Change-of-basis columns: `[[1,1],[0,1]]` in the old basis

| Hopf law | Original basis | Sheared basis |
|---|---|---|
| `associativity` | PASS | PASS |
| `left_unit` | PASS | PASS |
| `right_unit` | PASS | PASS |
| `coassociativity` | PASS | PASS |
| `left_counit` | PASS | PASS |
| `right_counit` | PASS | PASS |
| `delta_multiplicativity` | PASS | PASS |
| `delta_unit` | PASS | PASS |
| `epsilon_multiplicativity` | PASS | PASS |
| `epsilon_unit` | PASS | PASS |
| `left_antipode` | PASS | PASS |
| `right_antipode` | PASS | PASS |

## Component change

| Structure tensor | Components changed |
|---|---|
| `M` | yes |
| `Delta` | yes |
| `S` | no |
| `Eta` | no |
| `Epsilon` | yes |

All twelve Hopf-algebra laws passed before and after the actual basis transformation.
The Tensor IR is not involved in this script and therefore remains basis-independent by construction.

JSON SHA-256 after write: `96d47cb68c21c575669dbaa84e2f3024d1c7cdd4138ad4c5de8dce1936a26271`
