# Hopf Alg provider contract

## Objective

The tensor diagram identifies abstract linear maps and their contractions. A separate Hopf-algebra implementation supplies basis-dependent component arrays. The provider boundary is the only place where the two conventions meet.

## Required interface

A provider subtype implements:

```julia
basis_id(provider)::Symbol
basis_dimension(provider)::Int
has_structure_tensor(provider, op::Symbol)::Bool
structure_tensor(provider, op::Symbol)::StructureTensor
```

`StructureTensor` records operator, basis ID, array, input arity, output arity, and the hard convention `:inputs_then_outputs`.

## Required array axes

| Operator | Array access | Mathematical coefficient |
|---|---|---|
| `M` | `data[i,j,k]` | $M^k_{ij}$ |
| `Delta` | `data[k,i,j]` | $\Delta^{ij}_k$ |
| `S` | `data[i,j]` | $S^j_i$ |
| `Eta` | `data[j]` | $\eta^j$ |
| `Epsilon` | `data[i]` | $\varepsilon_i$ |

The provider must normalize any existing convention before constructing `StructureTensor`. Per-operation or per-diagram axis flags are forbidden.

## Integration with the existing algebra library

The existing Hopf algebra classes should remain authoritative for:

- basis definition and ordering;
- multiplication, coproduct, antipode, unit, and counit;
- coefficient ring;
- exact/symbolic coefficient representation;
- basis transforms;
- sparse support, if available.

Implement one adapter subtype. Do not copy algebra implementation into this package.

Suggested skeleton:

```julia
struct ExistingHopfAdapter{H,B} <: AbstractHopfAlgProvider
    algebra::H
    basis::B
    tensors::Dict{Symbol,StructureTensor}
end

basis_id(p::ExistingHopfAdapter) = basis_identifier(p.basis)
basis_dimension(p::ExistingHopfAdapter) = length(p.basis)
has_structure_tensor(p::ExistingHopfAdapter, op) = haskey(p.tensors, op)
structure_tensor(p::ExistingHopfAdapter, op) = p.tensors[op]
```

Populate `tensors` once, with explicit `permutedims` where the existing library differs from the package convention.

## Validation

`validate_provider` checks:

- positive dimension;
- provider/tensor basis equality;
- operator arity equality;
- every array axis equals the basis dimension;
- registry/operator name equality.

The integration test must additionally evaluate all laws in `full_hopf_axioms()` for at least one known finite-dimensional Hopf algebra. The included cyclic group algebra fixture performs this with exact integer coefficients.

## Basis change

`change_basis(provider, P, new_basis_id)` is an exact reference implementation for table providers. The columns of $P$ are the new basis vectors in the old basis:

$$
f_a=\sum_i e_iP_{ia}.
$$

For $T:V^{\otimes m}\to V^{\otimes n}$, input axes transform by $P$ and output axes by $P^{-1}$, while the stored order remains `inputs_then_outputs`. The method is deliberately brute force and intended for validation-scale dimensions.

The Tensor-IR hash must be identical before and after choosing or changing a provider. Alg IR must record the chosen basis ID. A basis transformation may change every component array but may not mutate vertex cycles, edge connectivity, or boundary cycles. The test suite performs an actual rational shear of the cyclic-group fixture and rechecks all Hopf axioms exactly; merely renaming a basis ID is not accepted as a basis-change test.

## Production symbolic backend

The included brute-force evaluator is only a reference implementation. A production Taft backend should consume `AlgIR` and exploit:

- sparse structure constants;
- Kronecker constraints;
- modular index equations;
- powers of the root of unity;
- deterministic elimination order;
- exact coefficient arithmetic.

This backend must not add basis-dependent fields to `TensorDiagram`.
