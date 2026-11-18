module AkaghefAlgebra

# Core (Phase D-2, D-3)
include("Core/NumericType.jl")
include("Core/SpaceSpec.jl")
include("Core/Interfaces.jl")

# Polynomial island (Phase D-4)
include("Polynomial/PolAlg.jl")
using .PolAlgs: PolAlg, polalg, coefficients, monomials, nterms, nvars, space,
                simplify, iscanonical, calc, evaluate
export PolAlg, polalg, coefficients, monomials, nterms, nvars, space,
       simplify, iscanonical, calc, evaluate

# SpaceSpec 再輸出 (tests で直接使うため)
using .SpaceSpecs: SpaceSpec, dim, basis_labels, grading
export SpaceSpec, dim, basis_labels, grading

# Interfaces (flat, no submodule) — 既に AkaghefAlgebra top-level にある
export additive_trait, IsAdditive, NotAdditive,
       compare_trait, IsEquatable, IsComparable,
       isapproxzero, isequiv, @test_additive_contract

# Sparse tensor (Phase: AlgLibMove, port of MATLAB Core/tensor/SparseEx.m)
include("Sparse/SparseEx.jl")
using .Sparse: SparseEx, from_array, to_array, nelem, rank_of,
               canonicalize, combine_terms, remove_zero,
               matmul, matpow, tensorprod, sparse_isapprox,
               sparse_permute, sparse_reshape, sparse_transpose, sparse_ctranspose
export SparseEx, from_array, to_array, nelem, rank_of,
       canonicalize, combine_terms, remove_zero,
       matmul, matpow, tensorprod, sparse_isapprox,
       sparse_permute, sparse_reshape, sparse_transpose, sparse_ctranspose

# Weighted finite-factor contraction
include("FiniteFactorEvaluation.jl")

# Hopf algebras (Phase: AlgLibMove)
# TEMP: pending Stage C.4 rehoming into Vector/* and Examples/* per julia_skeleton.md.
include("Hopf/HopfCore.jl")
using .HopfCore: HopfAlgebra, FiniteHopf, mul, unit, comul, counit, antipode,
                 basis_dim, verifyHopf, dualHopf, pairing_matrix
export HopfAlgebra, FiniteHopf, verifyHopf, dualHopf, pairing_matrix, basis_dim

include("Hopf/Sweedler.jl")
using .SweedlerMod: Sweedler
export Sweedler

include("Hopf/CyclicGroupAlg.jl")
using .CyclicGroupAlgMod: CyclicGroupAlg
export CyclicGroupAlg

include("Hopf/TaftAlg.jl")
using .TaftAlgMod: TaftAlg
export TaftAlg

# Exact sparse and lazy symbolic Taft calculus (right-coproduct convention).
include("Hopf/TaftExact.jl")
include("QSeries.jl")
include("Hopf/SymbolicTaft.jl")
include("Hopf/TaftNetworks.jl")
include("Hopf/TaftEvaluation.jl")
include("CyclotomicValues.jl")
PolAlgs.coefficients(x::CyclotomicValues.Cyclotomic) = CyclotomicValues.coefficients(x)
using .CyclotomicValues: Cyclotomic, RootSpec, normalize_root, root_spec,
                        specified_root, canonical_value, with_root
using .TaftNetworks: TaftExpression, simplify_invariant
using .TaftEvaluation: evaluate_invariant
export Cyclotomic, RootSpec, normalize_root, root_spec, specified_root,
       canonical_value, with_root, TaftExpression, simplify_invariant, evaluate_invariant
export TaftExact, SymbolicTaft, QSeries, TaftNetworks, TaftEvaluation

include("Hopf/HeisenbergDouble.jl")
using .HeisenbergDoubleMod: HeisenbergDouble, hd_mul,
                            verify_HD_associativity, hd_pairing_nondeg, hd_unit_ok
export HeisenbergDouble, hd_mul, verify_HD_associativity, hd_pairing_nondeg, hd_unit_ok

# R-convention O_q(SL2) dual PBW basis verification helpers.
include("Hopf/QSL2Dual.jl")
using .QSL2DualMod: qsl2_qnum, qsl2_qfactorial,
                     qsl2_root_pairing_iterative, qsl2_root_dual_coefficient,
                     qsl2_dual_pairing,
                     qsl2_old_formula_leaks, qsl2_corrected_generator_pairings
export qsl2_qnum, qsl2_qfactorial,
       qsl2_root_pairing_iterative, qsl2_root_dual_coefficient,
       qsl2_dual_pairing,
       qsl2_old_formula_leaks, qsl2_corrected_generator_pairings

# Finite-group multiplicative cochains (exact by default)
include("Cohomology/Cochains.jl")
using .Cohomology: GroupCochain, Cochain1, Cochain2, Cochain3,
                   cochain1, cochain2, cochain3,
                   group_order, group_identity, group_table,
                   coboundary, coboundary2, coboundary3,
                   is_normalized, is_cocycle
export GroupCochain, Cochain1, Cochain2, Cochain3,
       cochain1, cochain2, cochain3,
       group_order, group_identity, group_table,
       coboundary, coboundary2, coboundary3,
       is_normalized, is_cocycle

# Finite-group representation and fusion-coordinate calculations.
include("Fusion/FiniteGroupFusion.jl")
using .FiniteGroupFusion: MatrixRepresentation, representation_dim,
                          tensor_representation, intertwiner_basis,
                          fusion_matrix, fusion_matrix_result,
                          TraceDualBasis, trace_dual_basis,
                          RawTetrahedron, raw_tetrahedron, contract_trace_dual
export MatrixRepresentation, representation_dim, tensor_representation,
       intertwiner_basis, fusion_matrix, fusion_matrix_result,
       TraceDualBasis, trace_dual_basis,
       RawTetrahedron, raw_tetrahedron, contract_trace_dual

# Generic finite-presentation word-map certificates.  The package exports the
# submodule only; its bounded producer/replay API stays namespaced.
include("Groups/PresentationCertificates.jl")
using .Groups: PresentationCertificates
export Groups

# TODO: 以下は後続 Phase D wave で追加
# include("Sparse/SparseEx.jl")
# include("Vector/VectAlg.jl")
# include("String/StrAlg.jl")
# include("TensorDSL/CalcTE.jl")

end # module
