import Prim.LinearAlgebra.DoublyStochastic.Orthogonal.Rotation
import Prim.LinearAlgebra.PrincipalBasis.Core
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.PosDef

namespace Prim.LinearAlgebra

open scoped BigOperators
open DoublyStochasticKernel

variable {d : Nat}

/--
Spectral-representation form of the orthogonal-matrix Ky Fan sandwich.

This is the handoff to use once a concrete symmetric matrix has been reduced to
an orthogonal spectral representation `A = U * diagonal w * Uᵀ`; callers no
longer need to rewrite the selected diagonal sum by hand.
-/
theorem orthogonal_spectral_selectedDiagonalSum_sandwich {k : Nat}
    (A U : Prim.Mat d) (hU : U ∈ Matrix.orthogonalGroup (Prim.Idx d) ℝ)
    (w : Prim.Idx d → ℝ) (hanti : Antitone w)
    (hA : A = U * Matrix.diagonal w * U.transpose)
    {I : Finset (Prim.Idx d)} (hI : I.card = k) :
    trailingPartialSum d w k ≤ (∑ i ∈ I, A i i) ∧
      (∑ i ∈ I, A i i) ≤ leadingPartialSum d w k := by
  rw [hA]
  exact DoublyStochasticKernel.orthogonal_diagonal_conjugate_selectedSum_sandwich
    U hU w hanti hI

/-- Lower endpoint of `orthogonal_spectral_selectedDiagonalSum_sandwich`. -/
theorem trailingPartialSum_le_orthogonal_spectral_selectedDiagonalSum {k : Nat}
    (A U : Prim.Mat d) (hU : U ∈ Matrix.orthogonalGroup (Prim.Idx d) ℝ)
    (w : Prim.Idx d → ℝ) (hanti : Antitone w)
    (hA : A = U * Matrix.diagonal w * U.transpose)
    {I : Finset (Prim.Idx d)} (hI : I.card = k) :
    trailingPartialSum d w k ≤ ∑ i ∈ I, A i i :=
  (orthogonal_spectral_selectedDiagonalSum_sandwich A U hU w hanti hA hI).1

/-- Upper endpoint of `orthogonal_spectral_selectedDiagonalSum_sandwich`. -/
theorem orthogonal_spectral_selectedDiagonalSum_le_leadingPartialSum {k : Nat}
    (A U : Prim.Mat d) (hU : U ∈ Matrix.orthogonalGroup (Prim.Idx d) ℝ)
    (w : Prim.Idx d → ℝ) (hanti : Antitone w)
    (hA : A = U * Matrix.diagonal w * U.transpose)
    {I : Finset (Prim.Idx d)} (hI : I.card = k) :
    (∑ i ∈ I, A i i) ≤ leadingPartialSum d w k :=
  (orthogonal_spectral_selectedDiagonalSum_sandwich A U hU w hanti hA hI).2

/--
Packaged orthogonal spectral representation for matrix-level diagonal
majorization.

This is deliberately a small interface: it does not try to prove the spectral
theorem. Instead, it records the usual output shape of a spectral theorem and
immediately exposes the checked finite Ky Fan consequences for selected
diagonal sums.
-/
structure OrthogonalSpectralRepresentation (d : Nat) where
  matrix : Prim.Mat d
  eigenvalue : Prim.Idx d → ℝ
  eigenvalue_antitone : Antitone eigenvalue
  basisChange : Prim.Mat d
  basisChange_orthogonal : basisChange ∈ Matrix.orthogonalGroup (Prim.Idx d) ℝ
  matrix_eq_conjugate :
    matrix = basisChange * Matrix.diagonal eigenvalue * basisChange.transpose

namespace OrthogonalSpectralRepresentation

variable {d : Nat} (S : OrthogonalSpectralRepresentation d)

/-! ### Genuine ordered spectral data -/

/-- Ordered eigenvalues of a real Hermitian matrix, indexed by its `Fin d` dimension. -/
noncomputable def orderedEigenvalue {A : Prim.Mat d} (hA : A.IsHermitian) : Prim.Idx d → ℝ :=
  (Matrix.isHermitian_iff_isSymmetric.1 hA).eigenvalues (by simp)

/-- Ordered orthonormal eigenbasis matching `orderedEigenvalue`. -/
noncomputable def orderedEigenvectorBasis {A : Prim.Mat d} (hA : A.IsHermitian) :
    OrthonormalBasis (Prim.Idx d) ℝ (EuclideanSpace ℝ (Prim.Idx d)) :=
  (Matrix.isHermitian_iff_isSymmetric.1 hA).eigenvectorBasis (by simp)

/-- Matrix whose columns are the ordered orthonormal eigenvectors. -/
noncomputable def orderedBasisChange {A : Prim.Mat d} (hA : A.IsHermitian) : Prim.Mat d :=
  (EuclideanSpace.basisFun (Prim.Idx d) ℝ).toBasis.toMatrix
    (orderedEigenvectorBasis hA).toBasis

theorem orderedEigenvalue_antitone {A : Prim.Mat d} (hA : A.IsHermitian) :
    Antitone (orderedEigenvalue hA) :=
  (Matrix.isHermitian_iff_isSymmetric.1 hA).eigenvalues_antitone (by simp)

theorem orderedEigenvalue_nonneg {A : Prim.Mat d} (hA : A.PosSemidef)
    (i : Prim.Idx d) : 0 ≤ orderedEigenvalue hA.isHermitian i := by
  have hpos : A.toEuclideanLin.IsPositive := Matrix.isPositive_toEuclideanLin_iff.mpr hA
  simpa only [orderedEigenvalue] using hpos.nonneg_eigenvalues (by simp) i

theorem orderedBasisChange_mem_orthogonalGroup {A : Prim.Mat d} (hA : A.IsHermitian) :
    orderedBasisChange hA ∈ Matrix.orthogonalGroup (Prim.Idx d) ℝ := by
  exact (EuclideanSpace.basisFun (Prim.Idx d) ℝ).toMatrix_orthonormalBasis_mem_unitary
    (orderedEigenvectorBasis hA)

theorem mulVec_orderedEigenvectorBasis {A : Prim.Mat d} (hA : A.IsHermitian)
    (j : Prim.Idx d) :
    Matrix.mulVec A ⇑(orderedEigenvectorBasis hA j) =
      (orderedEigenvalue hA j) • ⇑(orderedEigenvectorBasis hA j) := by
  simpa only [orderedEigenvectorBasis, orderedEigenvalue, Matrix.toLpLin_apply,
    RCLike.real_smul_eq_coe_smul] using
      congr(⇑$((Matrix.isHermitian_iff_isSymmetric.1 hA).apply_eigenvectorBasis
        (by simp) j))

/-- Real spectral theorem with ordered eigenvalues and an orthogonal basis matrix. -/
theorem matrix_eq_ordered_conjugate {A : Prim.Mat d} (hA : A.IsHermitian) :
    A = orderedBasisChange hA * Matrix.diagonal (orderedEigenvalue hA) *
      (orderedBasisChange hA).transpose := by
  let U := orderedBasisChange hA
  let w := orderedEigenvalue hA
  have hU : U ∈ Matrix.orthogonalGroup (Prim.Idx d) ℝ :=
    orderedBasisChange_mem_orthogonalGroup hA
  have hAU : A * U = U * Matrix.diagonal w := by
    ext i j
    have heig := congrFun (mulVec_orderedEigenvectorBasis hA j) i
    simpa [U, w, Matrix.mul_apply, orderedBasisChange, Module.Basis.toMatrix_apply,
      Matrix.mulVec, dotProduct, Matrix.diagonal, mul_comm] using heig
  calc
    A = A * 1 := by simp
    _ = A * (U * U.transpose) := by
      rw [(Matrix.mem_orthogonalGroup_iff (Prim.Idx d) ℝ).mp hU]
    _ = (A * U) * U.transpose := by rw [Matrix.mul_assoc]
    _ = (U * Matrix.diagonal w) * U.transpose := by rw [hAU]

/-- Construct the checked spectral package directly from a positive-semidefinite matrix. -/
noncomputable def ofPosSemidef (A : Prim.Mat d) (hA : A.PosSemidef) :
    OrthogonalSpectralRepresentation d where
  matrix := A
  eigenvalue := orderedEigenvalue hA.isHermitian
  eigenvalue_antitone := orderedEigenvalue_antitone hA.isHermitian
  basisChange := orderedBasisChange hA.isHermitian
  basisChange_orthogonal := orderedBasisChange_mem_orthogonalGroup hA.isHermitian
  matrix_eq_conjugate := matrix_eq_ordered_conjugate hA.isHermitian

/-- Forget only the construction route while retaining the full spectral witness. -/
noncomputable def toPrincipalBasisData (h_nonneg : ∀ i, 0 ≤ S.eigenvalue i) :
    PrincipalBasisData d where
  representedMatrix := S.matrix
  eigenvalue := S.eigenvalue
  lambda_nonneg := h_nonneg
  lambda_antitone := S.eigenvalue_antitone
  basisMatrix := S.basisChange
  basisMatrix_orthogonal := S.basisChange_orthogonal
  representedMatrix_eq_conjugate := S.matrix_eq_conjugate

/-- Selected diagonal sum of the represented matrix. -/
noncomputable def selectedDiagonalSum (I : Finset (Prim.Idx d)) : ℝ :=
  ∑ i ∈ I, S.matrix i i

/-- Selected diagonal sums are the selected diagonals of the spectral conjugate. -/
theorem selectedDiagonalSum_eq_conjugate (I : Finset (Prim.Idx d)) :
    S.selectedDiagonalSum I =
      ∑ i ∈ I,
        (S.basisChange * Matrix.diagonal S.eigenvalue *
          S.basisChange.transpose) i i := by
  unfold selectedDiagonalSum
  rw [S.matrix_eq_conjugate]

/-- Spectral-representation selected-diagonal Ky Fan sandwich. -/
theorem selectedDiagonalSum_sandwich {k : Nat}
    {I : Finset (Prim.Idx d)} (hI : I.card = k) :
    trailingPartialSum d S.eigenvalue k ≤ S.selectedDiagonalSum I ∧
      S.selectedDiagonalSum I ≤ leadingPartialSum d S.eigenvalue k := by
  unfold selectedDiagonalSum
  rw [S.matrix_eq_conjugate]
  exact DoublyStochasticKernel.orthogonal_diagonal_conjugate_selectedSum_sandwich
    S.basisChange S.basisChange_orthogonal S.eigenvalue S.eigenvalue_antitone hI

/-- Lower endpoint for selected diagonal sums of a represented matrix. -/
theorem trailingPartialSum_le_selectedDiagonalSum {k : Nat}
    {I : Finset (Prim.Idx d)} (hI : I.card = k) :
    trailingPartialSum d S.eigenvalue k ≤ S.selectedDiagonalSum I :=
  (S.selectedDiagonalSum_sandwich hI).1

/-- Upper endpoint for selected diagonal sums of a represented matrix. -/
theorem selectedDiagonalSum_le_leadingPartialSum {k : Nat}
    {I : Finset (Prim.Idx d)} (hI : I.card = k) :
    S.selectedDiagonalSum I ≤ leadingPartialSum d S.eigenvalue k :=
  (S.selectedDiagonalSum_sandwich hI).2

/--
Package raw orthogonal spectral data as an `OrthogonalSpectralRepresentation`.

This is the local handoff expected from any future symmetric-matrix spectral
theorem: once the analytic or linear-algebra source has produced
`A = U * diagonal w * Uᵀ` with `U` orthogonal and `w` ordered, all checked Ky
Fan selected-diagonal consequences are available through the common interface.
-/
noncomputable def ofOrthogonalConjugate
    (A U : Prim.Mat d) (w : Prim.Idx d → ℝ) (hanti : Antitone w)
    (hU : U ∈ Matrix.orthogonalGroup (Prim.Idx d) ℝ)
    (hA : A = U * Matrix.diagonal w * U.transpose) :
    OrthogonalSpectralRepresentation d where
  matrix := A
  eigenvalue := w
  eigenvalue_antitone := hanti
  basisChange := U
  basisChange_orthogonal := hU
  matrix_eq_conjugate := hA

@[simp] theorem ofOrthogonalConjugate_selectedDiagonalSum
    (A U : Prim.Mat d) (w : Prim.Idx d → ℝ) (hanti : Antitone w)
    (hU : U ∈ Matrix.orthogonalGroup (Prim.Idx d) ℝ)
    (hA : A = U * Matrix.diagonal w * U.transpose)
    (I : Finset (Prim.Idx d)) :
    (ofOrthogonalConjugate A U w hanti hU hA).selectedDiagonalSum I =
      ∑ i ∈ I, A i i := by
  rfl

/--
The orthogonal-matrix rotation family as an orthogonal spectral
representation.

This is the concrete spectral source for matrices already presented as
`U * diagonal w * U.transpose`; it lets proof-facing layers consume the common
`OrthogonalSpectralRepresentation` interface without rebuilding the wrapper by
hand.
-/
noncomputable def ofOrthogonalMatrixRotation
    (w : Prim.Idx d → ℝ) (hanti : Antitone w)
    (U : OrthogonalMatrixRotation d) :
    OrthogonalSpectralRepresentation d where
  matrix := U.matrix * Matrix.diagonal w * U.matrix.transpose
  eigenvalue := w
  eigenvalue_antitone := hanti
  basisChange := U.matrix
  basisChange_orthogonal := U.matrix_mem_orthogonalGroup
  matrix_eq_conjugate := rfl

@[simp] theorem ofOrthogonalMatrixRotation_selectedDiagonalSum
    (w : Prim.Idx d → ℝ) (hanti : Antitone w)
    (U : OrthogonalMatrixRotation d) (I : Finset (Prim.Idx d)) :
    (ofOrthogonalMatrixRotation w hanti U).selectedDiagonalSum I =
      OrthogonalMatrixRotation.selectedDiagonalSum w U I := by
  rfl

end OrthogonalSpectralRepresentation

end Prim.LinearAlgebra
