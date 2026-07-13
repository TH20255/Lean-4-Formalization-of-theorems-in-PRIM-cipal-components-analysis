import Prim.LinearAlgebra.SpectralBridge
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
An ordered singular-value factorization for full-rank real square matrices.

The construction diagonalizes the positive-definite left Gram matrix
`A * A.transpose`.  The residual right factor is then proved orthogonal.
-/

namespace Prim.LinearAlgebra

noncomputable section

variable {d : Nat}

/-- Ordered full-rank singular-value data for a real square matrix. -/
structure FullRankSVD (A : Prim.Mat d) where
  left : Prim.Mat d
  singularSq : Prim.Idx d → ℝ
  right : Prim.Mat d
  left_orthogonal : left ∈ Matrix.orthogonalGroup (Prim.Idx d) ℝ
  right_orthogonal : right ∈ Matrix.orthogonalGroup (Prim.Idx d) ℝ
  singularSq_antitone : Antitone singularSq
  singularSq_pos : ∀ i, 0 < singularSq i
  matrix_eq :
    A = left * Matrix.diagonal (fun i => Real.sqrt (singularSq i)) * right

namespace FullRankSVD

/-- The left Gram matrix used to construct the factorization. -/
def gram (A : Prim.Mat d) : Prim.Mat d := A * A.transpose

theorem gram_posDef (A : Prim.Mat d) (hA : IsUnit A.det) :
    (gram A).PosDef := by
  rw [gram]
  exact Matrix.PosDef.mul_conjTranspose_self A
    (Matrix.vecMul_injective_iff_isUnit.mpr
      (A.isUnit_iff_isUnit_det.mpr hA))

theorem gram_posSemidef (A : Prim.Mat d) (hA : IsUnit A.det) :
    (gram A).PosSemidef :=
  (gram_posDef A hA).posSemidef

/-- Ordered spectral data for the left Gram matrix. -/
noncomputable def gramSpectral (A : Prim.Mat d) (hA : IsUnit A.det) :
    OrthogonalSpectralRepresentation d :=
  OrthogonalSpectralRepresentation.ofPosSemidef (gram A) (gram_posSemidef A hA)

theorem gramSpectral_eigenvalue_pos
    (A : Prim.Mat d) (hA : IsUnit A.det) (i : Prim.Idx d) :
    0 < (gramSpectral A hA).eigenvalue i := by
  have hnonneg :=
    OrthogonalSpectralRepresentation.orderedEigenvalue_nonneg
      (gram_posSemidef A hA) i
  apply lt_of_le_of_ne hnonneg
  intro hzero
  have hdiagDet :
      (Matrix.diagonal (gramSpectral A hA).eigenvalue).det = 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hzero.symm
  have hspec :
      gram A = (gramSpectral A hA).basisChange *
        Matrix.diagonal (gramSpectral A hA).eigenvalue *
          (gramSpectral A hA).basisChange.transpose :=
    (gramSpectral A hA).matrix_eq_conjugate
  have hgramDet : (gram A).det = 0 := by
    rw [hspec, Matrix.det_mul, Matrix.det_mul,
      hdiagDet, mul_zero, zero_mul]
  have hgramDet_ne : (gram A).det ≠ 0 := by
    rw [gram, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero hA.ne_zero hA.ne_zero
  exact hgramDet_ne hgramDet

/-- Positive diagonal singular-value matrix. -/
noncomputable def singularDiagonal (A : Prim.Mat d) (hA : IsUnit A.det) :
    Prim.Mat d :=
  Matrix.diagonal (fun i => Real.sqrt ((gramSpectral A hA).eigenvalue i))

theorem singularDiagonal_isUnit_det (A : Prim.Mat d) (hA : IsUnit A.det) :
    IsUnit (singularDiagonal A hA).det := by
  rw [singularDiagonal, Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.mpr <| Finset.prod_ne_zero_iff.mpr fun i _ =>
    Real.sqrt_ne_zero'.mpr (gramSpectral_eigenvalue_pos A hA i)

theorem singularDiagonal_mul_self (A : Prim.Mat d) (hA : IsUnit A.det) :
    singularDiagonal A hA * singularDiagonal A hA =
      Matrix.diagonal (gramSpectral A hA).eigenvalue := by
  rw [singularDiagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  simpa only [pow_two] using
    Real.sq_sqrt (gramSpectral_eigenvalue_pos A hA i).le

/-- Residual right orthogonal factor. -/
noncomputable def rightFactor (A : Prim.Mat d) (hA : IsUnit A.det) :
    Prim.Mat d :=
  (singularDiagonal A hA)⁻¹ *
    (gramSpectral A hA).basisChange.transpose * A

theorem matrix_eq_factors (A : Prim.Mat d) (hA : IsUnit A.det) :
    A = (gramSpectral A hA).basisChange * singularDiagonal A hA *
      rightFactor A hA := by
  symm
  let Q := (gramSpectral A hA).basisChange
  let D := singularDiagonal A hA
  have hDunit : IsUnit D.det := singularDiagonal_isUnit_det A hA
  have hQ :=
    (Matrix.mem_orthogonalGroup_iff (Prim.Idx d) ℝ).mp
      (gramSpectral A hA).basisChange_orthogonal
  change Q * D * (D⁻¹ * Q.transpose * A) = A
  calc
    Q * D * (D⁻¹ * Q.transpose * A) =
        Q * (D * D⁻¹) * Q.transpose * A := by noncomm_ring
    _ = Q * 1 * Q.transpose * A := by rw [Matrix.mul_nonsing_inv D hDunit]
    _ = A := by simpa [Q, Matrix.mul_assoc] using congrArg (fun M => M * A) hQ

theorem rightFactor_mul_transpose (A : Prim.Mat d) (hA : IsUnit A.det) :
    rightFactor A hA * (rightFactor A hA).transpose = 1 := by
  let Q := (gramSpectral A hA).basisChange
  let D := singularDiagonal A hA
  have hQcol : Q.transpose * Q = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (A := Q)).mp
      (gramSpectral A hA).basisChange_orthogonal
  have hgram :
      gram A = Q * Matrix.diagonal (gramSpectral A hA).eigenvalue * Q.transpose :=
    (gramSpectral A hA).matrix_eq_conjugate
  have hDsq :
      D * D = Matrix.diagonal (gramSpectral A hA).eigenvalue :=
    singularDiagonal_mul_self A hA
  have hDsymm : D.transpose = D := by
    simp [D, singularDiagonal]
  have hDinvSymm : D⁻¹.transpose = D⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hDsymm]
  have hDunit : IsUnit D.det := singularDiagonal_isUnit_det A hA
  change (D⁻¹ * Q.transpose * A) * (D⁻¹ * Q.transpose * A).transpose = 1
  calc
    (D⁻¹ * Q.transpose * A) * (D⁻¹ * Q.transpose * A).transpose =
        D⁻¹ * Q.transpose * (A * A.transpose) * Q * D⁻¹ := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hDinvSymm]
      noncomm_ring
    _ = D⁻¹ * Q.transpose * (gram A) * Q * D⁻¹ := by rw [gram]
    _ = D⁻¹ * Q.transpose *
          (Q * Matrix.diagonal (gramSpectral A hA).eigenvalue * Q.transpose) *
            Q * D⁻¹ := by rw [hgram]
    _ = D⁻¹ * Matrix.diagonal (gramSpectral A hA).eigenvalue * D⁻¹ := by
      rw [show
        D⁻¹ * Q.transpose *
              (Q * Matrix.diagonal (gramSpectral A hA).eigenvalue * Q.transpose) *
                Q * D⁻¹ =
            D⁻¹ * (Q.transpose * Q) *
              Matrix.diagonal (gramSpectral A hA).eigenvalue *
                (Q.transpose * Q) * D⁻¹ by noncomm_ring]
      rw [hQcol]
      simp
    _ = D⁻¹ * (D * D) * D⁻¹ := by rw [hDsq]
    _ = 1 := by
      simp [Matrix.mul_assoc, Matrix.nonsing_inv_mul D hDunit,
        Matrix.mul_nonsing_inv D hDunit]

theorem rightFactor_orthogonal (A : Prim.Mat d) (hA : IsUnit A.det) :
    rightFactor A hA ∈ Matrix.orthogonalGroup (Prim.Idx d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  exact rightFactor_mul_transpose A hA

/-- Every full-rank real square matrix has ordered full-rank SVD data. -/
noncomputable def ofIsUnitDet (A : Prim.Mat d) (hA : IsUnit A.det) :
    FullRankSVD A where
  left := (gramSpectral A hA).basisChange
  singularSq := (gramSpectral A hA).eigenvalue
  right := rightFactor A hA
  left_orthogonal := (gramSpectral A hA).basisChange_orthogonal
  right_orthogonal := rightFactor_orthogonal A hA
  singularSq_antitone := (gramSpectral A hA).eigenvalue_antitone
  singularSq_pos := gramSpectral_eigenvalue_pos A hA
  matrix_eq := matrix_eq_factors A hA

end FullRankSVD

end

end Prim.LinearAlgebra
