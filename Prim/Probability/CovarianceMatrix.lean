import Prim.Probability.ConditionalCovariance.Base
import Prim.LinearAlgebra.SpectralBridge
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Moments.CovarianceBilin
import Mathlib.LinearAlgebra.SesquilinearForm.Star

/-!
Covariance matrices and their genuine PCA spectral data for finite real random vectors.

The entrywise definition is the ordinary scalar covariance.  The positive-semidefinite
proof factors through Mathlib's covariance bilinear form on Euclidean space, after which
the ordered Hermitian spectral bridge supplies the PCA basis and eigenvalue profile.
-/

open MeasureTheory ProbabilityTheory

namespace Prim.Probability

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {d : Nat}

section IdentDistrib

variable {Ω' : Type*} [MeasurableSpace Ω']

/-- Identically distributed finite random vectors have the same coordinate means. -/
theorem meanVec_eq_of_identDistrib
    {X : Ω → Prim.Vec d} {Y : Ω' → Prim.Vec d}
    {μ : Measure Ω} {ν : Measure Ω'}
    (hXY : IdentDistrib X Y μ ν) :
    meanVec d μ X = meanVec d ν Y := by
  funext i
  exact (hXY.comp (measurable_pi_apply i)).integral_eq

/-- Identically distributed finite random vectors have the same covariance matrix. -/
theorem covarianceMatrix_eq_of_identDistrib
    {X : Ω → Prim.Vec d} {Y : Ω' → Prim.Vec d}
    {μ : Measure Ω} {ν : Measure Ω'}
    (hXY : IdentDistrib X Y μ ν) :
    covarianceMatrix d μ X = covarianceMatrix d ν Y := by
  have hmean : meanVec d μ X = meanVec d ν Y :=
    meanVec_eq_of_identDistrib hXY
  ext i j
  have hmeani : meanVec d μ X i = meanVec d ν Y i := congrFun hmean i
  have hmeanj : meanVec d μ X j = meanVec d ν Y j := congrFun hmean j
  let f : Prim.Vec d → ℝ := fun x =>
    (x i - meanVec d ν Y i) * (x j - meanVec d ν Y j)
  have hf : Measurable f :=
    ((measurable_pi_apply i).sub measurable_const).mul
      ((measurable_pi_apply j).sub measurable_const)
  simpa only [covarianceMatrix, hmeani, hmeanj, f] using
    (hXY.comp hf).integral_eq

end IdentDistrib

/-- The project covariance matrix agrees entrywise with Mathlib's scalar covariance. -/
theorem covarianceMatrix_eq_covariance (X : Ω → Prim.Vec d) (μ : Measure Ω)
    (i j : Prim.Idx d) :
    covarianceMatrix d μ X i j = cov[fun ω => X ω i, fun ω => X ω j; μ] := by
  rfl

/-- Subtracting a fixed vector subtracts that vector from the mean. -/
theorem meanVec_sub_const [IsProbabilityMeasure μ]
    (X : Ω → Prim.Vec d) (location : Prim.Vec d)
    (hX : ∀ i, Integrable (fun ω => X ω i) μ) :
    meanVec d μ (fun ω => X ω - location) = meanVec d μ X - location := by
  funext i
  simp only [meanVec, Pi.sub_apply]
  rw [integral_sub (hX i) (integrable_const (location i))]
  simp

/-- Covariance is invariant under subtraction of a fixed vector. -/
theorem covarianceMatrix_sub_const [IsProbabilityMeasure μ]
    (X : Ω → Prim.Vec d) (location : Prim.Vec d)
    (hX : ∀ i, Integrable (fun ω => X ω i) μ) :
    covarianceMatrix d μ (fun ω => X ω - location) = covarianceMatrix d μ X := by
  ext i j
  simp only [covarianceMatrix_eq_covariance, Pi.sub_apply]
  rw [covariance_sub_const_left (hX i), covariance_sub_const_right (hX j)]

/-- Matrix of the covariance bilinear form in the standard Euclidean basis. -/
noncomputable def covarianceBilinMatrix (X : Ω → Prim.Vec d) (μ : Measure Ω) : Prim.Mat d :=
  LinearMap.toMatrix₂ (EuclideanSpace.basisFun (Prim.Idx d) ℝ).toBasis
      (EuclideanSpace.basisFun (Prim.Idx d) ℝ).toBasis
    (covarianceBilin (μ.map (fun ω => WithLp.toLp 2 (X ω)))).toBilinForm

/-- Coordinatewise `L²` integrability identifies the two covariance-matrix definitions. -/
theorem covarianceMatrix_eq_covarianceBilinMatrix
    (X : Ω → Prim.Vec d) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ) :
    covarianceMatrix d μ X = covarianceBilinMatrix X μ := by
  ext i j
  simp only [covarianceMatrix, meanVec, covarianceBilinMatrix, LinearMap.toMatrix₂_apply]
  simpa only using
    (covarianceBilin_apply_basisFun (X := fun i ω => X ω i) hX i j).symm

/-- A finite-second-moment covariance matrix is positive semidefinite. -/
theorem covarianceMatrix_posSemidef
    (X : Ω → Prim.Vec d) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ) :
    (covarianceMatrix d μ X).PosSemidef := by
  rw [covarianceMatrix_eq_covarianceBilinMatrix X μ hX]
  have hB : LinearMap.IsPosSemidef
      (covarianceBilin (μ.map (fun ω => WithLp.toLp 2 (X ω)))).toBilinForm :=
    LinearMap.BilinForm.isPosSemidef_iff.mp isPosSemidef_covarianceBilin
  exact (LinearMap.isPosSemidef_iff_posSemidef_toMatrix
    (EuclideanSpace.basisFun (Prim.Idx d) ℝ).toBasis).mp hB

/-- Genuine ordered orthogonal spectral representation of a covariance matrix. -/
noncomputable def covarianceSpectralRepresentation
    (X : Ω → Prim.Vec d) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ) :
    Prim.LinearAlgebra.OrthogonalSpectralRepresentation d :=
  Prim.LinearAlgebra.OrthogonalSpectralRepresentation.ofPosSemidef
    (covarianceMatrix d μ X) (covarianceMatrix_posSemidef X μ hX)

/-- PCA basis data constructed from the actual covariance matrix of `X`. -/
noncomputable def covariancePrincipalBasisData
    (X : Ω → Prim.Vec d) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ) :
    Prim.LinearAlgebra.PrincipalBasisData d :=
  let hpsd := covarianceMatrix_posSemidef X μ hX
  (Prim.LinearAlgebra.OrthogonalSpectralRepresentation.ofPosSemidef
      (covarianceMatrix d μ X) hpsd).toPrincipalBasisData
    (fun i => Prim.LinearAlgebra.OrthogonalSpectralRepresentation.orderedEigenvalue_nonneg
      hpsd i)

@[simp] theorem covariancePrincipalBasisData_representedMatrix
    (X : Ω → Prim.Vec d) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ) :
    (covariancePrincipalBasisData X μ hX).representedMatrix = covarianceMatrix d μ X := by
  rfl

/-- Coordinates obtained by applying the transpose of a basis matrix. -/
noncomputable def basisCoordinates (Q : Prim.Mat d) (X : Ω → Prim.Vec d) : Ω → Prim.Vec d :=
  fun ω => Matrix.mulVec Q.transpose (X ω)

/-- Covariance transforms by orthogonal-coordinate conjugation, without requiring orthogonality. -/
theorem covarianceMatrix_basisCoordinates
    (Q : Prim.Mat d) (X : Ω → Prim.Vec d) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ) :
    covarianceMatrix d μ (basisCoordinates Q X) =
      Q.transpose * covarianceMatrix d μ X * Q := by
  ext i j
  rw [covarianceMatrix_eq_covariance]
  simp only [basisCoordinates, Matrix.mulVec, dotProduct]
  rw [covariance_fun_sum_fun_sum
    (fun a => (hX a).const_mul (Q.transpose i a))
    (fun b => (hX b).const_mul (Q.transpose j b))]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right]
  rw [Matrix.mul_assoc]
  simp [Matrix.mul_apply, covarianceMatrix_eq_covariance, Finset.mul_sum, mul_comm]

/-- PCA coordinates associated with a genuine principal-basis package. -/
noncomputable def pcaCoordinates
    (B : Prim.LinearAlgebra.PrincipalBasisData d) (X : Ω → Prim.Vec d) : Ω → Prim.Vec d :=
  basisCoordinates B.basisMatrix X

/-- A principal-basis package for the covariance of `X` diagonalizes the PCA-coordinate covariance. -/
theorem covarianceMatrix_pcaCoordinates
    (B : Prim.LinearAlgebra.PrincipalBasisData d)
    (X : Ω → Prim.Vec d) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ)
    (hB : B.representedMatrix = covarianceMatrix d μ X) :
    covarianceMatrix d μ (pcaCoordinates B X) = Matrix.diagonal B.eigenvalue := by
  rw [pcaCoordinates, covarianceMatrix_basisCoordinates B.basisMatrix X μ hX]
  rw [← hB, B.representedMatrix_eq_conjugate]
  have hQtQ : B.basisMatrix.transpose * B.basisMatrix = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (A := B.basisMatrix)).mp B.basisMatrix_orthogonal
  calc
    B.basisMatrix.transpose *
          (B.basisMatrix * Matrix.diagonal B.eigenvalue * B.basisMatrix.transpose) *
        B.basisMatrix =
      (B.basisMatrix.transpose * B.basisMatrix) * Matrix.diagonal B.eigenvalue *
        (B.basisMatrix.transpose * B.basisMatrix) := by noncomm_ring
    _ = Matrix.diagonal B.eigenvalue := by rw [hQtQ]; simp

/-- The canonical covariance PCA package yields diagonal covariance after transformation. -/
theorem covarianceMatrix_covariancePcaCoordinates
    (X : Ω → Prim.Vec d) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ) :
    covarianceMatrix d μ (pcaCoordinates (covariancePrincipalBasisData X μ hX) X) =
      Matrix.diagonal (covariancePrincipalBasisData X μ hX).eigenvalue := by
  exact covarianceMatrix_pcaCoordinates (covariancePrincipalBasisData X μ hX)
    X μ hX (covariancePrincipalBasisData_representedMatrix X μ hX)

theorem covariancePrincipalBasisData_basisMatrix_orthogonal
    (X : Ω → Prim.Vec d) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ) :
    (covariancePrincipalBasisData X μ hX).basisMatrix ∈
      Matrix.orthogonalGroup (Prim.Idx d) ℝ :=
  (covariancePrincipalBasisData X μ hX).basisMatrix_orthogonal

theorem covariancePrincipalBasisData_diagonalizes
    (X : Ω → Prim.Vec d) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ) :
    covarianceMatrix d μ X =
      (covariancePrincipalBasisData X μ hX).basisMatrix *
        Matrix.diagonal (covariancePrincipalBasisData X μ hX).eigenvalue *
          (covariancePrincipalBasisData X μ hX).basisMatrix.transpose :=
  (covariancePrincipalBasisData X μ hX).representedMatrix_eq_conjugate

end

end Prim.Probability
