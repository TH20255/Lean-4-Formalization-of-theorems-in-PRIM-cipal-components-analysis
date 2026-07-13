import Prim.Probability.ConditionalCovariance.Preserved.Core.Diagonal

open scoped BigOperators Matrix
open MeasureTheory

/-!
Frobenius and determinant API for event-conditioned preserved covariance.
-/

namespace Prim.Probability

/-- Frobenius-square of the preserved covariance matrix. -/
noncomputable def preservedFrobSq {Ω : Type*} [MeasurableSpace Ω] (d : Nat)
    (μ : Measure Ω) (s : Set Ω) (X : Ω → Prim.Vec d) : ℝ :=
  ∑ i, ∑ j, (preservedCov d μ s X i j) ^ (2 : Nat)

/-- Determinant of the preserved covariance matrix. -/
noncomputable def preservedDet {Ω : Type*} [MeasurableSpace Ω] (d : Nat)
    (μ : Measure Ω) (s : Set Ω) (X : Ω → Prim.Vec d) : ℝ :=
  Matrix.det (preservedCov d μ s X)


/-- Preserved Frobenius squares are unchanged by replacing the event with an a.e.-equal event. -/
theorem preservedFrobSq_congr_set {Ω : Type*} [MeasurableSpace Ω] (d : Nat)
    (μ : Measure Ω) {s t : Set Ω} (h : s =ᵐ[μ] t)
    (X : Ω → Prim.Vec d) :
    preservedFrobSq d μ s X = preservedFrobSq d μ t X := by
  rw [preservedFrobSq, preservedFrobSq, preservedCov_congr_set d μ h X]

/-- Preserved Frobenius squares are unchanged when the random vectors are a.e. equal. -/
theorem preservedFrobSq_congr_ae {Ω : Type*} [MeasurableSpace Ω] (d : Nat)
    (μ : Measure Ω) (s : Set Ω) {X Y : Ω → Prim.Vec d}
    (hXY : X =ᵐ[μ] Y) :
    preservedFrobSq d μ s X = preservedFrobSq d μ s Y := by
  rw [preservedFrobSq, preservedFrobSq, preservedCov_congr_ae d μ s hXY]

/-- Preserved determinants are unchanged by replacing the event with an a.e.-equal event. -/
theorem preservedDet_congr_set {Ω : Type*} [MeasurableSpace Ω] (d : Nat)
    (μ : Measure Ω) {s t : Set Ω} (h : s =ᵐ[μ] t)
    (X : Ω → Prim.Vec d) :
    preservedDet d μ s X = preservedDet d μ t X := by
  rw [preservedDet, preservedDet, preservedCov_congr_set d μ h X]

/-- Preserved determinants are unchanged when the random vectors are a.e. equal. -/
theorem preservedDet_congr_ae {Ω : Type*} [MeasurableSpace Ω] (d : Nat)
    (μ : Measure Ω) (s : Set Ω) {X Y : Ω → Prim.Vec d}
    (hXY : X =ᵐ[μ] Y) :
    preservedDet d μ s X = preservedDet d μ s Y := by
  rw [preservedDet, preservedDet, preservedCov_congr_ae d μ s hXY]


namespace DiagonalPreservedCovariance

variable {Ω : Type*} [MeasurableSpace Ω] {d : Nat}
variable {μ : Measure Ω} {s : Set Ω} {X : Ω → Prim.Vec d}
variable (hD : DiagonalPreservedCovariance d μ s X)


/-- Determinant formula for diagonal preserved covariance matrices. -/
theorem preservedDet_eq_prod_diagVal :
    preservedDet d μ s X = ∏ i, hD.diagVal i := by
  rw [preservedDet, hD.matrix_eq_diagonal]
  simp

/-- Frobenius-square formula for diagonal preserved covariance matrices. -/
theorem preservedFrobSq_eq_sum_sq_diagVal :
    preservedFrobSq d μ s X = ∑ i, (hD.diagVal i) ^ (2 : Nat) := by
  rw [preservedFrobSq, hD.matrix_eq_diagonal]
  classical
  simp [Matrix.diagonal]


end DiagonalPreservedCovariance

end Prim.Probability
