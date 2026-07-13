import Prim.Elliptical.Models.SignedExchangeableCoordinates.Basic
import Prim.Probability.ConditionalMeasure.Basic
import Prim.Probability.CovarianceMatrix

/-! Moment consequences of joint signed exchangeability. -/

namespace Prim.Elliptical.SignedExchangeableCoordinates.Model

open MeasureTheory

noncomputable section

variable {d : Nat} (M : Model d)

/-- Squared standardized coordinates are integrable. -/
theorem integrable_standardizedZ_sq (i : Prim.Idx d) :
    Integrable (fun omega => (M.standardizedZ omega i) ^ (2 : Nat)) M.μ := by
  have h := (M.integrable_Z_sq i).const_mul (1 / M.commonSecondMoment)
  apply h.congr
  filter_upwards with omega
  simp only [standardizedZ]
  rw [div_pow, Real.sq_sqrt M.commonSecondMoment_pos.le]
  ring

/-- Standardization gives unit coordinate second moments. -/
theorem integral_standardizedZ_sq_eq_one (i : Prim.Idx d) :
    (∫ omega, (M.standardizedZ omega i) ^ (2 : Nat) ∂M.μ) = 1 := by
  rw [show (fun omega => (M.standardizedZ omega i) ^ (2 : Nat)) =
      fun omega => (1 / M.commonSecondMoment) * (M.Z omega i) ^ (2 : Nat) by
    funext omega
    simp only [standardizedZ]
    rw [div_pow, Real.sq_sqrt M.commonSecondMoment_pos.le]
    ring]
  rw [integral_const_mul, M.integral_Z_sq_eq]
  field_simp [ne_of_gt M.commonSecondMoment_pos]

/-- Principal-coordinate squares are integrable. -/
theorem integrable_Y_sq (i : Prim.Idx d) :
    Integrable (fun omega => (M.Y omega i) ^ (2 : Nat)) M.μ := by
  have h := (M.integrable_standardizedZ_sq i).const_mul
    (M.profile.eigenvalue i)
  apply h.congr
  filter_upwards with omega
  simp only [Y]
  rw [mul_pow, Real.sq_sqrt (M.eigenvalue_pos i).le]

/-- Principal coordinates belong to `L²`. -/
theorem memLp_Y (i : Prim.Idx d) :
    MemLp (fun omega => M.Y omega i) 2 M.μ := by
  apply (memLp_two_iff_integrable_sq ?_).2 (M.integrable_Y_sq i)
  exact ((measurable_pi_apply i).comp M.measurable_Y).aestronglyMeasurable

/-- Every principal coordinate has zero mean by its sign-flip action. -/
theorem mean_Y_eq_zero (i : Prim.Idx d) :
    Prim.Probability.meanVec d M.μ M.Y i = 0 := by
  unfold Prim.Probability.meanVec
  exact Prim.Probability.integral_eq_zero_of_measurePreserving_comp_eq_neg
    M.μ (M.signFlipEquiv i) (M.signFlip_measurePreserving i)
      (fun omega => M.Y omega i) <|
        Filter.Eventually.of_forall fun omega => by
          simp [Y]

/-- The whole principal-coordinate mean vector vanishes. -/
theorem mean_Y_eq_zero_vector :
    Prim.Probability.meanVec d M.μ M.Y = 0 := by
  funext i
  exact M.mean_Y_eq_zero i

/-- Distinct principal coordinates have zero raw cross moment. -/
theorem integral_Y_mul_eq_zero {i j : Prim.Idx d} (hij : i ≠ j) :
    (∫ omega, M.Y omega i * M.Y omega j ∂M.μ) = 0 := by
  exact Prim.Probability.integral_eq_zero_of_measurePreserving_comp_eq_neg
    M.μ (M.signFlipEquiv i) (M.signFlip_measurePreserving i)
      (fun omega => M.Y omega i * M.Y omega j) <|
        Filter.Eventually.of_forall fun omega => by
          simp [Y, M.standardizedZ_signFlip_of_ne (Ne.symm hij)]

/-- Diagonal covariance equals the profile eigenvalue. -/
theorem covarianceMatrix_Y_diag (i : Prim.Idx d) :
    Prim.Probability.covarianceMatrix d M.μ M.Y i i =
      M.profile.eigenvalue i := by
  rw [Prim.Probability.covarianceMatrix, M.mean_Y_eq_zero i]
  simp only [sub_zero]
  rw [show (fun omega => M.Y omega i * M.Y omega i) =
      fun omega => M.profile.eigenvalue i *
        (M.standardizedZ omega i) ^ (2 : Nat) by
    funext omega
    simp only [Y]
    rw [show Real.sqrt (M.profile.eigenvalue i) * M.standardizedZ omega i *
        (Real.sqrt (M.profile.eigenvalue i) * M.standardizedZ omega i) =
      (Real.sqrt (M.profile.eigenvalue i)) ^ (2 : Nat) *
        (M.standardizedZ omega i) ^ (2 : Nat) by ring]
    rw [Real.sq_sqrt (M.eigenvalue_pos i).le]]
  rw [integral_const_mul, M.integral_standardizedZ_sq_eq_one]
  ring

/-- Distinct principal coordinates have zero covariance. -/
theorem covarianceMatrix_Y_offDiag {i j : Prim.Idx d} (hij : i ≠ j) :
    Prim.Probability.covarianceMatrix d M.μ M.Y i j = 0 := by
  rw [Prim.Probability.covarianceMatrix, M.mean_Y_eq_zero i,
    M.mean_Y_eq_zero j]
  simpa only [sub_zero] using M.integral_Y_mul_eq_zero hij

/-- Joint signed exchangeability yields covariance `diag λ`. -/
theorem covarianceMatrix_Y :
    Prim.Probability.covarianceMatrix d M.μ M.Y =
      Matrix.diagonal M.profile.eigenvalue := by
  ext i j
  by_cases hij : i = j
  · subst j
    rw [M.covarianceMatrix_Y_diag]
    simp
  · rw [M.covarianceMatrix_Y_offDiag hij]
    simp [Matrix.diagonal, hij]

end

end Prim.Elliptical.SignedExchangeableCoordinates.Model
