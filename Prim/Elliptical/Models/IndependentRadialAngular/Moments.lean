import Prim.Elliptical.Models.IndependentRadialAngular.Actions
import Prim.Geometry.SphereMoments.MomentProfiles.Source
import Prim.Probability.ConditionalMeasure.Basic
import Prim.Probability.CovarianceMatrix

/-!
Unconditioned first and second moments of independent radial/spherical models.

The angular identities are derived from the source's unit-sphere,
coordinate-permutation, and coordinate-sign-flip actions.  The product-space
calculation then exposes the common radial covariance scale.
-/

namespace Prim.Elliptical.IndependentRadialAngularModel

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace AngularSource

variable {d : Nat} (A : AngularSource d)

/-- Every angular coordinate square is integrable. -/
theorem integrable_coordinate_sq (i : Prim.Idx d) :
    Integrable (fun ω => (A.O ω i) ^ (2 : Nat)) A.μ := by
  letI : IsProbabilityMeasure A.μ := A.probability
  apply Integrable.of_bound
    (((measurable_pi_apply i).comp A.measurable_O).pow_const 2).aestronglyMeasurable 1
  filter_upwards [A.unit_sphere] with ω hunit
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    (A.O ω i) ^ (2 : Nat) ≤ ∑ j, (A.O ω j) ^ (2 : Nat) := by
      exact Finset.single_le_sum (fun j _ => sq_nonneg (A.O ω j)) (Finset.mem_univ i)
    _ = 1 := hunit

/-- Angular coordinate squares have the same expectation by permutation symmetry. -/
theorem integral_coordinate_sq_eq (i j : Prim.Idx d) :
    (∫ ω, (A.O ω i) ^ (2 : Nat) ∂A.μ) =
      ∫ ω, (A.O ω j) ^ (2 : Nat) ∂A.μ := by
  rcases A.exists_perm_action (Equiv.swap i j) with ⟨τ, hτ, hO⟩
  exact Prim.Geometry.SphereMomentProfile.secondMoment_integral_eq_of_measurePreserving_sq
    A.μ A.O τ hτ i j <| hO.mono fun ω hω => by
      rw [show A.O (τ ω) = EllipticalCore.angularPerm (Equiv.swap i j) (A.O ω) from hω]
      simp [EllipticalCore.angularPerm]

/-- The angular source determines a genuine spherical second-moment profile. -/
noncomputable def toSphereMomentProfile : Prim.Geometry.SphereMomentProfile d := by
  letI : IsProbabilityMeasure A.μ := A.probability
  exact Prim.Geometry.SphereMomentProfile.ofAEEqUnit A.μ A.O A.measurable_O
    A.integrable_coordinate_sq A.integral_coordinate_sq_eq A.unit_sphere

/-- A coordinate has zero mean by its sign-flip symmetry. -/
theorem integral_coordinate_eq_zero (i : Prim.Idx d) :
    (∫ ω, A.O ω i ∂A.μ) = 0 := by
  rcases A.exists_signFlip_action i with ⟨τ, hτ, hO⟩
  exact Prim.Probability.integral_eq_zero_of_measurePreserving_comp_eq_neg
    A.μ τ hτ (fun ω => A.O ω i) <| hO.mono fun ω hω => by
      change A.O (τ ω) i = -A.O ω i
      rw [show A.O (τ ω) = EllipticalCore.angularSignFlip i (A.O ω) from hω]
      simp [EllipticalCore.angularSignFlip]

/-- Distinct angular coordinates have zero raw cross moment. -/
theorem integral_coordinate_mul_eq_zero {i j : Prim.Idx d} (hij : i ≠ j) :
    (∫ ω, A.O ω i * A.O ω j ∂A.μ) = 0 := by
  rcases A.exists_signFlip_action i with ⟨τ, hτ, hO⟩
  exact Prim.Probability.integral_eq_zero_of_measurePreserving_comp_eq_neg
    A.μ τ hτ (fun ω => A.O ω i * A.O ω j) <| hO.mono fun ω hω => by
      change A.O (τ ω) i * A.O (τ ω) j = -(A.O ω i * A.O ω j)
      rw [show A.O (τ ω) = EllipticalCore.angularSignFlip i (A.O ω) from hω]
      simp [EllipticalCore.angularSignFlip, Ne.symm hij]

/-- In a nonempty dimension, every angular coordinate has second moment `1 / d`. -/
theorem integral_coordinate_sq_eq_inv [NeZero d] (i : Prim.Idx d) :
    (∫ ω, (A.O ω i) ^ (2 : Nat) ∂A.μ) = (1 : ℝ) / d := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n => exact A.toSphereMomentProfile.secondMoment_integral_eq_inv i

end AngularSource

namespace PositiveModel

variable {d : Nat} (M : PositiveModel d)

/-- The common radial second moment controlling covariance scale. -/
noncomputable def radialSecondMoment : ℝ :=
  ∫ ω, (M.radial.R ω) ^ (2 : Nat) ∂M.radial.μ

/-- The covariance scale is the radial second moment divided by dimension. -/
noncomputable def covarianceScale : ℝ := M.radialSecondMoment / d

/-- Every principal representation coordinate has a finite second moment. -/
theorem integrable_Y_sq (i : Prim.Idx d) :
    Integrable (fun ω => (M.Y ω i) ^ (2 : Nat)) M.measure := by
  letI : IsProbabilityMeasure M.radial.μ := M.radial.probability
  letI : IsProbabilityMeasure M.angular.μ := M.angular.probability
  have hprod : Integrable
      (fun ω : M.radial.Ω × M.angular.Ω =>
        (M.radial.R ω.1) ^ (2 : Nat) * (M.angular.O ω.2 i) ^ (2 : Nat))
      (M.radial.μ.prod M.angular.μ) :=
    M.radial.integrable_sq.mul_prod (M.angular.integrable_coordinate_sq i)
  have hscaled := hprod.mul_const (M.profile.eigenvalue i)
  apply hscaled.congr
  filter_upwards with ω
  simp only [Y, R, O]
  symm
  calc
    (M.radial.R ω.1 * Real.sqrt (M.profile.eigenvalue i) * M.angular.O ω.2 i) ^
        (2 : Nat) =
      (M.radial.R ω.1) ^ (2 : Nat) *
        (Real.sqrt (M.profile.eigenvalue i)) ^ (2 : Nat) *
          (M.angular.O ω.2 i) ^ (2 : Nat) := by ring
    _ = ((M.radial.R ω.1) ^ (2 : Nat) * (M.angular.O ω.2 i) ^ (2 : Nat)) *
        M.profile.eigenvalue i := by
      rw [Real.sq_sqrt (M.eigenvalue_pos i).le]
      ring

/-- Coordinatewise `L²` control for the principal representation. -/
theorem memLp_Y (i : Prim.Idx d) : MemLp (fun ω => M.Y ω i) 2 M.measure := by
  apply (memLp_two_iff_integrable_sq ?_).2 (M.integrable_Y_sq i)
  exact (((measurable_pi_apply i).comp M.core.measurable_Y).aestronglyMeasurable)

/-- Each principal representation coordinate has zero mean. -/
theorem mean_Y_eq_zero (i : Prim.Idx d) :
    Prim.Probability.meanVec d M.measure M.Y i = 0 := by
  rcases M.radialAngularSignFlipActionSource.exists_action i with ⟨τ, hτ, hR, hO⟩
  unfold Prim.Probability.meanVec
  exact Prim.Probability.integral_eq_zero_of_measurePreserving_comp_eq_neg
    M.measure τ hτ (fun ω => M.Y ω i) <| by
      filter_upwards [hR, hO] with ω hRω hOω
      change M.core.R (τ ω) * Real.sqrt (M.profile.eigenvalue i) * M.core.O (τ ω) i =
        -(M.core.R ω * Real.sqrt (M.profile.eigenvalue i) * M.core.O ω i)
      rw [hRω, show M.core.O (τ ω) =
        EllipticalCore.angularSignFlip i (M.core.O ω) from hOω]
      simp [EllipticalCore.angularSignFlip]

/-- The whole principal-coordinate mean vector vanishes. -/
theorem mean_Y_eq_zero_vector :
    Prim.Probability.meanVec d M.measure M.Y = 0 := by
  funext i
  exact M.mean_Y_eq_zero i

/-- Distinct principal representation coordinates have zero covariance. -/
theorem covarianceMatrix_Y_offDiag {i j : Prim.Idx d} (hij : i ≠ j) :
    Prim.Probability.covarianceMatrix d M.measure M.Y i j = 0 := by
  rw [Prim.Probability.covarianceMatrix]
  rw [M.mean_Y_eq_zero i, M.mean_Y_eq_zero j]
  simp only [sub_zero]
  rcases M.radialAngularSignFlipActionSource.exists_action i with ⟨τ, hτ, hR, hO⟩
  exact Prim.Probability.integral_eq_zero_of_measurePreserving_comp_eq_neg
    M.measure τ hτ (fun ω => M.Y ω i * M.Y ω j) <| by
      filter_upwards [hR, hO] with ω hRω hOω
      change
        (M.core.R (τ ω) * Real.sqrt (M.profile.eigenvalue i) * M.core.O (τ ω) i) *
          (M.core.R (τ ω) * Real.sqrt (M.profile.eigenvalue j) * M.core.O (τ ω) j) =
        -((M.core.R ω * Real.sqrt (M.profile.eigenvalue i) * M.core.O ω i) *
          (M.core.R ω * Real.sqrt (M.profile.eigenvalue j) * M.core.O ω j))
      rw [hRω, show M.core.O (τ ω) =
        EllipticalCore.angularSignFlip i (M.core.O ω) from hOω]
      simp [EllipticalCore.angularSignFlip, Ne.symm hij]

/-- Diagonal covariance is the profile eigenvalue times the common radial scale. -/
theorem covarianceMatrix_Y_diag [NeZero d] (i : Prim.Idx d) :
    Prim.Probability.covarianceMatrix d M.measure M.Y i i =
      M.covarianceScale * M.profile.eigenvalue i := by
  letI : IsProbabilityMeasure M.radial.μ := M.radial.probability
  letI : IsProbabilityMeasure M.angular.μ := M.angular.probability
  rw [Prim.Probability.covarianceMatrix, M.mean_Y_eq_zero i]
  simp only [sub_zero]
  rw [show (fun ω => M.Y ω i * M.Y ω i) =
      fun ω => ((M.radial.R ω.1) ^ (2 : Nat)) *
        ((M.angular.O ω.2 i) ^ (2 : Nat)) * M.profile.eigenvalue i by
    funext ω
    simp only [Y, R, O]
    calc
      (M.radial.R ω.1 * Real.sqrt (M.profile.eigenvalue i) * M.angular.O ω.2 i) *
          (M.radial.R ω.1 * Real.sqrt (M.profile.eigenvalue i) * M.angular.O ω.2 i) =
        (M.radial.R ω.1) ^ (2 : Nat) *
          (Real.sqrt (M.profile.eigenvalue i)) ^ (2 : Nat) *
            (M.angular.O ω.2 i) ^ (2 : Nat) := by ring
      _ = (M.radial.R ω.1) ^ (2 : Nat) *
          (M.angular.O ω.2 i) ^ (2 : Nat) * M.profile.eigenvalue i := by
        rw [Real.sq_sqrt (M.eigenvalue_pos i).le]
        ring]
  rw [integral_mul_const]
  change
    (∫ ω : M.radial.Ω × M.angular.Ω,
      (M.radial.R ω.1) ^ (2 : Nat) * (M.angular.O ω.2 i) ^ (2 : Nat)
        ∂M.radial.μ.prod M.angular.μ) * M.profile.eigenvalue i =
      M.covarianceScale * M.profile.eigenvalue i
  rw [integral_prod_mul
    (fun ω => (M.radial.R ω) ^ (2 : Nat))
    (fun ω => (M.angular.O ω i) ^ (2 : Nat))]
  rw [M.angular.integral_coordinate_sq_eq_inv i]
  simp only [radialSecondMoment, covarianceScale]
  ring

/-- The principal representation covariance is diagonal with profile `c * λ`. -/
theorem covarianceMatrix_Y [NeZero d] :
    Prim.Probability.covarianceMatrix d M.measure M.Y =
      Matrix.diagonal (fun i => M.covarianceScale * M.profile.eigenvalue i) := by
  ext i j
  by_cases hij : i = j
  · subst j
    rw [M.covarianceMatrix_Y_diag]
    simp
  · rw [M.covarianceMatrix_Y_offDiag hij]
    simp [Matrix.diagonal, hij]

end PositiveModel

end

end Prim.Elliptical.IndependentRadialAngularModel
