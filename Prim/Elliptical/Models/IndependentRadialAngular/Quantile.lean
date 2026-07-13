import Prim.Elliptical.Models.IndependentRadialAngular.Actions
import Prim.Elliptical.Core.Quantile.SourceConstructors
import Prim.Elliptical.Core.Quantile.RadialAngularSignFlipSources.Action.Separated

/-!
Principal quantile data obtained by multiplying independent radial and angular
upper-tail events.
-/

namespace Prim.Elliptical.IndependentRadialAngularModel.PositiveModel

open MeasureTheory

noncomputable section

variable {d : Nat} (M : PositiveModel d)

/-- Common principal radius induced by radial and angular cutoffs. -/
def principalRadius : Real := M.radial.radius * M.angular.cutoff

/-- Common principal tail level induced by independent tail events. -/
def principalTailAlpha : Real := M.radial.tailAlpha * M.angular.tailAlpha

theorem principalRadius_nonneg : 0 <= M.principalRadius :=
  mul_nonneg M.radial.radius_nonneg M.angular.cutoff_nonneg

theorem principalTailAlpha_pos : 0 < M.principalTailAlpha :=
  mul_pos M.radial.tailAlpha_pos M.angular.tailAlpha_pos

/-- Product of the radial and coordinate-angular upper-tail events. -/
def positiveTailRectangle (i : Fin d) : Set M.Sample :=
  {r | M.radial.radius <= M.radial.R r} ×ˢ
    {o | M.angular.cutoff <= M.angular.O o i}

theorem positiveTailRectangle_subset_upperTail (i : Fin d) :
    M.positiveTailRectangle i ⊆
      {omega | M.core.halfWidth M.principalRadius i <= M.core.Y omega i} := by
  rintro ⟨r, o⟩ ⟨hr, ho⟩
  have hproduct :
      M.radial.radius * M.angular.cutoff <=
        M.radial.R r * M.angular.O o i := by
    calc
      M.radial.radius * M.angular.cutoff <=
          M.radial.R r * M.angular.cutoff :=
        mul_le_mul_of_nonneg_right hr M.angular.cutoff_nonneg
      _ <= M.radial.R r * M.angular.O o i :=
        mul_le_mul_of_nonneg_left ho (M.radial.radius_nonneg.trans hr)
  have hscaled :=
    mul_le_mul_of_nonneg_left hproduct
      (Real.sqrt_nonneg (M.profile.eigenvalue i))
  simpa [EllipticalCore.halfWidth, principalRadius, mul_assoc, mul_comm,
    mul_left_comm] using hscaled

/-- Independent product tails give the common principal-coordinate upper tail. -/
theorem principalTailAlpha_le_upperTail (i : Fin d) :
    ENNReal.ofReal M.principalTailAlpha <=
      M.core.μ {omega | M.core.halfWidth M.principalRadius i <= M.core.Y omega i} := by
  letI : IsProbabilityMeasure M.angular.μ := M.angular.probability
  calc
    ENNReal.ofReal M.principalTailAlpha =
        ENNReal.ofReal M.radial.tailAlpha *
          ENNReal.ofReal M.angular.tailAlpha := by
      rw [principalTailAlpha, ENNReal.ofReal_mul M.radial.tailAlpha_pos.le]
    _ <= M.radial.μ {r | M.radial.radius <= M.radial.R r} *
          M.angular.μ {o | M.angular.cutoff <= M.angular.O o i} := by
      exact mul_le_mul M.radial.upper_tail_mass
        (M.angular.upper_tail_mass i) bot_le bot_le
    _ = M.measure (M.positiveTailRectangle i) := by
      rw [measure, positiveTailRectangle, Measure.prod_prod]
    _ <= M.core.μ
          {omega | M.core.halfWidth M.principalRadius i <= M.core.Y omega i} := by
      exact measure_mono (M.positiveTailRectangle_subset_upperTail i)

noncomputable def principalUpperTailMassSource :
    EllipticalCore.PrincipalUpperTailMassSource M.core where
  tailAlpha := M.principalTailAlpha
  radius := M.principalRadius
  hradius := M.principalRadius_nonneg
  upper_tail_mass := M.principalTailAlpha_le_upperTail

/-- Full principal central-quantile source; sign flips supply the lower tails. -/
noncomputable def principalCentralQuantileSource :
    EllipticalCore.PrincipalCentralQuantileSource M.core :=
  M.principalUpperTailMassSource.toPrincipalCentralQuantileSource
    M.radialAngularSignFlipActionSource.toPrincipalCoordinateSignFlipFamily

@[simp] theorem principalCentralQuantileSource_tailAlpha :
    M.principalCentralQuantileSource.tailAlpha = M.principalTailAlpha := rfl

@[simp] theorem principalCentralQuantileSource_radius :
    M.principalCentralQuantileSource.radius = M.principalRadius := rfl

end

end Prim.Elliptical.IndependentRadialAngularModel.PositiveModel
