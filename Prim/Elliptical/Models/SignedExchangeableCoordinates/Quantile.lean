import Prim.Elliptical.Models.SignedExchangeableCoordinates.ConditionalSecondMoment
import Prim.Probability.QuantileBox.Marginal.OneDimensional.Quantile

/-! A common canonical central quantile for signed-exchangeable coordinates. -/

namespace Prim.Elliptical.SignedExchangeableCoordinates.Model

open MeasureTheory

noncomputable section

variable {d : Nat} (M : Model d)

/-- A canonical coordinate used only to name the common marginal law. -/
def referenceIndex [NeZero d] : Prim.Idx d := ⟨0, NeZero.pos d⟩

/-- Marginal law of one standardized coordinate. -/
noncomputable def standardizedCoordinateLaw (i : Prim.Idx d) : Measure Real :=
  Measure.map (fun omega => M.standardizedZ omega i) M.μ

instance standardizedCoordinateLaw_isProbabilityMeasure (i : Prim.Idx d) :
    IsProbabilityMeasure (M.standardizedCoordinateLaw i) :=
  Measure.isProbabilityMeasure_map
    (((measurable_pi_apply i).comp M.measurable_standardizedZ).aemeasurable)

/-- Signed exchangeability makes all standardized coordinate laws equal. -/
theorem standardizedCoordinateLaw_eq
    (i ref : Prim.Idx d) :
    M.standardizedCoordinateLaw i = M.standardizedCoordinateLaw ref := by
  let sigma : Equiv.Perm (Prim.Idx d) := Equiv.swap i ref
  let tau := M.permutationEquiv sigma
  have hcoord : Measurable (fun omega => M.standardizedZ omega i) :=
    (measurable_pi_apply i).comp M.measurable_standardizedZ
  calc
    M.standardizedCoordinateLaw i =
        Measure.map (fun omega => M.standardizedZ omega i) M.μ := rfl
    _ = Measure.map (fun omega => M.standardizedZ omega i)
        (Measure.map tau M.μ) := by
      rw [(M.permutation_measurePreserving sigma).map_eq]
    _ = Measure.map
        ((fun omega => M.standardizedZ omega i) ∘ tau) M.μ := by
      exact Measure.map_map hcoord tau.measurable
    _ = Measure.map (fun omega => M.standardizedZ omega ref) M.μ := by
      congr 1
      funext omega
      simp [tau, sigma]
    _ = M.standardizedCoordinateLaw ref := rfl

/-- Every standardized coordinate law is invariant under reflection. -/
theorem standardizedCoordinateLaw_negInvariant (i : Prim.Idx d) :
    Measure.map Neg.neg (M.standardizedCoordinateLaw i) =
      M.standardizedCoordinateLaw i := by
  let tau := M.signFlipEquiv i
  have hcoord : Measurable (fun omega => M.standardizedZ omega i) :=
    (measurable_pi_apply i).comp M.measurable_standardizedZ
  calc
    Measure.map Neg.neg (M.standardizedCoordinateLaw i) =
        Measure.map (fun omega => -M.standardizedZ omega i) M.μ := by
      exact Measure.map_map measurable_neg hcoord
    _ = Measure.map (fun omega => M.standardizedZ (tau omega) i) M.μ := by
      congr 1
      funext omega
      simp [tau]
    _ = Measure.map (fun omega => M.standardizedZ omega i)
        (Measure.map tau M.μ) := by
      exact (Measure.map_map hcoord tau.measurable).symm
    _ = M.standardizedCoordinateLaw i := by
      rw [(M.signFlip_measurePreserving i).map_eq]
      rfl

/-- Canonical common upper-tail cutoff of the standardized marginal law. -/
noncomputable def centralQuantileRadius [NeZero d] (alpha : Real) : Real :=
  Prim.Probability.upperCDFQuantileCutoff
    (M.standardizedCoordinateLaw (referenceIndex (d := d))) alpha

/-- At central tail levels, the canonical symmetric cutoff is nonnegative. -/
theorem centralQuantileRadius_nonneg [NeZero d]
    {alpha : Real} (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2) :
    0 <= M.centralQuantileRadius alpha := by
  exact Prim.Probability.upperCDFQuantileCutoff_nonneg_of_negInvariant
    (M.standardizedCoordinateLaw (referenceIndex (d := d))) hpos hhalf
      (M.standardizedCoordinateLaw_negInvariant (referenceIndex (d := d)))

/-- Every standardized coordinate has upper-tail mass at least `alpha`. -/
theorem alpha_le_standardized_upperTail [NeZero d]
    {alpha : Real} (hhalf : alpha <= 1 / 2)
    (i : Prim.Idx d) :
    ENNReal.ofReal alpha <=
      M.μ {omega | M.centralQuantileRadius alpha <= M.standardizedZ omega i} := by
  have hlt : alpha < 1 := lt_of_le_of_lt hhalf (by norm_num)
  let W := Prim.Probability.DistributionUpperCDFQuantileWitness.ofLtOne
    (nu := M.standardizedCoordinateLaw (referenceIndex (d := d))) hlt
  have htail := W.toTailCutoffAssumption
  have hcutoff : W.cutoff = M.centralQuantileRadius alpha := by
    rfl
  rw [hcutoff] at htail
  rw [← M.standardizedCoordinateLaw_eq i (referenceIndex (d := d))] at htail
  unfold Prim.Probability.DistributionUpperTailCutoffAssumption at htail
  change ENNReal.ofReal alpha <=
    (Measure.map (fun omega => M.standardizedZ omega i) M.μ)
      (Set.Ici (M.centralQuantileRadius alpha)) at htail
  have hcoord : Measurable (fun omega => M.standardizedZ omega i) :=
    (measurable_pi_apply i).comp M.measurable_standardizedZ
  rw [Measure.map_apply hcoord measurableSet_Ici] at htail
  simpa [standardizedCoordinateLaw, Set.preimage, Set.mem_Ici] using htail

/-- Every standardized coordinate has lower-tail mass at least `alpha`. -/
theorem alpha_le_standardized_lowerTail [NeZero d]
    {alpha : Real} (hhalf : alpha <= 1 / 2)
    (i : Prim.Idx d) :
    ENNReal.ofReal alpha <=
      M.μ {omega | M.standardizedZ omega i <= -M.centralQuantileRadius alpha} := by
  have hlt : alpha < 1 := lt_of_le_of_lt hhalf (by norm_num)
  let W := Prim.Probability.DistributionLowerCDFQuantileWitness.ofLtOne
    (nu := M.standardizedCoordinateLaw (referenceIndex (d := d))) hlt
  have htail := W.toTailCutoffAssumption
  have hlower : W.cutoff = -M.centralQuantileRadius alpha := by
    change Prim.Probability.lowerCDFQuantileCutoff
        (M.standardizedCoordinateLaw (referenceIndex (d := d))) alpha =
      -Prim.Probability.upperCDFQuantileCutoff
        (M.standardizedCoordinateLaw (referenceIndex (d := d))) alpha
    exact
      Prim.Probability.DistributionCDFQuantileReferenceRadiusSource.lowerCDFQuantileCutoff_eq_neg_upperCDFQuantileCutoff_of_negInvariant
        (M.standardizedCoordinateLaw_negInvariant (referenceIndex (d := d)))
  rw [hlower] at htail
  rw [← M.standardizedCoordinateLaw_eq i (referenceIndex (d := d))] at htail
  unfold Prim.Probability.DistributionLowerTailCutoffAssumption at htail
  change ENNReal.ofReal alpha <=
    (Measure.map (fun omega => M.standardizedZ omega i) M.μ)
      (Set.Iic (-M.centralQuantileRadius alpha)) at htail
  have hcoord : Measurable (fun omega => M.standardizedZ omega i) :=
    (measurable_pi_apply i).comp M.measurable_standardizedZ
  rw [Measure.map_apply hcoord measurableSet_Iic] at htail
  simpa [standardizedCoordinateLaw, Set.preimage, Set.mem_Iic] using htail

/-- The strict upper tail beyond the canonical cutoff has mass at most `alpha`. -/
theorem standardized_strictUpperTail_le [NeZero d]
    {alpha : Real} (hpos : 0 < alpha) (i : Prim.Idx d) :
    M.μ {omega | M.centralQuantileRadius alpha < M.standardizedZ omega i} <=
      ENNReal.ofReal alpha := by
  have htail := Prim.Probability.measure_Ioi_upperCDFQuantileCutoff_le
    (M.standardizedCoordinateLaw (referenceIndex (d := d))) hpos
  have hcutoff : Prim.Probability.upperCDFQuantileCutoff
      (M.standardizedCoordinateLaw (referenceIndex (d := d))) alpha =
        M.centralQuantileRadius alpha := rfl
  rw [hcutoff] at htail
  rw [← M.standardizedCoordinateLaw_eq i (referenceIndex (d := d))] at htail
  change
    (Measure.map (fun omega => M.standardizedZ omega i) M.μ)
        (Set.Ioi (M.centralQuantileRadius alpha)) <= ENNReal.ofReal alpha at htail
  have hcoord : Measurable (fun omega => M.standardizedZ omega i) :=
    (measurable_pi_apply i).comp M.measurable_standardizedZ
  rw [Measure.map_apply hcoord measurableSet_Ioi] at htail
  simpa [Set.preimage, Set.mem_Ioi] using htail

/-- The strict lower tail beyond the reflected canonical cutoff has mass at most `alpha`. -/
theorem standardized_strictLowerTail_le [NeZero d]
    {alpha : Real} (hpos : 0 < alpha) (i : Prim.Idx d) :
    M.μ {omega | M.standardizedZ omega i < -M.centralQuantileRadius alpha} <=
      ENNReal.ofReal alpha := by
  have htail := Prim.Probability.measure_Iio_lowerCDFQuantileCutoff_le
    (M.standardizedCoordinateLaw (referenceIndex (d := d))) hpos
  have hlower : Prim.Probability.lowerCDFQuantileCutoff
      (M.standardizedCoordinateLaw (referenceIndex (d := d))) alpha =
        -M.centralQuantileRadius alpha := by
    exact
      Prim.Probability.DistributionCDFQuantileReferenceRadiusSource.lowerCDFQuantileCutoff_eq_neg_upperCDFQuantileCutoff_of_negInvariant
        (M.standardizedCoordinateLaw_negInvariant (referenceIndex (d := d)))
  rw [hlower] at htail
  rw [← M.standardizedCoordinateLaw_eq i (referenceIndex (d := d))] at htail
  change
    (Measure.map (fun omega => M.standardizedZ omega i) M.μ)
        (Set.Iio (-M.centralQuantileRadius alpha)) <= ENNReal.ofReal alpha at htail
  have hcoord : Measurable (fun omega => M.standardizedZ omega i) :=
    (measurable_pi_apply i).comp M.measurable_standardizedZ
  rw [Measure.map_apply hcoord measurableSet_Iio] at htail
  simpa [Set.preimage, Set.mem_Iio] using htail

/--
The common canonical marginal cutoff gives the PCA-coordinate central quantile
source for every signed-exchangeable model.
-/
noncomputable def centralQuantileSource [NeZero d]
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2) :
    M.core.CentralQuantileSource where
  tailAlpha := alpha
  radius := M.centralQuantileRadius alpha
  hradius := M.centralQuantileRadius_nonneg hpos hhalf
  lower_tail_mass := by
    intro i
    rw [show {omega | M.core.Y omega i <=
          -M.core.halfWidth (M.centralQuantileRadius alpha) i} =
        {omega | M.standardizedZ omega i <= -M.centralQuantileRadius alpha} by
      ext omega
      change Real.sqrt (M.profile.eigenvalue i) * M.standardizedZ omega i <=
          -(Real.sqrt (M.profile.eigenvalue i) * M.centralQuantileRadius alpha) <->
        M.standardizedZ omega i <= -M.centralQuantileRadius alpha
      rw [show -(Real.sqrt (M.profile.eigenvalue i) * M.centralQuantileRadius alpha) =
        Real.sqrt (M.profile.eigenvalue i) * (-M.centralQuantileRadius alpha) by ring]
      exact mul_le_mul_iff_of_pos_left (Real.sqrt_pos.2 (M.eigenvalue_pos i))]
    exact M.alpha_le_standardized_lowerTail hhalf i
  upper_tail_mass := by
    intro i
    rw [show {omega | M.core.halfWidth (M.centralQuantileRadius alpha) i <=
          M.core.Y omega i} =
        {omega | M.centralQuantileRadius alpha <= M.standardizedZ omega i} by
      ext omega
      change Real.sqrt (M.profile.eigenvalue i) * M.centralQuantileRadius alpha <=
          Real.sqrt (M.profile.eigenvalue i) * M.standardizedZ omega i <-> _
      exact mul_le_mul_iff_of_pos_left (Real.sqrt_pos.2 (M.eigenvalue_pos i))]
    exact M.alpha_le_standardized_upperTail hhalf i

@[simp] theorem centralQuantileSource_radius [NeZero d]
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2) :
    (M.centralQuantileSource alpha hpos hhalf).radius =
      M.centralQuantileRadius alpha := rfl

@[simp] theorem centralQuantileSource_tailAlpha [NeZero d]
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2) :
    (M.centralQuantileSource alpha hpos hhalf).tailAlpha = alpha := rfl

end

end Prim.Elliptical.SignedExchangeableCoordinates.Model
