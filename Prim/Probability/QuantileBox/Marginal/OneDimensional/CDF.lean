import Mathlib.Probability.CDF
import Prim.Probability.QuantileBox.Marginal.OneDimensional

/-!
CDF-style real-line cutoff assumptions for the one-dimensional quantile boundary.

This leaf is deliberately separate from `Marginal.OneDimensional`: the base
tail/existence layer does not need Mathlib's CDF API, while future quantile
work can target the witness assumptions below.
-/

namespace Prim.Probability

open MeasureTheory

/--
Lower-tail CDF cutoff assumption at a selected real cutoff.

For a probability measure `nu`, Mathlib's theorem `ProbabilityTheory.ofReal_cdf`
turns this real-valued CDF inequality into the lower-tail mass inequality
`ENNReal.ofReal alpha <= nu (Set.Iic cutoff)`.
-/
def DistributionLowerCDFCutoffAssumption
    (nu : Measure Real) (alpha cutoff : Real) : Prop :=
  alpha <= ProbabilityTheory.cdf nu cutoff

/--
Upper-tail CDF cutoff assumption at a selected real cutoff.

This uses the reflected distribution: an upper tail of `nu` at `cutoff` is a
lower tail of the pushforward law of `x |-> -x` at `-cutoff`.
-/
def DistributionUpperCDFCutoffAssumption
    (nu : Measure Real) (alpha cutoff : Real) : Prop :=
  alpha <= ProbabilityTheory.cdf (Measure.map Neg.neg nu) (-cutoff)

namespace DistributionLowerCDFCutoffAssumption

variable {nu : Measure Real} {alpha : Real}

/--
Endpoint constructor for lower CDF cutoffs: since Mathlib's CDF tends to `1`
at `+infty`, any level strictly below `1` has a finite lower CDF cutoff.
-/
theorem exists_of_lt_one (hα : alpha < 1) :
    exists cutoff : Real, DistributionLowerCDFCutoffAssumption nu alpha cutoff := by
  have hT := ProbabilityTheory.tendsto_cdf_atTop nu
  have hEv : ∀ᶠ cutoff in Filter.atTop,
      alpha < ProbabilityTheory.cdf nu cutoff := by
    exact hT.eventually (isOpen_Ioi.mem_nhds hα)
  rcases hEv.exists with ⟨cutoff, hcutoff⟩
  exact ⟨cutoff, le_of_lt hcutoff⟩

variable [IsProbabilityMeasure nu] {cutoff : Real}

/-- A lower CDF cutoff witness supplies the lower-tail cutoff assumption. -/
theorem toTailCutoffAssumption
    (h : DistributionLowerCDFCutoffAssumption nu alpha cutoff) :
    DistributionLowerTailCutoffAssumption nu alpha cutoff := by
  unfold DistributionLowerCDFCutoffAssumption at h
  unfold DistributionLowerTailCutoffAssumption
  calc
    ENNReal.ofReal alpha <= ENNReal.ofReal (ProbabilityTheory.cdf nu cutoff) :=
      ENNReal.ofReal_le_ofReal h
    _ = nu (Set.Iic cutoff) := ProbabilityTheory.ofReal_cdf nu cutoff

/-- A lower CDF cutoff witness supplies the distribution-level lower-tail target. -/
theorem toExists
    (h : DistributionLowerCDFCutoffAssumption nu alpha cutoff) :
    DistributionLowerTailCutoffExists nu alpha :=
  h.toTailCutoffAssumption.toExists

end DistributionLowerCDFCutoffAssumption

namespace DistributionUpperCDFCutoffAssumption

variable {nu : Measure Real} {alpha : Real}

/--
Endpoint constructor for upper CDF cutoffs, proved by applying the lower CDF
endpoint constructor to the reflected law.
-/
theorem exists_of_lt_one (hα : alpha < 1) :
    exists cutoff : Real, DistributionUpperCDFCutoffAssumption nu alpha cutoff := by
  rcases DistributionLowerCDFCutoffAssumption.exists_of_lt_one
      (nu := Measure.map Neg.neg nu) hα with ⟨reflectedCutoff, hreflected⟩
  refine ⟨-reflectedCutoff, ?_⟩
  simpa [DistributionUpperCDFCutoffAssumption, DistributionLowerCDFCutoffAssumption]
    using hreflected

variable [IsProbabilityMeasure nu] {cutoff : Real}

/-- A reflected upper CDF cutoff witness supplies the upper-tail cutoff assumption. -/
theorem toTailCutoffAssumption
    (h : DistributionUpperCDFCutoffAssumption nu alpha cutoff) :
    DistributionUpperTailCutoffAssumption nu alpha cutoff := by
  unfold DistributionUpperCDFCutoffAssumption at h
  unfold DistributionUpperTailCutoffAssumption
  haveI : IsProbabilityMeasure (Measure.map Neg.neg nu) :=
    Measure.isProbabilityMeasure_map continuous_neg.measurable.aemeasurable
  have htail : ENNReal.ofReal alpha <= Measure.map Neg.neg nu (Set.Iic (-cutoff)) := by
    calc
      ENNReal.ofReal alpha
          <= ENNReal.ofReal (ProbabilityTheory.cdf (Measure.map Neg.neg nu) (-cutoff)) :=
        ENNReal.ofReal_le_ofReal h
      _ = Measure.map Neg.neg nu (Set.Iic (-cutoff)) :=
        ProbabilityTheory.ofReal_cdf (Measure.map Neg.neg nu) (-cutoff)
  rw [Measure.map_apply continuous_neg.measurable measurableSet_Iic] at htail
  simpa [Set.preimage, Set.mem_Iic, Set.mem_Ici] using htail

/-- A reflected upper CDF cutoff witness supplies the distribution-level upper-tail target. -/
theorem toExists
    (h : DistributionUpperCDFCutoffAssumption nu alpha cutoff) :
    DistributionUpperTailCutoffExists nu alpha :=
  h.toTailCutoffAssumption.toExists

end DistributionUpperCDFCutoffAssumption

namespace ScalarLowerTailCutoffSource

variable {Omega : Type*} [MeasurableSpace Omega] {mu : Measure Omega}
  [IsProbabilityMeasure mu] {Z : Omega -> Real}

/--
Build the scalar lower-tail source from a CDF cutoff witness for the law of
`Z`.
-/
noncomputable def ofDistributionCDFCutoff (alpha cutoff : Real) (hZ : Measurable Z)
    (h : DistributionLowerCDFCutoffAssumption (Measure.map Z mu) alpha cutoff) :
    ScalarLowerTailCutoffSource mu Z := by
  haveI : IsProbabilityMeasure (Measure.map Z mu) :=
    Measure.isProbabilityMeasure_map hZ.aemeasurable
  exact ofDistributionTailCutoff alpha cutoff hZ h.toTailCutoffAssumption

end ScalarLowerTailCutoffSource

namespace ScalarUpperTailCutoffSource

variable {Omega : Type*} [MeasurableSpace Omega] {mu : Measure Omega}
  [IsProbabilityMeasure mu] {Z : Omega -> Real}

/--
Build the scalar upper-tail source from a reflected CDF cutoff witness for the
law of `Z`.
-/
noncomputable def ofDistributionCDFCutoff (alpha cutoff : Real) (hZ : Measurable Z)
    (h : DistributionUpperCDFCutoffAssumption (Measure.map Z mu) alpha cutoff) :
    ScalarUpperTailCutoffSource mu Z := by
  haveI : IsProbabilityMeasure (Measure.map Z mu) :=
    Measure.isProbabilityMeasure_map hZ.aemeasurable
  exact ofDistributionTailCutoff alpha cutoff hZ h.toTailCutoffAssumption

end ScalarUpperTailCutoffSource

namespace CoordinateLowerTailCutoffSource

variable {Omega : Type*} [MeasurableSpace Omega] {mu : Measure Omega}
  [IsProbabilityMeasure mu] {d : Nat} {X : Omega -> Prim.Vec d}

/--
Assemble coordinate lower-tail sources from CDF cutoff witnesses for the
coordinate laws.
-/
noncomputable def ofDistributionCDFCutoff (alpha : Real) (lower : Fin d -> Real)
    (hX : forall i : Fin d, Measurable (fun omega => X omega i))
    (h : forall i : Fin d,
      DistributionLowerCDFCutoffAssumption
        (Measure.map (fun omega => X omega i) mu) alpha (lower i)) :
    CoordinateLowerTailCutoffSource d mu X :=
  ofDistributionTailCutoff alpha lower hX fun i => by
    haveI : IsProbabilityMeasure (Measure.map (fun omega => X omega i) mu) :=
      Measure.isProbabilityMeasure_map (hX i).aemeasurable
    exact (h i).toTailCutoffAssumption

end CoordinateLowerTailCutoffSource

namespace CoordinateUpperTailCutoffSource

variable {Omega : Type*} [MeasurableSpace Omega] {mu : Measure Omega}
  [IsProbabilityMeasure mu] {d : Nat} {X : Omega -> Prim.Vec d}

/--
Assemble coordinate upper-tail sources from reflected CDF cutoff witnesses for
the coordinate laws.
-/
noncomputable def ofDistributionCDFCutoff (alpha : Real) (upper : Fin d -> Real)
    (hX : forall i : Fin d, Measurable (fun omega => X omega i))
    (h : forall i : Fin d,
      DistributionUpperCDFCutoffAssumption
        (Measure.map (fun omega => X omega i) mu) alpha (upper i)) :
    CoordinateUpperTailCutoffSource d mu X :=
  ofDistributionTailCutoff alpha upper hX fun i => by
    haveI : IsProbabilityMeasure (Measure.map (fun omega => X omega i) mu) :=
      Measure.isProbabilityMeasure_map (hX i).aemeasurable
    exact (h i).toTailCutoffAssumption

end CoordinateUpperTailCutoffSource

end Prim.Probability
