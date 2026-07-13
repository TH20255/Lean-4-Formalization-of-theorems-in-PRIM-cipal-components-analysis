import Prim.Probability.QuantileBox.Coverage
import Prim.Probability.QuantileBox.Marginal.OneDimensional.Quantile

/-!
Coverage of coordinate boxes built from canonical generalized-inverse CDF
cutoffs.
-/

namespace Prim.Probability

open MeasureTheory

/-- Canonical lower CDF cutoff for one coordinate law. -/
noncomputable def coordinateLowerCDFQuantileCutoff
    {Omega : Type*} [MeasurableSpace Omega] {mu : Measure Omega}
    {d : Nat} (X : Omega -> Prim.Vec d) (alpha : Real) (i : Fin d) : Real :=
  lowerCDFQuantileCutoff (Measure.map (fun omega => X omega i) mu) alpha

/-- Canonical reflected upper CDF cutoff for one coordinate law. -/
noncomputable def coordinateUpperCDFQuantileCutoff
    {Omega : Type*} [MeasurableSpace Omega] {mu : Measure Omega}
    {d : Nat} (X : Omega -> Prim.Vec d) (alpha : Real) (i : Fin d) : Real :=
  upperCDFQuantileCutoff (Measure.map (fun omega => X omega i) mu) alpha

/--
Canonical marginal CDF cutoffs give an explicit finite-union coverage bound.
The conclusion remains valid for laws with atoms because the excluded tails
are strict.
-/
theorem coordinateCDFQuantileInterval_measure_lowerBound
    {Omega : Type*} [MeasurableSpace Omega] {mu : Measure Omega}
    [IsProbabilityMeasure mu] {d : Nat} (X : Omega -> Prim.Vec d)
    (hX : forall i, Measurable (fun omega => X omega i))
    (alpha : Real) (hpos : 0 < alpha) (I : Finset (Fin d)) :
    1 - (I.card : ENNReal) * (2 * ENNReal.ofReal alpha) <=
      mu (intervalPeelEvent d X
        (coordinateLowerCDFQuantileCutoff (mu := mu) X alpha)
        (coordinateUpperCDFQuantileCutoff (mu := mu) X alpha) I) := by
  apply intervalPeelEvent_measure_lowerBound X (ENNReal.ofReal alpha)
  · intro i
    let law := Measure.map (fun omega => X omega i) mu
    letI : IsProbabilityMeasure law :=
      Measure.isProbabilityMeasure_map (hX i).aemeasurable
    have h := measure_Iio_lowerCDFQuantileCutoff_le law hpos
    rw [Measure.map_apply (hX i) measurableSet_Iio] at h
    simpa [law, strictLowerTailEvent, coordinateLowerCDFQuantileCutoff,
      Set.preimage] using h
  · intro i
    let law := Measure.map (fun omega => X omega i) mu
    letI : IsProbabilityMeasure law :=
      Measure.isProbabilityMeasure_map (hX i).aemeasurable
    have h := measure_Ioi_upperCDFQuantileCutoff_le law hpos
    rw [Measure.map_apply (hX i) measurableSet_Ioi] at h
    simpa [law, strictUpperTailEvent, coordinateUpperCDFQuantileCutoff,
      Set.preimage] using h

end Prim.Probability
