import Prim.Elliptical.Core.Quantile.RadialAngularCoordinateLaw
import Prim.Probability.QuantileBox.Marginal.OneDimensional.Quantile

/-!
Coordinate CDF quantile cutoff sources for the core principal-radius handoff.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

/--
Coordinate upper-tail cutoff source obtained from the canonical reflected CDF
quantile for every coordinate law, at any level below `1`.
-/
noncomputable def coordinateUpperCDFQuantileLtOneSource
    [IsProbabilityMeasure E.μ]
    (alpha : Real) (halpha : alpha < 1) :
    Prim.Probability.CoordinateUpperTailCutoffSource d E.μ E.Y :=
  Prim.Probability.CoordinateUpperTailCutoffSource.ofDistributionCDFQuantileLtOne
    (mu := E.μ) (X := E.Y) alpha
    (fun i => E.measurable_Y_coord i) halpha

/--
Coordinate lower-tail cutoff source obtained from the canonical CDF quantile
for every coordinate law, at any level below `1`.
-/
noncomputable def coordinateLowerCDFQuantileLtOneSource
    [IsProbabilityMeasure E.μ]
    (alpha : Real) (halpha : alpha < 1) :
    Prim.Probability.CoordinateLowerTailCutoffSource d E.μ E.Y :=
  Prim.Probability.CoordinateLowerTailCutoffSource.ofDistributionCDFQuantileLtOne
    (mu := E.μ) (X := E.Y) alpha
    (fun i => E.measurable_Y_coord i) halpha

@[simp] theorem coordinateUpperCDFQuantileLtOneSource_alpha
    [IsProbabilityMeasure E.μ] (alpha : Real) (halpha : alpha < 1) :
    (coordinateUpperCDFQuantileLtOneSource (E := E) alpha halpha).alpha =
      alpha := rfl

@[simp] theorem coordinateLowerCDFQuantileLtOneSource_alpha
    [IsProbabilityMeasure E.μ] (alpha : Real) (halpha : alpha < 1) :
    (coordinateLowerCDFQuantileLtOneSource (E := E) alpha halpha).alpha =
      alpha := rfl

@[simp] theorem coordinateUpperCDFQuantileLtOneSource_cutoff
    [IsProbabilityMeasure E.μ] (alpha : Real) (halpha : alpha < 1)
    (i : Fin d) :
    ((coordinateUpperCDFQuantileLtOneSource (E := E) alpha halpha).source i).cutoff =
      Prim.Probability.upperCDFQuantileCutoff
        (Measure.map (fun omega => E.Y omega i) E.μ) alpha := by
  simp [coordinateUpperCDFQuantileLtOneSource,
    Prim.Probability.CoordinateUpperTailCutoffSource.ofDistributionCDFQuantileLtOne,
    Prim.Probability.CoordinateUpperTailCutoffSource.ofDistributionCDFQuantileWitness,
    Prim.Probability.CoordinateUpperTailCutoffSource.ofDistributionCDFCutoff,
    Prim.Probability.DistributionUpperCDFQuantileWitness.ofLtOne,
    Prim.Probability.DistributionUpperCDFQuantileWitness.ofAttained]

@[simp] theorem coordinateLowerCDFQuantileLtOneSource_cutoff
    [IsProbabilityMeasure E.μ] (alpha : Real) (halpha : alpha < 1)
    (i : Fin d) :
    ((coordinateLowerCDFQuantileLtOneSource (E := E) alpha halpha).source i).cutoff =
      Prim.Probability.lowerCDFQuantileCutoff
        (Measure.map (fun omega => E.Y omega i) E.μ) alpha := by
  simp [coordinateLowerCDFQuantileLtOneSource,
    Prim.Probability.CoordinateLowerTailCutoffSource.ofDistributionCDFQuantileLtOne,
    Prim.Probability.CoordinateLowerTailCutoffSource.ofDistributionCDFQuantileWitness,
    Prim.Probability.CoordinateLowerTailCutoffSource.ofDistributionCDFCutoff,
    Prim.Probability.DistributionLowerCDFQuantileWitness.ofLtOne,
    Prim.Probability.DistributionLowerCDFQuantileWitness.ofAttained]

end EllipticalCore

end Prim.Elliptical
