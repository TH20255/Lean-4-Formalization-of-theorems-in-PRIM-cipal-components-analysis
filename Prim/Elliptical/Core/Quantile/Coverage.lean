import Prim.Elliptical.Core.Quantile
import Prim.Elliptical.Core.Quantile.CDFSources.RadiusNormalization
import Prim.Probability.QuantileBox.Coverage.CDF

/-!
Explicit coverage bounds for principal-coordinate boxes whose half-widths are
canonical marginal CDF quantiles.
-/

namespace Prim.Elliptical

open MeasureTheory

namespace EllipticalCore

variable {d : Nat} (E : EllipticalCore d)

/--
Matching lower and upper canonical marginal quantiles give a principal-box
coverage bound by a finite union bound.  No coordinate independence is used.
-/
theorem peelSetEvent_measure_lowerBound_of_cdfQuantileRadiusNormalization
    [IsProbabilityMeasure E.μ]
    (alpha radius : Real) (hpos : 0 < alpha)
    (hlower : lowerCDFQuantileRadiusNormalization (E := E) alpha radius)
    (hupper : upperCDFQuantileRadiusNormalization (E := E) alpha radius)
    (I : Finset (Prim.Idx d)) :
    1 - (I.card : ENNReal) * (2 * ENNReal.ofReal alpha) <=
      E.μ (E.peelSetEvent radius I) := by
  have hcoverage :=
    Prim.Probability.coordinateCDFQuantileInterval_measure_lowerBound
      (mu := E.μ) (d := d) E.Y (fun i => E.measurable_Y_coord i) alpha hpos I
  have hlowerFun :
      Prim.Probability.coordinateLowerCDFQuantileCutoff (mu := E.μ) E.Y alpha =
        fun i => -E.halfWidth radius i := by
    funext i
    exact hlower i
  have hupperFun :
      Prim.Probability.coordinateUpperCDFQuantileCutoff (mu := E.μ) E.Y alpha =
        E.halfWidth radius := by
    funext i
    exact hupper i
  rw [hlowerFun, hupperFun] at hcoverage
  rw [Prim.Probability.intervalPeelEvent_eq_peelEvent_of_symmetric
    d E.Y (fun i => -E.halfWidth radius i) (E.halfWidth radius)
      (E.halfWidth radius) (fun _ => rfl) (fun _ => rfl) I] at hcoverage
  simpa [EllipticalCore.peelSetEvent] using hcoverage

end EllipticalCore

end Prim.Elliptical
