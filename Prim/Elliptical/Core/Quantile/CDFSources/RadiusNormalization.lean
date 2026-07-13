import Prim.Elliptical.Core.Quantile.CDFSources.Cutoffs

/-!
Coordinate CDF quantile radius-normalization predicates.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

/--
The canonical upper CDF quantile cutoffs of the coordinate laws are the
principal half-widths for a common scalar radius.

Unlike `upperCDFQuantileCutoffsMatchHalfWidth`, this predicate mentions only
the real-valued CDF quantile selected by the generalized-inverse layer, not the
coordinate-source wrapper used by the downstream constructor.
-/
def upperCDFQuantileRadiusNormalization [IsProbabilityMeasure E.μ]
    (alpha radius : Real) : Prop :=
  forall i : Fin d,
    Prim.Probability.upperCDFQuantileCutoff
        (Measure.map (fun omega => E.Y omega i) E.μ) alpha =
      E.halfWidth radius i

/--
The canonical lower CDF quantile cutoffs of the coordinate laws are the
negative principal half-widths for a common scalar radius.
-/
def lowerCDFQuantileRadiusNormalization [IsProbabilityMeasure E.μ]
    (alpha radius : Real) : Prop :=
  forall i : Fin d,
    Prim.Probability.lowerCDFQuantileCutoff
        (Measure.map (fun omega => E.Y omega i) E.μ) alpha =
      -E.halfWidth radius i

end EllipticalCore

end Prim.Elliptical
