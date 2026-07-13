import Prim.Elliptical.Core.Quantile.CDFSources.RadiusNormalization

/-!
Basic CDF radius-normalization matching predicates.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

/--
The upper CDF quantile cutoffs match the principal half-widths for a common
scalar radius.

This is the named theorem target below the upper CDF quantile route: future
work can prove this predicate from the intended radius choice without changing
the downstream source packages.
-/
def upperCDFQuantileCutoffsMatchHalfWidth [IsProbabilityMeasure E.μ]
    (alpha radius : Real) (halpha : alpha < 1) : Prop :=
  forall i : Fin d,
    ((coordinateUpperCDFQuantileLtOneSource (E := E) alpha halpha).source i).cutoff =
      E.halfWidth radius i

/--
The lower CDF quantile cutoffs match the negative principal half-widths for a
common scalar radius.
-/
def lowerCDFQuantileCutoffsMatchNegHalfWidth [IsProbabilityMeasure E.μ]
    (alpha radius : Real) (halpha : alpha < 1) : Prop :=
  forall i : Fin d,
    ((coordinateLowerCDFQuantileLtOneSource (E := E) alpha halpha).source i).cutoff =
      -E.halfWidth radius i

theorem upperCDFQuantileCutoffsMatchHalfWidth_of_radiusNormalization
    [IsProbabilityMeasure E.μ]
    (alpha radius : Real) (halpha : alpha < 1)
    (h : upperCDFQuantileRadiusNormalization (E := E) alpha radius) :
    upperCDFQuantileCutoffsMatchHalfWidth (E := E) alpha radius halpha := by
  intro i
  simpa using h i

theorem lowerCDFQuantileCutoffsMatchNegHalfWidth_of_radiusNormalization
    [IsProbabilityMeasure E.μ]
    (alpha radius : Real) (halpha : alpha < 1)
    (h : lowerCDFQuantileRadiusNormalization (E := E) alpha radius) :
    lowerCDFQuantileCutoffsMatchNegHalfWidth (E := E) alpha radius halpha := by
  intro i
  simpa using h i

end EllipticalCore

end Prim.Elliptical
