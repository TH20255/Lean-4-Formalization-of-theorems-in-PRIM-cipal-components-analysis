import Prim.Elliptical.Core.Quantile.CDFRadiusSources.Basic
import Prim.Elliptical.Core.Quantile.CDFRadiusNormalization.Reference

/-!
Basic lower CDF radius source constructors.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

namespace PrincipalLowerCDFQuantileRadiusSource

/--
Package a lower CDF quantile cutoff-matching theorem as the named
principal-radius source.
-/
noncomputable def ofCutoffsMatchNegHalfWidth [IsProbabilityMeasure E.μ]
    (alpha radius : Real) (halpha : alpha < 1) (hradius : 0 <= radius)
    (hmatch : lowerCDFQuantileCutoffsMatchNegHalfWidth (E := E) alpha radius halpha) :
    PrincipalLowerCDFQuantileRadiusSource E where
  probability := inferInstance
  alpha := alpha
  radius := radius
  halpha := halpha
  hradius := hradius
  cutoff_eq_neg_halfWidth := hmatch

/--
Package a canonical lower CDF quantile radius-normalization theorem as the
named principal-radius source.
-/
noncomputable def ofRadiusNormalization [IsProbabilityMeasure E.μ]
    (alpha radius : Real) (halpha : alpha < 1) (hradius : 0 <= radius)
    (hnorm : lowerCDFQuantileRadiusNormalization (E := E) alpha radius) :
    PrincipalLowerCDFQuantileRadiusSource E :=
  ofCutoffsMatchNegHalfWidth (E := E) alpha radius halpha hradius
    (lowerCDFQuantileCutoffsMatchNegHalfWidth_of_radiusNormalization
      (E := E) alpha radius halpha hnorm)

/--
Package a common-reference-law scaling theorem as the named lower
principal-radius source.
-/
noncomputable def ofCoordinateLawScalesFromReference [IsProbabilityMeasure E.μ]
    {nu : Measure Real}
    (alpha radius : Real) (halpha : alpha < 1) (hradius : 0 <= radius)
    (hlaw : coordinateLawScalesFromReference E nu)
    (hscale : forall i : Fin d,
      Prim.Probability.DistributionLowerCDFQuantileScaleNormalization
        nu alpha radius (Real.sqrt (E.profile.eigenvalue i))) :
    PrincipalLowerCDFQuantileRadiusSource E :=
  ofRadiusNormalization (E := E) alpha radius halpha hradius
    (lowerCDFQuantileRadiusNormalization_of_coordinateLawScalesFromReference
      (E := E) alpha radius hlaw hscale)

/--
Package a common-reference-law theorem and a one-dimensional nonnegative-scale
normalization theorem as the named lower principal-radius source.
-/
noncomputable def ofCoordinateLawScalesFromReferenceAndScalesFromRadius
    [IsProbabilityMeasure E.μ] {nu : Measure Real}
    (alpha radius : Real) (halpha : alpha < 1) (hradius : 0 <= radius)
    (hlaw : coordinateLawScalesFromReference E nu)
    (hscale :
      Prim.Probability.DistributionLowerCDFQuantileScalesFromRadius
        nu alpha radius) :
    PrincipalLowerCDFQuantileRadiusSource E :=
  ofRadiusNormalization (E := E) alpha radius halpha hradius
    (lowerCDFQuantileRadiusNormalization_of_coordinateLawScalesFromReference_and_scalesFromRadius
      (E := E) alpha radius hlaw hscale)

/--
Package the lower half of a two-sided reference-law scaling source as the named
lower principal-radius source.
-/
noncomputable def ofCoordinateLawScalesFromReferenceAndScaleSource
    [IsProbabilityMeasure E.μ] {nu : Measure Real}
    (alpha radius : Real) (halpha : alpha < 1) (hradius : 0 <= radius)
    (hlaw : coordinateLawScalesFromReference E nu)
    (S :
      Prim.Probability.DistributionCDFQuantileScaleSource
        nu alpha radius) :
    PrincipalLowerCDFQuantileRadiusSource E :=
  ofCoordinateLawScalesFromReferenceAndScalesFromRadius
    (E := E) alpha radius halpha hradius hlaw S.lower_scales

/--
Package a stochastic-representation reference law for `R * O_i` and the
minimal one-dimensional reference-radius source as the named lower
principal-radius source.
-/
noncomputable def ofRadialAngularReferenceLawAndReferenceRadiusSource
    [IsProbabilityMeasure E.μ] {nu : Measure Real}
    (alpha radius : Real) (hpos : 0 < alpha) (halpha : alpha < 1)
    (hradius : 0 <= radius)
    (hlaw : RadialAngularReferenceLawSource E nu)
    (S :
      Prim.Probability.DistributionCDFQuantileReferenceRadiusSource
        nu alpha radius) :
    PrincipalLowerCDFQuantileRadiusSource E := by
  letI : IsProbabilityMeasure nu := hlaw.probability
  exact ofCoordinateLawScalesFromReferenceAndScaleSource
    (E := E) alpha radius halpha hradius
    (RadialAngularReferenceLawSource.toCoordinateLawScalesFromReference hlaw)
    (S.toScaleSource hpos halpha)

end PrincipalLowerCDFQuantileRadiusSource

end EllipticalCore

end Prim.Elliptical
