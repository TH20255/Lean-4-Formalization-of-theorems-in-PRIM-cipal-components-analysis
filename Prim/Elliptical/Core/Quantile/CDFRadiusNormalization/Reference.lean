import Prim.Elliptical.Core.Quantile.CDFRadiusNormalization.Basic
import Prim.Elliptical.Core.Quantile.RadialAngularPermutationSources.Reference.Basic

/-!
Reference-law CDF radius-normalization transport.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

theorem upperCDFQuantileRadiusNormalization_of_coordinateLawScalesFromReference
    [IsProbabilityMeasure E.μ] {nu : Measure Real}
    (alpha radius : Real)
    (hlaw : coordinateLawScalesFromReference E nu)
    (hscale : forall i : Fin d,
      Prim.Probability.DistributionUpperCDFQuantileScaleNormalization
        nu alpha radius (Real.sqrt (E.profile.eigenvalue i))) :
    upperCDFQuantileRadiusNormalization (E := E) alpha radius := by
  intro i
  unfold Prim.Probability.DistributionUpperCDFQuantileScaleNormalization at hscale
  rw [hlaw i]
  simpa [EllipticalCore.halfWidth] using hscale i

/--
The upper CDF quantile radius-normalization follows from a common reference law
and a one-dimensional theorem saying that the reference-law quantile scales
correctly at every nonnegative scale.
-/
theorem upperCDFQuantileRadiusNormalization_of_coordinateLawScalesFromReference_and_scalesFromRadius
    [IsProbabilityMeasure E.μ] {nu : Measure Real}
    (alpha radius : Real)
    (hlaw : coordinateLawScalesFromReference E nu)
    (hscale :
      Prim.Probability.DistributionUpperCDFQuantileScalesFromRadius
        nu alpha radius) :
    upperCDFQuantileRadiusNormalization (E := E) alpha radius :=
  upperCDFQuantileRadiusNormalization_of_coordinateLawScalesFromReference
    (E := E) alpha radius hlaw fun i =>
      hscale (Real.sqrt (E.profile.eigenvalue i)) (Real.sqrt_nonneg _)

theorem lowerCDFQuantileRadiusNormalization_of_coordinateLawScalesFromReference
    [IsProbabilityMeasure E.μ] {nu : Measure Real}
    (alpha radius : Real)
    (hlaw : coordinateLawScalesFromReference E nu)
    (hscale : forall i : Fin d,
      Prim.Probability.DistributionLowerCDFQuantileScaleNormalization
        nu alpha radius (Real.sqrt (E.profile.eigenvalue i))) :
    lowerCDFQuantileRadiusNormalization (E := E) alpha radius := by
  intro i
  unfold Prim.Probability.DistributionLowerCDFQuantileScaleNormalization at hscale
  rw [hlaw i]
  simpa [EllipticalCore.halfWidth] using hscale i

/--
The lower CDF quantile radius-normalization follows from a common reference law
and a one-dimensional theorem saying that the reference-law quantile scales
correctly at every nonnegative scale.
-/
theorem lowerCDFQuantileRadiusNormalization_of_coordinateLawScalesFromReference_and_scalesFromRadius
    [IsProbabilityMeasure E.μ] {nu : Measure Real}
    (alpha radius : Real)
    (hlaw : coordinateLawScalesFromReference E nu)
    (hscale :
      Prim.Probability.DistributionLowerCDFQuantileScalesFromRadius
        nu alpha radius) :
    lowerCDFQuantileRadiusNormalization (E := E) alpha radius :=
  lowerCDFQuantileRadiusNormalization_of_coordinateLawScalesFromReference
    (E := E) alpha radius hlaw fun i =>
      hscale (Real.sqrt (E.profile.eigenvalue i)) (Real.sqrt_nonneg _)

/--
The two-sided one-dimensional scaling package implies both upper and lower CDF
quantile radius-normalization predicates for the coordinate family.
-/
theorem cdfQuantileRadiusNormalization_pair_of_coordinateLawScalesFromReference_and_scaleSource
    [IsProbabilityMeasure E.μ] {nu : Measure Real}
    (alpha radius : Real)
    (hlaw : coordinateLawScalesFromReference E nu)
    (S :
      Prim.Probability.DistributionCDFQuantileScaleSource
        nu alpha radius) :
    upperCDFQuantileRadiusNormalization (E := E) alpha radius /\
      lowerCDFQuantileRadiusNormalization (E := E) alpha radius :=
  ⟨upperCDFQuantileRadiusNormalization_of_coordinateLawScalesFromReference_and_scalesFromRadius
      (E := E) alpha radius hlaw S.upper_scales,
    lowerCDFQuantileRadiusNormalization_of_coordinateLawScalesFromReference_and_scalesFromRadius
      (E := E) alpha radius hlaw S.lower_scales⟩

/--
The stochastic-representation reference law for `R * O_i`, together with the
minimal one-dimensional reference-radius source, implies both principal CDF
quantile radius-normalization predicates.
-/
theorem cdfQuantileRadiusNormalization_pair_of_radialAngularReferenceLaw_and_referenceRadiusSource
    [IsProbabilityMeasure E.μ] {nu : Measure Real}
    (alpha radius : Real) (hpos : 0 < alpha) (halpha : alpha < 1)
    (hlaw : RadialAngularReferenceLawSource E nu)
    (S :
      Prim.Probability.DistributionCDFQuantileReferenceRadiusSource
        nu alpha radius) :
    upperCDFQuantileRadiusNormalization (E := E) alpha radius /\
      lowerCDFQuantileRadiusNormalization (E := E) alpha radius := by
  letI : IsProbabilityMeasure nu := hlaw.probability
  exact cdfQuantileRadiusNormalization_pair_of_coordinateLawScalesFromReference_and_scaleSource
    (E := E) alpha radius
    (RadialAngularReferenceLawSource.toCoordinateLawScalesFromReference hlaw)
    (S.toScaleSource hpos halpha)

/--
The stochastic reference law, one upper reference cutoff, and symmetry of that
reference law under `x ↦ -x` imply both principal CDF quantile normalizations.
-/
theorem cdfQuantileRadiusNormalization_pair_of_radialAngularReferenceLaw_and_upperReferenceNegInvariant
    [IsProbabilityMeasure E.μ] {nu : Measure Real}
    (alpha radius : Real) (hpos : 0 < alpha) (halpha : alpha < 1)
    (hlaw : RadialAngularReferenceLawSource E nu)
    (hneg : Measure.map Neg.neg nu = nu)
    (hupper :
      Prim.Probability.upperCDFQuantileCutoff nu alpha = radius) :
    upperCDFQuantileRadiusNormalization (E := E) alpha radius /\
      lowerCDFQuantileRadiusNormalization (E := E) alpha radius :=
  cdfQuantileRadiusNormalization_pair_of_radialAngularReferenceLaw_and_referenceRadiusSource
    (E := E) alpha radius hpos halpha hlaw
    (Prim.Probability.DistributionCDFQuantileReferenceRadiusSource.ofUpperReferenceAndNegInvariant
      hneg hupper)

/--
The stochastic reference law, one lower reference cutoff, and symmetry of that
reference law under `x ↦ -x` imply both principal CDF quantile normalizations.
-/
theorem cdfQuantileRadiusNormalization_pair_of_radialAngularReferenceLaw_and_lowerReferenceNegInvariant
    [IsProbabilityMeasure E.μ] {nu : Measure Real}
    (alpha radius : Real) (hpos : 0 < alpha) (halpha : alpha < 1)
    (hlaw : RadialAngularReferenceLawSource E nu)
    (hneg : Measure.map Neg.neg nu = nu)
    (hlower :
      Prim.Probability.lowerCDFQuantileCutoff nu alpha = -radius) :
    upperCDFQuantileRadiusNormalization (E := E) alpha radius /\
      lowerCDFQuantileRadiusNormalization (E := E) alpha radius :=
  cdfQuantileRadiusNormalization_pair_of_radialAngularReferenceLaw_and_referenceRadiusSource
    (E := E) alpha radius hpos halpha hlaw
    (Prim.Probability.DistributionCDFQuantileReferenceRadiusSource.ofLowerReferenceAndNegInvariant
      hneg hlower)

end EllipticalCore

end Prim.Elliptical
