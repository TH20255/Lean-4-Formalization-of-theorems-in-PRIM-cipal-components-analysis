import Prim.Elliptical.Core.Quantile.CDFRadiusSources.Lower.Constructors.Basic

/-!
Lower CDF radius source forgetful maps.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

namespace PrincipalLowerCDFQuantileRadiusSource

variable (S : PrincipalLowerCDFQuantileRadiusSource E)

/-- Forget the principal-radius matching package to the coordinate lower source. -/
noncomputable def toCoordinateLowerTailCutoffSource :
    Prim.Probability.CoordinateLowerTailCutoffSource d E.μ E.Y := by
  letI : IsProbabilityMeasure E.μ := S.probability
  exact coordinateLowerCDFQuantileLtOneSource (E := E) S.alpha S.halpha

@[simp] theorem toCoordinateLowerTailCutoffSource_alpha :
    S.toCoordinateLowerTailCutoffSource.alpha = S.alpha := by
  simp [toCoordinateLowerTailCutoffSource]

@[simp] theorem toCoordinateLowerTailCutoffSource_cutoff
    (i : Fin d) :
    (S.toCoordinateLowerTailCutoffSource.source i).cutoff =
      -E.halfWidth S.radius i := by
  simpa [toCoordinateLowerTailCutoffSource] using S.cutoff_eq_neg_halfWidth i

/--
Use the lower CDF quantile radius package and coordinate sign-flip symmetry to
build the principal central quantile source.
-/
noncomputable def toPrincipalCentralQuantileSource
    (H : CoordinateSignFlipFamily E) :
    PrincipalCentralQuantileSource E := by
  letI : IsProbabilityMeasure E.μ := S.probability
  exact PrincipalCentralQuantileSource.ofCoordinateLowerTailCutoffSourceAndCoordinateSignFlipFamily
    S.toCoordinateLowerTailCutoffSource S.radius S.hradius
    (fun i => by
      simpa [toCoordinateLowerTailCutoffSource] using S.cutoff_eq_neg_halfWidth i)
    H

@[simp] theorem toPrincipalCentralQuantileSource_tailAlpha
    (H : CoordinateSignFlipFamily E) :
    (toPrincipalCentralQuantileSource S H).tailAlpha = S.alpha := by
  simp [toPrincipalCentralQuantileSource,
    PrincipalCentralQuantileSource.ofCoordinateLowerTailCutoffSourceAndCoordinateSignFlipFamily]

@[simp] theorem toPrincipalCentralQuantileSource_radius
    (H : CoordinateSignFlipFamily E) :
    (toPrincipalCentralQuantileSource S H).radius = S.radius := by
  simp [toPrincipalCentralQuantileSource]

end
PrincipalLowerCDFQuantileRadiusSource

end EllipticalCore

end Prim.Elliptical
