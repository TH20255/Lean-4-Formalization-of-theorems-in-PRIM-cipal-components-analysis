import Prim.Elliptical.Core.Quantile.CDFRadiusSources.Upper.Constructors.Basic

/-!
Upper CDF radius source forgetful maps.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

namespace PrincipalUpperCDFQuantileRadiusSource

variable (S : PrincipalUpperCDFQuantileRadiusSource E)

/-- Forget the principal-radius matching package to the coordinate upper source. -/
noncomputable def toCoordinateUpperTailCutoffSource :
    Prim.Probability.CoordinateUpperTailCutoffSource d E.μ E.Y := by
  letI : IsProbabilityMeasure E.μ := S.probability
  exact coordinateUpperCDFQuantileLtOneSource (E := E) S.alpha S.halpha

@[simp] theorem toCoordinateUpperTailCutoffSource_alpha :
    S.toCoordinateUpperTailCutoffSource.alpha = S.alpha := by
  simp [toCoordinateUpperTailCutoffSource]

@[simp] theorem toCoordinateUpperTailCutoffSource_cutoff
    (i : Fin d) :
    (S.toCoordinateUpperTailCutoffSource.source i).cutoff =
      E.halfWidth S.radius i := by
  simpa [toCoordinateUpperTailCutoffSource] using S.cutoff_eq_halfWidth i

/--
Use the upper CDF quantile radius package and coordinate sign-flip symmetry to
build the principal central quantile source.
-/
noncomputable def toPrincipalCentralQuantileSource
    (H : CoordinateSignFlipFamily E) :
    PrincipalCentralQuantileSource E := by
  letI : IsProbabilityMeasure E.μ := S.probability
  exact PrincipalCentralQuantileSource.ofCoordinateUpperTailCutoffSourceAndCoordinateSignFlipFamily
    S.toCoordinateUpperTailCutoffSource S.radius S.hradius
    (fun i => by
      simpa [toCoordinateUpperTailCutoffSource] using S.cutoff_eq_halfWidth i)
    H

@[simp] theorem toPrincipalCentralQuantileSource_tailAlpha
    (H : CoordinateSignFlipFamily E) :
    (toPrincipalCentralQuantileSource S H).tailAlpha = S.alpha := by
  simp [toPrincipalCentralQuantileSource,
    PrincipalCentralQuantileSource.ofCoordinateUpperTailCutoffSourceAndCoordinateSignFlipFamily]

@[simp] theorem toPrincipalCentralQuantileSource_radius
    (H : CoordinateSignFlipFamily E) :
    (toPrincipalCentralQuantileSource S H).radius = S.radius := by
  simp [toPrincipalCentralQuantileSource]

end
PrincipalUpperCDFQuantileRadiusSource

end EllipticalCore

end Prim.Elliptical
