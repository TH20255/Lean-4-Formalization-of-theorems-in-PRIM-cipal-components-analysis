import Prim.Elliptical.Core.Quantile.CDFRadiusSources.Upper.Forgetful
import Prim.Elliptical.Core.Quantile.CDFRadiusSources.Lower.Constructors.Basic

/-!
Forgetful maps from radial-angular CDF radius sources.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

namespace RadialAngularCDFQuantileSource

variable (S : RadialAngularCDFQuantileSource E)

/--
Forget the exact radial-angular CDF quantile package to the named upper
principal-radius source.
-/
noncomputable def toUpperCDFQuantileRadiusSource :
    PrincipalUpperCDFQuantileRadiusSource E := by
  letI : IsProbabilityMeasure E.μ := S.probability
  exact PrincipalUpperCDFQuantileRadiusSource.ofRadialAngularReferenceLawAndReferenceRadiusSource
    (E := E) S.alpha S.radius S.hpos S.halpha S.hradius
    S.radialAngularLaw S.referenceRadius

/--
Forget the exact radial-angular CDF quantile package to the named lower
principal-radius source.
-/
noncomputable def toLowerCDFQuantileRadiusSource :
    PrincipalLowerCDFQuantileRadiusSource E := by
  letI : IsProbabilityMeasure E.μ := S.probability
  exact PrincipalLowerCDFQuantileRadiusSource.ofRadialAngularReferenceLawAndReferenceRadiusSource
    (E := E) S.alpha S.radius S.hpos S.halpha S.hradius
    S.radialAngularLaw S.referenceRadius

/--
Build the principal central quantile source from the exact radial-angular CDF
quantile package and coordinate sign-flip symmetry.
-/
noncomputable def toPrincipalCentralQuantileSource
    (H : CoordinateSignFlipFamily E) :
    PrincipalCentralQuantileSource E :=
  S.toUpperCDFQuantileRadiusSource.toPrincipalCentralQuantileSource H

@[simp] theorem toUpperCDFQuantileRadiusSource_alpha :
    S.toUpperCDFQuantileRadiusSource.alpha = S.alpha := by
  simp [toUpperCDFQuantileRadiusSource,
    PrincipalUpperCDFQuantileRadiusSource.ofRadialAngularReferenceLawAndReferenceRadiusSource,
    PrincipalUpperCDFQuantileRadiusSource.ofCoordinateLawScalesFromReferenceAndScaleSource,
    PrincipalUpperCDFQuantileRadiusSource.ofCoordinateLawScalesFromReferenceAndScalesFromRadius,
    PrincipalUpperCDFQuantileRadiusSource.ofRadiusNormalization,
    PrincipalUpperCDFQuantileRadiusSource.ofCutoffsMatchHalfWidth]

@[simp] theorem toUpperCDFQuantileRadiusSource_radius :
    S.toUpperCDFQuantileRadiusSource.radius = S.radius := by
  simp [toUpperCDFQuantileRadiusSource,
    PrincipalUpperCDFQuantileRadiusSource.ofRadialAngularReferenceLawAndReferenceRadiusSource,
    PrincipalUpperCDFQuantileRadiusSource.ofCoordinateLawScalesFromReferenceAndScaleSource,
    PrincipalUpperCDFQuantileRadiusSource.ofCoordinateLawScalesFromReferenceAndScalesFromRadius,
    PrincipalUpperCDFQuantileRadiusSource.ofRadiusNormalization,
    PrincipalUpperCDFQuantileRadiusSource.ofCutoffsMatchHalfWidth]

@[simp] theorem toLowerCDFQuantileRadiusSource_alpha :
    S.toLowerCDFQuantileRadiusSource.alpha = S.alpha := by
  simp [toLowerCDFQuantileRadiusSource,
    PrincipalLowerCDFQuantileRadiusSource.ofRadialAngularReferenceLawAndReferenceRadiusSource,
    PrincipalLowerCDFQuantileRadiusSource.ofCoordinateLawScalesFromReferenceAndScaleSource,
    PrincipalLowerCDFQuantileRadiusSource.ofCoordinateLawScalesFromReferenceAndScalesFromRadius,
    PrincipalLowerCDFQuantileRadiusSource.ofRadiusNormalization,
    PrincipalLowerCDFQuantileRadiusSource.ofCutoffsMatchNegHalfWidth]

@[simp] theorem toLowerCDFQuantileRadiusSource_radius :
    S.toLowerCDFQuantileRadiusSource.radius = S.radius := by
  simp [toLowerCDFQuantileRadiusSource,
    PrincipalLowerCDFQuantileRadiusSource.ofRadialAngularReferenceLawAndReferenceRadiusSource,
    PrincipalLowerCDFQuantileRadiusSource.ofCoordinateLawScalesFromReferenceAndScaleSource,
    PrincipalLowerCDFQuantileRadiusSource.ofCoordinateLawScalesFromReferenceAndScalesFromRadius,
    PrincipalLowerCDFQuantileRadiusSource.ofRadiusNormalization,
    PrincipalLowerCDFQuantileRadiusSource.ofCutoffsMatchNegHalfWidth]

@[simp] theorem toPrincipalCentralQuantileSource_tailAlpha
    (H : CoordinateSignFlipFamily E) :
    (S.toPrincipalCentralQuantileSource H).tailAlpha = S.alpha := by
  simp [toPrincipalCentralQuantileSource]

@[simp] theorem toPrincipalCentralQuantileSource_radius
    (H : CoordinateSignFlipFamily E) :
    (S.toPrincipalCentralQuantileSource H).radius = S.radius := by
  simp [toPrincipalCentralQuantileSource]

end RadialAngularCDFQuantileSource

end EllipticalCore

end Prim.Elliptical
