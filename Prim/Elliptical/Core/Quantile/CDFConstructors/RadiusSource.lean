import Prim.Elliptical.Core.Quantile.CDFRadiusSources.Upper.Forgetful
import Prim.Elliptical.Core.Quantile.CDFRadiusSources.Lower.Forgetful

/-!
Named upper/lower CDF-radius-source constructors for the principal central quantile source.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

namespace PrincipalCentralQuantileSource

/--
Build the central quantile source directly from matching upper and lower CDF
quantile radius sources.  No coordinate sign-flip symmetry is needed because
the two one-sided CDF sources supply the two tail-mass inequalities separately.
-/
noncomputable def ofUpperLowerCDFQuantileRadiusSources
    (U : PrincipalUpperCDFQuantileRadiusSource E)
    (L : PrincipalLowerCDFQuantileRadiusSource E)
    (halpha : L.alpha = U.alpha)
    (hradius : L.radius = U.radius) :
    PrincipalCentralQuantileSource E where
  tailAlpha := U.alpha
  radius := U.radius
  hradius := U.hradius
  lower_tail_mass := by
    let Ltail := PrincipalLowerTailMassSource.ofCoordinateLowerTailCutoffSource
      L.toCoordinateLowerTailCutoffSource L.radius L.hradius
      (fun i => L.toCoordinateLowerTailCutoffSource_cutoff i)
    intro i
    simpa [Ltail, halpha, hradius] using Ltail.lower_tail_mass i
  upper_tail_mass := by
    let Utail := PrincipalUpperTailMassSource.ofCoordinateUpperTailCutoffSource
      U.toCoordinateUpperTailCutoffSource U.radius U.hradius
      (fun i => U.toCoordinateUpperTailCutoffSource_cutoff i)
    intro i
    simpa [Utail] using Utail.upper_tail_mass i

/--
Build the central quantile source from a named upper CDF quantile radius source
and coordinate sign-flip symmetry.
-/
noncomputable def ofPrincipalUpperCDFQuantileRadiusSourceAndCoordinateSignFlipFamily
    (S : PrincipalUpperCDFQuantileRadiusSource E)
    (H : CoordinateSignFlipFamily E) :
    PrincipalCentralQuantileSource E :=
  S.toPrincipalCentralQuantileSource H

/--
Build the central quantile source from a named lower CDF quantile radius source
and coordinate sign-flip symmetry.
-/
noncomputable def ofPrincipalLowerCDFQuantileRadiusSourceAndCoordinateSignFlipFamily
    (S : PrincipalLowerCDFQuantileRadiusSource E)
    (H : CoordinateSignFlipFamily E) :
    PrincipalCentralQuantileSource E :=
  S.toPrincipalCentralQuantileSource H

end PrincipalCentralQuantileSource

end EllipticalCore

end Prim.Elliptical
