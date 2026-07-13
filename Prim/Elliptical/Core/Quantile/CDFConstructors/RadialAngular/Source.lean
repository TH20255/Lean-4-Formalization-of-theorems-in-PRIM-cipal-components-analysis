import Prim.Elliptical.Core.Quantile.CDFRadiusSources.RadialAngular.Forgetful
import Prim.Elliptical.Core.Quantile.CDFConstructors.RadiusSource

/-!
Source-package radial-angular CDF-quantile constructors for the principal
central quantile source.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

namespace PrincipalCentralQuantileSource

/--
Build the central quantile source from the exact radial-angular CDF quantile
package using its upper and lower CDF sides.  No coordinate sign-flip symmetry
is required on this two-sided route.
-/
noncomputable def ofRadialAngularCDFQuantileSource
    (S : RadialAngularCDFQuantileSource E) :
    PrincipalCentralQuantileSource E :=
  ofUpperLowerCDFQuantileRadiusSources
    S.toUpperCDFQuantileRadiusSource S.toLowerCDFQuantileRadiusSource
    (by simp) (by simp)

end PrincipalCentralQuantileSource

end EllipticalCore

end Prim.Elliptical
