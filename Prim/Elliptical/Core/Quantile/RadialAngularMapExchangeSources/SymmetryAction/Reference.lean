import Prim.Elliptical.Core.Quantile.RadialAngularMapExchangeSources.SymmetryAction.Basic
import Prim.Elliptical.Core.Quantile.RadialAngularMapExchangeSources.PermutationAction.MapExchange
import Prim.Elliptical.Core.Quantile.RadialAngularSignFlipSources.Action.Separated

/-!
Reference-law and sign-flip projections from radial-angular symmetry actions.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

namespace RadialAngularSymmetryActionSource

/-- A radial/angular symmetry action supplies the common reference law. -/
noncomputable def toRadialAngularReferenceLawSource
    (S : RadialAngularSymmetryActionSource E) (ref : Fin d) :
    RadialAngularReferenceLawSource E (radialAngularCoordinateLaw E ref) :=
  S.toRadialAngularPermutationActionSource.toRadialAngularReferenceLawSource ref

/-- A radial/angular symmetry action supplies separated sign flips. -/
noncomputable def toSeparatedSignFlipFamily
    (S : RadialAngularSymmetryActionSource E) :
    RadialAngularSeparatedSignFlipFamily E :=
  S.toRadialAngularSignFlipActionSource.toSeparatedSignFlipFamily

/-- A radial/angular symmetry action supplies principal-coordinate sign flips. -/
noncomputable def toPrincipalCoordinateSignFlipFamily
    (S : RadialAngularSymmetryActionSource E) :
    CoordinateSignFlipFamily E :=
  S.toRadialAngularSignFlipActionSource.toPrincipalCoordinateSignFlipFamily

/-- A radial/angular symmetry action makes each scalar reference law symmetric. -/
theorem radialAngularCoordinateLaw_negInvariant
    (S : RadialAngularSymmetryActionSource E) (ref : Fin d) :
    Measure.map Neg.neg (radialAngularCoordinateLaw E ref) =
      radialAngularCoordinateLaw E ref :=
  S.toRadialAngularSignFlipActionSource.radialAngularCoordinateLaw_negInvariant ref

end RadialAngularSymmetryActionSource

end EllipticalCore

end Prim.Elliptical
