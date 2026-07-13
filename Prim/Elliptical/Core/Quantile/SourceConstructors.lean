import Prim.Elliptical.Core.Quantile.TailMass
import Prim.Elliptical.Core.Quantile.Constructors

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

namespace CoordinateSignFlipFamily

variable {d : Nat} {E : EllipticalCore d}

/--
The sign-flip family supplies the lower/upper tail-measure equality needed by
the one-sided quantile constructors.
-/
theorem tailMeasureEq (S : CoordinateSignFlipFamily E) (radius : Real) :
    ∀ i,
      E.μ {ω | E.Y ω i ≤ -E.halfWidth radius i} =
        E.μ {ω | E.halfWidth radius i ≤ E.Y ω i} :=
  PrincipalCentralQuantileSource.tailMeasureEq_of_measurePreserving_coordSignFlip_ae
    radius S.exists_flip

end CoordinateSignFlipFamily

namespace PrincipalUpperTailMassSource

variable {d : Nat} {E : EllipticalCore d}

/--
An upper-side tail-mass source plus coordinate sign-flip symmetry gives the full
central quantile source.
-/
noncomputable def toPrincipalCentralQuantileSource
    (S : PrincipalUpperTailMassSource E) (H : CoordinateSignFlipFamily E) :
    PrincipalCentralQuantileSource E :=
  PrincipalCentralQuantileSource.ofUpperTailMassAndTailMeasureEq
    S.tailAlpha S.radius S.hradius S.upper_tail_mass (H.tailMeasureEq S.radius)

@[simp] theorem toPrincipalCentralQuantileSource_tailAlpha
    (S : PrincipalUpperTailMassSource E) (H : CoordinateSignFlipFamily E) :
    (S.toPrincipalCentralQuantileSource H).tailAlpha = S.tailAlpha := rfl

@[simp] theorem toPrincipalCentralQuantileSource_radius
    (S : PrincipalUpperTailMassSource E) (H : CoordinateSignFlipFamily E) :
    (S.toPrincipalCentralQuantileSource H).radius = S.radius := rfl

end PrincipalUpperTailMassSource

namespace PrincipalLowerTailMassSource

variable {d : Nat} {E : EllipticalCore d}

/--
A lower-side tail-mass source plus coordinate sign-flip symmetry gives the full
central quantile source.
-/
noncomputable def toPrincipalCentralQuantileSource
    (S : PrincipalLowerTailMassSource E) (H : CoordinateSignFlipFamily E) :
    PrincipalCentralQuantileSource E :=
  PrincipalCentralQuantileSource.ofLowerTailMassAndTailMeasureEq
    S.tailAlpha S.radius S.hradius S.lower_tail_mass (H.tailMeasureEq S.radius)

@[simp] theorem toPrincipalCentralQuantileSource_tailAlpha
    (S : PrincipalLowerTailMassSource E) (H : CoordinateSignFlipFamily E) :
    (S.toPrincipalCentralQuantileSource H).tailAlpha = S.tailAlpha := rfl

@[simp] theorem toPrincipalCentralQuantileSource_radius
    (S : PrincipalLowerTailMassSource E) (H : CoordinateSignFlipFamily E) :
    (S.toPrincipalCentralQuantileSource H).radius = S.radius := rfl

end PrincipalLowerTailMassSource

namespace PrincipalCentralQuantileSource

variable {d : Nat} {E : EllipticalCore d}

/-- Build the central quantile source from an upper-tail source package. -/
noncomputable def ofUpperTailMassSourceAndCoordinateSignFlipFamily
    (S : PrincipalUpperTailMassSource E) (H : CoordinateSignFlipFamily E) :
    PrincipalCentralQuantileSource E :=
  S.toPrincipalCentralQuantileSource H

/-- Build the central quantile source from a lower-tail source package. -/
noncomputable def ofLowerTailMassSourceAndCoordinateSignFlipFamily
    (S : PrincipalLowerTailMassSource E) (H : CoordinateSignFlipFamily E) :
    PrincipalCentralQuantileSource E :=
  S.toPrincipalCentralQuantileSource H

end PrincipalCentralQuantileSource

end EllipticalCore

end Prim.Elliptical
