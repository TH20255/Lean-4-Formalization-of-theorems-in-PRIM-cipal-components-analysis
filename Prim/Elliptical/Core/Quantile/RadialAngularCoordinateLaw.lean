import Prim.Elliptical.Core.Quantile.CoordinateMeasurability

/-!
Source-facing radial-angular coordinate laws.

This owner layer defines the law of the scalar stochastic coordinate
`R * O_i`.  It is intentionally below angular/radial-angular source packages
and independent of the CDF quantile source layer.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat}

/-- Law of the source-facing radial-angular coordinate `R * O_i`. -/
noncomputable def radialAngularCoordinateLaw (E : EllipticalCore d) (i : Fin d) :
    Measure Real :=
  Measure.map (fun omega => E.R omega * E.O omega i) E.μ

/--
The coordinate laws of `E.Y` are scaled copies of a common real reference law.

At coordinate `i`, the scale is the square root of the `i`-th principal
eigenvalue. This is the distributional shape boundary below the current CDF
radius-normalization route.
-/
def coordinateLawScalesFromReference (E : EllipticalCore d)
    (nu : Measure Real) : Prop :=
  forall i : Fin d,
    Measure.map (fun omega => E.Y omega i) E.μ =
      Measure.map (fun x : Real => Real.sqrt (E.profile.eigenvalue i) * x) nu

end EllipticalCore

end Prim.Elliptical
