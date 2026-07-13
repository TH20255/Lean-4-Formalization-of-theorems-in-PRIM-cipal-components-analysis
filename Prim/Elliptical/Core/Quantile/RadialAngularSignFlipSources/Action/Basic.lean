import Prim.Elliptical.Core.Quantile.AngularActions.Basic

/-!
Basic radial/angular sign-flip action source.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

/--
Global radial/angular sign-flip action source.

For each coordinate it supplies a measure-preserving sample-space
transformation that preserves the radial factor `R` and flips the corresponding
angular coordinate in the full angular vector `O`.
-/
structure RadialAngularSignFlipActionSource
    (E : EllipticalCore d) where
  probability : IsProbabilityMeasure E.μ
  exists_action : forall i : Fin d,
    exists τ : MeasurableEquiv E.Ω E.Ω,
      MeasurePreserving τ E.μ E.μ ∧
      (fun omega => E.R (τ omega)) =ᵐ[E.μ] (fun omega => E.R omega) ∧
      (fun omega => E.O (τ omega)) =ᵐ[E.μ]
        (fun omega => angularSignFlip (d := d) i (E.O omega))

end EllipticalCore

end Prim.Elliptical
