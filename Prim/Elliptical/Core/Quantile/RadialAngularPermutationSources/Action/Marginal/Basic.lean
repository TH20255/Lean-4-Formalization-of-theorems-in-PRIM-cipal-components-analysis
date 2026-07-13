import Prim.Elliptical.Core.Quantile.RadialAngularPermutationSources.MeasurePreserving.Basic

/-!
Basic named sample-space angular permutation action sources.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

structure AngularMarginalPermutationActionSource
    (E : EllipticalCore d) (nu : Measure (Prim.Vec d)) where
  probability : IsProbabilityMeasure E.μ
  angular_law_eq : Measure.map E.O E.μ = nu
  exists_action : forall sigma : Equiv.Perm (Fin d),
    exists τ : MeasurableEquiv E.Ω E.Ω,
      MeasurePreserving τ E.μ E.μ ∧
      (fun omega => E.O (τ omega)) =ᵐ[E.μ]
        (fun omega => angularPerm (d := d) sigma (E.O omega))

end EllipticalCore

end Prim.Elliptical
