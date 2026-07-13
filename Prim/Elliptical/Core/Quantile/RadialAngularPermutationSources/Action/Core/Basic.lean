import Prim.Elliptical.Core.Quantile.AngularActions.Basic

/-!
Basic core sample-space angular permutation action sources.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

/--
Sample-space angular permutation action for the core's own angular law.

This is the lower-friction boundary for stochastic-representation work: it asks
directly for a measure-preserving sample-space action that permutes `O`, without
requiring callers to name the angular marginal law `Measure.map E.O E.μ`.
-/
structure CoreAngularPermutationActionSource
    (E : EllipticalCore d) where
  probability : IsProbabilityMeasure E.μ
  exists_action : forall sigma : Equiv.Perm (Fin d),
    exists τ : MeasurableEquiv E.Ω E.Ω,
      MeasurePreserving τ E.μ E.μ ∧
      (fun omega => E.O (τ omega)) =ᵐ[E.μ]
        (fun omega => angularPerm (d := d) sigma (E.O omega))

end EllipticalCore

end Prim.Elliptical
