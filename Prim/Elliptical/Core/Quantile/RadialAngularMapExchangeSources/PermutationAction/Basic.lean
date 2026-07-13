import Prim.Elliptical.Core.Quantile.RadialAngularBasic

/-!
Basic radial-angular permutation action sources.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

/--
Global radial/angular permutation-action source.

This is the next lower source shape below
`RadialAngularPermutationMapExchangeSource`: instead of choosing a separate
permutation for each target coordinate, it gives a measure-preserving
sample-space transformation for every finite coordinate permutation. The
per-coordinate source is recovered by applying this action to the transposition
that sends the target coordinate to the reference coordinate.
-/
structure RadialAngularPermutationActionSource
    (E : EllipticalCore d) where
  probability : IsProbabilityMeasure E.μ
  exists_action : forall σ : Equiv.Perm (Fin d),
    exists τ : MeasurableEquiv E.Ω E.Ω,
      MeasurePreserving τ E.μ E.μ ∧
      (fun omega => E.R (τ omega)) =ᵐ[E.μ] (fun omega => E.R omega) ∧
      (fun omega => E.O (τ omega)) =ᵐ[E.μ]
        (fun omega => fun j : Fin d => E.O omega (σ j))

end EllipticalCore

end Prim.Elliptical
