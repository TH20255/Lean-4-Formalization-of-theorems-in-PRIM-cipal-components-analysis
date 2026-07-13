import Prim.Elliptical.Core.Quantile.RadialAngularMapExchangeSources.PermutationAction.Basic
import Prim.Elliptical.Core.Quantile.RadialAngularSignFlipSources.Action.Basic

/-!
Basic radial-angular permutation/sign-flip symmetry action sources.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

/--
Global radial/angular symmetry action source.

This combines radial-preserving coordinate permutations with radial-preserving
coordinate sign flips. It is the stochastic-representation analogue of the
angular symmetry action, but strong enough to feed the separated sign-flip
handoff without an extra principal-coordinate symmetry assumption.
-/
structure RadialAngularSymmetryActionSource
    (E : EllipticalCore d) where
  probability : IsProbabilityMeasure E.μ
  exists_perm_action : forall σ : Equiv.Perm (Fin d),
    exists τ : MeasurableEquiv E.Ω E.Ω,
      MeasurePreserving τ E.μ E.μ ∧
      (fun omega => E.R (τ omega)) =ᵐ[E.μ] (fun omega => E.R omega) ∧
      (fun omega => E.O (τ omega)) =ᵐ[E.μ]
        (fun omega => fun j : Fin d => E.O omega (σ j))
  exists_signFlip_action : forall i : Fin d,
    exists τ : MeasurableEquiv E.Ω E.Ω,
      MeasurePreserving τ E.μ E.μ ∧
      (fun omega => E.R (τ omega)) =ᵐ[E.μ] (fun omega => E.R omega) ∧
      (fun omega => E.O (τ omega)) =ᵐ[E.μ]
        (fun omega => angularSignFlip (d := d) i (E.O omega))

namespace RadialAngularSymmetryActionSource

/--
Assemble radial/angular symmetry from separate radial-preserving permutation
and sign-flip action sources.
-/
noncomputable def ofPermutationAndSignFlipActionSources
    (P : RadialAngularPermutationActionSource E)
    (F : RadialAngularSignFlipActionSource E) :
    RadialAngularSymmetryActionSource E where
  probability := P.probability
  exists_perm_action := P.exists_action
  exists_signFlip_action := F.exists_action

/-- Project a radial/angular symmetry action to radial/angular permutation actions. -/
noncomputable def toRadialAngularPermutationActionSource
    (S : RadialAngularSymmetryActionSource E) :
    RadialAngularPermutationActionSource E where
  probability := S.probability
  exists_action := S.exists_perm_action

/-- Project a radial/angular symmetry action to radial/angular sign-flip actions. -/
noncomputable def toRadialAngularSignFlipActionSource
    (S : RadialAngularSymmetryActionSource E) :
    RadialAngularSignFlipActionSource E where
  probability := S.probability
  exists_action := S.exists_signFlip_action

end RadialAngularSymmetryActionSource

end EllipticalCore

end Prim.Elliptical
