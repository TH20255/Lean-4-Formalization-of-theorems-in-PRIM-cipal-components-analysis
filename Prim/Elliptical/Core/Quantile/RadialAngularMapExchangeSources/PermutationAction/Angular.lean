import Prim.Elliptical.Core.Quantile.RadialAngularMapExchangeSources.PermutationAction.Basic
import Prim.Elliptical.Core.Quantile.RadialAngularPermutationSources.Action.Core.Law

/-!
Angular projections of radial-angular permutation action sources.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

namespace RadialAngularPermutationActionSource

/--
A global radial/angular permutation action also gives the angular-only
sample-space action, forgetting the radial preservation field.
-/
noncomputable def toAngularMarginalPermutationActionSource
    (S : RadialAngularPermutationActionSource E) :
    AngularMarginalPermutationActionSource E (Measure.map E.O E.μ) where
  probability := S.probability
  angular_law_eq := rfl
  exists_action := by
    intro sigma
    rcases S.exists_action sigma with ⟨τ, hτ, _hR, hO⟩
    refine ⟨τ, hτ, ?_⟩
    filter_upwards [hO] with omega hOomega
    ext j
    simpa [angularPerm] using congrFun hOomega j

/--
A global radial/angular permutation action gives the core angular action by
forgetting the radial preservation field.
-/
noncomputable def toCoreAngularPermutationActionSource
    (S : RadialAngularPermutationActionSource E) :
    CoreAngularPermutationActionSource E where
  probability := S.probability
  exists_action := by
    intro sigma
    rcases S.exists_action sigma with ⟨τ, hτ, _hR, hO⟩
    refine ⟨τ, hτ, ?_⟩
    filter_upwards [hO] with omega hOomega
    ext j
    simpa [angularPerm] using congrFun hOomega j

/-- A radial/angular sample-space action gives lifted unit-sphere permutation invariance. -/
noncomputable def toAngularUnitSpherePermutationLawSource
    (S : RadialAngularPermutationActionSource E) :
    AngularUnitSpherePermutationLawSource E :=
  S.toCoreAngularPermutationActionSource.toAngularUnitSpherePermutationLawSource

/-- A radial/angular sample-space action preserves lifted unit-sphere permutations. -/
noncomputable def toAngularUnitSpherePermutationMeasurePreservingSource
    (S : RadialAngularPermutationActionSource E) :
    AngularUnitSpherePermutationMeasurePreservingSource E :=
  S.toCoreAngularPermutationActionSource.toAngularUnitSpherePermutationMeasurePreservingSource

/-- A radial/angular sample-space action preserves the lifted unit-sphere law. -/
theorem unitSphereSubtypeLaw_invariant
    (S : RadialAngularPermutationActionSource E) (sigma : Equiv.Perm (Fin d)) :
    Measure.map (angularUnitSpherePermEquiv (d := d) sigma)
      (angularUnitSphereSubtypeLaw E) = angularUnitSphereSubtypeLaw E :=
  S.toCoreAngularPermutationActionSource.unitSphereSubtypeLaw_invariant sigma

/-- A radial/angular sample-space action gives measure preservation on the lifted law. -/
theorem measurePreserving_unitSpherePermEquiv
    (S : RadialAngularPermutationActionSource E) (sigma : Equiv.Perm (Fin d)) :
    MeasurePreserving (angularUnitSpherePermEquiv (d := d) sigma)
      (angularUnitSphereSubtypeLaw E) (angularUnitSphereSubtypeLaw E) :=
  S.toCoreAngularPermutationActionSource.measurePreserving_unitSpherePermEquiv sigma

end RadialAngularPermutationActionSource

end EllipticalCore

end Prim.Elliptical
