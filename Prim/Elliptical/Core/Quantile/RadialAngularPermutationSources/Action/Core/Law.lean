import Prim.Elliptical.Core.Quantile.RadialAngularPermutationSources.Action.Core.Basic
import Prim.Elliptical.Core.Quantile.RadialAngularPermutationSources.Action.Marginal.Law

/-!
Law and reference consequences of core angular permutation actions.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

namespace CoreAngularPermutationActionSource

/-- View the core angular action as a named-marginal angular action. -/
noncomputable def toAngularMarginalPermutationActionSource
    (S : CoreAngularPermutationActionSource E) :
    AngularMarginalPermutationActionSource E (Measure.map E.O E.μ) where
  probability := S.probability
  angular_law_eq := rfl
  exists_action := S.exists_action

/-- The core angular action gives a measure-preserving angular marginal law. -/
noncomputable def toAngularMarginalPermutationMeasurePreservingSource
    (S : CoreAngularPermutationActionSource E) :
    AngularMarginalPermutationMeasurePreservingSource E (Measure.map E.O E.μ) :=
  S.toAngularMarginalPermutationActionSource.toAngularMarginalPermutationMeasurePreservingSource

/-- The core angular action gives an invariant angular marginal law. -/
noncomputable def toAngularMarginalPermutationLawSource
    (S : CoreAngularPermutationActionSource E) :
    AngularMarginalPermutationLawSource E (Measure.map E.O E.μ) :=
  S.toAngularMarginalPermutationActionSource.toAngularMarginalPermutationLawSource

/-- The core angular action gives angular law invariance for `O`. -/
noncomputable def toAngularPermutationLawSource
    (S : CoreAngularPermutationActionSource E) :
    AngularPermutationLawSource E :=
  S.toAngularMarginalPermutationActionSource.toAngularPermutationLawSource

/-- The core angular action gives lifted unit-sphere permutation invariance. -/
noncomputable def toAngularUnitSpherePermutationLawSource
    (S : CoreAngularPermutationActionSource E) :
    AngularUnitSpherePermutationLawSource E :=
  S.toAngularPermutationLawSource.toAngularUnitSpherePermutationLawSource

/-- The core angular action preserves lifted unit-sphere permutations. -/
noncomputable def toAngularUnitSpherePermutationMeasurePreservingSource
    (S : CoreAngularPermutationActionSource E) :
    AngularUnitSpherePermutationMeasurePreservingSource E :=
  S.toAngularPermutationLawSource.toAngularUnitSpherePermutationMeasurePreservingSource

/-- The core angular action preserves the lifted unit-sphere law. -/
theorem unitSphereSubtypeLaw_invariant
    (S : CoreAngularPermutationActionSource E)
    (sigma : Equiv.Perm (Fin d)) :
    Measure.map (angularUnitSpherePermEquiv (d := d) sigma)
      (angularUnitSphereSubtypeLaw E) = angularUnitSphereSubtypeLaw E :=
  S.toAngularPermutationLawSource.unitSphereSubtypeLaw_invariant sigma

/-- The core angular action gives measure preservation on the lifted law. -/
theorem measurePreserving_unitSpherePermEquiv
    (S : CoreAngularPermutationActionSource E)
    (sigma : Equiv.Perm (Fin d)) :
    MeasurePreserving (angularUnitSpherePermEquiv (d := d) sigma)
      (angularUnitSphereSubtypeLaw E) (angularUnitSphereSubtypeLaw E) :=
  S.toAngularPermutationLawSource.measurePreserving_unitSpherePermEquiv sigma

/-- The core angular action gives joint radial-angular law invariance. -/
noncomputable def toRadialAngularPermutationLawSource
    (S : CoreAngularPermutationActionSource E) :
    RadialAngularPermutationLawSource E :=
  S.toAngularPermutationLawSource.toRadialAngularPermutationLawSource

/-- The core angular action gives direct coordinate-law exchange. -/
noncomputable def toCoordinateLawExchangeSource
    (S : CoreAngularPermutationActionSource E) (ref : Fin d) :
    RadialAngularCoordinateLawExchangeSource E ref :=
  S.toAngularPermutationLawSource.toCoordinateLawExchangeSource ref

/-- The core angular action gives the common radial-angular law source. -/
noncomputable def toRadialAngularReferenceLawSource
    (S : CoreAngularPermutationActionSource E) (ref : Fin d) :
    RadialAngularReferenceLawSource E (radialAngularCoordinateLaw E ref) :=
  S.toAngularPermutationLawSource.toRadialAngularReferenceLawSource ref

end CoreAngularPermutationActionSource

end EllipticalCore

end Prim.Elliptical
