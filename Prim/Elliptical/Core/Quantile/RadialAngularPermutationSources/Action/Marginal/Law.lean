import Prim.Elliptical.Core.Quantile.RadialAngularPermutationSources.Action.Marginal.MeasurePreserving
import Prim.Elliptical.Core.Quantile.RadialAngularPermutationSources.MeasurePreserving.Law
import Prim.Elliptical.Core.Quantile.RadialAngularPermutationSources.MeasurePreserving.UnitSphere

/-!
Law and reference consequences of named angular permutation actions.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

namespace AngularMarginalPermutationActionSource

variable {nu : Measure (Prim.Vec d)}

/-- A sample-space angular action gives a named invariant angular marginal law. -/
noncomputable def toAngularMarginalPermutationLawSource
    (S : AngularMarginalPermutationActionSource E nu) :
    AngularMarginalPermutationLawSource E nu :=
  S.toAngularMarginalPermutationMeasurePreservingSource.toAngularMarginalPermutationLawSource

/-- A sample-space angular action gives angular law invariance for `O`. -/
noncomputable def toAngularPermutationLawSource
    (S : AngularMarginalPermutationActionSource E nu) :
    AngularPermutationLawSource E :=
  S.toAngularMarginalPermutationLawSource.toAngularPermutationLawSource

/-- A sample-space angular action gives lifted unit-sphere permutation invariance. -/
noncomputable def toAngularUnitSpherePermutationLawSource
    (S : AngularMarginalPermutationActionSource E nu) :
    AngularUnitSpherePermutationLawSource E :=
  S.toAngularPermutationLawSource.toAngularUnitSpherePermutationLawSource

/-- A sample-space angular action preserves lifted unit-sphere permutations. -/
noncomputable def toAngularUnitSpherePermutationMeasurePreservingSource
    (S : AngularMarginalPermutationActionSource E nu) :
    AngularUnitSpherePermutationMeasurePreservingSource E :=
  S.toAngularPermutationLawSource.toAngularUnitSpherePermutationMeasurePreservingSource

/-- A sample-space angular action preserves the lifted unit-sphere law. -/
theorem unitSphereSubtypeLaw_invariant
    (S : AngularMarginalPermutationActionSource E nu)
    (sigma : Equiv.Perm (Fin d)) :
    Measure.map (angularUnitSpherePermEquiv (d := d) sigma)
      (angularUnitSphereSubtypeLaw E) = angularUnitSphereSubtypeLaw E :=
  S.toAngularPermutationLawSource.unitSphereSubtypeLaw_invariant sigma

/-- A sample-space angular action gives measure preservation on the lifted law. -/
theorem measurePreserving_unitSpherePermEquiv
    (S : AngularMarginalPermutationActionSource E nu)
    (sigma : Equiv.Perm (Fin d)) :
    MeasurePreserving (angularUnitSpherePermEquiv (d := d) sigma)
      (angularUnitSphereSubtypeLaw E) (angularUnitSphereSubtypeLaw E) :=
  S.toAngularPermutationLawSource.measurePreserving_unitSpherePermEquiv sigma

/-- A sample-space angular action gives joint radial-angular law invariance. -/
noncomputable def toRadialAngularPermutationLawSource
    (S : AngularMarginalPermutationActionSource E nu) :
    RadialAngularPermutationLawSource E :=
  S.toAngularPermutationLawSource.toRadialAngularPermutationLawSource

/-- A sample-space angular action gives direct coordinate-law exchange. -/
noncomputable def toCoordinateLawExchangeSource
    (S : AngularMarginalPermutationActionSource E nu) (ref : Fin d) :
    RadialAngularCoordinateLawExchangeSource E ref :=
  S.toAngularPermutationLawSource.toCoordinateLawExchangeSource ref

/-- A sample-space angular action gives the common radial-angular law source. -/
noncomputable def toRadialAngularReferenceLawSource
    (S : AngularMarginalPermutationActionSource E nu) (ref : Fin d) :
    RadialAngularReferenceLawSource E (radialAngularCoordinateLaw E ref) :=
  S.toAngularPermutationLawSource.toRadialAngularReferenceLawSource ref

end AngularMarginalPermutationActionSource

end EllipticalCore

end Prim.Elliptical
