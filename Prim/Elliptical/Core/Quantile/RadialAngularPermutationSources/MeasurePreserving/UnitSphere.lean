import Prim.Elliptical.Core.Quantile.RadialAngularPermutationSources.AngularLaw.UnitSphere

/-!
Unit-sphere measure-preserving angular permutation sources.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

structure AngularUnitSpherePermutationMeasurePreservingSource
    (E : EllipticalCore d) where
  probability : IsProbabilityMeasure E.μ
  measurePreserving_perm : forall sigma : Equiv.Perm (Fin d),
    MeasurePreserving (angularUnitSpherePermEquiv (d := d) sigma)
      (angularUnitSphereSubtypeLaw E) (angularUnitSphereSubtypeLaw E)

namespace AngularPermutationLawSource

/--
Vector-level angular permutation invariance gives measure preservation of the
concrete permutation measurable equivalences on the lifted unit-sphere law.
-/
noncomputable def toAngularUnitSpherePermutationMeasurePreservingSource
    (S : AngularPermutationLawSource E) :
    AngularUnitSpherePermutationMeasurePreservingSource E where
  probability := S.probability
  measurePreserving_perm := S.measurePreserving_unitSpherePermEquiv

end AngularPermutationLawSource

namespace AngularMarginalPermutationMeasurePreservingSource

variable {nu : Measure (Prim.Vec d)}

/-- A measure-preserving named angular marginal law gives lifted unit-sphere invariance. -/
noncomputable def toAngularUnitSpherePermutationLawSource
    (S : AngularMarginalPermutationMeasurePreservingSource E nu) :
    AngularUnitSpherePermutationLawSource E :=
  S.toAngularPermutationLawSource.toAngularUnitSpherePermutationLawSource

/-- A measure-preserving named angular marginal law preserves lifted unit-sphere permutations. -/
noncomputable def toAngularUnitSpherePermutationMeasurePreservingSource
    (S : AngularMarginalPermutationMeasurePreservingSource E nu) :
    AngularUnitSpherePermutationMeasurePreservingSource E :=
  S.toAngularPermutationLawSource.toAngularUnitSpherePermutationMeasurePreservingSource

end AngularMarginalPermutationMeasurePreservingSource

namespace AngularUnitSpherePermutationLawSource

/--
Unit-sphere permutation law invariance gives measure preservation of the
concrete permutation measurable equivalences on the lifted unit-sphere law.
-/
noncomputable def toAngularUnitSpherePermutationMeasurePreservingSource
    (S : AngularUnitSpherePermutationLawSource E) :
    AngularUnitSpherePermutationMeasurePreservingSource E where
  probability := S.probability
  measurePreserving_perm := S.measurePreserving_unitSpherePermEquiv

end AngularUnitSpherePermutationLawSource

namespace AngularUnitSpherePermutationMeasurePreservingSource

/-- A measure-preserving unit-sphere permutation source gives unit-sphere law invariance. -/
noncomputable def toAngularUnitSpherePermutationLawSource
    (S : AngularUnitSpherePermutationMeasurePreservingSource E) :
    AngularUnitSpherePermutationLawSource E where
  probability := S.probability
  law_invariant := by
    intro sigma
    exact (S.measurePreserving_perm sigma).map_eq

/-- A measure-preserving unit-sphere permutation source gives angular permutation invariance. -/
noncomputable def toAngularPermutationLawSource
    (S : AngularUnitSpherePermutationMeasurePreservingSource E) :
    AngularPermutationLawSource E :=
  S.toAngularUnitSpherePermutationLawSource.toAngularPermutationLawSource

/-- A measure-preserving unit-sphere permutation source gives joint radial-angular law invariance. -/
noncomputable def toRadialAngularPermutationLawSource
    (S : AngularUnitSpherePermutationMeasurePreservingSource E) :
    RadialAngularPermutationLawSource E :=
  S.toAngularPermutationLawSource.toRadialAngularPermutationLawSource

/-- A measure-preserving unit-sphere permutation source gives direct coordinate-law exchange. -/
noncomputable def toCoordinateLawExchangeSource
    (S : AngularUnitSpherePermutationMeasurePreservingSource E) (ref : Fin d) :
    RadialAngularCoordinateLawExchangeSource E ref :=
  S.toAngularPermutationLawSource.toCoordinateLawExchangeSource ref

/-- A measure-preserving unit-sphere permutation source gives the common radial-angular law source. -/
noncomputable def toRadialAngularReferenceLawSource
    (S : AngularUnitSpherePermutationMeasurePreservingSource E) (ref : Fin d) :
    RadialAngularReferenceLawSource E (radialAngularCoordinateLaw E ref) :=
  S.toAngularPermutationLawSource.toRadialAngularReferenceLawSource ref

end AngularUnitSpherePermutationMeasurePreservingSource

end EllipticalCore

end Prim.Elliptical
