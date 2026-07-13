import Prim.Elliptical.Core.Quantile.RadialAngularPermutationSources.AngularLaw.Core
import Prim.Elliptical.Core.Quantile.RadialAngularMapExchangeSources.AngularModel.ToAngular
import Prim.Elliptical.Core.Quantile.RadialAngularMapExchangeSources.AngularModel.UnitSphere

/-!
Unit-sphere angular permutation-law sources.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

/--
Permutation invariance source for the core's lifted unit-sphere angular law.
-/
structure AngularUnitSpherePermutationLawSource
    (E : EllipticalCore d) where
  probability : IsProbabilityMeasure E.μ
  law_invariant : forall sigma : Equiv.Perm (Fin d),
    Measure.map (angularUnitSpherePermEquiv (d := d) sigma)
      (angularUnitSphereSubtypeLaw E) = angularUnitSphereSubtypeLaw E

namespace AngularPermutationLawSource

/--
Vector-level angular permutation invariance descends to the lifted unit-sphere
angular law.
-/
noncomputable def toAngularUnitSpherePermutationLawSource
    (S : AngularPermutationLawSource E) :
    AngularUnitSpherePermutationLawSource E where
  probability := S.probability
  law_invariant := S.unitSphereSubtypeLaw_invariant

end AngularPermutationLawSource

namespace AngularMarginalPermutationLawSource

variable {nu : Measure (Prim.Vec d)}

/-- A named invariant angular marginal law gives lifted unit-sphere permutation invariance. -/
noncomputable def toAngularUnitSpherePermutationLawSource
    (S : AngularMarginalPermutationLawSource E nu) :
    AngularUnitSpherePermutationLawSource E :=
  S.toAngularPermutationLawSource.toAngularUnitSpherePermutationLawSource

end AngularMarginalPermutationLawSource

namespace AngularUnitSpherePermutationLawSource

/-- Unit-sphere permutation invariance gives vector-level angular permutation invariance. -/
noncomputable def toAngularPermutationLawSource
    (S : AngularUnitSpherePermutationLawSource E) :
    AngularPermutationLawSource E :=
  (AngularPermutationModelSource.ofUnitSphereInvariantLaw
    (d := d) (angularUnitSphereSubtypeLaw E)
    S.law_invariant).toAngularPermutationLawSource
      (E := E) S.probability (angularUnitSphereSubtypeLaw_map_val E).symm

/-- Unit-sphere permutation law invariance gives measure preservation. -/
theorem measurePreserving_unitSpherePermEquiv
    (S : AngularUnitSpherePermutationLawSource E) (sigma : Equiv.Perm (Fin d)) :
    MeasurePreserving (angularUnitSpherePermEquiv (d := d) sigma)
      (angularUnitSphereSubtypeLaw E) (angularUnitSphereSubtypeLaw E) :=
  ⟨(angularUnitSpherePermEquiv (d := d) sigma).measurable,
    S.law_invariant sigma⟩

/-- Unit-sphere permutation invariance gives joint radial-angular law invariance. -/
noncomputable def toRadialAngularPermutationLawSource
    (S : AngularUnitSpherePermutationLawSource E) :
    RadialAngularPermutationLawSource E :=
  S.toAngularPermutationLawSource.toRadialAngularPermutationLawSource

/-- Unit-sphere permutation invariance gives direct coordinate-law exchange. -/
noncomputable def toCoordinateLawExchangeSource
    (S : AngularUnitSpherePermutationLawSource E) (ref : Fin d) :
    RadialAngularCoordinateLawExchangeSource E ref :=
  S.toAngularPermutationLawSource.toCoordinateLawExchangeSource ref

/-- Unit-sphere permutation invariance gives the common radial-angular law source. -/
noncomputable def toRadialAngularReferenceLawSource
    (S : AngularUnitSpherePermutationLawSource E) (ref : Fin d) :
    RadialAngularReferenceLawSource E (radialAngularCoordinateLaw E ref) :=
  S.toAngularPermutationLawSource.toRadialAngularReferenceLawSource ref

end AngularUnitSpherePermutationLawSource

end EllipticalCore

end Prim.Elliptical
