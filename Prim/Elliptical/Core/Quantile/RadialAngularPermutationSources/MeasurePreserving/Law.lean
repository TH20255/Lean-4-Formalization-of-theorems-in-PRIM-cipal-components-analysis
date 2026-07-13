import Prim.Elliptical.Core.Quantile.RadialAngularPermutationSources.AngularLaw.Marginal
import Prim.Elliptical.Core.Quantile.RadialAngularPermutationSources.MeasurePreserving.Basic

/-!
Law consequences of measure-preserving angular permutation sources.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

namespace AngularMarginalPermutationMeasurePreservingSource

variable {nu : Measure (Prim.Vec d)}

/-- A named measure-preserving angular marginal law preserves the lifted unit-sphere law. -/
theorem unitSphereSubtypeLaw_invariant
    (S : AngularMarginalPermutationMeasurePreservingSource E nu)
    (sigma : Equiv.Perm (Fin d)) :
    Measure.map (angularUnitSpherePermEquiv (d := d) sigma)
      (angularUnitSphereSubtypeLaw E) = angularUnitSphereSubtypeLaw E :=
  angularUnitSphereSubtypeLaw_invariant_of_angularLaw_invariant
    (fun sigma => by
      rw [S.angular_law_eq]
      exact (S.measurePreserving_perm sigma).map_eq)
    sigma

/-- A named measure-preserving angular marginal law gives preservation on the lifted law. -/
theorem measurePreserving_unitSpherePermEquiv
    (S : AngularMarginalPermutationMeasurePreservingSource E nu)
    (sigma : Equiv.Perm (Fin d)) :
    MeasurePreserving (angularUnitSpherePermEquiv (d := d) sigma)
      (angularUnitSphereSubtypeLaw E) (angularUnitSphereSubtypeLaw E) :=
  angularUnitSphereSubtypeLaw_measurePreserving_of_angularLaw_invariant
    (fun sigma => by
      rw [S.angular_law_eq]
      exact (S.measurePreserving_perm sigma).map_eq)
    sigma

/-- A measure-preserving named angular marginal law gives measure invariance. -/
noncomputable def toAngularMarginalPermutationLawSource
    (S : AngularMarginalPermutationMeasurePreservingSource E nu) :
    AngularMarginalPermutationLawSource E nu where
  probability := S.probability
  angular_law_eq := S.angular_law_eq
  law_invariant := by
    intro sigma
    exact (S.measurePreserving_perm sigma).map_eq

/-- A measure-preserving named angular marginal law gives angular law invariance for `O`. -/
noncomputable def toAngularPermutationLawSource
    (S : AngularMarginalPermutationMeasurePreservingSource E nu) :
    AngularPermutationLawSource E :=
  S.toAngularMarginalPermutationLawSource.toAngularPermutationLawSource

/-- A measure-preserving named angular marginal law gives joint radial-angular law invariance. -/
noncomputable def toRadialAngularPermutationLawSource
    (S : AngularMarginalPermutationMeasurePreservingSource E nu) :
    RadialAngularPermutationLawSource E :=
  S.toAngularPermutationLawSource.toRadialAngularPermutationLawSource

/-- A measure-preserving named angular marginal law gives direct coordinate-law exchange. -/
noncomputable def toCoordinateLawExchangeSource
    (S : AngularMarginalPermutationMeasurePreservingSource E nu) (ref : Fin d) :
    RadialAngularCoordinateLawExchangeSource E ref :=
  S.toAngularPermutationLawSource.toCoordinateLawExchangeSource ref

/-- A measure-preserving named angular marginal law gives the common radial-angular law source. -/
noncomputable def toRadialAngularReferenceLawSource
    (S : AngularMarginalPermutationMeasurePreservingSource E nu) (ref : Fin d) :
    RadialAngularReferenceLawSource E (radialAngularCoordinateLaw E ref) :=
  S.toAngularPermutationLawSource.toRadialAngularReferenceLawSource ref

end AngularMarginalPermutationMeasurePreservingSource

end EllipticalCore

end Prim.Elliptical
