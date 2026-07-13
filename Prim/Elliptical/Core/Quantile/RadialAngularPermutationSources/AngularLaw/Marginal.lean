import Prim.Elliptical.Core.Quantile.RadialAngularPermutationSources.AngularLaw.Core

/-!
Named marginal angular permutation-law sources.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

/--
Named angular marginal law with permutation invariance.

This source separates the concrete angular law `nu` from the random angular
variable `O`: the law of `O` is `nu`, and `nu` itself is invariant under finite
coordinate permutations.
-/
structure AngularMarginalPermutationLawSource
    (E : EllipticalCore d) (nu : Measure (Prim.Vec d)) where
  probability : IsProbabilityMeasure E.μ
  angular_law_eq : Measure.map E.O E.μ = nu
  law_invariant : forall sigma : Equiv.Perm (Fin d),
    Measure.map (angularPerm (d := d) sigma) nu = nu

namespace AngularMarginalPermutationLawSource

variable {nu : Measure (Prim.Vec d)}

/-- A named invariant angular marginal law preserves the lifted unit-sphere law. -/
theorem unitSphereSubtypeLaw_invariant
    (S : AngularMarginalPermutationLawSource E nu) (sigma : Equiv.Perm (Fin d)) :
    Measure.map (angularUnitSpherePermEquiv (d := d) sigma)
      (angularUnitSphereSubtypeLaw E) = angularUnitSphereSubtypeLaw E :=
  angularUnitSphereSubtypeLaw_invariant_of_angularLaw_invariant
    (fun sigma => by
      rw [S.angular_law_eq]
      exact S.law_invariant sigma)
    sigma

/-- A named invariant angular marginal law gives measure preservation on the lifted law. -/
theorem measurePreserving_unitSpherePermEquiv
    (S : AngularMarginalPermutationLawSource E nu) (sigma : Equiv.Perm (Fin d)) :
    MeasurePreserving (angularUnitSpherePermEquiv (d := d) sigma)
      (angularUnitSphereSubtypeLaw E) (angularUnitSphereSubtypeLaw E) :=
  angularUnitSphereSubtypeLaw_measurePreserving_of_angularLaw_invariant
    (fun sigma => by
      rw [S.angular_law_eq]
      exact S.law_invariant sigma)
    sigma

/-- A named invariant angular marginal law gives angular law invariance for `O`. -/
noncomputable def toAngularPermutationLawSource
    (S : AngularMarginalPermutationLawSource E nu) :
    AngularPermutationLawSource E where
  probability := S.probability
  angular_law_invariant := by
    intro sigma
    rw [S.angular_law_eq]
    exact S.law_invariant sigma

/-- A named invariant angular marginal law gives joint radial-angular law invariance. -/
noncomputable def toRadialAngularPermutationLawSource
    (S : AngularMarginalPermutationLawSource E nu) :
    RadialAngularPermutationLawSource E :=
  S.toAngularPermutationLawSource.toRadialAngularPermutationLawSource

/-- A named invariant angular marginal law gives direct coordinate-law exchange. -/
noncomputable def toCoordinateLawExchangeSource
    (S : AngularMarginalPermutationLawSource E nu) (ref : Fin d) :
    RadialAngularCoordinateLawExchangeSource E ref :=
  S.toAngularPermutationLawSource.toCoordinateLawExchangeSource ref

/-- A named invariant angular marginal law gives the common radial-angular law source. -/
noncomputable def toRadialAngularReferenceLawSource
    (S : AngularMarginalPermutationLawSource E nu) (ref : Fin d) :
    RadialAngularReferenceLawSource E (radialAngularCoordinateLaw E ref) :=
  S.toAngularPermutationLawSource.toRadialAngularReferenceLawSource ref

end AngularMarginalPermutationLawSource

end EllipticalCore

end Prim.Elliptical
