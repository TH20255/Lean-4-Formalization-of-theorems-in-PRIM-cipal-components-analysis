import Prim.Elliptical.Core.Quantile.RadialAngularPermutationSources.Reference.Permutation
import Prim.Elliptical.Core.Quantile.AngularActions.SubtypeLaw.Permutation

/-!
Core angular permutation-law sources.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

structure AngularPermutationLawSource
    (E : EllipticalCore d) where
  probability : IsProbabilityMeasure E.μ
  angular_law_invariant : forall sigma : Equiv.Perm (Fin d),
    Measure.map (angularPerm (d := d) sigma) (Measure.map E.O E.μ) =
      Measure.map E.O E.μ

namespace AngularPermutationLawSource

/-- Angular marginal permutation invariance preserves the lifted unit-sphere law. -/
theorem unitSphereSubtypeLaw_invariant
    (S : AngularPermutationLawSource E) (sigma : Equiv.Perm (Fin d)) :
    Measure.map (angularUnitSpherePermEquiv (d := d) sigma)
      (angularUnitSphereSubtypeLaw E) = angularUnitSphereSubtypeLaw E :=
  angularUnitSphereSubtypeLaw_invariant_of_angularLaw_invariant
    S.angular_law_invariant sigma

/-- Angular marginal permutation invariance gives measure preservation on the lifted law. -/
theorem measurePreserving_unitSpherePermEquiv
    (S : AngularPermutationLawSource E) (sigma : Equiv.Perm (Fin d)) :
    MeasurePreserving (angularUnitSpherePermEquiv (d := d) sigma)
      (angularUnitSphereSubtypeLaw E) (angularUnitSphereSubtypeLaw E) :=
  angularUnitSphereSubtypeLaw_measurePreserving_of_angularLaw_invariant
    S.angular_law_invariant sigma

/-- Angular marginal permutation invariance gives joint radial-angular law invariance. -/
noncomputable def toRadialAngularPermutationLawSource
    (S : AngularPermutationLawSource E) :
    RadialAngularPermutationLawSource E where
  probability := S.probability
  law_invariant := by
    intro sigma
    letI : IsProbabilityMeasure E.μ := S.probability
    have hpair := radialAngularPairLaw_eq_prod (E := E)
    have hperm : Measurable (angularPerm (d := d) sigma) :=
      measurable_angularPerm sigma
    calc
      Measure.map (radialAngularPairPerm (d := d) sigma)
          (radialAngularPairLaw E) =
          Measure.map (radialAngularPairPerm (d := d) sigma)
            ((Measure.map E.R E.μ).prod (Measure.map E.O E.μ)) := by
        rw [hpair]
      _ = (Measure.map E.R E.μ).prod
          (Measure.map (angularPerm (d := d) sigma) (Measure.map E.O E.μ)) := by
        change
          Measure.map (Prod.map id (angularPerm (d := d) sigma))
              ((Measure.map E.R E.μ).prod (Measure.map E.O E.μ)) =
            (Measure.map E.R E.μ).prod
              (Measure.map (angularPerm (d := d) sigma) (Measure.map E.O E.μ))
        rw [← Measure.map_prod_map (Measure.map E.R E.μ) (Measure.map E.O E.μ)
          measurable_id hperm]
        simp
      _ = (Measure.map E.R E.μ).prod (Measure.map E.O E.μ) := by
        rw [S.angular_law_invariant sigma]
      _ = radialAngularPairLaw E := hpair.symm

/-- Angular marginal permutation invariance gives direct coordinate-law exchange. -/
noncomputable def toCoordinateLawExchangeSource
    (S : AngularPermutationLawSource E) (ref : Fin d) :
    RadialAngularCoordinateLawExchangeSource E ref :=
  (S.toRadialAngularPermutationLawSource.toCoordinateLawExchangeSource ref)

/-- Angular marginal permutation invariance gives the common radial-angular law source. -/
noncomputable def toRadialAngularReferenceLawSource
    (S : AngularPermutationLawSource E) (ref : Fin d) :
    RadialAngularReferenceLawSource E (radialAngularCoordinateLaw E ref) :=
  (S.toRadialAngularPermutationLawSource.toRadialAngularReferenceLawSource ref)

end AngularPermutationLawSource

end EllipticalCore

end Prim.Elliptical
