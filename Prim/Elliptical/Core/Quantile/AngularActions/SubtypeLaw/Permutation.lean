import Prim.Elliptical.Core.Quantile.AngularActions.SubtypeLaw.Basic
import Prim.Elliptical.Core.Quantile.AngularActions.UnitSphere.Permutation

/-!
Permutation-invariance bridges for the lifted unit-sphere angular law.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

/--
Vector-level angular-law invariance descends to the lifted unit-sphere
subtype law.
-/
theorem angularUnitSphereSubtypeLaw_invariant_of_angularLaw_invariant
    (H : forall sigma : Equiv.Perm (Fin d),
      Measure.map (angularPerm (d := d) sigma) (Measure.map E.O E.μ) =
        Measure.map E.O E.μ)
    (sigma : Equiv.Perm (Fin d)) :
    Measure.map (angularUnitSpherePermEquiv (d := d) sigma)
      (angularUnitSphereSubtypeLaw E) = angularUnitSphereSubtypeLaw E := by
  apply (MeasurableEmbedding.map_injective
    (MeasurableEmbedding.subtype_coe (measurableSet_angularUnitSphereSet (d := d))))
  calc
    Measure.map ((↑) : angularUnitSphereSet d → Prim.Vec d)
        (Measure.map (angularUnitSpherePermEquiv (d := d) sigma)
          (angularUnitSphereSubtypeLaw E)) =
        Measure.map (((↑) : angularUnitSphereSet d → Prim.Vec d) ∘
          angularUnitSpherePermEquiv (d := d) sigma)
          (angularUnitSphereSubtypeLaw E) := by
      exact Measure.map_map measurable_subtype_coe
        (angularUnitSpherePermEquiv (d := d) sigma).measurable
    _ = Measure.map (angularPerm (d := d) sigma)
        (Measure.map ((↑) : angularUnitSphereSet d → Prim.Vec d)
          (angularUnitSphereSubtypeLaw E)) := by
      rw [Measure.map_map (measurable_angularPerm (d := d) sigma) measurable_subtype_coe]
      rfl
    _ = Measure.map (angularPerm (d := d) sigma) (Measure.map E.O E.μ) := by
      rw [angularUnitSphereSubtypeLaw_map_val]
    _ = Measure.map E.O E.μ := H sigma
    _ = Measure.map ((↑) : angularUnitSphereSet d → Prim.Vec d)
        (angularUnitSphereSubtypeLaw E) := by
      rw [angularUnitSphereSubtypeLaw_map_val]

/--
Vector-level angular-law invariance makes each unit-sphere coordinate
permutation measure-preserving for the lifted angular law.
-/
theorem angularUnitSphereSubtypeLaw_measurePreserving_of_angularLaw_invariant
    (H : forall sigma : Equiv.Perm (Fin d),
      Measure.map (angularPerm (d := d) sigma) (Measure.map E.O E.μ) =
        Measure.map E.O E.μ)
    (sigma : Equiv.Perm (Fin d)) :
    MeasurePreserving (angularUnitSpherePermEquiv (d := d) sigma)
      (angularUnitSphereSubtypeLaw E) (angularUnitSphereSubtypeLaw E) :=
  ⟨(angularUnitSpherePermEquiv (d := d) sigma).measurable,
  angularUnitSphereSubtypeLaw_invariant_of_angularLaw_invariant H sigma⟩

end EllipticalCore

end Prim.Elliptical
