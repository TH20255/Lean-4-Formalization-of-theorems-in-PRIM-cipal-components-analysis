import Prim.Elliptical.Core.Quantile.AngularActions.UnitSphere.Basic

/-!
Lifted unit-sphere angular law.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

/-- The angular law induced by the stochastic core is supported on the unit-sphere carrier. -/
theorem ae_angularLaw_mem_unitSphereSet (E : EllipticalCore d) :
    ∀ᵐ o ∂Measure.map E.O E.μ, o ∈ angularUnitSphereSet d := by
  change ∀ᵐ o ∂Measure.map E.O E.μ,
    ∑ j : Fin d, (o j) ^ 2 = (1 : Real)
  rw [ae_map_iff E.measurable_O.aemeasurable measurableSet_angularUnitSphereSet]
  exact E.angular_unit_sphere

/--
The angular law of the stochastic core, lifted to the unit-sphere subtype.

Mapping this law back along subtype coercion recovers the original angular law.
-/
noncomputable def angularUnitSphereSubtypeLaw (E : EllipticalCore d) :
    Measure (angularUnitSphereSet d) :=
  Measure.comap ((↑) : angularUnitSphereSet d → Prim.Vec d)
    (Measure.map E.O E.μ)

/-- The lifted unit-sphere angular law pushes forward to the core angular law. -/
theorem angularUnitSphereSubtypeLaw_map_val (E : EllipticalCore d) :
    Measure.map ((↑) : angularUnitSphereSet d → Prim.Vec d)
      (angularUnitSphereSubtypeLaw E) =
    Measure.map E.O E.μ := by
  rw [angularUnitSphereSubtypeLaw,
    map_comap_subtype_coe (measurableSet_angularUnitSphereSet (d := d))]
  exact Measure.restrict_eq_self_of_ae_mem
    (ae_angularLaw_mem_unitSphereSet E)

end EllipticalCore

end Prim.Elliptical
