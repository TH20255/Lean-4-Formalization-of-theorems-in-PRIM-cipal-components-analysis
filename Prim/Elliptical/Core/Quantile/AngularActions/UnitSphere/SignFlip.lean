import Prim.Elliptical.Core.Quantile.AngularActions.UnitSphere.Basic

/-!
Coordinate sign flips of the angular unit-sphere carrier.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

/-- Angular coordinate sign flips preserve the unit-sphere carrier. -/
theorem angularSignFlip_mem_unitSphere_iff
    (i : Fin d) (o : Prim.Vec d) :
    angularSignFlip (d := d) i o ∈ angularUnitSphereSet d ↔
      o ∈ angularUnitSphereSet d := by
  constructor
  · intro h
    simpa [angularUnitSphereSet, angularSignFlip] using h
  · intro h
    simpa [angularUnitSphereSet, angularSignFlip] using h

/-- Angular sign flip as a measurable equivalence of the angular unit sphere. -/
def angularUnitSphereSignFlipEquiv
    (i : Fin d) :
    angularUnitSphereSet d ≃ᵐ angularUnitSphereSet d where
  toEquiv :=
    { toFun := fun x =>
        ⟨angularSignFlip (d := d) i x.1,
          (angularSignFlip_mem_unitSphere_iff (d := d) i x.1).2 x.2⟩
      invFun := fun x =>
        ⟨angularSignFlip (d := d) i x.1,
          (angularSignFlip_mem_unitSphere_iff (d := d) i x.1).2 x.2⟩
      left_inv := by
        intro x
        ext j
        by_cases hji : j = i
        · simp [angularSignFlip, hji]
        · simp [angularSignFlip, hji]
      right_inv := by
        intro x
        ext j
        by_cases hji : j = i
        · simp [angularSignFlip, hji]
        · simp [angularSignFlip, hji] }
  measurable_toFun := by
    change Measurable (fun x : angularUnitSphereSet d =>
      (⟨angularSignFlip (d := d) i x.1,
        (angularSignFlip_mem_unitSphere_iff (d := d) i x.1).2 x.2⟩ :
          angularUnitSphereSet d))
    exact ((measurable_angularSignFlip (d := d) i).comp
      measurable_subtype_coe).subtype_mk
  measurable_invFun := by
    change Measurable (fun x : angularUnitSphereSet d =>
      (⟨angularSignFlip (d := d) i x.1,
        (angularSignFlip_mem_unitSphere_iff (d := d) i x.1).2 x.2⟩ :
          angularUnitSphereSet d))
    exact ((measurable_angularSignFlip (d := d) i).comp
      measurable_subtype_coe).subtype_mk

@[simp] theorem angularUnitSphereSignFlipEquiv_apply
    (i : Fin d) (o : angularUnitSphereSet d) :
    (angularUnitSphereSignFlipEquiv (d := d) i o : Prim.Vec d) =
      angularSignFlip (d := d) i o.1 := rfl

end EllipticalCore

end Prim.Elliptical
