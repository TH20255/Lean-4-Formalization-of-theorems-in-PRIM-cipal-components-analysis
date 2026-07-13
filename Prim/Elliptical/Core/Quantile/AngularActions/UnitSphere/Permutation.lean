import Prim.Elliptical.Core.Quantile.AngularActions.UnitSphere.Basic

/-!
Coordinate permutations of the angular unit-sphere carrier.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

/-- Coordinate permutations preserve the angular unit-sphere carrier. -/
theorem angularPerm_mem_unitSphere_iff
    (sigma : Equiv.Perm (Fin d)) (o : Prim.Vec d) :
    angularPerm (d := d) sigma o ∈ angularUnitSphereSet d ↔
      o ∈ angularUnitSphereSet d := by
  have hsum : (∑ j : Fin d, (o (sigma j)) ^ 2) =
      ∑ j : Fin d, (o j) ^ 2 :=
    Equiv.sum_comp sigma (fun j : Fin d => (o j) ^ 2)
  constructor
  · intro h
    simpa [angularUnitSphereSet, angularPerm, hsum] using h
  · intro h
    simpa [angularUnitSphereSet, angularPerm, hsum] using h

/-- Coordinate permutation as a measurable equivalence of the angular unit sphere. -/
def angularUnitSpherePermEquiv
    (sigma : Equiv.Perm (Fin d)) :
    angularUnitSphereSet d ≃ᵐ angularUnitSphereSet d where
  toEquiv :=
    { toFun := fun x =>
        ⟨angularPerm (d := d) sigma x.1,
          (angularPerm_mem_unitSphere_iff (d := d) sigma x.1).2 x.2⟩
      invFun := fun x =>
        ⟨angularPerm (d := d) sigma.symm x.1,
          (angularPerm_mem_unitSphere_iff (d := d) sigma.symm x.1).2 x.2⟩
      left_inv := by
        intro x
        ext j
        simp [angularPerm]
      right_inv := by
        intro x
        ext j
        simp [angularPerm] }
  measurable_toFun := by
    change Measurable (fun x : angularUnitSphereSet d =>
      (⟨angularPerm (d := d) sigma x.1,
        (angularPerm_mem_unitSphere_iff (d := d) sigma x.1).2 x.2⟩ :
          angularUnitSphereSet d))
    exact ((measurable_angularPerm (d := d) sigma).comp measurable_subtype_coe).subtype_mk
  measurable_invFun := by
    change Measurable (fun x : angularUnitSphereSet d =>
      (⟨angularPerm (d := d) sigma.symm x.1,
        (angularPerm_mem_unitSphere_iff (d := d) sigma.symm x.1).2 x.2⟩ :
          angularUnitSphereSet d))
    exact ((measurable_angularPerm (d := d) sigma.symm).comp measurable_subtype_coe).subtype_mk

@[simp] theorem angularUnitSpherePermEquiv_apply
    (sigma : Equiv.Perm (Fin d)) (o : angularUnitSphereSet d) :
    (angularUnitSpherePermEquiv (d := d) sigma o : Prim.Vec d) =
      angularPerm (d := d) sigma o.1 := rfl

end EllipticalCore

end Prim.Elliptical
