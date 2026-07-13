import Prim.Elliptical.Core.Quantile.AngularActions.Basic

/-!
Unit-sphere carrier for angular vectors.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

/-- The unit-sphere carrier for angular vectors. -/
def angularUnitSphereSet (d : Nat) : Set (Prim.Vec d) :=
  {o | ∑ j : Fin d, (o j) ^ 2 = (1 : Real)}

/-- Measurability of the angular unit-sphere carrier. -/
theorem measurableSet_angularUnitSphereSet :
    MeasurableSet (angularUnitSphereSet d) := by
  unfold angularUnitSphereSet
  exact measurableSet_eq_fun (by fun_prop) measurable_const

end EllipticalCore

end Prim.Elliptical
