import Prim.Elliptical.Core.BoxOps.Basic
import Prim.Probability.ConditionalCovariance.CentralBox.Metrics

open scoped BigOperators
open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} (E : EllipticalCore d)

/-- Frobenius-square after peeling a set of principal coordinates. -/
noncomputable def preservedFrobSqOn (q : ℝ) (hq : 0 ≤ q) (I : Finset (Prim.Idx d)) : ℝ :=
  (E.principalBoxData q hq).preservedFrobSq E.μ E.Y I

/-- Determinant after peeling a set of principal coordinates. -/
noncomputable def preservedDetOn (q : ℝ) (hq : 0 ≤ q) (I : Finset (Prim.Idx d)) : ℝ :=
  (E.principalBoxData q hq).preservedDet E.μ E.Y I


@[simp] theorem preservedFrobSqOn_eq (q : ℝ) (hq : 0 ≤ q) (I : Finset (Prim.Idx d)) :
    E.preservedFrobSqOn q hq I = Prim.Probability.preservedFrobSq d E.μ (E.peelSetEvent q I) E.Y := by
  rw [EllipticalCore.preservedFrobSqOn, Prim.Probability.CentralBoxData.preservedFrobSq]
  rw [E.principalBoxData_event_eq_peelSetEvent q hq I]

@[simp] theorem preservedDetOn_eq (q : ℝ) (hq : 0 ≤ q) (I : Finset (Prim.Idx d)) :
    E.preservedDetOn q hq I = Prim.Probability.preservedDet d E.μ (E.peelSetEvent q I) E.Y := by
  rw [EllipticalCore.preservedDetOn, Prim.Probability.CentralBoxData.preservedDet]
  rw [E.principalBoxData_event_eq_peelSetEvent q hq I]

end EllipticalCore

end Prim.Elliptical
