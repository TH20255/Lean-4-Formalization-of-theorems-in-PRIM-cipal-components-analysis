import Prim.Probability.ConditionalCovariance.CentralBox.Core.Diagonal
import Prim.Probability.ConditionalCovariance.Preserved.Metrics

open scoped BigOperators Matrix
open MeasureTheory

/-!
Central-box specializations of preserved covariance and diagonal witness API.
-/

namespace Prim.Probability

namespace CentralBoxData

variable {Ω : Type*} [MeasurableSpace Ω] {d : Nat} (B : CentralBoxData d)
/-- Frobenius-square after conditioning on a central-box peeling event. -/
noncomputable def preservedFrobSq (μ : Measure Ω) (X : Ω → Prim.Vec d)
    (I : Finset (Fin d)) : ℝ :=
  Prim.Probability.preservedFrobSq d μ (B.event X I) X

/-- Determinant after conditioning on a central-box peeling event. -/
noncomputable def preservedDet (μ : Measure Ω) (X : Ω → Prim.Vec d)
    (I : Finset (Fin d)) : ℝ :=
  Prim.Probability.preservedDet d μ (B.event X I) X


@[simp] theorem preservedFrobSq_eq (μ : Measure Ω) (X : Ω → Prim.Vec d)
    (I : Finset (Fin d)) :
    B.preservedFrobSq μ X I = Prim.Probability.preservedFrobSq d μ (B.event X I) X := by
  rfl

/-- Preserved Frobenius-squares agree when the selected coordinate half-widths agree. -/
theorem preservedFrobSq_congr (C : CentralBoxData d) (μ : Measure Ω)
    (X : Ω → Prim.Vec d) {I : Finset (Fin d)}
    (h : ∀ i ∈ I, B.q i = C.q i) :
    B.preservedFrobSq μ X I = C.preservedFrobSq μ X I := by
  unfold CentralBoxData.preservedFrobSq
  rw [B.event_congr C X h]

/-- Preserved Frobenius-squares agree when all coordinate half-widths agree. -/
theorem preservedFrobSq_congr_all (C : CentralBoxData d) (μ : Measure Ω)
    (X : Ω → Prim.Vec d) (h : ∀ i, B.q i = C.q i) (I : Finset (Fin d)) :
    B.preservedFrobSq μ X I = C.preservedFrobSq μ X I :=
  B.preservedFrobSq_congr C μ X (I := I) (fun i _hi => h i)

@[simp] theorem preservedDet_eq (μ : Measure Ω) (X : Ω → Prim.Vec d)
    (I : Finset (Fin d)) :
    B.preservedDet μ X I = Prim.Probability.preservedDet d μ (B.event X I) X := by
  rfl

/-- Preserved determinants agree when the selected coordinate half-widths agree. -/
theorem preservedDet_congr (C : CentralBoxData d) (μ : Measure Ω)
    (X : Ω → Prim.Vec d) {I : Finset (Fin d)}
    (h : ∀ i ∈ I, B.q i = C.q i) :
    B.preservedDet μ X I = C.preservedDet μ X I := by
  unfold CentralBoxData.preservedDet
  rw [B.event_congr C X h]

/-- Preserved determinants agree when all coordinate half-widths agree. -/
theorem preservedDet_congr_all (C : CentralBoxData d) (μ : Measure Ω)
    (X : Ω → Prim.Vec d) (h : ∀ i, B.q i = C.q i) (I : Finset (Fin d)) :
    B.preservedDet μ X I = C.preservedDet μ X I :=
  B.preservedDet_congr C μ X (I := I) (fun i _hi => h i)


namespace DiagonalPreservedCovariance

variable {μ : Measure Ω} {X : Ω → Prim.Vec d} {I : Finset (Fin d)}
variable (hD : B.DiagonalPreservedCovariance μ X I)


/-- Determinant formula for diagonal preserved covariance matrices on box events. -/
theorem preservedDet_eq_prod_diagVal :
    B.preservedDet μ X I = ∏ i, hD.diagVal i := by
  simpa [CentralBoxData.preservedDet] using
    (DiagonalPreservedCovariance.toGeneric (B := B) hD).preservedDet_eq_prod_diagVal

/-- Frobenius-square formula for diagonal preserved covariance matrices on box events. -/
theorem preservedFrobSq_eq_sum_sq_diagVal :
    B.preservedFrobSq μ X I = ∑ i, (hD.diagVal i) ^ (2 : Nat) := by
  simpa [CentralBoxData.preservedFrobSq] using
    (DiagonalPreservedCovariance.toGeneric (B := B) hD).preservedFrobSq_eq_sum_sq_diagVal


end DiagonalPreservedCovariance

end CentralBoxData

end Prim.Probability
