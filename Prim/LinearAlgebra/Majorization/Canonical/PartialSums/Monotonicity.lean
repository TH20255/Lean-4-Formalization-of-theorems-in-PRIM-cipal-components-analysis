import Prim.LinearAlgebra.Majorization.Canonical.PartialSums.Recurrence
import Mathlib.Tactic.Linarith

namespace Prim.LinearAlgebra

open scoped BigOperators

theorem leadingPartialSum_le_succ_of_nonneg {d k : Nat}
    (w : Prim.Idx d → ℝ) (hk : k < d) (hw : 0 ≤ w (⟨k, hk⟩ : Prim.Idx d)) :
    leadingPartialSum d w k ≤ leadingPartialSum d w (k + 1) := by
  rw [leadingPartialSum_succ w hk]
  linarith

theorem trailingPartialSum_le_succ_of_nonneg {d k : Nat}
    (w : Prim.Idx d → ℝ) (hk : k < d)
    (hw : 0 ≤ w (⟨d - (k + 1), by omega⟩ : Prim.Idx d)) :
    trailingPartialSum d w k ≤ trailingPartialSum d w (k + 1) := by
  rw [trailingPartialSum_succ w hk]
  linarith

theorem leadingPartialSum_succ_sub_nonneg {d k : Nat}
    (w : Prim.Idx d → ℝ) (hk : k < d) (hw : 0 ≤ w (⟨k, hk⟩ : Prim.Idx d)) :
    0 ≤ leadingPartialSum d w (k + 1) - leadingPartialSum d w k := by
  rw [leadingPartialSum_succ_sub w hk]
  exact hw

theorem trailingPartialSum_succ_sub_nonneg {d k : Nat}
    (w : Prim.Idx d → ℝ) (hk : k < d)
    (hw : 0 ≤ w (⟨d - (k + 1), by omega⟩ : Prim.Idx d)) :
    0 ≤ trailingPartialSum d w (k + 1) - trailingPartialSum d w k := by
  rw [trailingPartialSum_succ_sub w hk]
  exact hw

/-- For an antitone value profile, the leading partial-sum increments decrease. -/
theorem leadingPartialSum_succ_sub_anti_mono {d k : Nat}
    (w : Prim.Idx d → ℝ) (hanti : Antitone w) (hk : k + 1 < d) :
    leadingPartialSum d w (k + 2) - leadingPartialSum d w (k + 1) ≤
      leadingPartialSum d w (k + 1) - leadingPartialSum d w k := by
  have hk0 : k < d := lt_trans (Nat.lt_succ_self k) hk
  have hmono :
      w (⟨k + 1, hk⟩ : Prim.Idx d) ≤ w (⟨k, hk0⟩ : Prim.Idx d) := by
    exact hanti (by simp)
  rw [leadingPartialSum_succ_sub w hk, leadingPartialSum_succ_sub w hk0]
  exact hmono

/-- For an antitone value profile, the trailing partial-sum increments increase. -/
theorem trailingPartialSum_succ_sub_mono_of_antitone {d k : Nat}
    (w : Prim.Idx d → ℝ) (hanti : Antitone w) (hk : k + 1 < d) :
    trailingPartialSum d w (k + 1) - trailingPartialSum d w k ≤
      trailingPartialSum d w (k + 2) - trailingPartialSum d w (k + 1) := by
  have hmono :
      w (⟨d - (k + 1), by omega⟩ : Prim.Idx d) ≤
        w (⟨d - (k + 2), by omega⟩ : Prim.Idx d) := by
    exact hanti (by simp; omega)
  rw [trailingPartialSum_succ_sub w hk, trailingPartialSum_succ_sub w (by omega)]
  exact hmono

theorem leadingPartialSum_mono_of_nonneg {d k l : Nat}
    (w : Prim.Idx d → ℝ) (hkl : k ≤ l) (hnonneg : ∀ i, 0 ≤ w i) :
    leadingPartialSum d w k ≤ leadingPartialSum d w l := by
  rw [leadingPartialSum_eq_sum, leadingPartialSum_eq_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact leadingIndexSet_subset_leadingIndexSet hkl
  · intro i _hi _hnot
    exact hnonneg i

theorem trailingPartialSum_mono_of_nonneg {d k l : Nat}
    (w : Prim.Idx d → ℝ) (hkl : k ≤ l) (hnonneg : ∀ i, 0 ≤ w i) :
    trailingPartialSum d w k ≤ trailingPartialSum d w l := by
  rw [trailingPartialSum_eq_sum, trailingPartialSum_eq_sum]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact trailingIndexSet_subset_trailingIndexSet hkl
  · intro i _hi _hnot
    exact hnonneg i

end Prim.LinearAlgebra
