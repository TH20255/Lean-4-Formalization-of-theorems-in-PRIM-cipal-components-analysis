import Prim.LinearAlgebra.Majorization.Canonical.PartialSums.Basic
import Prim.LinearAlgebra.Majorization.Canonical.Sets.Recurrence

namespace Prim.LinearAlgebra

open scoped BigOperators

theorem leadingPartialSum_zero (d : Nat) (w : Prim.Idx d → ℝ) :
    leadingPartialSum d w 0 = 0 := by
  simp [leadingPartialSum, leadingIndexSet_zero]

theorem trailingPartialSum_zero (d : Nat) (w : Prim.Idx d → ℝ) :
    trailingPartialSum d w 0 = 0 := by
  simp [trailingPartialSum, trailingIndexSet_zero]

theorem leadingPartialSum_all (d : Nat) (w : Prim.Idx d → ℝ) :
    leadingPartialSum d w d = Finset.sum Finset.univ w := by
  simp [leadingPartialSum, leadingIndexSet_all]

theorem trailingPartialSum_all (d : Nat) (w : Prim.Idx d → ℝ) :
    trailingPartialSum d w d = Finset.sum Finset.univ w := by
  simp [trailingPartialSum, trailingIndexSet_all]

theorem leadingPartialSum_one {n : Nat} (w : Prim.Idx (n + 1) → ℝ) :
    leadingPartialSum (n + 1) w 1 = w 0 := by
  rw [leadingPartialSum, leadingIndexSet_one]
  simp

theorem trailingPartialSum_one {n : Nat} (w : Prim.Idx (n + 1) → ℝ) :
    trailingPartialSum (n + 1) w 1 = w (Fin.last n) := by
  rw [trailingPartialSum, trailingIndexSet_one]
  simp

/-- For an antitone value profile, the last coordinate is a lower bound for any singleton sum. -/
theorem trailingPartialSum_one_le_sum_of_card_one {n : Nat}
    (w : Prim.Idx (n + 1) → ℝ) (hanti : Antitone w)
    {I : Finset (Prim.Idx (n + 1))} (hI : I.card = 1) :
    trailingPartialSum (n + 1) w 1 ≤ Finset.sum I w := by
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hI
  rw [trailingPartialSum_one]
  simpa using hanti (Fin.le_last i)

/-- For an antitone value profile, the first coordinate is an upper bound for any singleton sum. -/
theorem sum_le_leadingPartialSum_one_of_card_one {n : Nat}
    (w : Prim.Idx (n + 1) → ℝ) (hanti : Antitone w)
    {I : Finset (Prim.Idx (n + 1))} (hI : I.card = 1) :
    Finset.sum I w ≤ leadingPartialSum (n + 1) w 1 := by
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hI
  rw [leadingPartialSum_one]
  simpa using hanti (Fin.zero_le i)

/-- Singleton sums sit between the trailing and leading one-coordinate partial sums. -/
theorem trailingPartialSum_one_le_sum_and_sum_le_leadingPartialSum_one
    {n : Nat} (w : Prim.Idx (n + 1) → ℝ) (hanti : Antitone w)
    {I : Finset (Prim.Idx (n + 1))} (hI : I.card = 1) :
    trailingPartialSum (n + 1) w 1 ≤ Finset.sum I w ∧
      Finset.sum I w ≤ leadingPartialSum (n + 1) w 1 := by
  exact ⟨trailingPartialSum_one_le_sum_of_card_one w hanti hI,
    sum_le_leadingPartialSum_one_of_card_one w hanti hI⟩

theorem leadingPartialSum_pred {n : Nat} (w : Prim.Idx (n + 1) → ℝ) :
    leadingPartialSum (n + 1) w n = Finset.sum (Finset.univ.erase (Fin.last n)) w := by
  rw [leadingPartialSum, leadingIndexSet_pred]

theorem trailingPartialSum_pred {n : Nat} (w : Prim.Idx (n + 1) → ℝ) :
    trailingPartialSum (n + 1) w n = Finset.sum (Finset.univ.erase (0 : Prim.Idx (n + 1))) w := by
  rw [trailingPartialSum, trailingIndexSet_pred]

theorem leadingPartialSum_pred_eq_total_sub_last {n : Nat} (w : Prim.Idx (n + 1) → ℝ) :
    leadingPartialSum (n + 1) w n =
      Finset.sum Finset.univ w - w (Fin.last n) := by
  rw [leadingPartialSum_pred]
  have hmem : Fin.last n ∈ (Finset.univ : Finset (Prim.Idx (n + 1))) := by
    simp
  have hsum :
      Finset.sum (Finset.univ.erase (Fin.last n)) w + w (Fin.last n) =
        Finset.sum Finset.univ w := by
    exact Finset.sum_erase_add (s := Finset.univ) (a := Fin.last n) (f := w) hmem
  exact eq_sub_of_add_eq hsum

theorem trailingPartialSum_pred_eq_total_sub_zero {n : Nat} (w : Prim.Idx (n + 1) → ℝ) :
    trailingPartialSum (n + 1) w n =
      Finset.sum Finset.univ w - w 0 := by
  rw [trailingPartialSum_pred]
  have hmem : (0 : Prim.Idx (n + 1)) ∈ (Finset.univ : Finset (Prim.Idx (n + 1))) := by
    simp
  have hsum :
      Finset.sum (Finset.univ.erase (0 : Prim.Idx (n + 1))) w + w 0 =
        Finset.sum Finset.univ w := by
    exact Finset.sum_erase_add (s := Finset.univ) (a := (0 : Prim.Idx (n + 1))) (f := w) hmem
  exact eq_sub_of_add_eq hsum

end Prim.LinearAlgebra
