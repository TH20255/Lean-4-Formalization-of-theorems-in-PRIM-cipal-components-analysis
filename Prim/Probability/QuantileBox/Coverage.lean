import Prim.Probability.QuantileBox.Event
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
Finite-union coverage bounds for coordinate boxes.

No coordinate independence is required: a common upper bound on each strict
one-sided tail controls the complement of every finite-coordinate interval box.
-/

namespace Prim.Probability

open MeasureTheory
open scoped BigOperators

/-- Strict violation below a coordinate's lower cutoff. -/
def strictLowerTailEvent {Omega : Type*} [MeasurableSpace Omega]
    {d : Nat} (X : Omega -> Prim.Vec d) (lower : Fin d -> Real)
    (i : Fin d) : Set Omega :=
  {omega | X omega i < lower i}

/-- Strict violation above a coordinate's upper cutoff. -/
def strictUpperTailEvent {Omega : Type*} [MeasurableSpace Omega]
    {d : Nat} (X : Omega -> Prim.Vec d) (upper : Fin d -> Real)
    (i : Fin d) : Set Omega :=
  {omega | upper i < X omega i}

/-- Union of all one-sided violations on the selected coordinates. -/
def intervalViolationEvent {Omega : Type*} [MeasurableSpace Omega]
    (d : Nat) (X : Omega -> Prim.Vec d) (lower upper : Fin d -> Real)
    (I : Finset (Fin d)) : Set Omega :=
  ⋃ i ∈ I, strictLowerTailEvent X lower i ∪ strictUpperTailEvent X upper i

/-- The finite-coordinate interval event fails exactly when one selected tail is violated. -/
theorem intervalPeelEvent_compl_eq_intervalViolationEvent
    {Omega : Type*} [MeasurableSpace Omega]
    (d : Nat) (X : Omega -> Prim.Vec d) (lower upper : Fin d -> Real)
    (I : Finset (Fin d)) :
    (intervalPeelEvent d X lower upper I)ᶜ =
      intervalViolationEvent d X lower upper I := by
  classical
  ext omega
  simp only [intervalPeelEvent, intervalViolationEvent, strictLowerTailEvent,
    strictUpperTailEvent, Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_iUnion,
    Set.mem_union, not_forall, not_and, not_le]
  constructor
  · rintro ⟨i, hi, hviolation⟩
    refine ⟨i, hi, ?_⟩
    by_cases hlower : lower i <= X omega i
    · exact Or.inr (hviolation hlower)
    · exact Or.inl (lt_of_not_ge hlower)
  · rintro ⟨i, hi, hviolation⟩
    refine ⟨i, hi, ?_⟩
    intro hlower
    rcases hviolation with hlowerViolation | hupperViolation
    · exact False.elim ((not_lt_of_ge hlower) hlowerViolation)
    · exact hupperViolation

/--
Finite union bound for a central interval box.

If every strict lower and upper marginal tail has mass at most `alpha`, then
the selected-coordinate box has probability at least
`1 - |I| * (2 * alpha)`.
-/
theorem intervalPeelEvent_measure_lowerBound
    {Omega : Type*} [MeasurableSpace Omega] {mu : Measure Omega}
    [IsProbabilityMeasure mu] {d : Nat} (X : Omega -> Prim.Vec d)
    (alpha : ENNReal) (lower upper : Fin d -> Real)
    (hlower : forall i, mu (strictLowerTailEvent X lower i) <= alpha)
    (hupper : forall i, mu (strictUpperTailEvent X upper i) <= alpha)
    (I : Finset (Fin d)) :
    1 - (I.card : ENNReal) * (2 * alpha) <=
      mu (intervalPeelEvent d X lower upper I) := by
  have hviolation :
      mu (intervalViolationEvent d X lower upper I) <=
        (I.card : ENNReal) * (2 * alpha) := by
    calc
      mu (intervalViolationEvent d X lower upper I) <=
          ∑ i ∈ I,
            mu (strictLowerTailEvent X lower i ∪ strictUpperTailEvent X upper i) := by
        exact measure_biUnion_finset_le I fun i =>
          strictLowerTailEvent X lower i ∪ strictUpperTailEvent X upper i
      _ <= ∑ i ∈ I, (alpha + alpha) := by
        gcongr with i hi
        exact (measure_union_le _ _).trans (add_le_add (hlower i) (hupper i))
      _ = (I.card : ENNReal) * (2 * alpha) := by
        simp
        ring
  have hcompl :
      mu (intervalPeelEvent d X lower upper I)ᶜ <=
        (I.card : ENNReal) * (2 * alpha) := by
    rw [intervalPeelEvent_compl_eq_intervalViolationEvent]
    exact hviolation
  apply tsub_le_iff_right.mpr
  calc
    1 = mu Set.univ := measure_univ.symm
    _ <= mu (intervalPeelEvent d X lower upper I) +
          mu (intervalPeelEvent d X lower upper I)ᶜ :=
      measure_univ_le_add_compl _
    _ <= mu (intervalPeelEvent d X lower upper I) +
          (I.card : ENNReal) * (2 * alpha) := add_le_add le_rfl hcompl

end Prim.Probability
