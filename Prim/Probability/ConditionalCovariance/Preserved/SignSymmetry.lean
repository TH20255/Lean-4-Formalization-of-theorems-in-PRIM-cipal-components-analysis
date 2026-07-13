import Prim.Probability.ConditionalCovariance.Preserved.Core.Diagonal

open scoped BigOperators Matrix
open MeasureTheory

/-!
Sign-symmetry API for event-conditioned preserved covariance.
-/

namespace Prim.Probability

/--
A measure-preserving sign symmetry that preserves the conditioning event
forces the corresponding conditioned coordinate mean to vanish.
-/
theorem meanVec_eq_zero_of_measurePreserving_comp_eq_neg
    {Ω : Type*} [MeasurableSpace Ω] (d : Nat)
    (μ : Measure Ω) (s : Set Ω) (X : Ω → Prim.Vec d)
    (τ : MeasurableEquiv Ω Ω) (hτ : MeasurePreserving τ μ μ)
    (hs : Filter.EventuallyEq (ae μ) (Set.preimage τ s) s)
    (i : Prim.Idx d)
    (hodd :
      Filter.EventuallyEq (ae μ)
        (fun ω => X (τ ω) i) (fun ω => - X ω i)) :
    meanVec d (condOn μ s) X i = 0 := by
  unfold meanVec
  exact
    integral_eq_zero_of_measurePreserving_comp_eq_neg
      (condOn μ s) τ
      (measurePreserving_condOn_of_measurePreserving_of_preimage_ae_eq
        μ s τ hτ hs)
      (fun ω => X ω i)
      (ae_condOn_of_ae μ s hodd)

/--
If a measure-preserving symmetry preserves the conditioning event, flips one
coordinate, and fixes another, then the conditioned centered cross moment of
those coordinates is zero.
-/
theorem preservedCenteredProductMoment_eq_zero_of_measurePreserving_odd_even
    {Ω : Type*} [MeasurableSpace Ω] (d : Nat)
    (μ : Measure Ω) (s : Set Ω) (X : Ω → Prim.Vec d)
    (τ : MeasurableEquiv Ω Ω) (hτ : MeasurePreserving τ μ μ)
    (hs : Filter.EventuallyEq (ae μ) (Set.preimage τ s) s)
    (i j : Prim.Idx d)
    (hodd_i :
      Filter.EventuallyEq (ae μ)
        (fun ω => X (τ ω) i) (fun ω => - X ω i))
    (heven_j :
      Filter.EventuallyEq (ae μ)
        (fun ω => X (τ ω) j) (fun ω => X ω j)) :
    preservedCenteredProductMoment d μ s X i j = 0 := by
  have hτcond :
      MeasurePreserving τ (condOn μ s) (condOn μ s) :=
    measurePreserving_condOn_of_measurePreserving_of_preimage_ae_eq
      μ s τ hτ hs
  have hmean_i : meanVec d (condOn μ s) X i = 0 :=
    meanVec_eq_zero_of_measurePreserving_comp_eq_neg
      d μ s X τ hτ hs i hodd_i
  unfold preservedCenteredProductMoment centeredProductMoment
  refine
    integral_eq_zero_of_measurePreserving_comp_eq_neg
      (condOn μ s) τ hτcond
      (fun ω =>
        (X ω i - meanVec d (condOn μ s) X i) *
          (X ω j - meanVec d (condOn μ s) X j)) ?_
  filter_upwards [ae_condOn_of_ae μ s hodd_i, ae_condOn_of_ae μ s heven_j]
    with ω hodd heven
  rw [hodd, heven, hmean_i]
  ring

/-- Covariance-entry form of sign-symmetry cross-moment cancellation. -/
theorem preservedCov_eq_zero_of_measurePreserving_odd_even
    {Ω : Type*} [MeasurableSpace Ω] (d : Nat)
    (μ : Measure Ω) (s : Set Ω) (X : Ω → Prim.Vec d)
    (τ : MeasurableEquiv Ω Ω) (hτ : MeasurePreserving τ μ μ)
    (hs : Filter.EventuallyEq (ae μ) (Set.preimage τ s) s)
    (i j : Prim.Idx d)
    (hodd_i :
      Filter.EventuallyEq (ae μ)
        (fun ω => X (τ ω) i) (fun ω => - X ω i))
    (heven_j :
      Filter.EventuallyEq (ae μ)
        (fun ω => X (τ ω) j) (fun ω => X ω j)) :
    preservedCov d μ s X i j = 0 := by
  rw [preservedCov_apply]
  exact
    preservedCenteredProductMoment_eq_zero_of_measurePreserving_odd_even
      d μ s X τ hτ hs i j hodd_i heven_j

/--
Build a full diagonal-covariance witness when each upper off-diagonal entry is
killed by an event-preserving sign symmetry.
-/
def diagonalPreservedCovarianceOfDiagAndUpperSignSymmetry {Ω : Type*}
    [MeasurableSpace Ω] (d : Nat) (μ : Measure Ω) (s : Set Ω)
    (X : Ω → Prim.Vec d) (diagVal : Prim.Idx d → ℝ)
    (hdiag : ∀ i, preservedCov d μ s X i i = diagVal i)
    (hupper :
      ∀ {i j : Prim.Idx d}, i < j →
        ∃ τ : MeasurableEquiv Ω Ω,
          MeasurePreserving τ μ μ ∧
            Filter.EventuallyEq (ae μ) (Set.preimage τ s) s ∧
            Filter.EventuallyEq (ae μ)
              (fun ω => X (τ ω) i) (fun ω => - X ω i) ∧
            Filter.EventuallyEq (ae μ)
              (fun ω => X (τ ω) j) (fun ω => X ω j)) :
    DiagonalPreservedCovariance d μ s X :=
  diagonalPreservedCovarianceOfDiagAndUpperOffDiag d μ s X diagVal hdiag
    (fun {i j} hij => by
      rcases hupper hij with ⟨τ, hτ, hs, hodd_i, heven_j⟩
      exact
        preservedCov_eq_zero_of_measurePreserving_odd_even
          d μ s X τ hτ hs i j hodd_i heven_j)

end Prim.Probability
