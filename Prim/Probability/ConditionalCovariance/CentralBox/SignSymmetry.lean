import Prim.Probability.ConditionalCovariance.CentralBox.UpperConstructors
import Prim.Probability.ConditionalCovariance.Preserved.SignSymmetry

open scoped BigOperators Matrix
open MeasureTheory

/-!
Sign-symmetry constructors for central-box preserved covariance witnesses.
-/

namespace Prim.Probability

namespace CentralBoxData

variable {Ω : Type*} [MeasurableSpace Ω] {d : Nat} (B : CentralBoxData d)

/--
Central-box specialization of the generic sign-symmetry mean-zero lemma.
-/
theorem meanVec_eq_zero_of_measurePreserving_comp_eq_neg
    (μ : Measure Ω) (X : Ω → Prim.Vec d) (I : Finset (Fin d))
    (τ : MeasurableEquiv Ω Ω) (hτ : MeasurePreserving τ μ μ)
    (hevent :
      Filter.EventuallyEq (ae μ)
        (Set.preimage τ (B.event X I)) (B.event X I))
    (i : Prim.Idx d)
    (hodd :
      Filter.EventuallyEq (ae μ)
        (fun ω => X (τ ω) i) (fun ω => - X ω i)) :
    meanVec d (condOn μ (B.event X I)) X i = 0 :=
  Prim.Probability.meanVec_eq_zero_of_measurePreserving_comp_eq_neg
    d μ (B.event X I) X τ hτ hevent i hodd

/--
Central-box sign-symmetry mean-zero lemma where event preservation is derived
from selected-coordinate absolute-value preservation.
-/
theorem meanVec_eq_zero_of_measurePreserving_abs_comp_eq_neg
    (μ : Measure Ω) (X : Ω → Prim.Vec d) (I : Finset (Fin d))
    (τ : MeasurableEquiv Ω Ω) (hτ : MeasurePreserving τ μ μ)
    (habs :
      ∀ᵐ ω ∂ μ, ∀ k, k ∈ I → |X (τ ω) k| = |X ω k|)
    (i : Prim.Idx d)
    (hodd :
      Filter.EventuallyEq (ae μ)
        (fun ω => X (τ ω) i) (fun ω => - X ω i)) :
    meanVec d (condOn μ (B.event X I)) X i = 0 :=
  B.meanVec_eq_zero_of_measurePreserving_comp_eq_neg
    μ X I τ hτ
    (B.event_preimage_ae_eq_of_abs_ae μ X I τ habs)
    i hodd

/--
Central-box specialization of the generic sign-symmetry cross-moment
cancellation lemma.
-/
theorem preservedCenteredProductMoment_eq_zero_of_measurePreserving_odd_even
    (μ : Measure Ω) (X : Ω → Prim.Vec d) (I : Finset (Fin d))
    (τ : MeasurableEquiv Ω Ω) (hτ : MeasurePreserving τ μ μ)
    (hevent :
      Filter.EventuallyEq (ae μ)
        (Set.preimage τ (B.event X I)) (B.event X I))
    (i j : Prim.Idx d)
    (hodd_i :
      Filter.EventuallyEq (ae μ)
        (fun ω => X (τ ω) i) (fun ω => - X ω i))
    (heven_j :
      Filter.EventuallyEq (ae μ)
        (fun ω => X (τ ω) j) (fun ω => X ω j)) :
    B.preservedCenteredProductMoment μ X I i j = 0 :=
  Prim.Probability.preservedCenteredProductMoment_eq_zero_of_measurePreserving_odd_even
    d μ (B.event X I) X τ hτ hevent i j hodd_i heven_j

/--
Central-box sign-symmetry cancellation where event preservation is derived
from selected-coordinate absolute-value preservation.
-/
theorem preservedCenteredProductMoment_eq_zero_of_measurePreserving_abs_odd_even
    (μ : Measure Ω) (X : Ω → Prim.Vec d) (I : Finset (Fin d))
    (τ : MeasurableEquiv Ω Ω) (hτ : MeasurePreserving τ μ μ)
    (habs :
      ∀ᵐ ω ∂ μ, ∀ k, k ∈ I → |X (τ ω) k| = |X ω k|)
    (i j : Prim.Idx d)
    (hodd_i :
      Filter.EventuallyEq (ae μ)
        (fun ω => X (τ ω) i) (fun ω => - X ω i))
    (heven_j :
      Filter.EventuallyEq (ae μ)
        (fun ω => X (τ ω) j) (fun ω => X ω j)) :
    B.preservedCenteredProductMoment μ X I i j = 0 :=
  B.preservedCenteredProductMoment_eq_zero_of_measurePreserving_odd_even
    μ X I τ hτ
    (B.event_preimage_ae_eq_of_abs_ae μ X I τ habs)
    i j hodd_i heven_j

/-- Central-box covariance-entry form of sign-symmetry cancellation. -/
theorem preservedCov_eq_zero_of_measurePreserving_odd_even
    (μ : Measure Ω) (X : Ω → Prim.Vec d) (I : Finset (Fin d))
    (τ : MeasurableEquiv Ω Ω) (hτ : MeasurePreserving τ μ μ)
    (hevent :
      Filter.EventuallyEq (ae μ)
        (Set.preimage τ (B.event X I)) (B.event X I))
    (i j : Prim.Idx d)
    (hodd_i :
      Filter.EventuallyEq (ae μ)
        (fun ω => X (τ ω) i) (fun ω => - X ω i))
    (heven_j :
      Filter.EventuallyEq (ae μ)
        (fun ω => X (τ ω) j) (fun ω => X ω j)) :
    B.preservedCov μ X I i j = 0 :=
  Prim.Probability.preservedCov_eq_zero_of_measurePreserving_odd_even
    d μ (B.event X I) X τ hτ hevent i j hodd_i heven_j

/--
Central-box covariance-entry sign-symmetry cancellation with event preservation
derived from selected-coordinate absolute-value preservation.
-/
theorem preservedCov_eq_zero_of_measurePreserving_abs_odd_even
    (μ : Measure Ω) (X : Ω → Prim.Vec d) (I : Finset (Fin d))
    (τ : MeasurableEquiv Ω Ω) (hτ : MeasurePreserving τ μ μ)
    (habs :
      ∀ᵐ ω ∂ μ, ∀ k, k ∈ I → |X (τ ω) k| = |X ω k|)
    (i j : Prim.Idx d)
    (hodd_i :
      Filter.EventuallyEq (ae μ)
        (fun ω => X (τ ω) i) (fun ω => - X ω i))
    (heven_j :
      Filter.EventuallyEq (ae μ)
        (fun ω => X (τ ω) j) (fun ω => X ω j)) :
    B.preservedCov μ X I i j = 0 :=
  B.preservedCov_eq_zero_of_measurePreserving_odd_even
    μ X I τ hτ
    (B.event_preimage_ae_eq_of_abs_ae μ X I τ habs)
    i j hodd_i heven_j


/--
Build a central-box diagonal-covariance witness when each upper off-diagonal
entry is killed by an event-preserving sign symmetry.
-/
def diagonalPreservedCovarianceOfDiagAndUpperSignSymmetry
    (μ : Measure Ω) (X : Ω → Prim.Vec d) (I : Finset (Fin d))
    (diagVal : Prim.Idx d → ℝ)
    (hdiag : ∀ i, B.preservedCov μ X I i i = diagVal i)
    (hupper :
      ∀ {i j : Prim.Idx d}, i < j →
        ∃ τ : MeasurableEquiv Ω Ω,
          MeasurePreserving τ μ μ ∧
            Filter.EventuallyEq (ae μ)
              (Set.preimage τ (B.event X I)) (B.event X I) ∧
            Filter.EventuallyEq (ae μ)
              (fun ω => X (τ ω) i) (fun ω => - X ω i) ∧
            Filter.EventuallyEq (ae μ)
              (fun ω => X (τ ω) j) (fun ω => X ω j)) :
    B.DiagonalPreservedCovariance μ X I :=
  B.diagonalPreservedCovarianceOfDiagAndUpperOffDiag μ X I diagVal hdiag
    (fun {i j} hij => by
      rcases hupper hij with ⟨τ, hτ, hevent, hodd_i, heven_j⟩
      exact
        B.preservedCov_eq_zero_of_measurePreserving_odd_even
          μ X I τ hτ hevent i j hodd_i heven_j)

/--
Build a central-box diagonal-covariance witness when upper off-diagonal
entries are killed by sign symmetries whose event preservation follows from
selected-coordinate absolute-value preservation.
-/
def diagonalPreservedCovarianceOfDiagAndUpperAbsSignSymmetry
    (μ : Measure Ω) (X : Ω → Prim.Vec d) (I : Finset (Fin d))
    (diagVal : Prim.Idx d → ℝ)
    (hdiag : ∀ i, B.preservedCov μ X I i i = diagVal i)
    (hupper :
      ∀ {i j : Prim.Idx d}, i < j →
        ∃ τ : MeasurableEquiv Ω Ω,
          MeasurePreserving τ μ μ ∧
            (∀ᵐ ω ∂ μ, ∀ k, k ∈ I → |X (τ ω) k| = |X ω k|) ∧
            Filter.EventuallyEq (ae μ)
              (fun ω => X (τ ω) i) (fun ω => - X ω i) ∧
            Filter.EventuallyEq (ae μ)
              (fun ω => X (τ ω) j) (fun ω => X ω j)) :
    B.DiagonalPreservedCovariance μ X I :=
  B.diagonalPreservedCovarianceOfDiagAndUpperOffDiag μ X I diagVal hdiag
    (fun {i j} hij => by
      rcases hupper hij with ⟨τ, hτ, habs, hodd_i, heven_j⟩
      exact
        B.preservedCov_eq_zero_of_measurePreserving_abs_odd_even
          μ X I τ hτ habs i j hodd_i heven_j)

end CentralBoxData

end Prim.Probability
