import Prim.LinearAlgebra.PrincipalBasis.Sets
import Prim.LinearAlgebra.Majorization.Canonical.PartialSums.Endpoints
import Prim.LinearAlgebra.Majorization.Canonical.PartialSums.Recurrence
import Prim.LinearAlgebra.Majorization.Canonical.PartialSums.Monotonicity
import Prim.LinearAlgebra.Majorization.Canonical.PartialSums.Totals

namespace Prim.LinearAlgebra

open scoped BigOperators

namespace PrincipalBasisData

variable {d : Nat} (B : PrincipalBasisData d)

/-- For a one-coordinate selection, the last ordered eigenvalue is a lower bound. -/
theorem eigenvalue_last_le_selectedEigenSum_of_card_one {n : Nat}
    (B : PrincipalBasisData (n + 1)) {I : Finset (Prim.Idx (n + 1))}
    (hI : I.card = 1) :
    B.eigenvalue (Fin.last n) ≤ B.selectedEigenSum I := by
  unfold PrincipalBasisData.selectedEigenSum
  simpa [trailingPartialSum_one] using
    trailingPartialSum_one_le_sum_of_card_one B.eigenvalue B.lambda_antitone hI

/-- For a one-coordinate selection, the first ordered eigenvalue is an upper bound. -/
theorem selectedEigenSum_le_eigenvalue_zero_of_card_one {n : Nat}
    (B : PrincipalBasisData (n + 1)) {I : Finset (Prim.Idx (n + 1))}
    (hI : I.card = 1) :
    B.selectedEigenSum I ≤ B.eigenvalue 0 := by
  unfold PrincipalBasisData.selectedEigenSum
  simpa [leadingPartialSum_one] using
    sum_le_leadingPartialSum_one_of_card_one B.eigenvalue B.lambda_antitone hI

/-- One-coordinate selected eigenvalue sums sit between the extreme ordered eigenvalues. -/
theorem selectedEigenSum_between_extreme_eigenvalues_of_card_one {n : Nat}
    (B : PrincipalBasisData (n + 1)) {I : Finset (Prim.Idx (n + 1))}
    (hI : I.card = 1) :
    B.eigenvalue (Fin.last n) ≤ B.selectedEigenSum I ∧
      B.selectedEigenSum I ≤ B.eigenvalue 0 := by
  exact ⟨B.eigenvalue_last_le_selectedEigenSum_of_card_one hI,
    B.selectedEigenSum_le_eigenvalue_zero_of_card_one hI⟩

theorem selectedEigenProd_singleton (i : Prim.Idx d) :
    B.selectedEigenProd ({i} : Finset (Prim.Idx d)) = B.eigenvalue i := by
  simp [PrincipalBasisData.selectedEigenProd]

theorem selectedEigenSqrtProd_singleton (i : Prim.Idx d) :
    B.selectedEigenSqrtProd ({i} : Finset (Prim.Idx d)) = Real.sqrt (B.eigenvalue i) := by
  simp [PrincipalBasisData.selectedEigenSqrtProd]

theorem selectedEigenSqSum_singleton (i : Prim.Idx d) :
    B.selectedEigenSqSum ({i} : Finset (Prim.Idx d)) = (B.eigenvalue i) ^ (2 : Nat) := by
  simp [PrincipalBasisData.selectedEigenSqSum]

/-- Selected eigenvalue sum on the principal leading set as a partial sum. -/
theorem selectedEigenSum_leadingSet_eq_leadingPartialSum (k : Nat) :
    B.selectedEigenSum (B.leadingSet k) = leadingPartialSum d B.eigenvalue k := by
  rw [B.leadingSet_eq_leadingIndexSet]
  rfl

/-- Selected eigenvalue sum on the principal trailing set as a partial sum. -/
theorem selectedEigenSum_trailingSet_eq_trailingPartialSum (k : Nat) :
    B.selectedEigenSum (B.trailingSet k) = trailingPartialSum d B.eigenvalue k := by
  rw [B.trailingSet_eq_trailingIndexSet]
  rfl

/-- The principal leading-set sum is total minus the complementary trailing partial sum. -/
theorem selectedEigenSum_leadingSet_eq_total_sub_trailingPartialSum
    {k : Nat} (hk : k ≤ d) :
    B.selectedEigenSum (B.leadingSet k) =
      Finset.sum Finset.univ B.eigenvalue - trailingPartialSum d B.eigenvalue (d - k) := by
  rw [B.leadingSet_eq_leadingIndexSet]
  exact eq_sub_of_add_eq
    (leadingPartialSum_add_trailingPartialSum_sub_eq_total d B.eigenvalue hk)

/-- The principal trailing-set sum is total minus the complementary leading partial sum. -/
theorem selectedEigenSum_trailingSet_eq_total_sub_leadingPartialSum
    {k : Nat} (hk : k ≤ d) :
    B.selectedEigenSum (B.trailingSet k) =
      Finset.sum Finset.univ B.eigenvalue - leadingPartialSum d B.eigenvalue (d - k) := by
  rw [B.trailingSet_eq_trailingIndexSet]
  exact eq_sub_of_add_eq
    (trailingPartialSum_add_leadingPartialSum_sub_eq_total d B.eigenvalue hk)

theorem selectedEigenSum_leadingSet_succ {k : Nat} (hk : k < d) :
    B.selectedEigenSum (B.leadingSet (k + 1)) =
      B.selectedEigenSum (B.leadingSet k) + B.eigenvalue (⟨k, hk⟩ : Prim.Idx d) := by
  rw [B.selectedEigenSum_leadingSet_eq_leadingPartialSum,
    B.selectedEigenSum_leadingSet_eq_leadingPartialSum]
  exact leadingPartialSum_succ B.eigenvalue hk

theorem selectedEigenSum_trailingSet_succ {k : Nat} (hk : k < d) :
    B.selectedEigenSum (B.trailingSet (k + 1)) =
      B.selectedEigenSum (B.trailingSet k) + B.eigenvalue (⟨d - (k + 1), by omega⟩ : Prim.Idx d) := by
  rw [B.selectedEigenSum_trailingSet_eq_trailingPartialSum,
    B.selectedEigenSum_trailingSet_eq_trailingPartialSum]
  exact trailingPartialSum_succ B.eigenvalue hk

theorem selectedEigenSum_leadingSet_succ_sub {k : Nat} (hk : k < d) :
    B.selectedEigenSum (B.leadingSet (k + 1)) - B.selectedEigenSum (B.leadingSet k) =
      B.eigenvalue (⟨k, hk⟩ : Prim.Idx d) := by
  rw [B.selectedEigenSum_leadingSet_eq_leadingPartialSum,
    B.selectedEigenSum_leadingSet_eq_leadingPartialSum]
  exact leadingPartialSum_succ_sub B.eigenvalue hk

theorem selectedEigenSum_trailingSet_succ_sub {k : Nat} (hk : k < d) :
    B.selectedEigenSum (B.trailingSet (k + 1)) - B.selectedEigenSum (B.trailingSet k) =
      B.eigenvalue (⟨d - (k + 1), by omega⟩ : Prim.Idx d) := by
  rw [B.selectedEigenSum_trailingSet_eq_trailingPartialSum,
    B.selectedEigenSum_trailingSet_eq_trailingPartialSum]
  exact trailingPartialSum_succ_sub B.eigenvalue hk

theorem selectedEigenSum_leadingSet_succ_sub_nonneg {k : Nat} (hk : k < d) :
    0 ≤ B.selectedEigenSum (B.leadingSet (k + 1)) - B.selectedEigenSum (B.leadingSet k) := by
  rw [B.selectedEigenSum_leadingSet_succ_sub hk]
  exact B.lambda_nonneg _

theorem selectedEigenSum_trailingSet_succ_sub_nonneg {k : Nat} (hk : k < d) :
    0 ≤ B.selectedEigenSum (B.trailingSet (k + 1)) - B.selectedEigenSum (B.trailingSet k) := by
  rw [B.selectedEigenSum_trailingSet_succ_sub hk]
  exact B.lambda_nonneg _

theorem selectedEigenSum_leadingSet_le_succ {k : Nat} (hk : k < d) :
    B.selectedEigenSum (B.leadingSet k) ≤ B.selectedEigenSum (B.leadingSet (k + 1)) := by
  rw [B.selectedEigenSum_leadingSet_succ hk]
  exact le_add_of_nonneg_right (B.lambda_nonneg _)

theorem selectedEigenSum_trailingSet_le_succ {k : Nat} (hk : k < d) :
    B.selectedEigenSum (B.trailingSet k) ≤ B.selectedEigenSum (B.trailingSet (k + 1)) := by
  rw [B.selectedEigenSum_trailingSet_succ hk]
  exact le_add_of_nonneg_right (B.lambda_nonneg _)

theorem selectedEigenSum_leadingSet_mono {k l : Nat} (hkl : k ≤ l) :
    B.selectedEigenSum (B.leadingSet k) ≤ B.selectedEigenSum (B.leadingSet l) := by
  rw [B.selectedEigenSum_leadingSet_eq_leadingPartialSum,
    B.selectedEigenSum_leadingSet_eq_leadingPartialSum]
  exact leadingPartialSum_mono_of_nonneg B.eigenvalue hkl B.lambda_nonneg

theorem selectedEigenSum_trailingSet_mono {k l : Nat} (hkl : k ≤ l) :
    B.selectedEigenSum (B.trailingSet k) ≤ B.selectedEigenSum (B.trailingSet l) := by
  rw [B.selectedEigenSum_trailingSet_eq_trailingPartialSum,
    B.selectedEigenSum_trailingSet_eq_trailingPartialSum]
  exact trailingPartialSum_mono_of_nonneg B.eigenvalue hkl B.lambda_nonneg

theorem selectedEigenSum_leadingSet_succ_sub_anti_mono {k : Nat} (hk : k + 1 < d) :
    B.selectedEigenSum (B.leadingSet (k + 2)) - B.selectedEigenSum (B.leadingSet (k + 1)) ≤
      B.selectedEigenSum (B.leadingSet (k + 1)) - B.selectedEigenSum (B.leadingSet k) := by
  simpa [B.selectedEigenSum_leadingSet_eq_leadingPartialSum] using
    leadingPartialSum_succ_sub_anti_mono B.eigenvalue B.lambda_antitone hk

theorem selectedEigenSum_trailingSet_succ_sub_mono {k : Nat} (hk : k + 1 < d) :
    B.selectedEigenSum (B.trailingSet (k + 1)) - B.selectedEigenSum (B.trailingSet k) ≤
      B.selectedEigenSum (B.trailingSet (k + 2)) - B.selectedEigenSum (B.trailingSet (k + 1)) := by
  simpa [B.selectedEigenSum_trailingSet_eq_trailingPartialSum] using
    trailingPartialSum_succ_sub_mono_of_antitone B.eigenvalue B.lambda_antitone hk

theorem selectedEigenSqrtProd_leadingSet_succ {k : Nat} (hk : k < d) :
    B.selectedEigenSqrtProd (B.leadingSet (k + 1)) =
      B.selectedEigenSqrtProd (B.leadingSet k) * Real.sqrt (B.eigenvalue (⟨k, hk⟩ : Prim.Idx d)) := by
  rw [B.leadingSet_succ hk, PrincipalBasisData.selectedEigenSqrtProd]
  have hnot : (⟨k, hk⟩ : Prim.Idx d) ∉ B.leadingSet k := by
    simp [mem_leadingSet]
  rw [Finset.prod_insert hnot, PrincipalBasisData.selectedEigenSqrtProd, mul_comm]

theorem selectedEigenSqrtProd_trailingSet_succ {k : Nat} (hk : k < d) :
    B.selectedEigenSqrtProd (B.trailingSet (k + 1)) =
      B.selectedEigenSqrtProd (B.trailingSet k) *
        Real.sqrt (B.eigenvalue (⟨d - (k + 1), by omega⟩ : Prim.Idx d)) := by
  rw [B.trailingSet_succ hk, PrincipalBasisData.selectedEigenSqrtProd]
  have hnot : (⟨d - (k + 1), by omega⟩ : Prim.Idx d) ∉ B.trailingSet k := by
    simp [mem_trailingSet]
    omega
  rw [Finset.prod_insert hnot, PrincipalBasisData.selectedEigenSqrtProd, mul_comm]

theorem selectedEigenSqrtProd_leadingSet_succ_sub {k : Nat} (hk : k < d) :
    B.selectedEigenSqrtProd (B.leadingSet (k + 1)) -
      B.selectedEigenSqrtProd (B.leadingSet k) =
        B.selectedEigenSqrtProd (B.leadingSet k) *
          (Real.sqrt (B.eigenvalue (⟨k, hk⟩ : Prim.Idx d)) - 1) := by
  rw [B.selectedEigenSqrtProd_leadingSet_succ hk]
  ring

theorem selectedEigenSqrtProd_trailingSet_succ_sub {k : Nat} (hk : k < d) :
    B.selectedEigenSqrtProd (B.trailingSet (k + 1)) -
      B.selectedEigenSqrtProd (B.trailingSet k) =
        B.selectedEigenSqrtProd (B.trailingSet k) *
          (Real.sqrt (B.eigenvalue (⟨d - (k + 1), by omega⟩ : Prim.Idx d)) - 1) := by
  rw [B.selectedEigenSqrtProd_trailingSet_succ hk]
  ring

end PrincipalBasisData

end Prim.LinearAlgebra
