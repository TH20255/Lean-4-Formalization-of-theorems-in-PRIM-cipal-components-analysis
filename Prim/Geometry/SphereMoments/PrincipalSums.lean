import Prim.Basic
import Prim.LinearAlgebra.PrincipalProfile
import Prim.LinearAlgebra.Majorization.Finite
import Prim.LinearAlgebra.Majorization.Canonical.PartialSums.Recurrence
import Prim.LinearAlgebra.Majorization.Canonical.PartialSums.Monotonicity
import Prim.LinearAlgebra.Majorization.Canonical.PartialSums.Totals

open scoped BigOperators

namespace Prim.Geometry

/-- Sum of selected eigenvalues with respect to a principal profile. -/
def principalEigenSum {d : Nat} (profile : Prim.LinearAlgebra.PrincipalProfile d)
    (I : Finset (Prim.Idx d)) : ℝ :=
  Finset.sum I (fun i => profile.eigenvalue i)

theorem principalEigenSum_eq_leadingPartialSum {d : Nat}
    (profile : Prim.LinearAlgebra.PrincipalProfile d) (k : Nat) :
    principalEigenSum profile (Prim.LinearAlgebra.leadingIndexSet d k) =
      Prim.LinearAlgebra.leadingPartialSum d profile.eigenvalue k := by
  rfl

theorem principalEigenSum_eq_trailingPartialSum {d : Nat}
    (profile : Prim.LinearAlgebra.PrincipalProfile d) (k : Nat) :
    principalEigenSum profile (Prim.LinearAlgebra.trailingIndexSet d k) =
      Prim.LinearAlgebra.trailingPartialSum d profile.eigenvalue k := by
  rfl

theorem principalEigenSum_eq_total_sub_trailingPartialSum {d : Nat}
    (profile : Prim.LinearAlgebra.PrincipalProfile d) {k : Nat} (hk : k ≤ d) :
    principalEigenSum profile (Prim.LinearAlgebra.leadingIndexSet d k) =
      Finset.sum Finset.univ profile.eigenvalue -
        Prim.LinearAlgebra.trailingPartialSum d profile.eigenvalue (d - k) := by
  exact eq_sub_of_add_eq
    (Prim.LinearAlgebra.leadingPartialSum_add_trailingPartialSum_sub_eq_total d profile.eigenvalue hk)

theorem principalEigenSum_eq_total_sub_leadingPartialSum {d : Nat}
    (profile : Prim.LinearAlgebra.PrincipalProfile d) {k : Nat} (hk : k ≤ d) :
    principalEigenSum profile (Prim.LinearAlgebra.trailingIndexSet d k) =
      Finset.sum Finset.univ profile.eigenvalue -
        Prim.LinearAlgebra.leadingPartialSum d profile.eigenvalue (d - k) := by
  exact eq_sub_of_add_eq
    (Prim.LinearAlgebra.trailingPartialSum_add_leadingPartialSum_sub_eq_total d profile.eigenvalue hk)

theorem principalEigenSum_leadingIndexSet_succ {d k : Nat}
    (profile : Prim.LinearAlgebra.PrincipalProfile d) (hk : k < d) :
    principalEigenSum profile (Prim.LinearAlgebra.leadingIndexSet d (k + 1)) =
      principalEigenSum profile (Prim.LinearAlgebra.leadingIndexSet d k) +
        profile.eigenvalue (⟨k, hk⟩ : Prim.Idx d) := by
  rw [principalEigenSum_eq_leadingPartialSum, principalEigenSum_eq_leadingPartialSum]
  exact Prim.LinearAlgebra.leadingPartialSum_succ profile.eigenvalue hk

theorem principalEigenSum_trailingIndexSet_succ {d k : Nat}
    (profile : Prim.LinearAlgebra.PrincipalProfile d) (hk : k < d) :
    principalEigenSum profile (Prim.LinearAlgebra.trailingIndexSet d (k + 1)) =
      principalEigenSum profile (Prim.LinearAlgebra.trailingIndexSet d k) +
        profile.eigenvalue (⟨d - (k + 1), by omega⟩ : Prim.Idx d) := by
  rw [principalEigenSum_eq_trailingPartialSum, principalEigenSum_eq_trailingPartialSum]
  exact Prim.LinearAlgebra.trailingPartialSum_succ profile.eigenvalue hk

theorem principalEigenSum_leadingIndexSet_succ_sub {d k : Nat}
    (profile : Prim.LinearAlgebra.PrincipalProfile d) (hk : k < d) :
    principalEigenSum profile (Prim.LinearAlgebra.leadingIndexSet d (k + 1)) -
      principalEigenSum profile (Prim.LinearAlgebra.leadingIndexSet d k) =
        profile.eigenvalue (⟨k, hk⟩ : Prim.Idx d) := by
  rw [principalEigenSum_eq_leadingPartialSum, principalEigenSum_eq_leadingPartialSum]
  exact Prim.LinearAlgebra.leadingPartialSum_succ_sub profile.eigenvalue hk

theorem principalEigenSum_trailingIndexSet_succ_sub {d k : Nat}
    (profile : Prim.LinearAlgebra.PrincipalProfile d) (hk : k < d) :
    principalEigenSum profile (Prim.LinearAlgebra.trailingIndexSet d (k + 1)) -
      principalEigenSum profile (Prim.LinearAlgebra.trailingIndexSet d k) =
        profile.eigenvalue (⟨d - (k + 1), by omega⟩ : Prim.Idx d) := by
  rw [principalEigenSum_eq_trailingPartialSum, principalEigenSum_eq_trailingPartialSum]
  exact Prim.LinearAlgebra.trailingPartialSum_succ_sub profile.eigenvalue hk

theorem principalEigenSum_leadingIndexSet_succ_sub_nonneg {d k : Nat}
    (profile : Prim.LinearAlgebra.PrincipalProfile d) (hk : k < d) :
    0 ≤ principalEigenSum profile (Prim.LinearAlgebra.leadingIndexSet d (k + 1)) -
      principalEigenSum profile (Prim.LinearAlgebra.leadingIndexSet d k) := by
  rw [principalEigenSum_leadingIndexSet_succ_sub profile hk]
  exact profile.lambda_nonneg _

theorem principalEigenSum_trailingIndexSet_succ_sub_nonneg {d k : Nat}
    (profile : Prim.LinearAlgebra.PrincipalProfile d) (hk : k < d) :
    0 ≤ principalEigenSum profile (Prim.LinearAlgebra.trailingIndexSet d (k + 1)) -
      principalEigenSum profile (Prim.LinearAlgebra.trailingIndexSet d k) := by
  rw [principalEigenSum_trailingIndexSet_succ_sub profile hk]
  exact profile.lambda_nonneg _

theorem principalEigenSum_leadingIndexSet_le_succ {d k : Nat}
    (profile : Prim.LinearAlgebra.PrincipalProfile d) (hk : k < d) :
    principalEigenSum profile (Prim.LinearAlgebra.leadingIndexSet d k) ≤
      principalEigenSum profile (Prim.LinearAlgebra.leadingIndexSet d (k + 1)) := by
  rw [principalEigenSum_leadingIndexSet_succ profile hk]
  exact le_add_of_nonneg_right (profile.lambda_nonneg _)

theorem principalEigenSum_trailingIndexSet_le_succ {d k : Nat}
    (profile : Prim.LinearAlgebra.PrincipalProfile d) (hk : k < d) :
    principalEigenSum profile (Prim.LinearAlgebra.trailingIndexSet d k) ≤
      principalEigenSum profile (Prim.LinearAlgebra.trailingIndexSet d (k + 1)) := by
  rw [principalEigenSum_trailingIndexSet_succ profile hk]
  exact le_add_of_nonneg_right (profile.lambda_nonneg _)

theorem principalEigenSum_leadingIndexSet_mono {d : Nat}
    (profile : Prim.LinearAlgebra.PrincipalProfile d) {k l : Nat} (hkl : k ≤ l) :
    principalEigenSum profile (Prim.LinearAlgebra.leadingIndexSet d k) ≤
      principalEigenSum profile (Prim.LinearAlgebra.leadingIndexSet d l) := by
  rw [principalEigenSum_eq_leadingPartialSum, principalEigenSum_eq_leadingPartialSum]
  exact Prim.LinearAlgebra.leadingPartialSum_mono_of_nonneg profile.eigenvalue hkl profile.lambda_nonneg

theorem principalEigenSum_trailingIndexSet_mono {d : Nat}
    (profile : Prim.LinearAlgebra.PrincipalProfile d) {k l : Nat} (hkl : k ≤ l) :
    principalEigenSum profile (Prim.LinearAlgebra.trailingIndexSet d k) ≤
      principalEigenSum profile (Prim.LinearAlgebra.trailingIndexSet d l) := by
  rw [principalEigenSum_eq_trailingPartialSum, principalEigenSum_eq_trailingPartialSum]
  exact Prim.LinearAlgebra.trailingPartialSum_mono_of_nonneg profile.eigenvalue hkl profile.lambda_nonneg

/-- Among all `k`-element coordinate sets, the canonical leading set maximizes
the principal eigenvalue sum. -/
theorem principalEigenSum_le_leadingIndexSet_of_card_eq {d k : Nat}
    (profile : Prim.LinearAlgebra.PrincipalProfile d)
    {I : Finset (Prim.Idx d)} (hI : I.card = k) :
    principalEigenSum profile I ≤
      principalEigenSum profile (Prim.LinearAlgebra.leadingIndexSet d k) := by
  rw [principalEigenSum_eq_leadingPartialSum]
  change Finset.sum I profile.eigenvalue ≤
    Prim.LinearAlgebra.leadingPartialSum d profile.eigenvalue k
  exact Prim.LinearAlgebra.sum_le_leadingPartialSum_of_card_eq
    profile.eigenvalue profile.lambda_antitone hI

/-- Among all `k`-element coordinate sets, the canonical trailing set minimizes
the principal eigenvalue sum. -/
theorem principalEigenSum_trailingIndexSet_le_of_card_eq {d k : Nat}
    (profile : Prim.LinearAlgebra.PrincipalProfile d)
    {I : Finset (Prim.Idx d)} (hI : I.card = k) :
    principalEigenSum profile (Prim.LinearAlgebra.trailingIndexSet d k) ≤
      principalEigenSum profile I := by
  rw [principalEigenSum_eq_trailingPartialSum]
  change Prim.LinearAlgebra.trailingPartialSum d profile.eigenvalue k ≤
    Finset.sum I profile.eigenvalue
  exact Prim.LinearAlgebra.trailingPartialSum_le_sum_of_card_eq
    profile.eigenvalue profile.lambda_antitone hI

/-- Fixed-cardinality sandwich for principal eigenvalue sums. -/
theorem principalEigenSum_between_canonical_of_card_eq {d k : Nat}
    (profile : Prim.LinearAlgebra.PrincipalProfile d)
    {I : Finset (Prim.Idx d)} (hI : I.card = k) :
    principalEigenSum profile (Prim.LinearAlgebra.trailingIndexSet d k) ≤
      principalEigenSum profile I ∧
        principalEigenSum profile I ≤
          principalEigenSum profile (Prim.LinearAlgebra.leadingIndexSet d k) := by
  exact ⟨principalEigenSum_trailingIndexSet_le_of_card_eq profile hI,
    principalEigenSum_le_leadingIndexSet_of_card_eq profile hI⟩

/-- Removing one coordinate from the full selected sum subtracts its eigenvalue. -/
theorem principalEigenSum_univ_erase_eq_total_sub {d : Nat}
    (profile : Prim.LinearAlgebra.PrincipalProfile d) (i : Prim.Idx d) :
    principalEigenSum profile (Finset.univ.erase i) =
      Finset.sum Finset.univ profile.eigenvalue - profile.eigenvalue i := by
  have hmem : i ∈ (Finset.univ : Finset (Prim.Idx d)) := by
    simp
  exact eq_sub_of_add_eq
    (Finset.sum_erase_add (s := Finset.univ) (a := i) (f := profile.eigenvalue) hmem)

end Prim.Geometry
