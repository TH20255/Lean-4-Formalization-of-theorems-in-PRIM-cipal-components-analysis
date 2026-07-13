import Prim.LinearAlgebra.Majorization.Finite
import Prim.LinearAlgebra.PrincipalBasis.Sets
import Prim.Proofs.KDimensional.Core.Base.Basic

namespace Prim.Proofs

open scoped BigOperators
open Prim.Elliptical

namespace KDimensionalProfile

variable {d : Nat} (P : KDimensionalProfile d)

/-- Larger principal leading sets preserve no more trace. -/
theorem preservedTraceOn_leadingSet_anti_mono
    (basis : Prim.LinearAlgebra.PrincipalBasisData d)
    (_hbasis : ∀ i, basis.eigenvalue i = P.core.profile.eigenvalue i)
    {k l : Nat} (hkl : k ≤ l) :
    P.core.preservedTraceOn P.q (basis.leadingSet l) ≤
      P.core.preservedTraceOn P.q (basis.leadingSet k) := by
  rw [basis.leadingSet_eq_leadingIndexSet, basis.leadingSet_eq_leadingIndexSet]
  exact P.preservedTraceOn_leadingIndexSet_anti_mono hkl

/-- Larger principal trailing sets preserve no more trace. -/
theorem preservedTraceOn_trailingSet_anti_mono
    (basis : Prim.LinearAlgebra.PrincipalBasisData d)
    (_hbasis : ∀ i, basis.eigenvalue i = P.core.profile.eigenvalue i)
    {k l : Nat} (hkl : k ≤ l) :
    P.core.preservedTraceOn P.q (basis.trailingSet l) ≤
      P.core.preservedTraceOn P.q (basis.trailingSet k) := by
  rw [basis.trailingSet_eq_trailingIndexSet, basis.trailingSet_eq_trailingIndexSet]
  exact P.preservedTraceOn_trailingIndexSet_anti_mono hkl

/--
At fixed cardinality, the canonical leading set preserves no more trace than
the canonical trailing set.
-/
theorem leadingIndexSet_trace_le_trailingIndexSet_trace
    {k : Nat} (hk : k ≤ d) :
    P.core.preservedTraceOn P.q (Prim.LinearAlgebra.leadingIndexSet d k) ≤
      P.core.preservedTraceOn P.q (Prim.LinearAlgebra.trailingIndexSet d k) := by
  apply P.preservedTraceOn_le_of_eigenSum_le
  simpa [eigenSum, Prim.LinearAlgebra.leadingPartialSum] using
    (Prim.LinearAlgebra.sum_le_leadingPartialSum_of_card_eq
      P.core.profile.eigenvalue P.core.profile.lambda_antitone
      (I := Prim.LinearAlgebra.trailingIndexSet d k)
      (Prim.LinearAlgebra.trailingIndexSet_card hk))

/-- At fixed cardinality, the canonical leading set preserves no more trace than
any selected set of the same size. -/
theorem leadingIndexSet_trace_le_of_card_eq
    {k : Nat} {I : Finset (Prim.Idx d)} (hI : I.card = k) :
    P.core.preservedTraceOn P.q (Prim.LinearAlgebra.leadingIndexSet d k) ≤
      P.core.preservedTraceOn P.q I := by
  apply P.preservedTraceOn_le_of_eigenSum_le
  simpa [eigenSum, Prim.LinearAlgebra.leadingPartialSum] using
    (Prim.LinearAlgebra.sum_le_leadingPartialSum_of_card_eq
      P.core.profile.eigenvalue P.core.profile.lambda_antitone hI)

/-- At fixed cardinality, every selected set preserves no more trace than the
canonical trailing set of the same size. -/
theorem trace_le_trailingIndexSet_trace_of_card_eq
    {k : Nat} {I : Finset (Prim.Idx d)} (hI : I.card = k) :
    P.core.preservedTraceOn P.q I ≤
      P.core.preservedTraceOn P.q (Prim.LinearAlgebra.trailingIndexSet d k) := by
  apply P.preservedTraceOn_le_of_eigenSum_le
  simpa [eigenSum, Prim.LinearAlgebra.trailingPartialSum] using
    (Prim.LinearAlgebra.trailingPartialSum_le_sum_of_card_eq
      P.core.profile.eigenvalue P.core.profile.lambda_antitone hI)

/-- Fixed-cardinality trace sandwich for arbitrary selected coordinate sets. -/
theorem trace_sandwich_of_card_eq
    {k : Nat} {I : Finset (Prim.Idx d)} (hI : I.card = k) :
    P.core.preservedTraceOn P.q (Prim.LinearAlgebra.leadingIndexSet d k) ≤
        P.core.preservedTraceOn P.q I ∧
      P.core.preservedTraceOn P.q I ≤
        P.core.preservedTraceOn P.q (Prim.LinearAlgebra.trailingIndexSet d k) := by
  exact ⟨P.leadingIndexSet_trace_le_of_card_eq hI,
    P.trace_le_trailingIndexSet_trace_of_card_eq hI⟩

/--
Principal-basis version of the fixed-cardinality leading-versus-trailing trace
comparison.
-/
theorem leadingSet_trace_le_trailingSet_trace
    (basis : Prim.LinearAlgebra.PrincipalBasisData d)
    (_hbasis : ∀ i, basis.eigenvalue i = P.core.profile.eigenvalue i)
    {k : Nat} (hk : k ≤ d) :
    P.core.preservedTraceOn P.q (basis.leadingSet k) ≤
      P.core.preservedTraceOn P.q (basis.trailingSet k) := by
  rw [basis.leadingSet_eq_leadingIndexSet, basis.trailingSet_eq_trailingIndexSet]
  exact P.leadingIndexSet_trace_le_trailingIndexSet_trace hk

/-- Principal-basis leading-set lower endpoint for arbitrary same-cardinality
selected coordinate sets. -/
theorem leadingSet_trace_le_of_card_eq
    (basis : Prim.LinearAlgebra.PrincipalBasisData d)
    (_hbasis : ∀ i, basis.eigenvalue i = P.core.profile.eigenvalue i)
    {k : Nat} {I : Finset (Prim.Idx d)} (hI : I.card = k) :
    P.core.preservedTraceOn P.q (basis.leadingSet k) ≤
      P.core.preservedTraceOn P.q I := by
  rw [basis.leadingSet_eq_leadingIndexSet]
  exact P.leadingIndexSet_trace_le_of_card_eq hI

/-- Principal-basis trailing-set upper endpoint for arbitrary same-cardinality
selected coordinate sets. -/
theorem trace_le_trailingSet_trace_of_card_eq
    (basis : Prim.LinearAlgebra.PrincipalBasisData d)
    (_hbasis : ∀ i, basis.eigenvalue i = P.core.profile.eigenvalue i)
    {k : Nat} {I : Finset (Prim.Idx d)} (hI : I.card = k) :
    P.core.preservedTraceOn P.q I ≤
      P.core.preservedTraceOn P.q (basis.trailingSet k) := by
  rw [basis.trailingSet_eq_trailingIndexSet]
  exact P.trace_le_trailingIndexSet_trace_of_card_eq hI

/-- Principal-basis fixed-cardinality trace sandwich for arbitrary selected
coordinate sets. -/
theorem trace_sandwich_on_basis_of_card_eq
    (basis : Prim.LinearAlgebra.PrincipalBasisData d)
    (hbasis : ∀ i, basis.eigenvalue i = P.core.profile.eigenvalue i)
    {k : Nat} {I : Finset (Prim.Idx d)} (hI : I.card = k) :
    P.core.preservedTraceOn P.q (basis.leadingSet k) ≤
        P.core.preservedTraceOn P.q I ∧
      P.core.preservedTraceOn P.q I ≤
        P.core.preservedTraceOn P.q (basis.trailingSet k) := by
  exact ⟨P.leadingSet_trace_le_of_card_eq basis hbasis hI,
    P.trace_le_trailingSet_trace_of_card_eq basis hbasis hI⟩


end KDimensionalProfile

end Prim.Proofs
