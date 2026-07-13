import Prim.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fintype

/-! Finite pointed permutations used by PCA-coordinate symmetry arguments. -/

namespace Prim.Elliptical.PCACoordinate

/-- Map equal-cardinality coordinate sets by a permutation of all coordinates. -/
theorem exists_setPermutation
    {d : Nat} {I J : Finset (Prim.Idx d)} (hcard : I.card = J.card) :
    exists sigma : Equiv.Perm (Prim.Idx d), I.image sigma = J := by
  classical
  let e : I ≃ J := Finset.equivOfCardEq hcard
  let sigma : Equiv.Perm (Prim.Idx d) := e.extendSubtype
  refine ⟨sigma, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    exact e.extendSubtype_mem y hy
  · rw [Finset.card_image_of_injective I sigma.injective, hcard]

/-- Map equal-cardinality selected sets while prescribing one selected point. -/
theorem exists_pointedPermutation_of_mem
    {d : Nat} {I J : Finset (Prim.Idx d)} (hcard : I.card = J.card)
    {i j : Prim.Idx d} (hi : i ∈ I) (hj : j ∈ J) :
    exists sigma : Equiv.Perm (Prim.Idx d),
      I.image sigma = J ∧ sigma i = j := by
  classical
  let e0 : I ≃ J := Finset.equivOfCardEq hcard
  let e : I ≃ J := e0.trans (Equiv.swap (e0 ⟨i, hi⟩) ⟨j, hj⟩)
  let sigma : Equiv.Perm (Prim.Idx d) := e.extendSubtype
  have himage_subset : I.image sigma ⊆ J := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    exact e.extendSubtype_mem y hy
  have himage : I.image sigma = J := by
    apply Finset.eq_of_subset_of_card_le himage_subset
    rw [Finset.card_image_of_injective I sigma.injective, hcard]
  refine ⟨sigma, himage, ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e i hi]
  simp [e]

/-- Map equal-cardinality selected sets while prescribing one unselected point. -/
theorem exists_pointedPermutation_of_not_mem
    {d : Nat} {I J : Finset (Prim.Idx d)} (hcard : I.card = J.card)
    {i j : Prim.Idx d} (hi : i ∉ I) (hj : j ∉ J) :
    exists sigma : Equiv.Perm (Prim.Idx d),
      I.image sigma = J ∧ sigma i = j := by
  classical
  let Ic : Finset (Prim.Idx d) := Iᶜ
  let Jc : Finset (Prim.Idx d) := Jᶜ
  have hcompcard : Ic.card = Jc.card := by
    simp [Ic, Jc, Finset.card_compl, hcard]
  have hi_compl : i ∈ Ic := by simp [Ic, hi]
  have hj_compl : j ∈ Jc := by simp [Jc, hj]
  let e0 : Ic ≃ Jc := Finset.equivOfCardEq hcompcard
  let e : Ic ≃ Jc :=
    e0.trans (Equiv.swap (e0 ⟨i, hi_compl⟩) ⟨j, hj_compl⟩)
  let sigma : Equiv.Perm (Prim.Idx d) := e.extendSubtype
  have himage_subset : I.image sigma ⊆ J := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    have hy_not_compl : y ∉ Ic := by simp [Ic, hy]
    have hsigma_not_compl : sigma y ∉ Jc :=
      e.extendSubtype_not_mem y hy_not_compl
    simpa [Jc] using hsigma_not_compl
  have himage : I.image sigma = J := by
    apply Finset.eq_of_subset_of_card_le himage_subset
    rw [Finset.card_image_of_injective I sigma.injective, hcard]
  refine ⟨sigma, himage, ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e i hi_compl]
  simp [e]

end Prim.Elliptical.PCACoordinate
