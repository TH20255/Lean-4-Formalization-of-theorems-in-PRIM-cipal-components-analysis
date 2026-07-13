import Prim.LinearAlgebra.Majorization.Canonical.Sets.Cardinality

/-! Canonical representative data for nontrivial fixed-cardinality PCA sets. -/

namespace Prim.Elliptical.PCACoordinateRepresentative

variable {d k : Nat}

/-- Canonical size-`k` set used to compute selected and outside moments. -/
def set : Finset (Prim.Idx d) :=
  Prim.LinearAlgebra.leadingIndexSet d k

/-- Canonical coordinate inside `set` when `0 < k < d`. -/
def selected (hk_pos : 0 < k) (hk_lt : k < d) : Prim.Idx d :=
  ⟨0, lt_trans hk_pos hk_lt⟩

/-- Canonical coordinate immediately outside `set`. -/
def outside (hk_lt : k < d) : Prim.Idx d :=
  ⟨k, hk_lt⟩

@[simp] theorem card (hk_lt : k < d) :
    (set (d := d) (k := k)).card = k :=
  Prim.LinearAlgebra.leadingIndexSet_card hk_lt.le

@[simp] theorem selected_mem (hk_pos : 0 < k) (hk_lt : k < d) :
    selected hk_pos hk_lt ∈ set (d := d) (k := k) :=
  Prim.LinearAlgebra.mem_leadingIndexSet.mpr hk_pos

@[simp] theorem outside_not_mem (hk_lt : k < d) :
    outside hk_lt ∉ set (d := d) (k := k) := by
  change outside hk_lt ∉ Prim.LinearAlgebra.leadingIndexSet d k
  rw [Prim.LinearAlgebra.mem_leadingIndexSet]
  exact Nat.lt_irrefl k

end Prim.Elliptical.PCACoordinateRepresentative
