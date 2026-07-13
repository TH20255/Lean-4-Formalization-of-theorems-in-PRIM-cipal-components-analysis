import Prim.Elliptical.Core.Quantile.CoordinateMeasurability

/-!
Vector-level angular permutation and sign-flip actions.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}


/-- Coordinate permutation acting on angular vectors. -/
def angularPerm {d : Nat} (sigma : Equiv.Perm (Fin d)) :
    Prim.Vec d → Prim.Vec d :=
  fun o => fun j : Fin d => o (sigma j)

/-- Coordinate permutation as a measurable equivalence of angular vectors. -/
def angularPermEquiv {d : Nat} (sigma : Equiv.Perm (Fin d)) :
    Prim.Vec d ≃ᵐ Prim.Vec d where
  toEquiv :=
    { toFun := angularPerm (d := d) sigma
      invFun := angularPerm (d := d) sigma.symm
      left_inv := by
        intro o
        ext j
        simp [angularPerm]
      right_inv := by
        intro o
        ext j
        simp [angularPerm] }
  measurable_toFun := by
    exact measurable_pi_iff.mpr fun j =>
      Measurable.eval (a := sigma j)
        (g := fun o : Prim.Vec d => o) measurable_id
  measurable_invFun := by
    exact measurable_pi_iff.mpr fun j =>
      Measurable.eval (a := sigma.symm j)
        (g := fun o : Prim.Vec d => o) measurable_id

@[simp] theorem angularPermEquiv_apply
    (sigma : Equiv.Perm (Fin d)) (o : Prim.Vec d) :
    angularPermEquiv (d := d) sigma o =
      angularPerm (d := d) sigma o := rfl

/-- Measurability of angular coordinate permutation. -/
theorem measurable_angularPerm
    (sigma : Equiv.Perm (Fin d)) :
    Measurable (angularPerm (d := d) sigma) := by
  exact measurable_pi_iff.mpr fun j =>
    Measurable.eval (a := sigma j)
      (g := fun o : Prim.Vec d => o) measurable_id

/-- Flip one angular coordinate. -/
def angularSignFlip {d : Nat} (i : Fin d) :
    Prim.Vec d → Prim.Vec d :=
  fun o => fun j : Fin d => if j = i then -o j else o j

/-- Measurability of a one-coordinate angular sign flip. -/
theorem measurable_angularSignFlip
    (i : Fin d) :
    Measurable (angularSignFlip (d := d) i) := by
  exact measurable_pi_iff.mpr fun j => by
    by_cases hji : j = i
    · have hmeas : Measurable (fun o : Prim.Vec d => -o i) :=
        (Measurable.eval (a := i)
          (g := fun o : Prim.Vec d => o) measurable_id).neg
      simpa [angularSignFlip, hji] using hmeas
    · have hmeas : Measurable (fun o : Prim.Vec d => o j) :=
        Measurable.eval (a := j)
          (g := fun o : Prim.Vec d => o) measurable_id
      simpa [angularSignFlip, hji] using hmeas

/-- Apply a list of angular sign flips from left to right. -/
def angularSignFlipList {d : Nat} (indices : List (Fin d)) :
    Prim.Vec d → Prim.Vec d :=
  fun o => indices.foldl (fun o i => angularSignFlip (d := d) i o) o

@[simp] theorem angularSignFlipList_nil {d : Nat} (o : Prim.Vec d) :
    angularSignFlipList ([] : List (Fin d)) o = o := rfl

@[simp] theorem angularSignFlipList_cons {d : Nat} (i : Fin d)
    (indices : List (Fin d)) (o : Prim.Vec d) :
    angularSignFlipList (i :: indices) o =
      angularSignFlipList indices (angularSignFlip (d := d) i o) := rfl

@[simp] theorem angularSignFlipList_map_succ_zero {n : Nat}
    (indices : List (Fin n)) (o : Prim.Vec (n + 1)) :
    angularSignFlipList (indices.map Fin.succ) o 0 = o 0 := by
  induction indices generalizing o with
  | nil => simp [angularSignFlipList]
  | cons i is ih =>
      calc
        angularSignFlipList ((i :: is).map Fin.succ) o 0 =
            angularSignFlipList (is.map Fin.succ)
              (angularSignFlip (d := n + 1) i.succ o) 0 := rfl
        _ = (angularSignFlip (d := n + 1) i.succ o) 0 := ih _
        _ = o 0 := by
          have hne : Ne (0 : Fin (n + 1)) i.succ :=
            Ne.symm (Fin.succ_ne_zero i)
          simp [angularSignFlip, hne]

@[simp] theorem angularSignFlipList_map_succ_succ {n : Nat}
    (indices : List (Fin n)) (o : Prim.Vec (n + 1)) (j : Fin n) :
    angularSignFlipList (indices.map Fin.succ) o j.succ =
      angularSignFlipList indices (fun k : Fin n => o k.succ) j := by
  induction indices generalizing o with
  | nil => simp [angularSignFlipList]
  | cons i is ih =>
      have htail :
          (fun k : Fin n =>
              (angularSignFlip (d := n + 1) i.succ o) k.succ) =
            angularSignFlip (d := n) i (fun k : Fin n => o k.succ) := by
        ext k
        simp [angularSignFlip]
      calc
        angularSignFlipList ((i :: is).map Fin.succ) o j.succ =
            angularSignFlipList (is.map Fin.succ)
              (angularSignFlip (d := n + 1) i.succ o) j.succ := rfl
        _ = angularSignFlipList is
              (fun k : Fin n =>
                (angularSignFlip (d := n + 1) i.succ o) k.succ) j := ih _
        _ = angularSignFlipList is
              (angularSignFlip (d := n) i (fun k : Fin n => o k.succ)) j := by
          rw [htail]
        _ = angularSignFlipList (i :: is) (fun k : Fin n => o k.succ) j := rfl

/-- Flipping every angular coordinate is global angular negation. -/
@[simp] theorem angularSignFlipList_finRange {d : Nat} (o : Prim.Vec d) :
    angularSignFlipList (List.finRange d) o = fun j => -o j := by
  induction d with
  | zero =>
      ext j
      exact Fin.elim0 j
  | succ n ih =>
      ext j
      cases j using Fin.cases with
      | zero =>
          calc
            angularSignFlipList (List.finRange (n + 1)) o 0 =
                angularSignFlipList ((List.finRange n).map Fin.succ)
                  (angularSignFlip (d := n + 1) 0 o) 0 := by
              rw [List.finRange_succ]
              rfl
            _ = (angularSignFlip (d := n + 1) 0 o) 0 :=
              angularSignFlipList_map_succ_zero (List.finRange n)
                (angularSignFlip (d := n + 1) 0 o)
            _ = -o 0 := by simp [angularSignFlip]
      | succ j =>
          have htail :
              (fun k : Fin n =>
                  (angularSignFlip (d := n + 1) 0 o) k.succ) =
                (fun k : Fin n => o k.succ) := by
            ext k
            have hne : Ne k.succ (0 : Fin (n + 1)) := Fin.succ_ne_zero k
            simp [angularSignFlip, hne]
          calc
            angularSignFlipList (List.finRange (n + 1)) o j.succ =
                angularSignFlipList ((List.finRange n).map Fin.succ)
                  (angularSignFlip (d := n + 1) 0 o) j.succ := by
              rw [List.finRange_succ]
              rfl
            _ = angularSignFlipList (List.finRange n)
                  (fun k : Fin n =>
                    (angularSignFlip (d := n + 1) 0 o) k.succ) j :=
              angularSignFlipList_map_succ_succ (List.finRange n)
                (angularSignFlip (d := n + 1) 0 o) j
            _ = angularSignFlipList (List.finRange n)
                  (fun k : Fin n => o k.succ) j := by
              rw [htail]
            _ = -o j.succ := by
              exact congrFun (ih (fun k : Fin n => o k.succ)) j


end EllipticalCore

end Prim.Elliptical
