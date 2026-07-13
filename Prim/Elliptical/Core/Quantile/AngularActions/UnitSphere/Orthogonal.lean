import Prim.Elliptical.Core.Quantile.AngularActions.UnitSphere.Permutation
import Prim.Elliptical.Core.Quantile.AngularActions.UnitSphere.SignFlip
import Prim.LinearAlgebra.DoublyStochastic.Orthogonal.Rotation

/-!
Orthogonal actions on the angular unit-sphere carrier.
-/

open MeasureTheory
open scoped BigOperators

namespace Prim.Elliptical

namespace EllipticalCore

open Prim.LinearAlgebra.DoublyStochasticKernel

variable {d : Nat}

/-- Orthogonal matrix rotations acting on angular vectors. -/
def angularOrthogonal (U : OrthogonalMatrixRotation d) :
    Prim.Vec d -> Prim.Vec d :=
  fun o => Matrix.mulVec U.matrix o

/-- The permutation matrix whose `mulVec` action is `angularPerm sigma`. -/
noncomputable def orthogonalPermutationMatrix
    (sigma : Equiv.Perm (Fin d)) : Prim.Mat d :=
  fun j k => if sigma j = k then (1 : Real) else 0

theorem orthogonalPermutationMatrix_mulVec
    (sigma : Equiv.Perm (Fin d)) (o : Prim.Vec d) :
    Matrix.mulVec (orthogonalPermutationMatrix (d := d) sigma) o =
      angularPerm (d := d) sigma o := by
  ext j
  unfold Matrix.mulVec dotProduct angularPerm
  refine (Finset.sum_eq_single (sigma j)
    (fun k _hk hk => by
      simp [orthogonalPermutationMatrix, hk.symm])
    (fun hnot => False.elim (hnot (Finset.mem_univ (sigma j))))).trans ?_
  simp [orthogonalPermutationMatrix]

theorem orthogonalPermutationMatrix_mul_transpose
    (sigma : Equiv.Perm (Fin d)) :
    orthogonalPermutationMatrix (d := d) sigma *
        (orthogonalPermutationMatrix (d := d) sigma).transpose = 1 := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  by_cases hjk : j = k
  case pos =>
    subst k
    refine (Finset.sum_eq_single (sigma j)
      (fun l _hl hl => by
        simp [orthogonalPermutationMatrix, hl.symm])
      (fun hnot => False.elim (hnot (Finset.mem_univ (sigma j))))).trans ?_
    simp [orthogonalPermutationMatrix]
  case neg =>
    have hzero :
        (∑ l : Fin d,
          orthogonalPermutationMatrix (d := d) sigma j l *
            orthogonalPermutationMatrix (d := d) sigma k l) = 0 := by
      exact Finset.sum_eq_zero (fun l _hl => by
        by_cases hjl : sigma j = l <;> by_cases hkl : sigma k = l
        · have h : j = k := sigma.injective (by simp [hjl, hkl])
          exact False.elim (hjk h)
        · simp [orthogonalPermutationMatrix, hjl, hkl]
        · simp [orthogonalPermutationMatrix, hjl, hkl]
        · simp [orthogonalPermutationMatrix, hjl, hkl])
    rw [hzero]
    simp [hjk]

/-- Coordinate permutations as orthogonal matrix rotations. -/
noncomputable def orthogonalPermutationRotation
    (sigma : Equiv.Perm (Fin d)) : OrthogonalMatrixRotation d :=
  ⟨orthogonalPermutationMatrix (d := d) sigma, by
    rw [Matrix.mem_orthogonalGroup_iff]
    exact orthogonalPermutationMatrix_mul_transpose (d := d) sigma⟩

@[simp] theorem orthogonalPermutationRotation_matrix
    (sigma : Equiv.Perm (Fin d)) :
    (orthogonalPermutationRotation (d := d) sigma).matrix =
      orthogonalPermutationMatrix (d := d) sigma := rfl

@[simp] theorem angularOrthogonal_permutationRotation
    (sigma : Equiv.Perm (Fin d)) (o : Prim.Vec d) :
    angularOrthogonal (d := d)
        (orthogonalPermutationRotation (d := d) sigma) o =
      angularPerm (d := d) sigma o := by
  exact orthogonalPermutationMatrix_mulVec (d := d) sigma o

/-- The diagonal sign-flip vector for a single coordinate. -/
noncomputable def orthogonalSignFlipVec
    (i : Fin d) : Fin d -> Real :=
  fun j => if j = i then -1 else 1

/-- The sign-flip matrix whose `mulVec` action is `angularSignFlip i`. -/
noncomputable def orthogonalSignFlipMatrix
    (i : Fin d) : Prim.Mat d :=
  Matrix.diagonal (orthogonalSignFlipVec (d := d) i)

theorem orthogonalSignFlipMatrix_mulVec
    (i : Fin d) (o : Prim.Vec d) :
    Matrix.mulVec (orthogonalSignFlipMatrix (d := d) i) o =
      angularSignFlip (d := d) i o := by
  ext j
  rw [orthogonalSignFlipMatrix, Matrix.mulVec_diagonal]
  by_cases hji : j = i
  all_goals simp [orthogonalSignFlipVec, angularSignFlip, hji]

theorem orthogonalSignFlipMatrix_mul_transpose
    (i : Fin d) :
    orthogonalSignFlipMatrix (d := d) i *
        (orthogonalSignFlipMatrix (d := d) i).transpose = 1 := by
  ext j k
  by_cases hjk : j = k
  case pos =>
    subst k
    by_cases hji : j = i
    all_goals
      simp [orthogonalSignFlipMatrix, orthogonalSignFlipVec, Matrix.mul_apply,
        Matrix.diagonal, hji]
  case neg =>
    simp [orthogonalSignFlipMatrix, orthogonalSignFlipVec, Matrix.mul_apply,
      Matrix.diagonal, hjk]

/-- Single-coordinate sign flips as orthogonal matrix rotations. -/
noncomputable def orthogonalSignFlipRotation
    (i : Fin d) : OrthogonalMatrixRotation d :=
  ⟨orthogonalSignFlipMatrix (d := d) i, by
    rw [Matrix.mem_orthogonalGroup_iff]
    exact orthogonalSignFlipMatrix_mul_transpose (d := d) i⟩

@[simp] theorem orthogonalSignFlipRotation_matrix
    (i : Fin d) :
    (orthogonalSignFlipRotation (d := d) i).matrix =
      orthogonalSignFlipMatrix (d := d) i := rfl

@[simp] theorem angularOrthogonal_signFlipRotation
    (i : Fin d) (o : Prim.Vec d) :
    angularOrthogonal (d := d)
        (orthogonalSignFlipRotation (d := d) i) o =
      angularSignFlip (d := d) i o := by
  exact orthogonalSignFlipMatrix_mulVec (d := d) i o

/-- Orthogonal angular actions are measurable on ambient angular vectors. -/
theorem measurable_angularOrthogonal
    (U : OrthogonalMatrixRotation d) :
    Measurable (angularOrthogonal (d := d) U) := by
  exact measurable_pi_iff.mpr fun i => by
    unfold angularOrthogonal
    simp [Matrix.mulVec, dotProduct]
    fun_prop

/-- Orthogonal angular actions preserve the squared Euclidean norm. -/
theorem angularOrthogonal_sq_sum_eq
    (U : OrthogonalMatrixRotation d) (o : Prim.Vec d) :
    (Finset.univ.sum
      (fun i : Fin d => (angularOrthogonal (d := d) U o i) ^ (2 : Nat))) =
      Finset.univ.sum (fun i : Fin d => (o i) ^ (2 : Nat)) := by
  unfold angularOrthogonal
  have hcol : U.matrix.transpose * U.matrix = 1 :=
    ((Matrix.mem_orthogonalGroup_iff' (A := U.matrix)).mp
      U.matrix_mem_orthogonalGroup)
  have hvec : Matrix.vecMul (Matrix.mulVec U.matrix o) U.matrix = o := by
    calc
      Matrix.vecMul (Matrix.mulVec U.matrix o) U.matrix =
          Matrix.mulVec U.matrix.transpose (Matrix.mulVec U.matrix o) := by
            rw [Matrix.mulVec_transpose]
      _ = Matrix.mulVec (U.matrix.transpose * U.matrix) o := by
            rw [Matrix.mulVec_mulVec]
      _ = o := by
            rw [hcol]
            simp
  calc
    (Finset.univ.sum
        (fun i : Fin d => (Matrix.mulVec U.matrix o i) ^ (2 : Nat))) =
        dotProduct (Matrix.mulVec U.matrix o) (Matrix.mulVec U.matrix o) := by
          simp [dotProduct, pow_two]
    _ = dotProduct (Matrix.vecMul (Matrix.mulVec U.matrix o) U.matrix) o := by
          rw [Matrix.dotProduct_mulVec]
    _ = Finset.univ.sum (fun i : Fin d => (o i) ^ (2 : Nat)) := by
          rw [hvec]
          simp [dotProduct, pow_two]

/-- Orthogonal angular actions preserve membership in the angular unit sphere. -/
theorem angularOrthogonal_mem_unitSphere_iff
    (U : OrthogonalMatrixRotation d) (o : Prim.Vec d) :
    angularUnitSphereSet d (angularOrthogonal (d := d) U o) <->
      angularUnitSphereSet d o := by
  constructor
  case mp =>
    intro h
    change (Finset.univ.sum
      (fun i : Fin d => (angularOrthogonal (d := d) U o i) ^ (2 : Nat))) =
      1 at h
    change Finset.univ.sum (fun i : Fin d => (o i) ^ (2 : Nat)) = 1
    rw [angularOrthogonal_sq_sum_eq (d := d) U o] at h
    exact h
  case mpr =>
    intro h
    change Finset.univ.sum (fun i : Fin d => (o i) ^ (2 : Nat)) = 1 at h
    change (Finset.univ.sum
      (fun i : Fin d => (angularOrthogonal (d := d) U o i) ^ (2 : Nat))) =
      1
    rw [angularOrthogonal_sq_sum_eq (d := d) U o]
    exact h

/-- Orthogonal angular action restricted to the angular unit sphere. -/
noncomputable def angularUnitSphereOrthogonal
    (U : OrthogonalMatrixRotation d) :
    angularUnitSphereSet d -> angularUnitSphereSet d :=
  fun o => Subtype.mk (angularOrthogonal (d := d) U o.1)
    ((angularOrthogonal_mem_unitSphere_iff (d := d) U o.1).2 o.2)

/-- The restricted orthogonal unit-sphere action is measurable. -/
theorem measurable_angularUnitSphereOrthogonal
    (U : OrthogonalMatrixRotation d) :
    Measurable (angularUnitSphereOrthogonal (d := d) U) := by
  change Measurable (fun x : angularUnitSphereSet d =>
    (Subtype.mk (angularOrthogonal (d := d) U x.1)
      ((angularOrthogonal_mem_unitSphere_iff (d := d) U x.1).2 x.2) :
        angularUnitSphereSet d))
  exact ((measurable_angularOrthogonal (d := d) U).comp
    measurable_subtype_coe).subtype_mk

/-- Applying an orthogonal rotation and then its transpose recovers the vector. -/
theorem angularOrthogonal_transpose_apply_self
    (U : OrthogonalMatrixRotation d) (o : Prim.Vec d) :
    angularOrthogonal (d := d) (OrthogonalMatrixRotation.transpose U)
        (angularOrthogonal (d := d) U o) = o := by
  unfold angularOrthogonal
  have hcol : U.matrix.transpose * U.matrix = 1 :=
    ((Matrix.mem_orthogonalGroup_iff' (A := U.matrix)).mp
      U.matrix_mem_orthogonalGroup)
  calc
    Matrix.mulVec (OrthogonalMatrixRotation.transpose U).matrix
        (Matrix.mulVec U.matrix o) =
        Matrix.mulVec ((OrthogonalMatrixRotation.transpose U).matrix *
          U.matrix) o := by
            rw [Matrix.mulVec_mulVec]
    _ = Matrix.mulVec (U.matrix.transpose * U.matrix) o := by
          simp
    _ = o := by
          rw [hcol]
          simp

/-- Applying the transpose of an orthogonal rotation and then the rotation recovers the vector. -/
theorem angularOrthogonal_self_apply_transpose
    (U : OrthogonalMatrixRotation d) (o : Prim.Vec d) :
    angularOrthogonal (d := d) U
        (angularOrthogonal (d := d) (OrthogonalMatrixRotation.transpose U) o) = o := by
  unfold angularOrthogonal
  have hrow : U.matrix * U.matrix.transpose = 1 :=
    ((Matrix.mem_orthogonalGroup_iff (A := U.matrix)).mp
      U.matrix_mem_orthogonalGroup)
  calc
    Matrix.mulVec U.matrix
        (Matrix.mulVec (OrthogonalMatrixRotation.transpose U).matrix o) =
        Matrix.mulVec (U.matrix *
          (OrthogonalMatrixRotation.transpose U).matrix) o := by
            rw [Matrix.mulVec_mulVec]
    _ = Matrix.mulVec (U.matrix * U.matrix.transpose) o := by
          simp
    _ = o := by
          rw [hrow]
          simp

/-- Orthogonal angular action as a measurable equivalence of the unit sphere. -/
noncomputable def angularUnitSphereOrthogonalEquiv
    (U : OrthogonalMatrixRotation d) :
    angularUnitSphereSet d ≃ᵐ angularUnitSphereSet d where
  toEquiv :=
    { toFun := angularUnitSphereOrthogonal (d := d) U
      invFun :=
        angularUnitSphereOrthogonal (d := d)
          (OrthogonalMatrixRotation.transpose U)
      left_inv := by
        intro x
        apply Subtype.ext
        exact angularOrthogonal_transpose_apply_self (d := d) U x.1
      right_inv := by
        intro x
        apply Subtype.ext
        exact angularOrthogonal_self_apply_transpose (d := d) U x.1 }
  measurable_toFun := measurable_angularUnitSphereOrthogonal (d := d) U
  measurable_invFun :=
    measurable_angularUnitSphereOrthogonal (d := d)
      (OrthogonalMatrixRotation.transpose U)

@[simp] theorem angularUnitSphereOrthogonal_apply
    (U : OrthogonalMatrixRotation d) (o : angularUnitSphereSet d) :
    (angularUnitSphereOrthogonal (d := d) U o : Prim.Vec d) =
      angularOrthogonal (d := d) U o.1 := rfl

@[simp] theorem angularUnitSphereOrthogonalEquiv_apply
    (U : OrthogonalMatrixRotation d) (o : angularUnitSphereSet d) :
    (angularUnitSphereOrthogonalEquiv (d := d) U o : Prim.Vec d) =
      angularOrthogonal (d := d) U o.1 := rfl

@[simp] theorem angularUnitSphereOrthogonalEquiv_permutationRotation
    (sigma : Equiv.Perm (Fin d)) :
    angularUnitSphereOrthogonalEquiv (d := d)
        (orthogonalPermutationRotation (d := d) sigma) =
      angularUnitSpherePermEquiv (d := d) sigma := by
  ext o j
  simp

@[simp] theorem angularUnitSphereOrthogonalEquiv_signFlipRotation
    (i : Fin d) :
    angularUnitSphereOrthogonalEquiv (d := d)
        (orthogonalSignFlipRotation (d := d) i) =
      angularUnitSphereSignFlipEquiv (d := d) i := by
  ext o j
  simp

end EllipticalCore

end Prim.Elliptical
