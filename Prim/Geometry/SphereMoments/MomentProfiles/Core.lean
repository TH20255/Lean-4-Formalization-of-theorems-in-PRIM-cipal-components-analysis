import Prim.Geometry.SphereMoments.PrincipalSums
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
open MeasureTheory

namespace Prim.Geometry

/-- The complement of one `Fin` index is enumerated by `Fin.succAbove`. -/
theorem univ_erase_eq_map_succAbove {n : Nat} (selected : Prim.Idx (n + 2)) :
    (Finset.univ.erase selected : Finset (Prim.Idx (n + 2))) =
      Finset.univ.map (Fin.succAboveEmb selected) := by
  have h :=
    Fin.univ_succAbove (n + 1) selected
  rw [h]
  simp

/-- Sum over the complement of one `Fin` index by reindexing with `Fin.succAbove`. -/
theorem sum_univ_erase_eq_sum_succAbove {n : Nat}
    (selected : Prim.Idx (n + 2)) (f : Prim.Idx (n + 2) → ℝ) :
    Finset.sum (Finset.univ.erase selected) f =
      Finset.sum Finset.univ (fun i : Prim.Idx (n + 1) => f (selected.succAbove i)) := by
  rw [univ_erase_eq_map_succAbove selected]
  simp [Fin.succAboveEmb]


/--
Abstract second-moment profile for a spherical angular component.

This packages exactly the part of the sphere argument that the paper uses at the
level of second moments: all coordinates have the same second moment, and the
sum of these second moments is `1`.
-/
structure SphereMomentProfile (d : Nat) where
  Ω : Type
  instMeasurableSpace : MeasurableSpace Ω
  μ : Measure Ω
  O : Ω → Prim.Vec d
  measurable_O : Measurable O
  coordSecondMoment : Prim.Idx d → ℝ
  secondMoment_formula :
    ∀ i, ∫ ω, (O ω i) ^ (2 : Nat) ∂ μ = coordSecondMoment i
  secondMoment_const :
    ∀ i j, coordSecondMoment i = coordSecondMoment j
  secondMoment_sum :
    Finset.sum Finset.univ coordSecondMoment = 1

attribute [instance] SphereMomentProfile.instMeasurableSpace

namespace SphereMomentProfile

variable {d : Nat} (P : SphereMomentProfile d)

/-- Any two coordinate second moments agree. -/
theorem coordSecondMoment_eq (i j : Prim.Idx d) :
    P.coordSecondMoment i = P.coordSecondMoment j :=
  P.secondMoment_const i j

/-- Rewriting the total second-moment sum using any chosen coordinate. -/
theorem secondMoment_sum_eq_card_mul {n : Nat} (P : SphereMomentProfile (n + 1))
    (i : Prim.Idx (n + 1)) :
    Finset.sum Finset.univ P.coordSecondMoment = ((n + 1 : Nat) : ℝ) * P.coordSecondMoment i := by
  rw [Finset.sum_congr rfl (fun j _ => P.secondMoment_const j i)]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp

/--
In dimension `n + 1`, each coordinate second moment equals `1 / (n + 1)`.

This is the exact second-moment identity used in the paper's proof when the
angular component is uniformly distributed on the unit sphere.
-/
theorem coordSecondMoment_eq_inv {n : Nat} (P : SphereMomentProfile (n + 1))
    (i : Prim.Idx (n + 1)) :
    P.coordSecondMoment i = (1 : ℝ) / ((n + 1 : Nat) : ℝ) := by
  have hsum : ((n + 1 : Nat) : ℝ) * P.coordSecondMoment i = 1 := by
    rw [← P.secondMoment_sum_eq_card_mul i, P.secondMoment_sum]
  have hcard_pos : (0 : ℝ) < ((n + 1 : Nat) : ℝ) := by
    exact_mod_cast Nat.succ_pos n
  have hcard_ne : ((n + 1 : Nat) : ℝ) ≠ 0 := ne_of_gt hcard_pos
  apply (eq_div_iff hcard_ne).2
  simpa [mul_comm] using hsum

/-- Integral form of the spherical coordinate second-moment identity. -/
theorem secondMoment_integral_eq_inv {n : Nat} (P : SphereMomentProfile (n + 1))
    (i : Prim.Idx (n + 1)) :
    ∫ ω, (P.O ω i) ^ (2 : Nat) ∂ P.μ = (1 : ℝ) / ((n + 1 : Nat) : ℝ) := by
  rw [P.secondMoment_formula i, P.coordSecondMoment_eq_inv i]

/-- Integral form of equality of coordinate second moments. -/
theorem secondMoment_integral_eq (i j : Prim.Idx d) :
    ∫ ω, (P.O ω i) ^ (2 : Nat) ∂ P.μ =
      ∫ ω, (P.O ω j) ^ (2 : Nat) ∂ P.μ := by
  rw [P.secondMoment_formula i, P.secondMoment_formula j, P.coordSecondMoment_eq i j]

/-- Integral form of equality with the zeroth coordinate in a nonempty dimension. -/
theorem secondMoment_integral_eq_zeroIndex {n : Nat} (P : SphereMomentProfile (n + 1))
    (i : Prim.Idx (n + 1)) :
    ∫ ω, (P.O ω i) ^ (2 : Nat) ∂ P.μ =
      ∫ ω, (P.O ω 0) ^ (2 : Nat) ∂ P.μ := by
  exact P.secondMoment_integral_eq i 0

/-- Weighted coordinate second moments over any selected set collapse to selected trace divided
by the dimension. -/
theorem weightedCoordSecondMoment_sum_eq_principalEigenSum_div {n : Nat}
    (P : SphereMomentProfile (n + 1))
    (profile : Prim.LinearAlgebra.PrincipalProfile (n + 1))
    (I : Finset (Prim.Idx (n + 1))) :
    Finset.sum I (fun i => profile.eigenvalue i * P.coordSecondMoment i) =
      principalEigenSum profile I / ((n + 1 : Nat) : ℝ) := by
  calc
    Finset.sum I (fun i => profile.eigenvalue i * P.coordSecondMoment i)
        = Finset.sum I
            (fun i => profile.eigenvalue i * ((1 : ℝ) / ((n + 1 : Nat) : ℝ))) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [P.coordSecondMoment_eq_inv i]
    _ = principalEigenSum profile I * ((1 : ℝ) / ((n + 1 : Nat) : ℝ)) := by
            rw [principalEigenSum, Finset.sum_mul]
    _ = principalEigenSum profile I / ((n + 1 : Nat) : ℝ) := by
            ring

/-- Weighted coordinate second moments over all coordinates collapse to the trace divided by the dimension. -/
theorem weightedCoordSecondMoment_sum_eq_trace_div {n : Nat}
    (P : SphereMomentProfile (n + 1))
    (profile : Prim.LinearAlgebra.PrincipalProfile (n + 1)) :
    Finset.sum Finset.univ (fun i => profile.eigenvalue i * P.coordSecondMoment i) =
      (Finset.sum Finset.univ profile.eigenvalue) / ((n + 1 : Nat) : ℝ) := by
  exact P.weightedCoordSecondMoment_sum_eq_principalEigenSum_div profile Finset.univ

/-- Integral-valued version of the selected weighted second-moment identity. -/
theorem weightedSecondMoment_integral_sum_eq_principalEigenSum_div {n : Nat}
    (P : SphereMomentProfile (n + 1))
    (profile : Prim.LinearAlgebra.PrincipalProfile (n + 1))
    (I : Finset (Prim.Idx (n + 1))) :
    Finset.sum I
        (fun i => profile.eigenvalue i * ∫ ω, (P.O ω i) ^ (2 : Nat) ∂ P.μ) =
      principalEigenSum profile I / ((n + 1 : Nat) : ℝ) := by
  calc
    Finset.sum I
        (fun i => profile.eigenvalue i * ∫ ω, (P.O ω i) ^ (2 : Nat) ∂ P.μ)
        = Finset.sum I
            (fun i => profile.eigenvalue i * P.coordSecondMoment i) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [P.secondMoment_formula i]
    _ = principalEigenSum profile I / ((n + 1 : Nat) : ℝ) := by
            exact P.weightedCoordSecondMoment_sum_eq_principalEigenSum_div profile I

/-- Integral-valued version of the full weighted second-moment trace identity. -/
theorem weightedSecondMoment_integral_sum_eq_trace_div {n : Nat}
    (P : SphereMomentProfile (n + 1))
    (profile : Prim.LinearAlgebra.PrincipalProfile (n + 1)) :
    Finset.sum Finset.univ
        (fun i => profile.eigenvalue i * ∫ ω, (P.O ω i) ^ (2 : Nat) ∂ P.μ) =
      (Finset.sum Finset.univ profile.eigenvalue) / ((n + 1 : Nat) : ℝ) := by
  exact P.weightedSecondMoment_integral_sum_eq_principalEigenSum_div profile Finset.univ

/-- Weighted coordinate second moments over all but one coordinate. -/
theorem weightedCoordSecondMoment_sum_erase_eq_remainder_div {n : Nat}
    (P : SphereMomentProfile (n + 1))
    (profile : Prim.LinearAlgebra.PrincipalProfile (n + 1)) (i : Prim.Idx (n + 1)) :
    Finset.sum (Finset.univ.erase i) (fun j => profile.eigenvalue j * P.coordSecondMoment j) =
      (Finset.sum Finset.univ profile.eigenvalue - profile.eigenvalue i) /
        ((n + 1 : Nat) : ℝ) := by
  calc
    Finset.sum (Finset.univ.erase i)
        (fun j => profile.eigenvalue j * P.coordSecondMoment j)
        = principalEigenSum profile (Finset.univ.erase i) / ((n + 1 : Nat) : ℝ) := by
            exact P.weightedCoordSecondMoment_sum_eq_principalEigenSum_div profile
              (Finset.univ.erase i)
    _ = (Finset.sum Finset.univ profile.eigenvalue - profile.eigenvalue i) /
          ((n + 1 : Nat) : ℝ) := by
            rw [principalEigenSum_univ_erase_eq_total_sub profile i]

/-- Integral-valued weighted second moments over all but one coordinate. -/
theorem weightedSecondMoment_integral_sum_erase_eq_remainder_div {n : Nat}
    (P : SphereMomentProfile (n + 1))
    (profile : Prim.LinearAlgebra.PrincipalProfile (n + 1)) (i : Prim.Idx (n + 1)) :
    Finset.sum (Finset.univ.erase i)
        (fun j => profile.eigenvalue j * ∫ ω, (P.O ω j) ^ (2 : Nat) ∂ P.μ) =
      (Finset.sum Finset.univ profile.eigenvalue - profile.eigenvalue i) /
        ((n + 1 : Nat) : ℝ) := by
  calc
    Finset.sum (Finset.univ.erase i)
        (fun j => profile.eigenvalue j * ∫ ω, (P.O ω j) ^ (2 : Nat) ∂ P.μ)
        = principalEigenSum profile (Finset.univ.erase i) / ((n + 1 : Nat) : ℝ) := by
            exact P.weightedSecondMoment_integral_sum_eq_principalEigenSum_div profile
              (Finset.univ.erase i)
    _ = (Finset.sum Finset.univ profile.eigenvalue - profile.eigenvalue i) /
          ((n + 1 : Nat) : ℝ) := by
            rw [principalEigenSum_univ_erase_eq_total_sub profile i]

/--
Weighted complement-coordinate second moments, represented by a genuine
`SphereMomentProfile (n + 1)` and embedded into ambient dimension `n + 2` with
`selected.succAbove`.
-/
theorem weightedCoordSecondMoment_sum_succAbove_eq_remainder_div {n : Nat}
    (P : SphereMomentProfile (n + 1))
    (profile : Prim.LinearAlgebra.PrincipalProfile (n + 2))
    (selected : Prim.Idx (n + 2)) :
    Finset.sum Finset.univ
        (fun i : Prim.Idx (n + 1) =>
          profile.eigenvalue (selected.succAbove i) * P.coordSecondMoment i) =
      (Finset.sum Finset.univ profile.eigenvalue - profile.eigenvalue selected) /
        ((n + 1 : Nat) : ℝ) := by
  calc
    Finset.sum Finset.univ
        (fun i : Prim.Idx (n + 1) =>
          profile.eigenvalue (selected.succAbove i) * P.coordSecondMoment i) =
        Finset.sum Finset.univ
          (fun i : Prim.Idx (n + 1) =>
            profile.eigenvalue (selected.succAbove i) *
              ((1 : ℝ) / ((n + 1 : Nat) : ℝ))) := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          rw [P.coordSecondMoment_eq_inv i]
    _ =
        Finset.sum Finset.univ
          (fun i : Prim.Idx (n + 1) => profile.eigenvalue (selected.succAbove i)) *
            ((1 : ℝ) / ((n + 1 : Nat) : ℝ)) := by
          rw [Finset.sum_mul]
    _ =
        Finset.sum (Finset.univ.erase selected) profile.eigenvalue *
            ((1 : ℝ) / ((n + 1 : Nat) : ℝ)) := by
          rw [sum_univ_erase_eq_sum_succAbove selected profile.eigenvalue]
    _ =
      (Finset.sum Finset.univ profile.eigenvalue - profile.eigenvalue selected) /
        ((n + 1 : Nat) : ℝ) := by
          rw [show Finset.sum (Finset.univ.erase selected) profile.eigenvalue =
              Finset.sum Finset.univ profile.eigenvalue - profile.eigenvalue selected from
            principalEigenSum_univ_erase_eq_total_sub profile selected]
          ring

/--
Integral-valued version of the embedded complement-coordinate second-moment
identity.
-/
theorem weightedSecondMoment_integral_sum_succAbove_eq_remainder_div {n : Nat}
    (P : SphereMomentProfile (n + 1))
    (profile : Prim.LinearAlgebra.PrincipalProfile (n + 2))
    (selected : Prim.Idx (n + 2)) :
    Finset.sum Finset.univ
        (fun i : Prim.Idx (n + 1) =>
          profile.eigenvalue (selected.succAbove i) *
            ∫ ω, (P.O ω i) ^ (2 : Nat) ∂ P.μ) =
      (Finset.sum Finset.univ profile.eigenvalue - profile.eigenvalue selected) /
        ((n + 1 : Nat) : ℝ) := by
  calc
    Finset.sum Finset.univ
        (fun i : Prim.Idx (n + 1) =>
          profile.eigenvalue (selected.succAbove i) *
            ∫ ω, (P.O ω i) ^ (2 : Nat) ∂ P.μ) =
        Finset.sum Finset.univ
          (fun i : Prim.Idx (n + 1) =>
            profile.eigenvalue (selected.succAbove i) * P.coordSecondMoment i) := by
          refine Finset.sum_congr rfl ?_
          intro i _hi
          rw [P.secondMoment_formula i]
    _ =
      (Finset.sum Finset.univ profile.eigenvalue - profile.eigenvalue selected) /
        ((n + 1 : Nat) : ℝ) := by
          exact P.weightedCoordSecondMoment_sum_succAbove_eq_remainder_div profile selected

/--
Scaled integral-valued complement second moments.  This is the form used after
fixing one coordinate to `ω`: the remaining angular radius contributes the
factor `scale`.
-/
theorem weightedScaledSecondMoment_integral_sum_succAbove_eq_remainder_div_mul {n : Nat}
    (P : SphereMomentProfile (n + 1))
    (profile : Prim.LinearAlgebra.PrincipalProfile (n + 2))
    (selected : Prim.Idx (n + 2)) (scale : ℝ) :
    Finset.sum Finset.univ
        (fun i : Prim.Idx (n + 1) =>
          profile.eigenvalue (selected.succAbove i) *
            (scale * ∫ ω, (P.O ω i) ^ (2 : Nat) ∂ P.μ)) =
      ((Finset.sum Finset.univ profile.eigenvalue - profile.eigenvalue selected) /
          ((n + 1 : Nat) : ℝ)) * scale := by
  calc
    Finset.sum Finset.univ
        (fun i : Prim.Idx (n + 1) =>
          profile.eigenvalue (selected.succAbove i) *
            (scale * ∫ ω, (P.O ω i) ^ (2 : Nat) ∂ P.μ)) =
        scale *
          Finset.sum Finset.univ
            (fun i : Prim.Idx (n + 1) =>
              profile.eigenvalue (selected.succAbove i) *
                ∫ ω, (P.O ω i) ^ (2 : Nat) ∂ P.μ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i _hi
          ring
    _ =
        scale *
          ((Finset.sum Finset.univ profile.eigenvalue - profile.eigenvalue selected) /
            ((n + 1 : Nat) : ℝ)) := by
          rw [P.weightedSecondMoment_integral_sum_succAbove_eq_remainder_div profile selected]
    _ =
      ((Finset.sum Finset.univ profile.eigenvalue - profile.eigenvalue selected) /
          ((n + 1 : Nat) : ℝ)) * scale := by
          ring

/-- All coordinate second moments equal the zeroth one when the dimension is nonempty. -/
theorem coordSecondMoment_eq_zeroIndex {n : Nat} (P : SphereMomentProfile (n + 1))
    (i : Prim.Idx (n + 1)) :
    P.coordSecondMoment i = P.coordSecondMoment 0 :=
  P.secondMoment_const i 0

end SphereMomentProfile

/--
Algebraic second-moment profile on the complement of one selected coordinate.

This is the local spherical calculation used by the one-coordinate conditioning
step: once a coordinate is fixed, the remaining coordinates are treated
symmetrically and their total second-moment mass is `scale`.
-/
structure ComplementMomentProfile (d : Nat) where
  selected : Prim.Idx d
  scale : ℝ
  coordSecondMoment : Prim.Idx d → ℝ
  secondMoment_const_on_complement :
    ∀ {j k}, j ≠ selected → k ≠ selected → coordSecondMoment j = coordSecondMoment k
  secondMoment_sum_complement :
    Finset.sum (Finset.univ.erase selected) coordSecondMoment = scale

namespace ComplementMomentProfile

variable {d : Nat} (P : ComplementMomentProfile d)

/-- Canonical complement profile with constant second moment on the complement. -/
noncomputable def ofConstantComplement {n : Nat} (selected : Prim.Idx (n + 2))
    (scale : ℝ) : ComplementMomentProfile (n + 2) where
  selected := selected
  scale := scale
  coordSecondMoment := fun _ => scale / ((n + 1 : Nat) : ℝ)
  secondMoment_const_on_complement := by
    intro j k hj hk
    rfl
  secondMoment_sum_complement := by
    have hcard : (Finset.univ.erase selected).card = n + 1 := by
      simp
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have hden_pos : (0 : ℝ) < ((n + 1 : Nat) : ℝ) := by
      exact_mod_cast Nat.succ_pos n
    field_simp [hden_pos.ne']

@[simp] theorem ofConstantComplement_selected {n : Nat}
    (selected : Prim.Idx (n + 2)) (scale : ℝ) :
    (ofConstantComplement selected scale).selected = selected := rfl

@[simp] theorem ofConstantComplement_scale {n : Nat}
    (selected : Prim.Idx (n + 2)) (scale : ℝ) :
    (ofConstantComplement selected scale).scale = scale := rfl

@[simp] theorem ofConstantComplement_coordSecondMoment {n : Nat}
    (selected : Prim.Idx (n + 2)) (scale : ℝ) (j : Prim.Idx (n + 2)) :
    (ofConstantComplement selected scale).coordSecondMoment j =
      scale / ((n + 1 : Nat) : ℝ) := rfl

/-- In the canonical constant-complement profile, each complement coordinate has
the expected value `scale / (n + 1)`. -/
theorem ofConstantComplement_coordSecondMoment_eq_scale_div {n : Nat}
    (selected : Prim.Idx (n + 2)) (scale : ℝ) {j : Prim.Idx (n + 2)} :
    (ofConstantComplement selected scale).coordSecondMoment j =
      scale / ((n + 1 : Nat) : ℝ) := by
  rfl

/-- Membership in the complement set is exactly being different from the selected index. -/
theorem mem_complement_iff (j : Prim.Idx d) :
    j ∈ (Finset.univ.erase P.selected) ↔ j ≠ P.selected := by
  simp

/-- Any two complement-coordinate second moments agree. -/
theorem coordSecondMoment_eq_of_ne {j k : Prim.Idx d}
    (hj : j ≠ P.selected) (hk : k ≠ P.selected) :
    P.coordSecondMoment j = P.coordSecondMoment k :=
  P.secondMoment_const_on_complement hj hk

/-- The complement contains `n + 1` coordinates in ambient dimension `n + 2`. -/
theorem complement_card {n : Nat} (P : ComplementMomentProfile (n + 2)) :
    (Finset.univ.erase P.selected).card = n + 1 := by
  simp

/-- Rewriting the complement second-moment sum using any complement coordinate. -/
theorem secondMoment_sum_complement_eq_card_mul {n : Nat}
    (P : ComplementMomentProfile (n + 2)) {j : Prim.Idx (n + 2)}
    (hj : j ≠ P.selected) :
    Finset.sum (Finset.univ.erase P.selected) P.coordSecondMoment =
      ((n + 1 : Nat) : ℝ) * P.coordSecondMoment j := by
  rw [Finset.sum_congr rfl]
  · rw [Finset.sum_const, P.complement_card, nsmul_eq_mul]
  · intro k hk
    exact P.coordSecondMoment_eq_of_ne ((P.mem_complement_iff k).1 hk) hj

/-- Each complement coordinate has second moment `scale / (n + 1)`. -/
theorem coordSecondMoment_eq_scale_div {n : Nat}
    (P : ComplementMomentProfile (n + 2)) {j : Prim.Idx (n + 2)}
    (hj : j ≠ P.selected) :
    P.coordSecondMoment j = P.scale / ((n + 1 : Nat) : ℝ) := by
  have hsum : ((n + 1 : Nat) : ℝ) * P.coordSecondMoment j = P.scale := by
    rw [← P.secondMoment_sum_complement_eq_card_mul hj, P.secondMoment_sum_complement]
  have hcard_pos : (0 : ℝ) < ((n + 1 : Nat) : ℝ) := by
    exact_mod_cast Nat.succ_pos n
  have hcard_ne : ((n + 1 : Nat) : ℝ) ≠ 0 := ne_of_gt hcard_pos
  apply (eq_div_iff hcard_ne).2
  simpa [mul_comm] using hsum

/-- Weighted complement second moments collapse to the complement eigenvalue sum
times the common complement second moment. -/
theorem weightedCoordSecondMoment_sum_complement_eq_principalEigenSum_mul {n : Nat}
    (P : ComplementMomentProfile (n + 2))
    (profile : Prim.LinearAlgebra.PrincipalProfile (n + 2)) :
    Finset.sum (Finset.univ.erase P.selected)
        (fun j => profile.eigenvalue j * P.coordSecondMoment j) =
      principalEigenSum profile (Finset.univ.erase P.selected) *
        (P.scale / ((n + 1 : Nat) : ℝ)) := by
  calc
    Finset.sum (Finset.univ.erase P.selected)
        (fun j => profile.eigenvalue j * P.coordSecondMoment j)
        = Finset.sum (Finset.univ.erase P.selected)
            (fun j => profile.eigenvalue j * (P.scale / ((n + 1 : Nat) : ℝ))) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            rw [P.coordSecondMoment_eq_scale_div ((P.mem_complement_iff j).1 hj)]
    _ = principalEigenSum profile (Finset.univ.erase P.selected) *
          (P.scale / ((n + 1 : Nat) : ℝ)) := by
            rw [principalEigenSum, Finset.sum_mul]

/-- Weighted complement second moments in remainder-spectrum form. -/
theorem weightedCoordSecondMoment_sum_complement_eq_remainder_mul {n : Nat}
    (P : ComplementMomentProfile (n + 2))
    (profile : Prim.LinearAlgebra.PrincipalProfile (n + 2)) :
    Finset.sum (Finset.univ.erase P.selected)
        (fun j => profile.eigenvalue j * P.coordSecondMoment j) =
      (Finset.sum Finset.univ profile.eigenvalue - profile.eigenvalue P.selected) *
        (P.scale / ((n + 1 : Nat) : ℝ)) := by
  rw [P.weightedCoordSecondMoment_sum_complement_eq_principalEigenSum_mul profile,
    principalEigenSum_univ_erase_eq_total_sub profile P.selected]

/-- Weighted complement second moments in the paper's `(remainder / dimension) * scale` form. -/
theorem weightedCoordSecondMoment_sum_complement_eq_remainder_div_mul {n : Nat}
    (P : ComplementMomentProfile (n + 2))
    (profile : Prim.LinearAlgebra.PrincipalProfile (n + 2)) :
    Finset.sum (Finset.univ.erase P.selected)
        (fun j => profile.eigenvalue j * P.coordSecondMoment j) =
      ((Finset.sum Finset.univ profile.eigenvalue - profile.eigenvalue P.selected) /
          ((n + 1 : Nat) : ℝ)) * P.scale := by
  rw [P.weightedCoordSecondMoment_sum_complement_eq_remainder_mul profile]
  ring

/-- The canonical constant-complement profile yields the remainder-spectrum formula immediately. -/
theorem ofConstantComplement_weightedCoordSecondMoment_sum_eq_remainder_div_mul {n : Nat}
    (selected : Prim.Idx (n + 2)) (scale : ℝ)
    (profile : Prim.LinearAlgebra.PrincipalProfile (n + 2)) :
    Finset.sum (Finset.univ.erase selected)
        (fun j => profile.eigenvalue j *
          (ofConstantComplement selected scale).coordSecondMoment j) =
      ((Finset.sum Finset.univ profile.eigenvalue - profile.eigenvalue selected) /
          ((n + 1 : Nat) : ℝ)) * scale := by
  exact (ofConstantComplement selected scale).weightedCoordSecondMoment_sum_complement_eq_remainder_div_mul profile

end ComplementMomentProfile

end Prim.Geometry
