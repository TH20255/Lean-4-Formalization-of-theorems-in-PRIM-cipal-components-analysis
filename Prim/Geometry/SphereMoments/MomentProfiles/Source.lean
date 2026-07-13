import Prim.Geometry.SphereMoments.MomentProfiles.Core

open scoped BigOperators
open MeasureTheory

namespace Prim.Geometry

namespace SphereMomentProfile

variable {d : Nat} (P : SphereMomentProfile d)

/--
If a probability-space angular map is a.e. on the unit sphere, then the sum of
its coordinate second moments is one.

This is the measure-theoretic source of the `secondMoment_sum` field: the only
analytic inputs are coordinate-square integrability and the a.e. identity
`∑ i, O_i^2 = 1`.
-/
theorem secondMoment_integral_sum_eq_one_of_ae_unit
    {Ω : Type} [MeasurableSpace Ω] {d : Nat} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (O : Ω → Prim.Vec d)
    (hint : ∀ i : Prim.Idx d, Integrable (fun ω => (O ω i) ^ (2 : Nat)) μ)
    (hunit : ∀ᵐ ω ∂ μ,
      Finset.sum Finset.univ (fun i : Prim.Idx d => (O ω i) ^ (2 : Nat)) = 1) :
    Finset.sum Finset.univ
        (fun i : Prim.Idx d => ∫ ω, (O ω i) ^ (2 : Nat) ∂ μ) = 1 := by
  calc
    Finset.sum Finset.univ
        (fun i : Prim.Idx d => ∫ ω, (O ω i) ^ (2 : Nat) ∂ μ)
        = ∫ ω,
            Finset.sum Finset.univ
              (fun i : Prim.Idx d => (O ω i) ^ (2 : Nat)) ∂ μ := by
            rw [integral_finset_sum]
            intro i _hi
            exact hint i
    _ = ∫ _ω, (1 : ℝ) ∂ μ := by
            exact integral_congr_ae hunit
    _ = 1 := by
            simp

/--
A measure-preserving coordinate symmetry identifies two coordinate second
moments.

The hypothesis is stated on squared coordinates, so it covers both coordinate
permutations and sign changes.  This is the local source theorem for deriving
the `secondMoment_const` field from spherical coordinate symmetries.
-/
theorem secondMoment_integral_eq_of_measurePreserving_sq
    {Ω : Type} [MeasurableSpace Ω] {d : Nat} (μ : Measure Ω)
    (O : Ω → Prim.Vec d) (τ : MeasurableEquiv Ω Ω)
    (hτ : MeasurePreserving τ μ μ) (i j : Prim.Idx d)
    (hsq : ∀ᵐ ω ∂ μ, (O (τ ω) i) ^ (2 : Nat) = (O ω j) ^ (2 : Nat)) :
    (∫ ω, (O ω i) ^ (2 : Nat) ∂ μ) =
      ∫ ω, (O ω j) ^ (2 : Nat) ∂ μ := by
  have hcomp :
      (∫ ω, (O (τ ω) i) ^ (2 : Nat) ∂ μ) =
        ∫ ω, (O ω i) ^ (2 : Nat) ∂ μ :=
    hτ.integral_comp' (fun ω => (O ω i) ^ (2 : Nat))
  have hsq_int :
      (∫ ω, (O (τ ω) i) ^ (2 : Nat) ∂ μ) =
        ∫ ω, (O ω j) ^ (2 : Nat) ∂ μ :=
    integral_congr_ae hsq
  exact hcomp.symm.trans hsq_int

/--
Construct a spherical second-moment profile from the usual first-principles
probability facts: coordinate-square integrability, equality of coordinate
second moments, and a.e. unit norm.

The constructor removes the need to assume `secondMoment_sum` directly when a
future analytic proof has already established the underlying unit-sphere
identity.
-/
noncomputable def ofAEEqUnit
    {Ω : Type} [MeasurableSpace Ω] {d : Nat} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (O : Ω → Prim.Vec d)
    (measurable_O : Measurable O)
    (hint : ∀ i : Prim.Idx d, Integrable (fun ω => (O ω i) ^ (2 : Nat)) μ)
    (hconst :
      ∀ i j : Prim.Idx d,
        (∫ ω, (O ω i) ^ (2 : Nat) ∂ μ) =
          ∫ ω, (O ω j) ^ (2 : Nat) ∂ μ)
    (hunit : ∀ᵐ ω ∂ μ,
      Finset.sum Finset.univ (fun i : Prim.Idx d => (O ω i) ^ (2 : Nat)) = 1) :
    SphereMomentProfile d where
  Ω := Ω
  instMeasurableSpace := inferInstance
  μ := μ
  O := O
  measurable_O := measurable_O
  coordSecondMoment := fun i => ∫ ω, (O ω i) ^ (2 : Nat) ∂ μ
  secondMoment_formula := by
    intro i
    rfl
  secondMoment_const := hconst
  secondMoment_sum := by
    exact secondMoment_integral_sum_eq_one_of_ae_unit μ O hint hunit

/--
Construct a spherical second-moment profile from an a.e. unit-sphere angular map
and coordinate-square symmetries.

This packages the most useful first-principles source boundary currently used
by the spherical route: probability normalization gives total mass, while
measure-preserving coordinate symmetries give equality of coordinate second
moments.
-/
noncomputable def ofAEEqUnitOfSecondMomentSymmetry
    {Ω : Type} [MeasurableSpace Ω] {d : Nat} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (O : Ω → Prim.Vec d)
    (measurable_O : Measurable O)
    (hint : ∀ i : Prim.Idx d, Integrable (fun ω => (O ω i) ^ (2 : Nat)) μ)
    (hsymm :
      ∀ i j : Prim.Idx d,
        ∃ τ : MeasurableEquiv Ω Ω,
          MeasurePreserving τ μ μ ∧
            ∀ᵐ ω ∂ μ, (O (τ ω) i) ^ (2 : Nat) = (O ω j) ^ (2 : Nat))
    (hunit : ∀ᵐ ω ∂ μ,
      Finset.sum Finset.univ (fun i : Prim.Idx d => (O ω i) ^ (2 : Nat)) = 1) :
    SphereMomentProfile d :=
  ofAEEqUnit μ O measurable_O hint
    (fun i j => by
      rcases hsymm i j with ⟨τ, hτ, hsq⟩
      exact secondMoment_integral_eq_of_measurePreserving_sq μ O τ hτ i j hsq)
    hunit


end SphereMomentProfile

namespace ComplementMomentProfile

variable {d : Nat} (P : ComplementMomentProfile d)
/--
If a probability-space angular slice has a.e. complement-square mass `scale`,
then the sum of complement coordinate second moments is `scale`.

This is the complement analogue of
`SphereMomentProfile.secondMoment_integral_sum_eq_one_of_ae_unit`: it turns the
source-side identity on a fixed-coordinate slice into the
`secondMoment_sum_complement` field.
-/
theorem secondMoment_integral_sum_complement_eq_scale_of_ae
    {Ω : Type} [MeasurableSpace Ω] {d : Nat} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (O : Ω → Prim.Vec d) (selected : Prim.Idx d)
    (scale : ℝ)
    (hint :
      ∀ j : Prim.Idx d, j ≠ selected →
        Integrable (fun ω => (O ω j) ^ (2 : Nat)) μ)
    (hscale : ∀ᵐ ω ∂ μ,
      Finset.sum (Finset.univ.erase selected)
        (fun j : Prim.Idx d => (O ω j) ^ (2 : Nat)) = scale) :
    Finset.sum (Finset.univ.erase selected)
        (fun j : Prim.Idx d => ∫ ω, (O ω j) ^ (2 : Nat) ∂ μ) = scale := by
  calc
    Finset.sum (Finset.univ.erase selected)
        (fun j : Prim.Idx d => ∫ ω, (O ω j) ^ (2 : Nat) ∂ μ)
        = ∫ ω,
            Finset.sum (Finset.univ.erase selected)
              (fun j : Prim.Idx d => (O ω j) ^ (2 : Nat)) ∂ μ := by
            rw [integral_finset_sum]
            intro j hj
            exact hint j (by simpa using hj)
    _ = ∫ _ω, scale ∂ μ := by
            exact integral_congr_ae hscale
    _ = scale := by
            simp

/--
Build a complement moment profile from a probability-space fixed-coordinate
slice once the analytic source has proved complement-coordinate integrability,
equality of complement second moments, and the a.e. complement-square mass.
-/
noncomputable def ofAEComplementEqScale
    {Ω : Type} [MeasurableSpace Ω] {d : Nat} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (O : Ω → Prim.Vec d) (selected : Prim.Idx d)
    (scale : ℝ)
    (hint :
      ∀ j : Prim.Idx d, j ≠ selected →
        Integrable (fun ω => (O ω j) ^ (2 : Nat)) μ)
    (hconst :
      ∀ {j k : Prim.Idx d}, j ≠ selected → k ≠ selected →
        (∫ ω, (O ω j) ^ (2 : Nat) ∂ μ) =
          ∫ ω, (O ω k) ^ (2 : Nat) ∂ μ)
    (hscale : ∀ᵐ ω ∂ μ,
      Finset.sum (Finset.univ.erase selected)
        (fun j : Prim.Idx d => (O ω j) ^ (2 : Nat)) = scale) :
    ComplementMomentProfile d where
  selected := selected
  scale := scale
  coordSecondMoment := fun j => ∫ ω, (O ω j) ^ (2 : Nat) ∂ μ
  secondMoment_const_on_complement := by
    intro j k hj hk
    exact hconst hj hk
  secondMoment_sum_complement := by
    exact secondMoment_integral_sum_complement_eq_scale_of_ae
      μ O selected scale hint hscale

/--
Build a complement moment profile from a.e. complement-square mass and
measure-preserving square symmetries between all non-selected coordinates.

This is the most useful source form for the future conditional angular
distribution: once rotations/permutations of the complement slice are known to
preserve the conditional law, the equality of complement second moments is
derived automatically.
-/
noncomputable def ofAEComplementEqScaleOfSecondMomentSymmetry
    {Ω : Type} [MeasurableSpace Ω] {d : Nat} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (O : Ω → Prim.Vec d) (selected : Prim.Idx d)
    (scale : ℝ)
    (hint :
      ∀ j : Prim.Idx d, j ≠ selected →
        Integrable (fun ω => (O ω j) ^ (2 : Nat)) μ)
    (hsymm :
      ∀ {j k : Prim.Idx d}, j ≠ selected → k ≠ selected →
        ∃ τ : MeasurableEquiv Ω Ω,
          MeasurePreserving τ μ μ ∧
            ∀ᵐ ω ∂ μ, (O (τ ω) j) ^ (2 : Nat) =
              (O ω k) ^ (2 : Nat))
    (hscale : ∀ᵐ ω ∂ μ,
      Finset.sum (Finset.univ.erase selected)
        (fun j : Prim.Idx d => (O ω j) ^ (2 : Nat)) = scale) :
    ComplementMomentProfile d :=
  ofAEComplementEqScale μ O selected scale hint
    (fun {j k} hj hk => by
      rcases hsymm (j := j) (k := k) hj hk with ⟨τ, hτ, hsq⟩
      exact SphereMomentProfile.secondMoment_integral_eq_of_measurePreserving_sq
        μ O τ hτ j k hsq)
    hscale


end ComplementMomentProfile

end Prim.Geometry
