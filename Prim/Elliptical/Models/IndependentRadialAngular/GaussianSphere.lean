import Prim.Elliptical.Models.IndependentRadialAngular.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
The non-atomic spherical law obtained by normalizing independent standard
Gaussian coordinates.
-/

namespace Prim.Elliptical.IndependentRadialAngularModel.GaussianSphere

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

variable {d : Nat}

/-- Product law of `d` independent standard real Gaussian coordinates. -/
def measure (d : Nat) : Measure (Prim.Vec d) :=
  Measure.pi fun _ : Fin d => gaussianReal 0 1

instance (d : Nat) : IsProbabilityMeasure (measure d) := by
  unfold measure
  infer_instance

instance standardGaussian_isOpenPosMeasure :
    (gaussianReal 0 1).IsOpenPosMeasure where
  open_pos U hU hne := by
    intro hzero
    have hvolume : volume U = 0 :=
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero) hzero
    exact hU.measure_ne_zero volume hne hvolume

instance (d : Nat) : (measure d).IsOpenPosMeasure := by
  unfold measure
  infer_instance

instance [NeZero d] : NoAtoms (measure d) := by
  letI : forall _ : Fin d, NoAtoms (gaussianReal 0 1) :=
    fun _ => noAtoms_gaussianReal one_ne_zero
  unfold measure
  infer_instance

/-- Euclidean radius of a raw Gaussian coordinate vector. -/
def radius (x : Prim.Vec d) : Real :=
  Real.sqrt (∑ i, (x i) ^ (2 : Nat))

/-- Normalize a raw Gaussian vector; its value at zero is immaterial a.e. -/
def angular (x : Prim.Vec d) : Prim.Vec d :=
  fun i => x i / radius x

theorem measurable_radius : Measurable (radius (d := d)) := by
  unfold radius
  exact (Finset.measurable_sum _ (by fun_prop)).sqrt

theorem measurable_angular : Measurable (angular (d := d)) := by
  exact measurable_pi_lambda _ fun i =>
    (measurable_pi_apply i).div measurable_radius

theorem sum_sq_pos {x : Prim.Vec d} (hx : x ≠ 0) :
    0 < ∑ i, (x i) ^ (2 : Nat) := by
  have hexists : exists i, x i ≠ 0 := by
    contrapose! hx
    funext i
    exact hx i
  obtain ⟨i, hi⟩ := hexists
  exact Finset.sum_pos' (fun j _ => sq_nonneg (x j))
    ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

theorem angular_unit_sphere_of_ne_zero {x : Prim.Vec d} (hx : x ≠ 0) :
    ∑ i, (angular x i) ^ (2 : Nat) = 1 := by
  have hsum_nonneg : 0 <= ∑ i, (x i) ^ (2 : Nat) :=
    Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  have hsum_ne : (∑ i, (x i) ^ (2 : Nat)) ≠ 0 :=
    ne_of_gt (sum_sq_pos hx)
  calc
    ∑ i, (angular x i) ^ (2 : Nat) =
        (∑ i, (x i) ^ (2 : Nat)) / (radius x) ^ (2 : Nat) := by
      simp_rw [angular, div_pow]
      rw [Finset.sum_div]
    _ = (∑ i, (x i) ^ (2 : Nat)) / (∑ i, (x i) ^ (2 : Nat)) := by
      rw [radius, Real.sq_sqrt hsum_nonneg]
    _ = 1 := div_self hsum_ne

theorem ae_ne_zero [NeZero d] :
    ∀ᵐ x ∂measure d, x ≠ 0 := by
  letI : NoAtoms (gaussianReal 0 1) := noAtoms_gaussianReal one_ne_zero
  have hcoord := Measure.ae_eval_ne
    (fun _ : Fin d => gaussianReal 0 1) (0 : Fin d) 0
  filter_upwards [hcoord] with x hx
  intro hzero
  apply hx
  simp [hzero]

theorem angular_unit_sphere [NeZero d] :
    ∀ᵐ x ∂measure d, ∑ i, (angular x i) ^ (2 : Nat) = 1 := by
  filter_upwards [ae_ne_zero (d := d)] with x hx
  exact angular_unit_sphere_of_ne_zero hx

/-- Positive coordinate-axis vector used to witness a spherical cap. -/
def axis (i : Fin d) : Prim.Vec d :=
  fun j => if j = i then 1 else 0

@[simp] theorem radius_axis (i : Fin d) : radius (axis i) = 1 := by
  simp [radius, axis]

@[simp] theorem angular_axis (i : Fin d) : angular (axis i) i = 1 := by
  simp [angular, axis]

theorem continuous_radius : Continuous (radius (d := d)) := by
  unfold radius
  fun_prop

theorem continuousAt_angular_axis (i : Fin d) :
    ContinuousAt (fun x => angular x i) (axis i) := by
  apply (continuous_apply i).continuousAt.div continuous_radius.continuousAt
  simp

/-- Every positive spherical coordinate cap has positive Gaussian-direction mass. -/
theorem positive_cap_ne_zero (i : Fin d) :
    measure d {x | (1 / 2 : Real) < angular x i} ≠ 0 := by
  have hcap_nhds : {x | (1 / 2 : Real) < angular x i} ∈ nhds (axis i) := by
    have htarget : Set.Ioi (1 / 2 : Real) ∈ nhds (angular (axis i) i) := by
      rw [angular_axis]
      exact isOpen_Ioi.mem_nhds (by norm_num)
    exact (continuousAt_angular_axis i).preimage_mem_nhds htarget
  rcases mem_nhds_iff.mp hcap_nhds with ⟨U, hUsub, hUopen, haxis⟩
  intro hzero
  exact hUopen.measure_ne_zero (measure d) ⟨axis i, haxis⟩
    (measure_mono_null hUsub hzero)

/-- Relabel raw Gaussian coordinates by a coordinate permutation. -/
def permutationEquiv (sigma : Equiv.Perm (Fin d)) :
    MeasurableEquiv (Prim.Vec d) (Prim.Vec d) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin d => Real) sigma.symm

@[simp] theorem permutationEquiv_apply
    (sigma : Equiv.Perm (Fin d)) (x : Prim.Vec d) (j : Fin d) :
    permutationEquiv sigma x j = x (sigma j) := by
  simpa [permutationEquiv] using
    MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : Fin d => Real) sigma.symm x (sigma j)

theorem measurePreserving_permutationEquiv (sigma : Equiv.Perm (Fin d)) :
    MeasurePreserving (permutationEquiv sigma) (measure d) (measure d) := by
  refine ⟨(permutationEquiv sigma).measurable, ?_⟩
  simpa [measure] using
    Measure.pi_map_piCongrLeft sigma.symm
      (fun _ : Fin d => gaussianReal 0 1)

theorem radius_permutationEquiv
    (sigma : Equiv.Perm (Fin d)) (x : Prim.Vec d) :
    radius (permutationEquiv sigma x) = radius x := by
  unfold radius
  congr 1
  simpa only [permutationEquiv_apply] using
    Equiv.sum_comp sigma (fun i => (x i) ^ (2 : Nat))

theorem angular_permutation
    (sigma : Equiv.Perm (Fin d)) (x : Prim.Vec d) :
    angular (permutationEquiv sigma x) =
      EllipticalCore.angularPerm (d := d) sigma (angular x) := by
  ext j
  simp [angular, radius_permutationEquiv, EllipticalCore.angularPerm]

/-- Strict spherical cap at the positive cutoff `1/2`. -/
def cap (i : Fin d) : Set (Prim.Vec d) :=
  {x | (1 / 2 : Real) < angular x i}

theorem measurableSet_cap (i : Fin d) : MeasurableSet (cap i) := by
  exact measurableSet_lt measurable_const
    ((measurable_pi_apply i).comp measurable_angular)

/-- Common positive mass of the coordinate caps. -/
def tailMass [NeZero d] : Real :=
  (measure d (cap (0 : Fin d))).toReal

theorem tailMass_pos [NeZero d] : 0 < tailMass (d := d) := by
  exact ENNReal.toReal_pos (positive_cap_ne_zero (0 : Fin d)) (measure_ne_top _ _)

theorem measure_cap_eq [NeZero d] (i : Fin d) :
    measure d (cap i) = measure d (cap (0 : Fin d)) := by
  let sigma : Equiv.Perm (Fin d) := Equiv.swap (0 : Fin d) i
  have hpre : permutationEquiv sigma ⁻¹' cap (0 : Fin d) = cap i := by
    ext x
    change (1 / 2 : Real) < angular (permutationEquiv sigma x) 0 ↔
      (1 / 2 : Real) < angular x i
    rw [angular_permutation]
    simp [EllipticalCore.angularPerm, sigma]
  have hmeasure := (measurePreserving_permutationEquiv sigma).measure_preimage
    (measurableSet_cap (0 : Fin d)).nullMeasurableSet
  rwa [hpre] at hmeasure

theorem tailMass_le_angular_tail [NeZero d] (i : Fin d) :
    ENNReal.ofReal (tailMass (d := d)) <=
      measure d {x | (1 / 2 : Real) <= angular x i} := by
  calc
    ENNReal.ofReal (tailMass (d := d)) = measure d (cap (0 : Fin d)) := by
      exact ENNReal.ofReal_toReal (measure_ne_top _ _)
    _ = measure d (cap i) := (measure_cap_eq i).symm
    _ <= measure d {x | (1 / 2 : Real) <= angular x i} := by
      apply measure_mono
      intro x hx
      change (1 / 2 : Real) < angular x i at hx
      exact hx.le

/-- Flip one raw Gaussian coordinate. -/
def signFlip (i : Fin d) (x : Prim.Vec d) : Prim.Vec d :=
  fun j => if j = i then -x j else x j

@[simp] theorem signFlip_apply (i j : Fin d) (x : Prim.Vec d) :
    signFlip i x j = if j = i then -x j else x j := rfl

theorem measurable_signFlip (i : Fin d) : Measurable (signFlip i) := by
  exact measurable_pi_iff.2 fun j => by
    by_cases h : j = i
    · subst j
      simp only [signFlip_apply, if_pos]
      have hi : Measurable (fun x : Prim.Vec d => x i) := measurable_pi_apply i
      exact hi.neg
    · simp only [signFlip_apply, h]
      show Measurable (fun x : Prim.Vec d => x j)
      exact measurable_pi_apply j

theorem signFlip_involutive (i : Fin d) : Function.Involutive (signFlip i) := by
  intro x
  funext j
  by_cases h : j = i <;> simp [signFlip, h]

def signFlipEquiv (i : Fin d) :
    MeasurableEquiv (Prim.Vec d) (Prim.Vec d) where
  toFun := signFlip i
  invFun := signFlip i
  left_inv := signFlip_involutive i
  right_inv := signFlip_involutive i
  measurable_toFun := measurable_signFlip i
  measurable_invFun := measurable_signFlip i

@[simp] theorem signFlipEquiv_apply
    (i j : Fin d) (x : Prim.Vec d) :
    signFlipEquiv i x j = if j = i then -x j else x j := by
  rfl

theorem measurePreserving_signFlipEquiv (i : Fin d) :
    MeasurePreserving (signFlipEquiv i) (measure d) (measure d) := by
  refine ⟨(signFlipEquiv i).measurable, ?_⟩
  have hmap :
      (measure d).map (fun x j => if j = i then -x j else x j) = measure d := by
    rw [measure]
    calc
      (Measure.pi fun _ : Fin d => gaussianReal 0 1).map
          (fun x j => if j = i then -x j else x j) =
          Measure.pi (fun j =>
            (gaussianReal 0 1).map (fun x => if j = i then -x else x)) := by
        simpa only using
          (Measure.pi_map_pi
            (μ := fun _ : Fin d => gaussianReal 0 1)
            (f := fun j : Fin d => fun x : Real => if j = i then -x else x)
            (fun j => by
              by_cases h : j = i
              · simp only [h, if_pos]
                exact measurable_id.neg.aemeasurable
              · simp only [h]
                exact measurable_id.aemeasurable))
      _ = Measure.pi fun _ : Fin d => gaussianReal 0 1 := by
        congr 1
        funext j
        by_cases h : j = i
        · simp [h, gaussianReal_map_neg]
        · simp [h]
  have hfun : (signFlipEquiv i : Prim.Vec d -> Prim.Vec d) =
      fun x j => if j = i then -x j else x j := by
    funext x j
    exact signFlipEquiv_apply i j x
  rw [hfun]
  exact hmap

theorem radius_signFlipEquiv (i : Fin d) (x : Prim.Vec d) :
    radius (signFlipEquiv i x) = radius x := by
  simp [radius]

theorem angular_signFlip (i : Fin d) (x : Prim.Vec d) :
    angular (signFlipEquiv i x) =
      EllipticalCore.angularSignFlip (d := d) i (angular x) := by
  ext j
  by_cases h : j = i
  · subst j
    simp [angular, radius_signFlipEquiv, EllipticalCore.angularSignFlip, neg_div]
  · simp [angular, radius_signFlipEquiv, EllipticalCore.angularSignFlip, h]

/-- Concrete non-atomic spherical angular source. -/
noncomputable def source [NeZero d] : AngularSource d where
  Ω := Prim.Vec d
  instMeasurableSpace := inferInstance
  μ := measure d
  probability := inferInstance
  O := angular
  measurable_O := measurable_angular
  unit_sphere := angular_unit_sphere
  cutoff := 1 / 2
  cutoff_nonneg := by norm_num
  tailAlpha := tailMass
  tailAlpha_pos := tailMass_pos
  upper_tail_mass := tailMass_le_angular_tail
  exists_perm_action := by
    intro sigma
    exact ⟨permutationEquiv sigma, measurePreserving_permutationEquiv sigma,
      Filter.Eventually.of_forall (angular_permutation sigma)⟩
  exists_signFlip_action := by
    intro i
    exact ⟨signFlipEquiv i, measurePreserving_signFlipEquiv i,
      Filter.Eventually.of_forall (angular_signFlip i)⟩

/-- The concrete angular source is carried by a non-atomic sample measure. -/
theorem source_noAtoms [NeZero d] : NoAtoms (source (d := d)).μ := by
  change NoAtoms (measure d)
  infer_instance

@[simp] theorem source_cutoff [NeZero d] :
    (source (d := d)).cutoff = 1 / 2 := rfl

end

end Prim.Elliptical.IndependentRadialAngularModel.GaussianSphere
