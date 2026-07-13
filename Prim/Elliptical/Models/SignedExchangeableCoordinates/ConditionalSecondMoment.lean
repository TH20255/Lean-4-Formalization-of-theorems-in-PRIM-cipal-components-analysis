import Prim.Elliptical.Models.SignedExchangeableCoordinates.Actions
import Prim.Elliptical.StochasticRepresentation.PCACoordinate.PointedPermutation

/-!
Fixed-cardinality conditional second moments for signed-exchangeable coordinates.

Permutation symmetry identifies all selected moments and all unselected
moments. Swapping one selected and one unselected coordinate then proves that
the selected coefficient is no larger than the unselected coefficient.
-/

namespace Prim.Elliptical.SignedExchangeableCoordinates.Model

open MeasureTheory

noncomputable section

variable {d : Nat} (M : Model d)

/-- Principal-coordinate conditional squares are scaled standardized squares. -/
theorem conditionalSqMoment_eq_eigenvalue_mul
    (q : Real) (hq : 0 <= q) (I : Finset (Prim.Idx d)) (j : Prim.Idx d) :
    ({ core := M.core, q := q, q_nonneg := hq, a := 0, b := 0 } :
        DistributionalPCACoordinateMomentProfile d).conditionalSqMoment I j =
      M.profile.eigenvalue j * M.conditionalStandardizedSqMoment q I j := by
  unfold DistributionalPCACoordinateMomentProfile.conditionalSqMoment
  unfold DistributionalPCACoordinateMomentProfile.principalBoxEvent
  rw [show M.core.peelSetEvent q I = M.normalizedBoxEvent q I from
    M.principalBoxEvent_eq_normalizedBoxEvent q I]
  change
    (∫ omega, M.Y omega j * M.Y omega j ∂
      Prim.Probability.condOn M.μ (M.normalizedBoxEvent q I)) =
      M.profile.eigenvalue j *
        (∫ omega, M.standardizedSq j omega ∂
          Prim.Probability.condOn M.μ (M.normalizedBoxEvent q I))
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun omega => by
    simp only [standardizedSq, Y]
    have hsqrt := Real.sq_sqrt (le_of_lt (M.eigenvalue_pos j))
    nlinarith

/--
Within one central box, a selected standardized coordinate has no larger
conditional square moment than an unselected coordinate.
-/
theorem conditionalStandardizedSqMoment_le_of_mem_not_mem
    (q : Real) (I : Finset (Prim.Idx d)) {j l : Prim.Idx d}
    (hj : j ∈ I) (hl : l ∉ I) :
    M.conditionalStandardizedSqMoment q I j <=
      M.conditionalStandardizedSqMoment q I l := by
  let sigma : Equiv.Perm (Prim.Idx d) := Equiv.swap j l
  let tau := M.permutationEquiv sigma
  let s : Set (M.Ω) := M.normalizedBoxEvent q I
  let f : M.Ω -> Real := M.standardizedSq j
  let g : M.Ω -> Real := M.standardizedSq l
  have hs : MeasurableSet s := M.measurableSet_normalizedBoxEvent q I
  have htau : MeasurePreserving tau M.μ M.μ :=
    M.permutation_measurePreserving sigma
  have hf : Integrable f M.μ := M.integrable_standardizedSq j
  have hg : Integrable g M.μ := M.integrable_standardizedSq l
  have hsymm :
      ∀ᵐ omega ∂M.μ,
        0 <= s.indicator (fun x => g x - f x) omega +
          s.indicator (fun x => g x - f x) (tau omega) := by
    filter_upwards with omega
    have hfj : f (tau omega) = g omega := by
      simp [f, g, tau, sigma, standardizedSq]
    have hgl : g (tau omega) = f omega := by
      simp [f, g, tau, sigma, standardizedSq]
    by_cases homega : omega ∈ s
    · by_cases htauomega : tau omega ∈ s
      · rw [Set.indicator_of_mem homega, Set.indicator_of_mem htauomega,
          hfj, hgl]
        linarith
      · rw [Set.indicator_of_mem homega, Set.indicator_of_notMem htauomega]
        have hjbound : |M.standardizedZ omega j| <= q := homega j hj
        have hlbound : ¬ |M.standardizedZ omega l| <= q := by
          intro hlbound
          apply htauomega
          intro i hi
          change |M.standardizedZ (tau omega) i| <= q
          rw [show M.standardizedZ (tau omega) i = M.standardizedZ omega (sigma i) by
            simp [ tau]]
          by_cases hij : i = j
          · subst i
            simpa [sigma] using hlbound
          · have hil : i ≠ l := by
              intro hil
              subst i
              exact hl hi
            rw [Equiv.swap_apply_of_ne_of_ne hij hil]
            exact homega i hi
        have hsq : (M.standardizedZ omega j) ^ (2 : Nat) <
            (M.standardizedZ omega l) ^ (2 : Nat) :=
          sq_lt_sq.mpr (lt_of_le_of_lt hjbound (lt_of_not_ge hlbound))
        have hfg : f omega < g omega := by
          simpa [f, g, standardizedSq] using hsq
        linarith
    · by_cases htauomega : tau omega ∈ s
      · rw [Set.indicator_of_notMem homega, Set.indicator_of_mem htauomega,
          hfj, hgl]
        have hlbound : |M.standardizedZ omega l| <= q := by
          have h := htauomega j hj
          change |M.standardizedZ (tau omega) j| <= q at h
          simpa [ tau, sigma] using h
        have hjbound : ¬ |M.standardizedZ omega j| <= q := by
          intro hjbound
          apply homega
          intro i hi
          by_cases hij : i = j
          · subst i
            exact hjbound
          · have hil : i ≠ l := by
              intro hil
              subst i
              exact hl hi
            have h := htauomega i hi
            change |M.standardizedZ (tau omega) i| <= q at h
            simpa [ tau, sigma, Equiv.swap_apply_of_ne_of_ne hij hil] using h
        have hsq : (M.standardizedZ omega l) ^ (2 : Nat) <
            (M.standardizedZ omega j) ^ (2 : Nat) :=
          sq_lt_sq.mpr (lt_of_le_of_lt hlbound (lt_of_not_ge hjbound))
        have hgf : g omega < f omega := by
          simpa [f, g, standardizedSq] using hsq
        linarith
      · rw [Set.indicator_of_notMem homega, Set.indicator_of_notMem htauomega]
        simp
  exact Prim.Probability.condOn_integral_le_of_measurePreserving_symmetrization
    M.μ s hs tau htau f g hf hg hsymm

/-- Representative selected and unselected coefficients for an interior cardinality. -/
def momentProfile
    (q : Real) (hq : 0 <= q) (I : Finset (Prim.Idx d))
    (selected unselected : Prim.Idx d) :
    DistributionalPCACoordinateMomentProfile d where
  core := M.core
  q := q
  q_nonneg := hq
  a := M.conditionalStandardizedSqMoment q I unselected
  b := M.conditionalStandardizedSqMoment q I selected

@[simp] theorem momentProfile_core
    (q : Real) (hq : 0 <= q) (I : Finset (Prim.Idx d))
    (selected unselected : Prim.Idx d) :
    (M.momentProfile q hq I selected unselected).core = M.core := rfl

/-- Construct the generic fixed-cardinality source from one pointed box. -/
noncomputable def conditionalSecondMomentSource
    {k : Nat} (q : Real) (hq : 0 <= q)
    (I : Finset (Prim.Idx d)) (hI : I.card = k)
    (selected unselected : Prim.Idx d)
    (hselected : selected ∈ I) (hunselected : unselected ∉ I) :
    StochasticPCACoordinateConditionalSecondMomentSource
      (M.momentProfile q hq I selected unselected) k where
  coeff_nonpos := by
    have hle := M.conditionalStandardizedSqMoment_le_of_mem_not_mem
      q I hselected hunselected
    dsimp [momentProfile]
    linarith
  mean_zero := by
    intro J _hJ j
    simpa [momentProfile,
      DistributionalPCACoordinateMomentProfile.principalBoxEvent] using
      M.principalBox_mean_zero q J j
  rawSecondMoment_not_mem := by
    intro J hJ j hj
    rcases PCACoordinate.exists_pointedPermutation_of_not_mem
          (hI.trans hJ.symm)
          hunselected hj with ⟨sigma, hsigmaI, hsigmaPoint⟩
    have heq := M.conditionalStandardizedSqMoment_image sigma q I unselected
    rw [hsigmaI, hsigmaPoint] at heq
    rw [show (M.momentProfile q hq I selected unselected).conditionalSqMoment J j =
        M.profile.eigenvalue j * M.conditionalStandardizedSqMoment q J j by
      exact M.conditionalSqMoment_eq_eigenvalue_mul q hq J j]
    dsimp [momentProfile]
    rw [heq]
    ring
  rawSecondMoment_mem := by
    intro J hJ j hj
    rcases PCACoordinate.exists_pointedPermutation_of_mem
          (hI.trans hJ.symm)
          hselected hj with ⟨sigma, hsigmaI, hsigmaPoint⟩
    have heq := M.conditionalStandardizedSqMoment_image sigma q I selected
    rw [hsigmaI, hsigmaPoint] at heq
    rw [show (M.momentProfile q hq I selected unselected).conditionalSqMoment J j =
        M.profile.eigenvalue j * M.conditionalStandardizedSqMoment q J j by
      exact M.conditionalSqMoment_eq_eigenvalue_mul q hq J j]
    dsimp [momentProfile]
    rw [heq]
    ring

/-- For the full coordinate set, selected and unselected coefficients coincide. -/
def fullMomentProfile
    (q : Real) (hq : 0 <= q) (selected : Prim.Idx d) :
    DistributionalPCACoordinateMomentProfile d where
  core := M.core
  q := q
  q_nonneg := hq
  a := M.conditionalStandardizedSqMoment q Finset.univ selected
  b := M.conditionalStandardizedSqMoment q Finset.univ selected

/-- The full-cardinality source, whose unselected branch is vacuous. -/
noncomputable def fullConditionalSecondMomentSource
    (q : Real) (hq : 0 <= q) (selected : Prim.Idx d) :
    StochasticPCACoordinateConditionalSecondMomentSource
      (M.fullMomentProfile q hq selected) d where
  coeff_nonpos := by simp [fullMomentProfile]
  mean_zero := by
    intro I _hI j
    simpa [fullMomentProfile,
      DistributionalPCACoordinateMomentProfile.principalBoxEvent] using
      M.principalBox_mean_zero q I j
  rawSecondMoment_not_mem := by
    intro I hI j hj
    have hIuniv : I = Finset.univ :=
      Finset.eq_univ_of_card I (by simpa using hI)
    subst I
    simp at hj
  rawSecondMoment_mem := by
    intro I hI j hj
    have hIuniv : I = Finset.univ :=
      Finset.eq_univ_of_card I (by simpa using hI)
    subst I
    rcases PCACoordinate.exists_pointedPermutation_of_mem
        (show (Finset.univ : Finset (Prim.Idx d)).card = Finset.univ.card by rfl)
        (Finset.mem_univ selected) (Finset.mem_univ j) with
      ⟨sigma, _hsigmaI, hsigmaPoint⟩
    have heq := M.conditionalStandardizedSqMoment_image
      sigma q (Finset.univ : Finset (Prim.Idx d)) selected
    rw [Finset.image_univ_of_surjective sigma.surjective, hsigmaPoint] at heq
    rw [show (M.fullMomentProfile q hq selected).conditionalSqMoment Finset.univ j =
        M.profile.eigenvalue j *
          M.conditionalStandardizedSqMoment q Finset.univ j by
      exact M.conditionalSqMoment_eq_eigenvalue_mul q hq Finset.univ j]
    dsimp [fullMomentProfile]
    rw [heq]
    ring

/-- A profile together with its verified source at a fixed cardinality. -/
structure ConditionalSecondMomentPackage (q : Real) (k : Nat) where
  profile : DistributionalPCACoordinateMomentProfile d
  profile_core : profile.core = M.core
  profile_q : profile.q = q
  profile_a_nonneg : 0 <= profile.a
  profile_b_nonneg : 0 <= profile.b
  source : StochasticPCACoordinateConditionalSecondMomentSource profile k

/--
Every nonempty feasible cardinality has a conditional second-moment source.
The full-cardinality case is separated because its unselected branch is empty.
-/
noncomputable def conditionalSecondMomentPackage [NeZero d]
    (q : Real) (hq : 0 <= q) (k : Nat) (hk_pos : 0 < k) (hk_le : k <= d) :
    M.ConditionalSecondMomentPackage q k := by
  classical
  by_cases hk_full : k = d
  · subst k
    let selected : Prim.Idx d := ⟨0, NeZero.pos d⟩
    exact
      { profile := M.fullMomentProfile q hq selected
        profile_core := rfl
        profile_q := rfl
        profile_a_nonneg := M.conditionalStandardizedSqMoment_nonneg q Finset.univ selected
        profile_b_nonneg := M.conditionalStandardizedSqMoment_nonneg q Finset.univ selected
        source := M.fullConditionalSecondMomentSource q hq selected }
  · let I := Prim.LinearAlgebra.leadingIndexSet d k
    have hI : I.card = k := Prim.LinearAlgebra.leadingIndexSet_card hk_le
    have hI_nonempty : I.Nonempty := by
      apply Finset.card_pos.mp
      rw [hI]
      exact hk_pos
    let selected := Classical.choose hI_nonempty
    have hselected : selected ∈ I := Classical.choose_spec hI_nonempty
    have hk_lt : k < d := lt_of_le_of_ne hk_le hk_full
    have hI_ne_univ : I ≠ Finset.univ := by
      intro h
      have : d = k := by simpa [h] using hI
      exact hk_full this.symm
    have hexists_unselected : ∃ i, i ∉ I := by
      apply not_forall.mp
      intro hall
      exact hI_ne_univ (Finset.eq_univ_iff_forall.mpr hall)
    let unselected := Classical.choose hexists_unselected
    have hunselected : unselected ∉ I :=
      Classical.choose_spec hexists_unselected
    exact
      { profile := M.momentProfile q hq I selected unselected
        profile_core := rfl
        profile_q := rfl
        profile_a_nonneg := M.conditionalStandardizedSqMoment_nonneg q I unselected
        profile_b_nonneg := M.conditionalStandardizedSqMoment_nonneg q I selected
        source := M.conditionalSecondMomentSource q hq I hI selected unselected
          hselected hunselected }

end

end Prim.Elliptical.SignedExchangeableCoordinates.Model
