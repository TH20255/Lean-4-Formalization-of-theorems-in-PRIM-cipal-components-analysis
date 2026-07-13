import Prim.Elliptical.StochasticRepresentation.PCACoordinate.ConditionalSecondMoment.EffectiveRank
import Prim.Probability.ConditionalMeasure.ExchangeableTruncation

/-!
The sign of the PCA-coordinate conditional second-moment coefficient.

For one selected coordinate `j` and one unselected coordinate `l`, swap the two
coordinates.  The original and swapped principal-box indicators agree on all
other coordinates.  Averaging their moment differences leaves a pointwise
nonnegative integrand, because the selected event truncates `R * O_j` while the
swapped event truncates `R * O_l`.
-/

namespace Prim.Elliptical

open MeasureTheory

noncomputable section

namespace StochasticPCACoordinateMomentProfile

variable {d : Nat}

/-- A finite radial second moment controls every radial/angular coordinate square. -/
theorem integrable_radialAngularSq
    (P : StochasticPCACoordinateMomentProfile d)
    (hradial : Integrable (fun omega => (P.core.R omega) ^ (2 : Nat)) P.core.μ)
    (j : Prim.Idx d) :
    Integrable (P.radialAngularSq j) P.core.μ := by
  apply hradial.mono
  · exact
      ((P.core.measurable_R.pow_const (2 : Nat)).mul
        ((P.core.measurable_O.eval).pow_const (2 : Nat))).aestronglyMeasurable
  · filter_upwards [P.core.angular_unit_sphere] with omega hsphere
    have hcoord_le_sum :
        (P.core.O omega j) ^ (2 : Nat) <=
          ∑ i, (P.core.O omega i) ^ (2 : Nat) := by
      exact Finset.single_le_sum (fun i _hi => sq_nonneg (P.core.O omega i))
        (Finset.mem_univ j)
    have hcoord_le_one : (P.core.O omega j) ^ (2 : Nat) <= 1 := by
      simpa [hsphere] using hcoord_le_sum
    have hR_nonneg : 0 <= (P.core.R omega) ^ (2 : Nat) := sq_nonneg _
    have hO_nonneg : 0 <= (P.core.O omega j) ^ (2 : Nat) := sq_nonneg _
    simp only [radialAngularSq, EllipticalCore.radialAngularSq, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hR_nonneg hO_nonneg), abs_of_nonneg hR_nonneg]
    exact mul_le_of_le_one_right hR_nonneg hcoord_le_one

end StochasticPCACoordinateMomentProfile

namespace EllipticalPCACoordinateConditionalSecondMomentSource

variable {d : Nat} {P : StochasticPCACoordinateMomentProfile d} {k : Nat}

/--
Within one normalized box, a selected coordinate has no larger `R^2 O_j^2`
conditional moment than an unselected coordinate.
-/
theorem normalizedConditionalRadialAngularSqMoment_le_of_mem_not_mem
    (Hperm : EllipticalCore.RadialAngularPermutationActionSource P.core)
    (hradial : Integrable (fun omega => (P.core.R omega) ^ (2 : Nat)) P.core.μ)
    (I : Finset (Prim.Idx d)) {j l : Prim.Idx d}
    (hj : j ∈ I) (hl : l ∉ I) :
    (∫ omega, P.radialAngularSq j omega ∂
        Prim.Probability.condOn P.core.μ
          (P.normalizedPrincipalBoxEvent I)) <=
      ∫ omega, P.radialAngularSq l omega ∂
        Prim.Probability.condOn P.core.μ
          (P.normalizedPrincipalBoxEvent I) := by
  let sigma : Equiv.Perm (Prim.Idx d) := Equiv.swap j l
  rcases Hperm.exists_action sigma with ⟨tau, htau, hR, hO⟩
  let s : Set P.core.Ω := P.normalizedPrincipalBoxEvent I
  let f : P.core.Ω -> Real := P.radialAngularSq j
  let g : P.core.Ω -> Real := P.radialAngularSq l
  have hs : MeasurableSet s := P.measurableSet_normalizedPrincipalBoxEvent I
  have hf : Integrable f P.core.μ := P.integrable_radialAngularSq hradial j
  have hg : Integrable g P.core.μ := P.integrable_radialAngularSq hradial l
  have hsymm :
      ∀ᵐ omega ∂ P.core.μ,
        0 <=
          s.indicator (fun x => g x - f x) omega +
            s.indicator (fun x => g x - f x) (tau omega) := by
    filter_upwards [hR, hO] with omega hRomega hOomega
    have hfj : f (tau omega) = g omega := by
      simp only [f, g, StochasticPCACoordinateMomentProfile.radialAngularSq,
        EllipticalCore.radialAngularSq]
      rw [hRomega, congrFun hOomega j]
      simp [sigma]
    have hgl : g (tau omega) = f omega := by
      simp only [f, g, StochasticPCACoordinateMomentProfile.radialAngularSq,
        EllipticalCore.radialAngularSq]
      rw [hRomega, congrFun hOomega l]
      simp [sigma]
    by_cases homega : omega ∈ s
    · by_cases htauomega : tau omega ∈ s
      · rw [Set.indicator_of_mem homega, Set.indicator_of_mem htauomega,
          hfj, hgl]
        linarith
      · rw [Set.indicator_of_mem homega, Set.indicator_of_notMem htauomega]
        have hjbound :
            |P.core.R omega * P.core.O omega j| <= P.q := by
          exact homega j hj
        have hlbound :
            ¬ |P.core.R omega * P.core.O omega l| <= P.q := by
          intro hlbound
          apply htauomega
          intro i hi
          rw [hRomega, congrFun hOomega i]
          by_cases hij : i = j
          · subst i
            simpa [sigma] using hlbound
          · have hil : i ≠ l := by
              intro hil
              subst i
              exact hl hi
            have hsigma_i : sigma i = i := by
              exact Equiv.swap_apply_of_ne_of_ne hij hil
            rw [hsigma_i]
            exact homega i hi
        have hsq :
            (P.core.R omega * P.core.O omega j) ^ (2 : Nat) <
              (P.core.R omega * P.core.O omega l) ^ (2 : Nat) :=
          sq_lt_sq.mpr (lt_of_le_of_lt hjbound (lt_of_not_ge hlbound))
        have hfg : f omega < g omega := by
          simpa [f, g, StochasticPCACoordinateMomentProfile.radialAngularSq,
            EllipticalCore.radialAngularSq, mul_pow] using hsq
        linarith
    · by_cases htauomega : tau omega ∈ s
      · rw [Set.indicator_of_notMem homega, Set.indicator_of_mem htauomega,
          hfj, hgl]
        have hlbound :
            |P.core.R omega * P.core.O omega l| <= P.q := by
          have := htauomega j hj
          rw [hRomega, congrFun hOomega j] at this
          simpa [sigma] using this
        have hjbound :
            ¬ |P.core.R omega * P.core.O omega j| <= P.q := by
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
            have hi_tau := htauomega i hi
            rw [hRomega, congrFun hOomega i] at hi_tau
            have hsigma_i : sigma i = i := by
              exact Equiv.swap_apply_of_ne_of_ne hij hil
            rw [hsigma_i] at hi_tau
            exact hi_tau
        have hsq :
            (P.core.R omega * P.core.O omega l) ^ (2 : Nat) <
              (P.core.R omega * P.core.O omega j) ^ (2 : Nat) :=
          sq_lt_sq.mpr (lt_of_le_of_lt hlbound (lt_of_not_ge hjbound))
        have hgf : g omega < f omega := by
          simpa [f, g, StochasticPCACoordinateMomentProfile.radialAngularSq,
            EllipticalCore.radialAngularSq, mul_pow] using hsq
        linarith
      · rw [Set.indicator_of_notMem homega,
          Set.indicator_of_notMem htauomega]
        simp
  have hnormalized :
      (∫ omega, f omega ∂ Prim.Probability.condOn P.core.μ s) <=
        ∫ omega, g omega ∂ Prim.Probability.condOn P.core.μ s :=
    Prim.Probability.condOn_integral_le_of_measurePreserving_symmetrization
      P.core.μ s hs tau htau f g hf hg hsymm
  exact hnormalized

/--
Within one semidefinite principal box, a coordinate selected by the effective
positive-coordinate event has no larger square moment than a coordinate
outside that event.
-/
theorem conditionalRadialAngularSqMoment_le_of_effective_mem_not_mem
    (Hperm : EllipticalCore.RadialAngularPermutationActionSource P.core)
    (hradial : Integrable (fun omega => (P.core.R omega) ^ (2 : Nat)) P.core.μ)
    (I : Finset (Prim.Idx d)) {j l : Prim.Idx d}
    (hj : j ∈ P.positiveSelectedCoordinates I)
    (hl : l ∉ P.positiveSelectedCoordinates I) :
    P.conditionalRadialAngularSqMoment I j <=
      P.conditionalRadialAngularSqMoment I l := by
  change
    (∫ omega, P.radialAngularSq j omega ∂
        Prim.Probability.condOn P.core.μ (P.principalBoxEvent I)) <=
      ∫ omega, P.radialAngularSq l omega ∂
        Prim.Probability.condOn P.core.μ (P.principalBoxEvent I)
  rw [P.condOn_principalBox_eq_normalized_positiveSelected I]
  exact normalizedConditionalRadialAngularSqMoment_le_of_mem_not_mem
    Hperm hradial (P.positiveSelectedCoordinates I) hj hl

/--
Under a strictly positive spectrum, the effective comparison specializes to
ordinary selected and unselected coordinates.
-/
theorem conditionalRadialAngularSqMoment_le_of_mem_not_mem
    (hpositive : ∀ i, 0 < P.core.profile.eigenvalue i)
    (Hperm : EllipticalCore.RadialAngularPermutationActionSource P.core)
    (hradial : Integrable (fun omega => (P.core.R omega) ^ (2 : Nat)) P.core.μ)
    (I : Finset (Prim.Idx d)) {j l : Prim.Idx d}
    (hj : j ∈ I) (hl : l ∉ I) :
    P.conditionalRadialAngularSqMoment I j <=
      P.conditionalRadialAngularSqMoment I l := by
  have hevent :
      P.principalBoxEvent I =ᵐ[P.core.μ] P.normalizedPrincipalBoxEvent I := by
    filter_upwards [P.core.principal_rep] with omega hrep
    exact propext (P.mem_principalBoxEvent_iff_normalized_of_rep
      hpositive omega hrep I)
  change
    (∫ omega, P.radialAngularSq j omega ∂
        Prim.Probability.condOn P.core.μ (P.principalBoxEvent I)) <=
      ∫ omega, P.radialAngularSq l omega ∂
        Prim.Probability.condOn P.core.μ (P.principalBoxEvent I)
  rw [Prim.Probability.condOn_congr_set P.core.μ hevent]
  exact normalizedConditionalRadialAngularSqMoment_le_of_mem_not_mem
    Hperm hradial I hj hl

/--
Construct the interior fixed-cardinality source without assuming the sign of
`b-a`.  Once both membership branches are inhabited, the selected and
unselected anchors together with the exchange comparison force `b <= a`.
-/
noncomputable def ofPermutationAndSignFlipActionsAndTwoAnchors
    (hpositive : ∀ i, 0 < P.core.profile.eigenvalue i)
    (Hperm : EllipticalCore.RadialAngularPermutationActionSource P.core)
    (Hflip : EllipticalCore.RadialAngularSignFlipActionSource P.core)
    (hradial : Integrable (fun omega => (P.core.R omega) ^ (2 : Nat)) P.core.μ)
    (hmem_anchor :
      ∃ J : Finset (Prim.Idx d), ∃ j : Prim.Idx d,
        J.card = k ∧ j ∈ J ∧
          P.conditionalRadialAngularSqMoment J j = P.b)
    (hnot_anchor :
      ∃ J : Finset (Prim.Idx d), ∃ j : Prim.Idx d,
        J.card = k ∧ j ∉ J ∧
          P.conditionalRadialAngularSqMoment J j = P.a) :
    EllipticalPCACoordinateConditionalSecondMomentSource P k := by
  rcases hmem_anchor with ⟨J, j, hJ, hj, hj_anchor⟩
  rcases hnot_anchor with ⟨K, l, hK, hl, hl_anchor⟩
  have hK_pos : 0 < K.card := by
    rw [hK, ← hJ]
    exact Finset.card_pos.mpr ⟨j, hj⟩
  rcases Finset.card_pos.mp hK_pos with ⟨m, hm⟩
  have hselected :
      P.conditionalRadialAngularSqMoment K m =
        P.conditionalRadialAngularSqMoment J j :=
    conditionalRadialAngularSqMoment_eq_of_mem Hperm hpositive
      (hK.trans hJ.symm) hm hj
  have hcompare :
      P.conditionalRadialAngularSqMoment K m <=
        P.conditionalRadialAngularSqMoment K l :=
    conditionalRadialAngularSqMoment_le_of_mem_not_mem
      hpositive Hperm hradial K hm hl
  have hcoeff : P.b - P.a <= 0 := by
    rw [hselected, hj_anchor, hl_anchor] at hcompare
    linarith
  exact ofPermutationAndSignFlipActionsAndAnchors
    hpositive Hperm Hflip hcoeff
    (fun _ => ⟨J, j, hJ, hj, hj_anchor⟩)
    (fun _ => ⟨K, l, hK, hl, hl_anchor⟩)

/--
Construct the fixed-cardinality source directly from one representative
selected/unselected pair.  The profile coefficients are defined by those two
moments, so the only analytic finiteness input is the radial second moment;
permutation symmetry propagates the representative values and proves their
ordering.
-/
noncomputable def ofRepresentativeMomentsAndPermutationSignFlipActions
    (E : EllipticalCore d) (q : Real) (q_nonneg : 0 <= q)
    (I : Finset (Prim.Idx d)) (hI : I.card = k)
    (selected unselected : Prim.Idx d)
    (hselected : selected ∈ I) (hunselected : unselected ∉ I)
    (hpositive : ∀ i, 0 < E.profile.eigenvalue i)
    (Hperm : EllipticalCore.RadialAngularPermutationActionSource E)
    (Hflip : EllipticalCore.RadialAngularSignFlipActionSource E)
    (hradial : Integrable (fun omega => (E.R omega) ^ (2 : Nat)) E.μ) :
    EllipticalPCACoordinateConditionalSecondMomentSource
      (StochasticPCACoordinateMomentProfile.ofRepresentativeMoments
        E q q_nonneg I selected unselected) k := by
  let P := StochasticPCACoordinateMomentProfile.ofRepresentativeMoments
    E q q_nonneg I selected unselected
  change EllipticalPCACoordinateConditionalSecondMomentSource P k
  apply ofPermutationAndSignFlipActionsAndTwoAnchors
      (P := P)
      (hpositive := by simpa [P] using hpositive)
      (Hperm := by simpa [P] using Hperm)
      (Hflip := by simpa [P] using Hflip)
      (hradial := by simpa [P] using hradial)
  · refine ⟨I, selected, hI, hselected, ?_⟩
    rfl
  · refine ⟨I, unselected, hI, hunselected, ?_⟩
    rfl

end EllipticalPCACoordinateConditionalSecondMomentSource

end

end Prim.Elliptical
