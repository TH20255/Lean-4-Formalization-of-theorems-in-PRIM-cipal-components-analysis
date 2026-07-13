import Prim.Elliptical.StochasticRepresentation.PCACoordinate.ConditionalSecondMoment.MeanZero
import Prim.Elliptical.Core.Quantile.RadialAngularMapExchangeSources.PermutationAction.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fintype

/-!
Permutation transport for fixed-cardinality PCA conditional second moments.

Strict positivity of the principal eigenvalues makes the scaled principal-box
event equivalent to the normalized event `|R O_i| <= q`. A radial/angular
permutation action can then transport the conditioned square moment between any
two pointed coordinate sets with the same cardinality and membership status.
-/

namespace Prim.Elliptical

open MeasureTheory

noncomputable section

namespace StochasticPCACoordinateMomentProfile

variable {d : Nat}

/-- The same event after cancelling strictly positive principal scales. -/
def normalizedPrincipalBoxEvent (P : StochasticPCACoordinateMomentProfile d)
    (I : Finset (Prim.Idx d)) : Set P.core.Ω :=
  {omega | ∀ i, i ∈ I -> |P.core.R omega * P.core.O omega i| <= P.q}

@[simp] theorem mem_normalizedPrincipalBoxEvent
    (P : StochasticPCACoordinateMomentProfile d)
    (I : Finset (Prim.Idx d)) (omega : P.core.Ω) :
    omega ∈ P.normalizedPrincipalBoxEvent I ↔
      ∀ i, i ∈ I -> |P.core.R omega * P.core.O omega i| <= P.q := by
  rfl

/-- The normalized principal-box event is measurable. -/
theorem measurableSet_normalizedPrincipalBoxEvent
    (P : StochasticPCACoordinateMomentProfile d)
    (I : Finset (Prim.Idx d)) :
    MeasurableSet (P.normalizedPrincipalBoxEvent I) := by
  change MeasurableSet {omega | ∀ i, i ∈ I ->
    |P.core.R omega * P.core.O omega i| <= P.q}
  have hmeas : MeasurableSet (⋂ i ∈ I,
      {omega | |P.core.R omega * P.core.O omega i| <= P.q}) := by
    exact I.measurableSet_biInter fun i _hi => by
      have hcoord : Measurable (fun omega =>
          P.core.R omega * P.core.O omega i) :=
        P.core.measurable_R.mul P.core.measurable_O.eval
      exact measurableSet_le (continuous_abs.measurable.comp hcoord) measurable_const
  convert hmeas using 1
  ext omega
  simp

/-- Principal-box events are measurable because the principal vector is measurable. -/
theorem measurableSet_principalBoxEvent
    (P : StochasticPCACoordinateMomentProfile d)
    (I : Finset (Prim.Idx d)) : MeasurableSet (P.principalBoxEvent I) := by
  change MeasurableSet {omega | ∀ i, i ∈ I ->
    |P.core.Y omega i| <= (P.core.principalBoxData P.q P.q_nonneg).q i}
  have hmeas : MeasurableSet (⋂ i ∈ I,
      {omega | |P.core.Y omega i| <=
        (P.core.principalBoxData P.q P.q_nonneg).q i}) := by
    exact I.measurableSet_biInter fun i _hi => by
      have hcoord : Measurable (fun omega => P.core.Y omega i) :=
        P.core.measurable_Y.eval
      exact measurableSet_le (continuous_abs.measurable.comp hcoord) measurable_const
  convert hmeas using 1
  ext omega
  simp

/-- Cancel one strictly positive principal scale in a box-coordinate inequality. -/
theorem principalBoxCoordinate_iff_normalized_of_rep
    (P : StochasticPCACoordinateMomentProfile d)
    (omega : P.core.Ω)
    (hrep : forall i,
      P.core.Y omega i =
        P.core.R omega * Real.sqrt (P.core.profile.eigenvalue i) * P.core.O omega i)
    (i : Prim.Idx d) (hpositive : 0 < P.core.profile.eigenvalue i) :
    |P.core.Y omega i| <= (P.core.principalBoxData P.q P.q_nonneg).q i ↔
      |P.core.R omega * P.core.O omega i| <= P.q := by
  have hsqrt : 0 < Real.sqrt (P.core.profile.eigenvalue i) :=
    Real.sqrt_pos.2 hpositive
  have habs :
      |P.core.R omega * Real.sqrt (P.core.profile.eigenvalue i) * P.core.O omega i| =
        Real.sqrt (P.core.profile.eigenvalue i) *
          |P.core.R omega * P.core.O omega i| := by
    simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    ring
  rw [hrep i]
  change
    |P.core.R omega * Real.sqrt (P.core.profile.eigenvalue i) * P.core.O omega i| <=
        Real.sqrt (P.core.profile.eigenvalue i) * P.q ↔ _
  rw [habs]
  exact mul_le_mul_iff_of_pos_left hsqrt

/-- Pointwise principal-box membership is the normalized radial/angular event. -/
theorem mem_principalBoxEvent_iff_normalized_of_rep
    (P : StochasticPCACoordinateMomentProfile d)
    (hpositive : forall i, 0 < P.core.profile.eigenvalue i)
    (omega : P.core.Ω)
    (hrep : forall i,
      P.core.Y omega i =
        P.core.R omega * Real.sqrt (P.core.profile.eigenvalue i) * P.core.O omega i)
    (I : Finset (Prim.Idx d)) :
    omega ∈ P.principalBoxEvent I ↔ omega ∈ P.normalizedPrincipalBoxEvent I := by
  simp only [principalBoxEvent, EllipticalCore.pcaPrincipalBoxEvent,
    Prim.Probability.CentralBoxData.mem_event, mem_normalizedPrincipalBoxEvent]
  constructor
  · intro h i hi
    exact (P.principalBoxCoordinate_iff_normalized_of_rep
      omega hrep i (hpositive i)).mp (h i hi)
  · intro h i hi
    exact (P.principalBoxCoordinate_iff_normalized_of_rep
      omega hrep i (hpositive i)).mpr (h i hi)

end StochasticPCACoordinateMomentProfile

namespace EllipticalPCACoordinateConditionalSecondMomentSource

variable {d : Nat} {P : StochasticPCACoordinateMomentProfile d} {k : Nat}

/-- Equal-cardinality coordinate sets are related by a permutation of all coordinates. -/
theorem exists_setPermutation
    {I J : Finset (Prim.Idx d)} (hcard : I.card = J.card) :
    ∃ sigma : Equiv.Perm (Prim.Idx d), I.image sigma = J := by
  classical
  let e : I ≃ J := Finset.equivOfCardEq hcard
  let sigma : Equiv.Perm (Prim.Idx d) := e.extendSubtype
  refine ⟨sigma, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    exact e.extendSubtype_mem y hy
  · rw [Finset.card_image_of_injective I sigma.injective, hcard]

/--
Extend an equivalence of selected subtypes to a coordinate permutation that
maps one selected set to the other and sends a prescribed selected point to a
prescribed selected point.
-/
theorem exists_pointedPermutation_of_mem
    {I J : Finset (Prim.Idx d)} (hcard : I.card = J.card)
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

/-- The pointed-permutation construction for points outside both selected sets. -/
theorem exists_pointedPermutation_of_not_mem
    {I J : Finset (Prim.Idx d)} (hcard : I.card = J.card)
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

/--
A radial/angular permutation action transports normalized principal-box events
and coordinate-square integrands.  Unlike principal-box transport, this
statement does not require a strictly positive spectrum.
-/
theorem exists_normalizedPrincipalBoxPermutationTransport
    (Hperm : EllipticalCore.RadialAngularPermutationActionSource P.core)
    (sigma : Equiv.Perm (Prim.Idx d)) (I : Finset (Prim.Idx d)) :
    exists tau : MeasurableEquiv P.core.Ω P.core.Ω,
      MeasurePreserving tau P.core.μ P.core.μ ∧
        Filter.EventuallyEq (ae P.core.μ)
          (Set.preimage tau (P.normalizedPrincipalBoxEvent I))
          (P.normalizedPrincipalBoxEvent (I.image sigma)) ∧
        (∀ᵐ omega ∂ P.core.μ, ∀ j : Prim.Idx d,
          P.radialAngularSq j (tau omega) =
            P.radialAngularSq (sigma j) omega) := by
  rcases Hperm.exists_action sigma with ⟨tau, htau, hR, hO⟩
  refine ⟨tau, htau, ?_, ?_⟩
  · filter_upwards [hR, hO] with omega hRomega hOomega
    apply propext
    change
      (∀ i, i ∈ I ->
        |P.core.R (tau omega) * P.core.O (tau omega) i| <= P.q) ↔
      ∀ l, l ∈ I.image sigma ->
        |P.core.R omega * P.core.O omega l| <= P.q
    constructor
    · intro h l hl
      rcases Finset.mem_image.mp hl with ⟨i, hi, rfl⟩
      have hcoord := h i hi
      rw [hRomega, congrFun hOomega i] at hcoord
      exact hcoord
    · intro h i hi
      have hcoord := h (sigma i) (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
      rw [hRomega, congrFun hOomega i]
      exact hcoord
  · filter_upwards [hR, hO] with omega hRomega hOomega j
    simp only [StochasticPCACoordinateMomentProfile.radialAngularSq,
      EllipticalCore.radialAngularSq]
    rw [hRomega, congrFun hOomega j]

/-- Conditional coordinate-square moments on normalized boxes are equivariant. -/
theorem normalizedConditionalRadialAngularSqMoment_image
    (Hperm : EllipticalCore.RadialAngularPermutationActionSource P.core)
    (sigma : Equiv.Perm (Prim.Idx d)) (I : Finset (Prim.Idx d))
    (j : Prim.Idx d) :
    (∫ omega, P.radialAngularSq (sigma j) omega ∂
        Prim.Probability.condOn P.core.μ
          (P.normalizedPrincipalBoxEvent (I.image sigma))) =
      ∫ omega, P.radialAngularSq j omega ∂
        Prim.Probability.condOn P.core.μ
          (P.normalizedPrincipalBoxEvent I) := by
  rcases exists_normalizedPrincipalBoxPermutationTransport Hperm sigma I with
    ⟨tau, htau, hevent, hmoment⟩
  have htau_cond :
      MeasurePreserving tau
        (Prim.Probability.condOn P.core.μ
          (P.normalizedPrincipalBoxEvent (I.image sigma)))
        (Prim.Probability.condOn P.core.μ
          (P.normalizedPrincipalBoxEvent I)) :=
    Prim.Probability.measurePreserving_condOn_between_of_measurePreserving_of_preimage_ae_eq
      P.core.μ (P.normalizedPrincipalBoxEvent (I.image sigma))
      (P.normalizedPrincipalBoxEvent I)
      (P.measurableSet_normalizedPrincipalBoxEvent I) tau htau hevent
  have hmoment_cond :
      (fun omega => P.radialAngularSq j (tau omega)) =ᵐ[
        Prim.Probability.condOn P.core.μ
          (P.normalizedPrincipalBoxEvent (I.image sigma))]
        (fun omega => P.radialAngularSq (sigma j) omega) :=
    Prim.Probability.ae_eq_condOn_of_ae_eq P.core.μ
      (P.normalizedPrincipalBoxEvent (I.image sigma))
      (hmoment.mono fun _omega homega => homega j)
  calc
    (∫ omega, P.radialAngularSq (sigma j) omega ∂
        Prim.Probability.condOn P.core.μ
          (P.normalizedPrincipalBoxEvent (I.image sigma))) =
        ∫ omega, P.radialAngularSq j (tau omega) ∂
          Prim.Probability.condOn P.core.μ
            (P.normalizedPrincipalBoxEvent (I.image sigma)) := by
      exact integral_congr_ae hmoment_cond.symm
    _ = ∫ omega, P.radialAngularSq j omega ∂
          Prim.Probability.condOn P.core.μ
            (P.normalizedPrincipalBoxEvent I) := by
      exact htau_cond.integral_comp' (P.radialAngularSq j)

/--
A radial/angular permutation action transports principal-box events and the
coordinate-square integrand through any coordinate permutation.
-/
theorem exists_principalBoxPermutationTransport
    (Hperm : EllipticalCore.RadialAngularPermutationActionSource P.core)
    (hpositive : forall i, 0 < P.core.profile.eigenvalue i)
    (sigma : Equiv.Perm (Prim.Idx d)) (I : Finset (Prim.Idx d)) :
    exists tau : MeasurableEquiv P.core.Ω P.core.Ω,
      MeasurePreserving tau P.core.μ P.core.μ ∧
        Filter.EventuallyEq (ae P.core.μ)
          (Set.preimage tau (P.principalBoxEvent I))
          (P.principalBoxEvent (I.image sigma)) ∧
        (∀ᵐ omega ∂ P.core.μ, ∀ j : Prim.Idx d,
          P.radialAngularSq j (tau omega) =
            P.radialAngularSq (sigma j) omega) := by
  rcases Hperm.exists_action sigma with ⟨tau, htau, hR, hO⟩
  refine ⟨tau, htau, ?_, ?_⟩
  · have hrep_tau := htau.quasiMeasurePreserving.ae P.core.principal_rep
    filter_upwards [hrep_tau, P.core.principal_rep, hR, hO] with
      omega hrep_tau_omega hrep_omega hRomega hOomega
    apply propext
    change (tau omega ∈ P.principalBoxEvent I) ↔
      omega ∈ P.principalBoxEvent (I.image sigma)
    rw [P.mem_principalBoxEvent_iff_normalized_of_rep
      hpositive (tau omega) hrep_tau_omega I]
    rw [P.mem_principalBoxEvent_iff_normalized_of_rep
      hpositive omega hrep_omega (I.image sigma)]
    simp only [StochasticPCACoordinateMomentProfile.mem_normalizedPrincipalBoxEvent]
    constructor
    · intro h l hl
      rcases Finset.mem_image.mp hl with ⟨i, hi, rfl⟩
      have hcoord := h i hi
      rw [hRomega, congrFun hOomega i] at hcoord
      exact hcoord
    · intro h i hi
      have hcoord := h (sigma i) (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
      rw [hRomega, congrFun hOomega i]
      exact hcoord
  · filter_upwards [hR, hO] with omega hRomega hOomega j
    simp only [StochasticPCACoordinateMomentProfile.radialAngularSq,
      EllipticalCore.radialAngularSq]
    rw [hRomega, congrFun hOomega j]

/-- Equal-cardinality principal boxes have equal probability under permutation symmetry. -/
theorem principalBoxEvent_measure_eq_of_card_eq
    (Hperm : EllipticalCore.RadialAngularPermutationActionSource P.core)
    (hpositive : ∀ i, 0 < P.core.profile.eigenvalue i)
    {I J : Finset (Prim.Idx d)} (hcard : I.card = J.card) :
    P.core.μ (P.principalBoxEvent I) = P.core.μ (P.principalBoxEvent J) := by
  rcases exists_setPermutation hcard with ⟨sigma, hsigma⟩
  rcases exists_principalBoxPermutationTransport Hperm hpositive sigma I with
    ⟨tau, htau, hevent, _hmoment⟩
  rw [hsigma] at hevent
  calc
    P.core.μ (P.principalBoxEvent I) =
        P.core.μ (tau ⁻¹' P.principalBoxEvent I) := by
      exact (htau.measure_preimage
        (P.measurableSet_principalBoxEvent I).nullMeasurableSet).symm
    _ = P.core.μ (P.principalBoxEvent J) := measure_congr hevent

/-- Conditional radial/angular square moments are equivariant under images. -/
theorem conditionalRadialAngularSqMoment_image
    (Hperm : EllipticalCore.RadialAngularPermutationActionSource P.core)
    (hpositive : forall i, 0 < P.core.profile.eigenvalue i)
    (sigma : Equiv.Perm (Prim.Idx d)) (I : Finset (Prim.Idx d))
    (j : Prim.Idx d) :
    P.conditionalRadialAngularSqMoment (I.image sigma) (sigma j) =
      P.conditionalRadialAngularSqMoment I j := by
  rcases exists_principalBoxPermutationTransport Hperm hpositive sigma I with
    ⟨tau, htau, hevent, hmoment⟩
  have htau_cond :
      MeasurePreserving tau
        (Prim.Probability.condOn P.core.μ
          (P.principalBoxEvent (I.image sigma)))
        (Prim.Probability.condOn P.core.μ (P.principalBoxEvent I)) :=
    Prim.Probability.measurePreserving_condOn_between_of_measurePreserving_of_preimage_ae_eq
      P.core.μ (P.principalBoxEvent (I.image sigma)) (P.principalBoxEvent I)
      (P.measurableSet_principalBoxEvent I) tau htau hevent
  have hmoment_cond :
      (fun omega => P.radialAngularSq j (tau omega)) =ᵐ[
        Prim.Probability.condOn P.core.μ
          (P.principalBoxEvent (I.image sigma))]
        (fun omega => P.radialAngularSq (sigma j) omega) :=
    Prim.Probability.ae_eq_condOn_of_ae_eq P.core.μ
      (P.principalBoxEvent (I.image sigma))
      (hmoment.mono fun _omega homega => homega j)
  calc
    P.conditionalRadialAngularSqMoment (I.image sigma) (sigma j) =
        ∫ omega, P.radialAngularSq j (tau omega) ∂
          Prim.Probability.condOn P.core.μ
            (P.principalBoxEvent (I.image sigma)) := by
      exact integral_congr_ae hmoment_cond.symm
    _ = P.conditionalRadialAngularSqMoment I j := by
      exact htau_cond.integral_comp' (P.radialAngularSq j)

/-- All selected pointed boxes of the same cardinality have the same square moment. -/
theorem conditionalRadialAngularSqMoment_eq_of_mem
    (Hperm : EllipticalCore.RadialAngularPermutationActionSource P.core)
    (hpositive : forall i, 0 < P.core.profile.eigenvalue i)
    {I J : Finset (Prim.Idx d)} (hcard : I.card = J.card)
    {i j : Prim.Idx d} (hi : i ∈ I) (hj : j ∈ J) :
    P.conditionalRadialAngularSqMoment I i =
      P.conditionalRadialAngularSqMoment J j := by
  rcases exists_pointedPermutation_of_mem hcard hi hj with
    ⟨sigma, himage, hsigma⟩
  simpa [himage, hsigma] using
    (conditionalRadialAngularSqMoment_image Hperm hpositive sigma I i).symm

/-- All unselected pointed boxes of the same cardinality have the same square moment. -/
theorem conditionalRadialAngularSqMoment_eq_of_not_mem
    (Hperm : EllipticalCore.RadialAngularPermutationActionSource P.core)
    (hpositive : forall i, 0 < P.core.profile.eigenvalue i)
    {I J : Finset (Prim.Idx d)} (hcard : I.card = J.card)
    {i j : Prim.Idx d} (hi : i ∉ I) (hj : j ∉ J) :
    P.conditionalRadialAngularSqMoment I i =
      P.conditionalRadialAngularSqMoment J j := by
  rcases exists_pointedPermutation_of_not_mem hcard hi hj with
    ⟨sigma, himage, hsigma⟩
  simpa [himage, hsigma] using
    (conditionalRadialAngularSqMoment_image Hperm hpositive sigma I i).symm

/--
Construct the fixed-cardinality source from permutation and sign-flip actions,
one selected scalar anchor, and one unselected scalar anchor. Anchors are only
required when the corresponding branch is inhabited.
-/
noncomputable def ofPermutationAndSignFlipActionsAndAnchors
    (hpositive : forall i, 0 < P.core.profile.eigenvalue i)
    (Hperm : EllipticalCore.RadialAngularPermutationActionSource P.core)
    (Hflip : EllipticalCore.RadialAngularSignFlipActionSource P.core)
    (hcoeff : P.b - P.a <= 0)
    (hmem_anchor : k ≠ 0 ->
      exists J : Finset (Prim.Idx d), exists j : Prim.Idx d,
        J.card = k ∧ j ∈ J ∧
          P.conditionalRadialAngularSqMoment J j = P.b)
    (hnot_anchor : k ≠ d ->
      exists J : Finset (Prim.Idx d), exists j : Prim.Idx d,
        J.card = k ∧ j ∉ J ∧
          P.conditionalRadialAngularSqMoment J j = P.a) :
    EllipticalPCACoordinateConditionalSecondMomentSource P k where
  coeff_nonpos := hcoeff
  mean_zero := by
    intro I _hI j
    exact principalBox_mean_zero_of_radialAngularSignFlipAction Hflip I j
  weightedSecondMoment_mem := by
    intro I hI j hj
    have hk : k ≠ 0 := by
      intro hk
      have hIempty : I = ∅ := Finset.card_eq_zero.mp (hI.trans hk)
      subst I
      simp at hj
    rcases hmem_anchor hk with ⟨J, l, hJ, hl, hanchor⟩
    have heq : P.conditionalRadialAngularSqMoment I j =
        P.conditionalRadialAngularSqMoment J l :=
      conditionalRadialAngularSqMoment_eq_of_mem Hperm hpositive
        (hI.trans hJ.symm) hj hl
    change P.core.profile.eigenvalue j *
        P.conditionalRadialAngularSqMoment I j =
      P.b * P.core.profile.eigenvalue j
    rw [heq, hanchor]
    exact mul_comm _ _
  weightedSecondMoment_not_mem := by
    intro I hI j hj
    have hk : k ≠ d := by
      intro hk
      have hIuniv : I = Finset.univ := by
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ I)
        simp [hI, hk]
      apply hj
      rw [hIuniv]
      simp
    rcases hnot_anchor hk with ⟨J, l, hJ, hl, hanchor⟩
    have heq : P.conditionalRadialAngularSqMoment I j =
        P.conditionalRadialAngularSqMoment J l :=
      conditionalRadialAngularSqMoment_eq_of_not_mem Hperm hpositive
        (hI.trans hJ.symm) hj hl
    change P.core.profile.eigenvalue j *
        P.conditionalRadialAngularSqMoment I j =
      P.a * P.core.profile.eigenvalue j
    rw [heq, hanchor]
    exact mul_comm _ _

end EllipticalPCACoordinateConditionalSecondMomentSource

end


end Prim.Elliptical
