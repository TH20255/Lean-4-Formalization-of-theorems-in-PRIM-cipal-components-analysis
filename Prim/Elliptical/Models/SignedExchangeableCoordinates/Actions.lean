import Prim.Elliptical.Models.SignedExchangeableCoordinates.Moments
import Prim.Probability.ConditionalMeasure.ExchangeableTruncation

/-! Central-box transport under signed coordinate permutations. -/

namespace Prim.Elliptical.SignedExchangeableCoordinates.Model

open MeasureTheory

noncomputable section

variable {d : Nat} (M : Model d)

/-- Central box in standardized raw coordinates. -/
def normalizedBoxEvent (q : Real) (I : Finset (Prim.Idx d)) : Set M.Ω :=
  {omega | forall i, i ∈ I -> |M.standardizedZ omega i| <= q}

@[simp] theorem mem_normalizedBoxEvent
    {q : Real} {I : Finset (Prim.Idx d)} {omega : M.Ω} :
    omega ∈ M.normalizedBoxEvent q I <->
      forall i, i ∈ I -> |M.standardizedZ omega i| <= q := Iff.rfl

theorem measurableSet_normalizedBoxEvent (q : Real) (I : Finset (Prim.Idx d)) :
    MeasurableSet (M.normalizedBoxEvent q I) := by
  rw [show M.normalizedBoxEvent q I =
      Prim.Probability.peelEvent d M.standardizedZ (fun _ => q) I by rfl]
  rw [Prim.Probability.peelEvent_eq_preimage_peelTargetSet]
  exact (Prim.Probability.measurableSet_peelTargetSet d (fun _ => q) I).preimage
    M.measurable_standardizedZ

/-- Positive principal scales cancel from selected box inequalities. -/
theorem principalBoxEvent_eq_normalizedBoxEvent
    (q : Real) (I : Finset (Prim.Idx d)) :
    M.core.peelSetEvent q I = M.normalizedBoxEvent q I := by
  ext omega
  constructor
  · intro h i hi
    have hcoord := h i hi
    change
      |Real.sqrt (M.profile.eigenvalue i) * M.standardizedZ omega i| <=
        Real.sqrt (M.profile.eigenvalue i) * q at hcoord
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hcoord
    exact (mul_le_mul_iff_of_pos_left (Real.sqrt_pos.2 (M.eigenvalue_pos i))).mp hcoord
  · intro h i hi
    have hcoord := h i hi
    change
      |Real.sqrt (M.profile.eigenvalue i) * M.standardizedZ omega i| <=
        Real.sqrt (M.profile.eigenvalue i) * q
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_iff_of_pos_left (Real.sqrt_pos.2 (M.eigenvalue_pos i))).mpr hcoord

/-- Squared standardized coordinate integrand. -/
def standardizedSq (j : Prim.Idx d) (omega : M.Ω) : Real :=
  (M.standardizedZ omega j) ^ (2 : Nat)

noncomputable def conditionalStandardizedSqMoment
    (q : Real) (I : Finset (Prim.Idx d)) (j : Prim.Idx d) : Real :=
  ∫ omega, M.standardizedSq j omega ∂
    Prim.Probability.condOn M.μ (M.normalizedBoxEvent q I)

/-- Conditional standardized square moments are nonnegative. -/
theorem conditionalStandardizedSqMoment_nonneg
    (q : Real) (I : Finset (Prim.Idx d)) (j : Prim.Idx d) :
    0 <= M.conditionalStandardizedSqMoment q I j := by
  apply integral_nonneg
  intro omega
  exact sq_nonneg _

theorem integrable_standardizedSq (j : Prim.Idx d) :
    Integrable (M.standardizedSq j) M.μ := by
  simpa [standardizedSq] using M.integrable_standardizedZ_sq j

/-- A permutation transports a standardized box to the image coordinate set. -/
theorem permutation_preimage_normalizedBoxEvent
    (sigma : Equiv.Perm (Prim.Idx d)) (q : Real)
    (I : Finset (Prim.Idx d)) :
    (M.permutationEquiv sigma) ⁻¹' M.normalizedBoxEvent q I =
      M.normalizedBoxEvent q (I.image sigma) := by
  ext omega
  constructor
  · intro h l hl
    rcases Finset.mem_image.mp hl with ⟨i, hi, rfl⟩
    simpa using h i hi
  · intro h i hi
    have hcoord := h (sigma i) (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    simpa using hcoord

theorem standardizedSq_permutation
    (sigma : Equiv.Perm (Prim.Idx d)) (j : Prim.Idx d) (omega : M.Ω) :
    M.standardizedSq j (M.permutationEquiv sigma omega) =
      M.standardizedSq (sigma j) omega := by
  simp [standardizedSq]

/-- Conditional standardized square moments are permutation-equivariant. -/
theorem conditionalStandardizedSqMoment_image
    (sigma : Equiv.Perm (Prim.Idx d)) (q : Real)
    (I : Finset (Prim.Idx d)) (j : Prim.Idx d) :
    M.conditionalStandardizedSqMoment q (I.image sigma) (sigma j) =
      M.conditionalStandardizedSqMoment q I j := by
  let tau := M.permutationEquiv sigma
  have htau := M.permutation_measurePreserving sigma
  have hevent : Set.preimage tau (M.normalizedBoxEvent q I) =
      M.normalizedBoxEvent q (I.image sigma) :=
    M.permutation_preimage_normalizedBoxEvent sigma q I
  have htau_cond :
      MeasurePreserving tau
        (Prim.Probability.condOn M.μ (M.normalizedBoxEvent q (I.image sigma)))
        (Prim.Probability.condOn M.μ (M.normalizedBoxEvent q I)) :=
    Prim.Probability.measurePreserving_condOn_between_of_measurePreserving_of_preimage_ae_eq
      M.μ (M.normalizedBoxEvent q (I.image sigma))
      (M.normalizedBoxEvent q I) (M.measurableSet_normalizedBoxEvent q I)
      tau htau (Filter.Eventually.of_forall fun omega => by simp [hevent])
  calc
    M.conditionalStandardizedSqMoment q (I.image sigma) (sigma j) =
        ∫ omega, M.standardizedSq j (tau omega) ∂
          Prim.Probability.condOn M.μ
            (M.normalizedBoxEvent q (I.image sigma)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun omega =>
        (M.standardizedSq_permutation sigma j omega).symm
    _ = M.conditionalStandardizedSqMoment q I j := by
      exact htau_cond.integral_comp' (M.standardizedSq j)

/-- A one-coordinate sign flip preserves every standardized central box. -/
theorem signFlip_preimage_normalizedBoxEvent
    (j : Prim.Idx d) (q : Real) (I : Finset (Prim.Idx d)) :
    (M.signFlipEquiv j) ⁻¹' M.normalizedBoxEvent q I =
      M.normalizedBoxEvent q I := by
  ext omega
  constructor <;> intro h i hi
  · by_cases hij : i = j
    · subst i
      simpa using h j hi
    · simpa [M.standardizedZ_signFlip_of_ne hij] using h i hi
  · by_cases hij : i = j
    · subst i
      simpa using h j hi
    · simpa [M.standardizedZ_signFlip_of_ne hij] using h i hi

/-- Every principal coordinate has zero conditional mean on a central box. -/
theorem principalBox_mean_zero
    (q : Real) (I : Finset (Prim.Idx d)) (j : Prim.Idx d) :
    Prim.Probability.meanVec d
      (Prim.Probability.condOn M.μ (M.core.peelSetEvent q I)) M.Y j = 0 := by
  rw [M.principalBoxEvent_eq_normalizedBoxEvent q I]
  let tau := M.signFlipEquiv j
  have htau_cond : MeasurePreserving tau
      (Prim.Probability.condOn M.μ (M.normalizedBoxEvent q I))
      (Prim.Probability.condOn M.μ (M.normalizedBoxEvent q I)) :=
    Prim.Probability.measurePreserving_condOn_of_measurePreserving_of_preimage_ae_eq
      M.μ (M.normalizedBoxEvent q I) tau
      (M.signFlip_measurePreserving j)
      (Filter.Eventually.of_forall fun omega => by
        dsimp [tau]
        apply propext
        change omega ∈ (M.signFlipEquiv j) ⁻¹' M.normalizedBoxEvent q I <->
          omega ∈ M.normalizedBoxEvent q I
        rw [M.signFlip_preimage_normalizedBoxEvent j q I])
  unfold Prim.Probability.meanVec
  apply Prim.Probability.integral_eq_zero_of_measurePreserving_comp_eq_neg
    _ tau htau_cond
  exact Filter.Eventually.of_forall fun omega => by
    dsimp [tau, Y]
    rw [M.standardizedZ_signFlip_same]
    ring

end

end Prim.Elliptical.SignedExchangeableCoordinates.Model
