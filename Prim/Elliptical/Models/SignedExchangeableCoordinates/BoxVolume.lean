import Prim.Elliptical.Models.SignedExchangeableCoordinates.Endpoints
import Prim.Probability.QuantileBox.Coverage
import Prim.LinearAlgebra.PrincipalBasis.ProductBounds

/-!
Equal-probability and geometric-volume endpoints for signed-exchangeable
actual laws. No radial/angular or elliptical structure is used.
-/

namespace Prim.Elliptical.SignedExchangeableCoordinates

noncomputable section

namespace Model

open MeasureTheory

variable {d : Nat} (M : Model d)

/-- Equal-cardinality standardized central boxes have equal probability. -/
theorem normalizedBoxEvent_measure_eq_of_card_eq
    (q : Real) {I J : Finset (Prim.Idx d)} (hcard : I.card = J.card) :
    M.μ (M.normalizedBoxEvent q I) = M.μ (M.normalizedBoxEvent q J) := by
  rcases PCACoordinate.exists_setPermutation hcard with ⟨sigma, hsigma⟩
  let tau := M.permutationEquiv sigma
  have hevent := M.permutation_preimage_normalizedBoxEvent sigma q I
  rw [hsigma] at hevent
  calc
    M.μ (M.normalizedBoxEvent q I) =
        M.μ (tau ⁻¹' M.normalizedBoxEvent q I) := by
      exact ((M.permutation_measurePreserving sigma).measure_preimage
        (M.measurableSet_normalizedBoxEvent q I).nullMeasurableSet).symm
    _ = M.μ (M.normalizedBoxEvent q J) := by rw [hevent]

/-- Equal-cardinality principal boxes have equal probability. -/
theorem principalBoxEvent_measure_eq_of_card_eq
    (q : Real) {I J : Finset (Prim.Idx d)} (hcard : I.card = J.card) :
    M.μ (M.core.peelSetEvent q I) = M.μ (M.core.peelSetEvent q J) := by
  rw [M.principalBoxEvent_eq_normalizedBoxEvent q I,
    M.principalBoxEvent_eq_normalizedBoxEvent q J]
  exact M.normalizedBoxEvent_measure_eq_of_card_eq q hcard

/--
Every canonical selected box has Bonferroni coverage
`1 - |I| * (2 * alpha)`; no coordinate independence is used.
-/
theorem normalizedBoxEvent_measure_lowerBound [NeZero d]
    (alpha : Real) (hpos : 0 < alpha) (I : Finset (Prim.Idx d)) :
    1 - (I.card : ENNReal) * (2 * ENNReal.ofReal alpha) <=
      M.μ (M.normalizedBoxEvent (M.centralQuantileRadius alpha) I) := by
  let q := M.centralQuantileRadius alpha
  have hcoverage := Prim.Probability.intervalPeelEvent_measure_lowerBound
    M.standardizedZ (ENNReal.ofReal alpha) (fun _ => -q) (fun _ => q)
    (M.standardized_strictLowerTail_le hpos)
    (M.standardized_strictUpperTail_le hpos) I
  rw [Prim.Probability.intervalPeelEvent_eq_peelEvent_of_symmetric
    d M.standardizedZ (fun _ => -q) (fun _ => q) (fun _ => q)
      (fun _ => rfl) (fun _ => rfl) I] at hcoverage
  simpa [q, normalizedBoxEvent] using hcoverage

/-- Fixed-cardinality specialization of the canonical coverage bound. -/
theorem principalBoxEvent_measure_lowerBound [NeZero d]
    (alpha : Real) (hpos : 0 < alpha) (k : Nat)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    1 - (k : ENNReal) * (2 * ENNReal.ofReal alpha) <=
      M.μ (M.core.peelSetEvent (M.centralQuantileRadius alpha) I) := by
  rw [M.principalBoxEvent_eq_normalizedBoxEvent]
  simpa [hI] using M.normalizedBoxEvent_measure_lowerBound alpha hpos I

end Model

namespace Representation

open MeasureTheory ProbabilityTheory Prim.LinearAlgebra

variable {d : Nat} {Omega : Type*} [MeasurableSpace Omega]
    {mu : Measure Omega} {X : Omega -> Prim.Vec d}
    (E : Representation mu X)

/-- Probability content of an actual covariance-PCA central box. -/
noncomputable def actualPcaBoxProbability [NeZero d]
    (alpha : Real) (I : Finset (Prim.Idx d)) : ENNReal :=
  mu (E.actualPcaCoordinates ⁻¹' E.pcaTargetSet alpha I)

/-- Actual and signed-exchangeable model boxes have the same probability. -/
theorem actualPcaBoxProbability_eq_model [NeZero d]
    (alpha : Real) (I : Finset (Prim.Idx d)) :
    E.actualPcaBoxProbability alpha I =
      E.model.μ (E.model.core.peelSetEvent
        (E.model.centralQuantileRadius alpha) I) := by
  have h := E.principalCoordinates_identDistrib_modelY.measure_mem_eq
    (E.measurableSet_pcaTargetSet alpha I)
  simpa only [actualPcaBoxProbability, actualPcaCoordinates, pcaTargetSet,
    PCACoordinateCore.peelSetEvent,
    Prim.Probability.peelEvent_eq_preimage_peelTargetSet] using h

/-- Equal-cardinality actual PCA boxes have equal probability. -/
theorem actualPcaBoxProbability_eq_of_card_eq [NeZero d]
    (alpha : Real) {I J : Finset (Prim.Idx d)} (hcard : I.card = J.card) :
    E.actualPcaBoxProbability alpha I = E.actualPcaBoxProbability alpha J := by
  rw [E.actualPcaBoxProbability_eq_model alpha I,
    E.actualPcaBoxProbability_eq_model alpha J]
  exact E.model.principalBoxEvent_measure_eq_of_card_eq
    (E.model.centralQuantileRadius alpha) hcard

/-- Actual fixed-cardinality boxes inherit the finite-union coverage bound. -/
theorem actualPcaBoxProbability_lowerBound [NeZero d]
    (alpha : Real) (hpos : 0 < alpha) (k : Nat)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    1 - (k : ENNReal) * (2 * ENNReal.ofReal alpha) <=
      E.actualPcaBoxProbability alpha I := by
  rw [E.actualPcaBoxProbability_eq_model alpha I]
  exact E.model.principalBoxEvent_measure_lowerBound alpha hpos k I hI

/-- Geometric volume of the canonical actual PCA box in its selected subspace. -/
noncomputable def actualPcaBoxVolume [NeZero d]
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2)
    (I : Finset (Prim.Idx d)) : Real :=
  (E.model.centralQuantileSource alpha hpos hhalf).toCentralQuantileBoxData
    |>.toCentralBoxData.boxVolume I

/-- Closed fixed-cardinality formula for the geometric box volume. -/
theorem actualPcaBoxVolume_formula [NeZero d]
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2)
    (k : Nat) (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    E.actualPcaBoxVolume alpha hpos hhalf I =
      ((2 : Real) * E.model.centralQuantileRadius alpha) ^ k *
        E.toCovariancePrincipalBasisData.selectedEigenSqrtProd I := by
  unfold actualPcaBoxVolume
  rw [Prim.Probability.CentralBoxData.boxVolume_eq_fixedCard_pow_mul_prod _ hI]
  change (2 : Real) ^ k *
      (∏ i ∈ I, Real.sqrt (E.model.profile.eigenvalue i) *
        E.model.centralQuantileRadius alpha) = _
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, hI]
  unfold PrincipalBasisData.selectedEigenSqrtProd
  simp only [toCovariancePrincipalBasisData_eigenvalue]
  ring

/-- Pettiest and leading covariance-PCA coordinate sets are the volume endpoints. -/
theorem actualPcaBoxVolumeEndpoint [NeZero d]
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2)
    (k : Nat) (hk_le : k <= d)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    E.actualPcaBoxVolume alpha hpos hhalf
        (E.toCovariancePrincipalBasisData.trailingSet k) <=
      E.actualPcaBoxVolume alpha hpos hhalf I /\
    E.actualPcaBoxVolume alpha hpos hhalf I <=
      E.actualPcaBoxVolume alpha hpos hhalf
        (E.toCovariancePrincipalBasisData.leadingSet k) := by
  have hfactor : 0 <= ((2 : Real) * E.model.centralQuantileRadius alpha) ^ k :=
    pow_nonneg (mul_nonneg (by norm_num)
      (E.model.centralQuantileRadius_nonneg hpos hhalf)) k
  rw [E.actualPcaBoxVolume_formula alpha hpos hhalf k _
      (E.toCovariancePrincipalBasisData.trailingSet_card hk_le),
    E.actualPcaBoxVolume_formula alpha hpos hhalf k I hI,
    E.actualPcaBoxVolume_formula alpha hpos hhalf k _
      (E.toCovariancePrincipalBasisData.leadingSet_card hk_le)]
  exact ⟨mul_le_mul_of_nonneg_left
      (E.toCovariancePrincipalBasisData.selectedEigenSqrtProd_trailingSet_le_of_card_eq
        E.model.eigenvalue_pos hI) hfactor,
    mul_le_mul_of_nonneg_left
      (E.toCovariancePrincipalBasisData.selectedEigenSqrtProd_le_leadingSet_of_card_eq
        E.model.eigenvalue_pos hI) hfactor⟩

/-- The pettiest PCA-coordinate box minimizes geometric volume. -/
theorem actualPcaBoxVolume_trailing_isMinOn [NeZero d]
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2)
    (k : Nat) (hk_le : k <= d) :
    IsMinOn (E.actualPcaBoxVolume alpha hpos hhalf) (coordinateSelections d k)
      (E.toCovariancePrincipalBasisData.trailingSet k) := by
  rw [isMinOn_iff]
  intro I hI
  exact (E.actualPcaBoxVolumeEndpoint alpha hpos hhalf k hk_le I hI).1

/-- The leading PCA-coordinate box maximizes geometric volume. -/
theorem actualPcaBoxVolume_leading_isMaxOn [NeZero d]
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2)
    (k : Nat) (hk_le : k <= d) :
    IsMaxOn (E.actualPcaBoxVolume alpha hpos hhalf) (coordinateSelections d k)
      (E.toCovariancePrincipalBasisData.leadingSet k) := by
  rw [isMaxOn_iff]
  intro I hI
  exact (E.actualPcaBoxVolumeEndpoint alpha hpos hhalf k hk_le I hI).2

/--
Publication-facing equal-probability minimum-volume theorem. Every fixed-`k`
actual PCA box has the same probability and coverage at least
`1 - k * (2 * alpha)`; pettiest coordinates minimize geometric volume and
leading coordinates maximize it.
-/
theorem actualPcaEqualProbabilityMinimumVolumeWithCoverage [NeZero d]
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2)
    (k : Nat) (hk_le : k <= d) :
    E.toCovariancePrincipalBasisData.trailingSet k ∈ coordinateSelections d k /\
    E.toCovariancePrincipalBasisData.leadingSet k ∈ coordinateSelections d k /\
    (∀ I ∈ coordinateSelections d k,
      1 - (k : ENNReal) * (2 * ENNReal.ofReal alpha) <=
        E.actualPcaBoxProbability alpha I) /\
    (∀ I ∈ coordinateSelections d k, ∀ J ∈ coordinateSelections d k,
      E.actualPcaBoxProbability alpha I = E.actualPcaBoxProbability alpha J) /\
    IsMinOn (E.actualPcaBoxVolume alpha hpos hhalf) (coordinateSelections d k)
      (E.toCovariancePrincipalBasisData.trailingSet k) /\
    IsMaxOn (E.actualPcaBoxVolume alpha hpos hhalf) (coordinateSelections d k)
      (E.toCovariancePrincipalBasisData.leadingSet k) := by
  exact ⟨E.toCovariancePrincipalBasisData.trailingSet_card hk_le,
    E.toCovariancePrincipalBasisData.leadingSet_card hk_le,
    fun I hI => E.actualPcaBoxProbability_lowerBound alpha hpos k I hI,
    fun I hI J hJ => E.actualPcaBoxProbability_eq_of_card_eq alpha (hI.trans hJ.symm),
    E.actualPcaBoxVolume_trailing_isMinOn alpha hpos hhalf k hk_le,
    E.actualPcaBoxVolume_leading_isMaxOn alpha hpos hhalf k hk_le⟩

end Representation

end

end Prim.Elliptical.SignedExchangeableCoordinates
