import Prim.Elliptical.Models.CenteredElliptical
import Prim.Elliptical.Models.PCAEllipticalPeeling.Frobenius
import Prim.Elliptical.Models.PCAEllipticalPeeling.Coverage
import Prim.Elliptical.StochasticRepresentation.PCACoordinate.ConditionalSecondMoment.Permutation
import Prim.Probability.ConditionalCovariance.Preserved.IdentDistrib

/-!
PCA-coordinate endpoint theorems for actual centered elliptical random vectors.

The probability and conditional-covariance objectives are defined on the
original sample space after applying the covariance PCA basis.  Identical
distribution transports them to the normalized principal-coordinate model,
where the existing checked endpoint theorems apply.
-/

namespace Prim.Elliptical.CenteredElliptical.Representation

open MeasureTheory ProbabilityTheory
open Prim.LinearAlgebra

noncomputable section

variable {d k : Nat} [NeZero d]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Prim.Vec d}
  (E : CenteredElliptical.Representation μ X)

/-- Actual covariance-PCA coordinates of the original elliptical vector. -/
noncomputable def actualPcaCoordinates : Ω → Prim.Vec d :=
  Prim.Probability.pcaCoordinates E.toCovariancePrincipalBasisData X

/-- Central-box target in PCA coordinate space at the model's exact marginal cutoff. -/
noncomputable def pcaTargetSet
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) :
    Set (Prim.Vec d) :=
  Prim.Probability.peelTargetSet d
    (E.toCenteredModel.toPositiveModel.core.halfWidth
      (E.toCenteredModel.principalRadius P.alpha)) I

theorem measurableSet_pcaTargetSet
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) :
    MeasurableSet (E.pcaTargetSet P I) :=
  Prim.Probability.measurableSet_peelTargetSet d _ I

/-- Probability of the exact PCA central box for the original random vector. -/
noncomputable def actualPcaBoxProbability
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) : ENNReal :=
  μ (E.actualPcaCoordinates ⁻¹' E.pcaTargetSet P I)

/-- The actual and normalized-model PCA boxes have the same probability. -/
theorem actualPcaBoxProbability_eq_model
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) :
    E.actualPcaBoxProbability P I =
      E.toCenteredModel.toPositiveModel.measure
        (E.toCenteredModel.toPositiveModel.Y ⁻¹' E.pcaTargetSet P I) := by
  exact E.pcaCoordinates_identDistrib_centeredModel.measure_mem_eq
    (E.measurableSet_pcaTargetSet P I)

/-- Every actual cardinality-`k` PCA box has coverage at least `1 - k * alpha`. -/
theorem actualPcaBoxProbability_lowerBound
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    1 - ENNReal.ofReal ((k : Real) * P.alpha) <=
      E.actualPcaBoxProbability P I := by
  rw [E.actualPcaBoxProbability_eq_model P I]
  simpa [PCAEllipticalPeelingModel.CenteredModel.toPositiveModel,
    EllipticalCore.peelSetEvent, pcaTargetSet,
    Prim.Probability.peelEvent_eq_preimage_peelTargetSet] using
    E.toCenteredModel.pcaBoxProbability_lowerBound P I hI

/-- All cardinality-`k` PCA boxes have the same probability content. -/
theorem actualPcaBoxProbability_eq_of_card_eq
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    {I J : Finset (Prim.Idx d)} (hcard : I.card = J.card) :
    E.actualPcaBoxProbability P I = E.actualPcaBoxProbability P J := by
  let M := E.toCenteredModel.toPositiveModel
  let S : StochasticPCACoordinateMomentProfile d :=
    { core := M.core
      q := E.toCenteredModel.principalRadius P.alpha
      q_nonneg := E.toCenteredModel.principalRadius_nonneg P
      a := 0
      b := 0 }
  have hmodel :=
    EllipticalPCACoordinateConditionalSecondMomentSource.principalBoxEvent_measure_eq_of_card_eq
      (P := S) M.radialAngularPermutationActionSource M.eigenvalue_pos hcard
  rw [E.actualPcaBoxProbability_eq_model P I,
    E.actualPcaBoxProbability_eq_model P J]
  simpa [S, M, StochasticPCACoordinateMomentProfile.principalBoxEvent,
    EllipticalCore.pcaPrincipalBoxEvent, pcaTargetSet] using hmodel

/-- Preserved covariance trace of the actual PCA coordinates on their central box. -/
noncomputable def actualPcaTrace
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) : ℝ :=
  Prim.Probability.preservedTrace d μ
    (E.actualPcaCoordinates ⁻¹' E.pcaTargetSet P I) E.actualPcaCoordinates

/-- Preserved Frobenius square of the actual PCA-coordinate covariance. -/
noncomputable def actualPcaFrobeniusSq
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) : ℝ :=
  Prim.Probability.preservedFrobSq d μ
    (E.actualPcaCoordinates ⁻¹' E.pcaTargetSet P I) E.actualPcaCoordinates

/-- Preserved Frobenius norm of the actual PCA-coordinate covariance. -/
noncomputable def actualPcaFrobeniusNorm
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) : ℝ :=
  Real.sqrt (E.actualPcaFrobeniusSq P I)

/-- The actual conditional trace is exactly the checked principal-model trace. -/
theorem actualPcaTrace_eq_model
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) :
    E.actualPcaTrace P I =
      E.toCenteredModel.toPositiveModel.core.preservedTraceOn
        (E.toCenteredModel.principalRadius P.alpha) I := by
  have h := Prim.Probability.preservedTrace_preimage_eq
    E.pcaCoordinates_identDistrib_centeredModel (E.measurableSet_pcaTargetSet P I)
  simpa only [actualPcaTrace, actualPcaCoordinates, pcaTargetSet,
    EllipticalCore.preservedTraceOn, EllipticalCore.peelSetEvent,
    Prim.Probability.peelEvent_eq_preimage_peelTargetSet] using h

/-- The actual conditional Frobenius square is exactly the checked model objective. -/
theorem actualPcaFrobeniusSq_eq_model
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) :
    E.actualPcaFrobeniusSq P I = E.toCenteredModel.pcaFrobeniusSq P I := by
  have h := Prim.Probability.preservedFrobSq_preimage_eq
    E.pcaCoordinates_identDistrib_centeredModel (E.measurableSet_pcaTargetSet P I)
  rw [E.toCenteredModel.pcaFrobeniusSq_eq_preservedFrobSqOn P I]
  simpa only [actualPcaFrobeniusSq, actualPcaCoordinates, pcaTargetSet,
    EllipticalCore.preservedFrobSqOn, EllipticalCore.peelSetEvent,
    Prim.Probability.peelEvent_eq_preimage_peelTargetSet] using h

/-- The geometric PCA box volume attached to the true covariance profile. -/
noncomputable def actualPcaBoxVolume
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) : ℝ :=
  E.toCenteredModel.pcaBoxVolume P I

/-- Leading/trailing actual PCA coordinates give the trace endpoints. -/
theorem actualPcaTraceEndpoint
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    E.actualPcaTrace P (E.toCovariancePrincipalBasisData.leadingSet k) ≤
        E.actualPcaTrace P I ∧
      E.actualPcaTrace P I ≤
        E.actualPcaTrace P (E.toCovariancePrincipalBasisData.trailingSet k) := by
  rw [E.actualPcaTrace_eq_model P, E.actualPcaTrace_eq_model P,
    E.actualPcaTrace_eq_model P,
    E.toCovariancePrincipalBasisData.leadingSet_eq_leadingIndexSet,
    E.toCovariancePrincipalBasisData.trailingSet_eq_trailingIndexSet]
  have h := E.toCenteredModel.endpointSource P |>.principalTrace_sandwich I <| by
    rw [E.toCenteredModel.endpointSource_k P]
    exact hI
  simpa [StochasticPCACoordinateEndpointSource.leadingPrincipalTrace,
    StochasticPCACoordinateEndpointSource.selectedPrincipalTrace,
    StochasticPCACoordinateEndpointSource.trailingPrincipalTrace] using h

/-- Trailing/leading actual PCA coordinates give the box-volume endpoints. -/
theorem actualPcaBoxVolumeEndpoint
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    E.actualPcaBoxVolume P (E.toCovariancePrincipalBasisData.trailingSet k) ≤
        E.actualPcaBoxVolume P I ∧
      E.actualPcaBoxVolume P I ≤
        E.actualPcaBoxVolume P (E.toCovariancePrincipalBasisData.leadingSet k) := by
  exact E.toCenteredModel.pcaBoxVolumeEndpoint P I hI

/-- Leading/trailing actual PCA coordinates give the Frobenius-square endpoints. -/
theorem actualPcaFrobeniusSqEndpoint
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    E.actualPcaFrobeniusSq P (E.toCovariancePrincipalBasisData.leadingSet k) ≤
        E.actualPcaFrobeniusSq P I ∧
      E.actualPcaFrobeniusSq P I ≤
        E.actualPcaFrobeniusSq P (E.toCovariancePrincipalBasisData.trailingSet k) := by
  rw [E.actualPcaFrobeniusSq_eq_model P, E.actualPcaFrobeniusSq_eq_model P,
    E.actualPcaFrobeniusSq_eq_model P]
  exact E.toCenteredModel.pcaFrobeniusSqEndpoint P I hI

/-- Leading/trailing actual PCA coordinates give the Frobenius-norm endpoints. -/
theorem actualPcaFrobeniusNormEndpoint
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    E.actualPcaFrobeniusNorm P (E.toCovariancePrincipalBasisData.leadingSet k) ≤
        E.actualPcaFrobeniusNorm P I ∧
      E.actualPcaFrobeniusNorm P I ≤
        E.actualPcaFrobeniusNorm P (E.toCovariancePrincipalBasisData.trailingSet k) := by
  rcases E.actualPcaFrobeniusSqEndpoint P I hI with ⟨hlead, htrail⟩
  exact ⟨Real.sqrt_le_sqrt hlead, Real.sqrt_le_sqrt htrail⟩

end

end Prim.Elliptical.CenteredElliptical.Representation
