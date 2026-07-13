import Prim.Elliptical.Models.LocationElliptical
import Prim.Elliptical.Models.CenteredElliptical.Endpoints

/-!
PCA-coordinate endpoint theorems for elliptical random vectors with location.

The PCA coordinates are explicitly centered at the represented mean.  Their
central boxes are therefore the corresponding boxes around the PCA image of
the location in raw coordinate space.
-/

namespace Prim.Elliptical.LocationElliptical.Representation

open MeasureTheory ProbabilityTheory

noncomputable section

variable {d k : Nat} [NeZero d]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Prim.Vec d}
  (E : LocationElliptical.Representation μ X)

/-- Feasible PCA-coordinate selections of a prescribed cardinality. -/
def coordinateSelections (d k : Nat) : Set (Finset (Prim.Idx d)) :=
  {I | I.card = k}

/-- The represented location expressed in the covariance PCA basis. -/
noncomputable def pcaLocation : Prim.Vec d :=
  Matrix.mulVec E.basisMatrix.transpose E.location

/-- Raw PCA coordinates before subtracting the PCA image of the location. -/
noncomputable def rawPcaCoordinates : Ω → Prim.Vec d :=
  Prim.Probability.pcaCoordinates E.toCovariancePrincipalBasisData X

/-- Covariance-PCA coordinates centered at the represented location. -/
noncomputable def actualPcaCoordinates : Ω → Prim.Vec d :=
  Prim.Probability.pcaCoordinates E.toCovariancePrincipalBasisData E.centeredVector

/-- Centered PCA coordinates are raw PCA coordinates minus the PCA location. -/
theorem actualPcaCoordinates_eq_raw_sub_location :
    E.actualPcaCoordinates = fun ω => E.rawPcaCoordinates ω - E.pcaLocation := by
  funext ω
  change Matrix.mulVec E.basisMatrix.transpose (X ω - E.location) =
    Matrix.mulVec E.basisMatrix.transpose (X ω) -
      Matrix.mulVec E.basisMatrix.transpose E.location
  exact Matrix.mulVec_sub E.basisMatrix.transpose (X ω) E.location

/-- Exact central target in coordinates centered at the PCA location. -/
noncomputable def pcaTargetSet
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) : Set (Prim.Vec d) :=
  E.toCenteredRepresentation.pcaTargetSet P I

/-- The same target written as a box around the location in raw PCA space. -/
noncomputable def rawPcaTargetSet
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) : Set (Prim.Vec d) :=
  (fun z => z - E.pcaLocation) ⁻¹' E.pcaTargetSet P I

/-- Raw translated boxes and centered PCA boxes define exactly the same event. -/
theorem rawPcaEvent_eq_centered
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) :
    E.rawPcaCoordinates ⁻¹' E.rawPcaTargetSet P I =
      E.actualPcaCoordinates ⁻¹' E.pcaTargetSet P I := by
  rw [E.actualPcaCoordinates_eq_raw_sub_location]
  rfl

/-- Probability content of a location-centered PCA box. -/
noncomputable def actualPcaBoxProbability
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) : ENNReal :=
  μ (E.actualPcaCoordinates ⁻¹' E.pcaTargetSet P I)

/-- The same probability written using the translated box in raw PCA coordinates. -/
noncomputable def rawPcaBoxProbability
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) : ENNReal :=
  μ (E.rawPcaCoordinates ⁻¹' E.rawPcaTargetSet P I)

theorem rawPcaBoxProbability_eq_actual
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) :
    E.rawPcaBoxProbability P I = E.actualPcaBoxProbability P I := by
  rw [rawPcaBoxProbability, actualPcaBoxProbability, E.rawPcaEvent_eq_centered P I]

theorem actualPcaBoxProbability_eq_centered
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) :
    E.actualPcaBoxProbability P I =
      E.toCenteredRepresentation.actualPcaBoxProbability P I := by
  rfl

/-- Every actual cardinality-`k` location-centered PCA box has coverage at least `1 - k * alpha`. -/
theorem actualPcaBoxProbability_lowerBound
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    1 - ENNReal.ofReal ((k : Real) * P.alpha) <=
      E.actualPcaBoxProbability P I := by
  rw [E.actualPcaBoxProbability_eq_centered P I]
  exact E.toCenteredRepresentation.actualPcaBoxProbability_lowerBound P I hI

/-- The translated raw-coordinate form has the same explicit coverage guarantee. -/
theorem rawPcaBoxProbability_lowerBound
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    1 - ENNReal.ofReal ((k : Real) * P.alpha) <=
      E.rawPcaBoxProbability P I := by
  rw [E.rawPcaBoxProbability_eq_actual P I]
  exact E.actualPcaBoxProbability_lowerBound P I hI

/-- Every two location-centered PCA boxes selecting equally many coordinates have equal mass. -/
theorem actualPcaBoxProbability_eq_of_card_eq
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    {I J : Finset (Prim.Idx d)} (hcard : I.card = J.card) :
    E.actualPcaBoxProbability P I = E.actualPcaBoxProbability P J := by
  rw [E.actualPcaBoxProbability_eq_centered P I,
    E.actualPcaBoxProbability_eq_centered P J]
  exact E.toCenteredRepresentation.actualPcaBoxProbability_eq_of_card_eq P hcard

/-- The equal-mass statement also holds for boxes centered at the raw PCA location. -/
theorem rawPcaBoxProbability_eq_of_card_eq
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    {I J : Finset (Prim.Idx d)} (hcard : I.card = J.card) :
    E.rawPcaBoxProbability P I = E.rawPcaBoxProbability P J := by
  rw [E.rawPcaBoxProbability_eq_actual P I, E.rawPcaBoxProbability_eq_actual P J]
  exact E.actualPcaBoxProbability_eq_of_card_eq P hcard

/-- Preserved covariance trace on the location-centered PCA box. -/
noncomputable def actualPcaTrace
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) : ℝ :=
  Prim.Probability.preservedTrace d μ
    (E.actualPcaCoordinates ⁻¹' E.pcaTargetSet P I) E.actualPcaCoordinates

/-- Geometric volume of the location-centered PCA box. -/
noncomputable def actualPcaBoxVolume
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) : ℝ :=
  E.toCenteredRepresentation.actualPcaBoxVolume P I

/-- Preserved covariance Frobenius square on the location-centered PCA box. -/
noncomputable def actualPcaFrobeniusSq
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) : ℝ :=
  Prim.Probability.preservedFrobSq d μ
    (E.actualPcaCoordinates ⁻¹' E.pcaTargetSet P I) E.actualPcaCoordinates

/-- Preserved covariance Frobenius norm on the location-centered PCA box. -/
noncomputable def actualPcaFrobeniusNorm
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) : ℝ :=
  Real.sqrt (E.actualPcaFrobeniusSq P I)

theorem actualPcaTrace_eq_centered
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) :
    E.actualPcaTrace P I = E.toCenteredRepresentation.actualPcaTrace P I := by
  rfl

theorem actualPcaFrobeniusSq_eq_centered
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) :
    E.actualPcaFrobeniusSq P I =
      E.toCenteredRepresentation.actualPcaFrobeniusSq P I := by
  rfl

/-- Leading/trailing covariance-PCA coordinates give the trace endpoints. -/
theorem actualPcaTraceEndpoint
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    E.actualPcaTrace P (E.toCovariancePrincipalBasisData.leadingSet k) ≤
        E.actualPcaTrace P I ∧
      E.actualPcaTrace P I ≤
        E.actualPcaTrace P (E.toCovariancePrincipalBasisData.trailingSet k) := by
  exact E.toCenteredRepresentation.actualPcaTraceEndpoint P I hI

/-- Trailing/leading covariance-PCA coordinates give the box-volume endpoints. -/
theorem actualPcaBoxVolumeEndpoint
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    E.actualPcaBoxVolume P (E.toCovariancePrincipalBasisData.trailingSet k) ≤
        E.actualPcaBoxVolume P I ∧
      E.actualPcaBoxVolume P I ≤
        E.actualPcaBoxVolume P (E.toCovariancePrincipalBasisData.leadingSet k) := by
  exact E.toCenteredRepresentation.actualPcaBoxVolumeEndpoint P I hI

/-- Leading/trailing covariance-PCA coordinates give the Frobenius-norm endpoints. -/
theorem actualPcaFrobeniusNormEndpoint
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    E.actualPcaFrobeniusNorm P (E.toCovariancePrincipalBasisData.leadingSet k) ≤
        E.actualPcaFrobeniusNorm P I ∧
      E.actualPcaFrobeniusNorm P I ≤
        E.actualPcaFrobeniusNorm P (E.toCovariancePrincipalBasisData.trailingSet k) := by
  have h := E.toCenteredRepresentation.actualPcaFrobeniusNormEndpoint P I hI
  exact h

/-! Application-facing optimizer statements on the fixed-cardinality domain. -/

/-- The leading PCA-coordinate set is a feasible cardinality-`k` selection. -/
theorem leadingSet_mem_coordinateSelections
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k) :
    E.toCovariancePrincipalBasisData.leadingSet k ∈ coordinateSelections d k :=
  E.toCovariancePrincipalBasisData.leadingSet_card P.k_le_dimension

/-- The trailing PCA-coordinate set is a feasible cardinality-`k` selection. -/
theorem trailingSet_mem_coordinateSelections
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k) :
    E.toCovariancePrincipalBasisData.trailingSet k ∈ coordinateSelections d k :=
  E.toCovariancePrincipalBasisData.trailingSet_card P.k_le_dimension

/-- Leading PCA coordinates minimize the preserved covariance trace. -/
theorem actualPcaTrace_leading_isMinOn
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k) :
    IsMinOn (E.actualPcaTrace P) (coordinateSelections d k)
      (E.toCovariancePrincipalBasisData.leadingSet k) := by
  rw [isMinOn_iff]
  intro I hI
  exact (E.actualPcaTraceEndpoint P I hI).1

/-- Trailing PCA coordinates maximize the preserved covariance trace. -/
theorem actualPcaTrace_trailing_isMaxOn
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k) :
    IsMaxOn (E.actualPcaTrace P) (coordinateSelections d k)
      (E.toCovariancePrincipalBasisData.trailingSet k) := by
  rw [isMaxOn_iff]
  intro I hI
  exact (E.actualPcaTraceEndpoint P I hI).2

/-- Trailing PCA coordinates minimize the central-box volume. -/
theorem actualPcaBoxVolume_trailing_isMinOn
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k) :
    IsMinOn (E.actualPcaBoxVolume P) (coordinateSelections d k)
      (E.toCovariancePrincipalBasisData.trailingSet k) := by
  rw [isMinOn_iff]
  intro I hI
  exact (E.actualPcaBoxVolumeEndpoint P I hI).1

/-- Leading PCA coordinates maximize the central-box volume. -/
theorem actualPcaBoxVolume_leading_isMaxOn
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k) :
    IsMaxOn (E.actualPcaBoxVolume P) (coordinateSelections d k)
      (E.toCovariancePrincipalBasisData.leadingSet k) := by
  rw [isMaxOn_iff]
  intro I hI
  exact (E.actualPcaBoxVolumeEndpoint P I hI).2

/-- Leading PCA coordinates minimize the preserved covariance Frobenius norm. -/
theorem actualPcaFrobeniusNorm_leading_isMinOn
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k) :
    IsMinOn (E.actualPcaFrobeniusNorm P) (coordinateSelections d k)
      (E.toCovariancePrincipalBasisData.leadingSet k) := by
  rw [isMinOn_iff]
  intro I hI
  exact (E.actualPcaFrobeniusNormEndpoint P I hI).1

/-- Trailing PCA coordinates maximize the preserved covariance Frobenius norm. -/
theorem actualPcaFrobeniusNorm_trailing_isMaxOn
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k) :
    IsMaxOn (E.actualPcaFrobeniusNorm P) (coordinateSelections d k)
      (E.toCovariancePrincipalBasisData.trailingSet k) := by
  rw [isMaxOn_iff]
  intro I hI
  exact (E.actualPcaFrobeniusNormEndpoint P I hI).2

/--
The location-aware PCA coordinate-selection theorem for all three objectives.

`IsMinOn` and `IsMaxOn` assert optimality without asserting uniqueness, so the
statement remains correct when covariance eigenvalues are tied.
-/
theorem actualPcaSelectionOptimality
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k) :
    E.toCovariancePrincipalBasisData.leadingSet k ∈ coordinateSelections d k ∧
      E.toCovariancePrincipalBasisData.trailingSet k ∈ coordinateSelections d k ∧
      IsMinOn (E.actualPcaTrace P) (coordinateSelections d k)
        (E.toCovariancePrincipalBasisData.leadingSet k) ∧
      IsMaxOn (E.actualPcaTrace P) (coordinateSelections d k)
        (E.toCovariancePrincipalBasisData.trailingSet k) ∧
      IsMinOn (E.actualPcaBoxVolume P) (coordinateSelections d k)
        (E.toCovariancePrincipalBasisData.trailingSet k) ∧
      IsMaxOn (E.actualPcaBoxVolume P) (coordinateSelections d k)
        (E.toCovariancePrincipalBasisData.leadingSet k) ∧
      IsMinOn (E.actualPcaFrobeniusNorm P) (coordinateSelections d k)
        (E.toCovariancePrincipalBasisData.leadingSet k) ∧
      IsMaxOn (E.actualPcaFrobeniusNorm P) (coordinateSelections d k)
        (E.toCovariancePrincipalBasisData.trailingSet k) := by
  exact ⟨E.leadingSet_mem_coordinateSelections P,
    E.trailingSet_mem_coordinateSelections P,
    E.actualPcaTrace_leading_isMinOn P,
    E.actualPcaTrace_trailing_isMaxOn P,
    E.actualPcaBoxVolume_trailing_isMinOn P,
    E.actualPcaBoxVolume_leading_isMaxOn P,
    E.actualPcaFrobeniusNorm_leading_isMinOn P,
    E.actualPcaFrobeniusNorm_trailing_isMaxOn P⟩

end


end Prim.Elliptical.LocationElliptical.Representation
