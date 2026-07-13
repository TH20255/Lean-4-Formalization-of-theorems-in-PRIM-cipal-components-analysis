import Prim.Elliptical.Models.LocationElliptical.Endpoints

/-!
Equal-probability minimum-volume decisions for location-aware PCA boxes.

An action selects exactly `k` covariance-PCA coordinates.  Its acceptance
region is the corresponding central box around the raw PCA image of the
location, and its loss is geometric box volume.  Permutation symmetry gives
equal probability content to all actions, while ordered eigenvalues make the
trailing (pettiest) action minimum-volume.
-/

namespace Prim.Elliptical.LocationElliptical

open MeasureTheory

noncomputable section

/-- Admissible decisions select exactly `k` of the `d` PCA coordinates. -/
def PcaBoxAction (d k : Nat) :=
  {I : Finset (Prim.Idx d) // I.card = k}

namespace PcaBoxAction

variable {d k : Nat}

@[simp] theorem card (A : PcaBoxAction d k) : A.val.card = k := A.property

end PcaBoxAction

namespace Representation

variable {d k : Nat} [NeZero d]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Prim.Vec d}
  (E : LocationElliptical.Representation μ X)

/-- The action selecting the leading principal coordinates. -/
noncomputable def minimumVolumeLeadingAction
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k) :
    PcaBoxAction d k :=
  ⟨E.toCovariancePrincipalBasisData.leadingSet k,
    E.toCovariancePrincipalBasisData.leadingSet_card P.k_le_dimension⟩

/-- The action selecting the trailing, or pettiest, principal coordinates. -/
noncomputable def minimumVolumeTrailingAction
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k) :
    PcaBoxAction d k :=
  ⟨E.toCovariancePrincipalBasisData.trailingSet k,
    E.toCovariancePrincipalBasisData.trailingSet_card P.k_le_dimension⟩

/-- Acceptance region in raw PCA coordinates, centered at `Qᵀ location`. -/
noncomputable def pcaBoxAcceptanceTarget
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (A : PcaBoxAction d k) : Set (Prim.Vec d) :=
  E.rawPcaTargetSet P A.val

/-- Sample-space acceptance event associated with an admissible action. -/
noncomputable def pcaBoxAcceptanceEvent
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (A : PcaBoxAction d k) : Set Ω :=
  E.rawPcaCoordinates ⁻¹' E.pcaBoxAcceptanceTarget P A

/-- Probability content of the action's acceptance region. -/
noncomputable def pcaBoxAcceptanceProbability
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (A : PcaBoxAction d k) : ENNReal :=
  μ (E.pcaBoxAcceptanceEvent P A)

/-- Geometric-volume loss for a PCA-box decision. -/
noncomputable def pcaBoxVolumeLoss
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (A : PcaBoxAction d k) : Real :=
  E.actualPcaBoxVolume P A.val

theorem pcaBoxAcceptanceProbability_eq_rawPcaBoxProbability
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (A : PcaBoxAction d k) :
    E.pcaBoxAcceptanceProbability P A = E.rawPcaBoxProbability P A.val := by
  rfl

/-- Every admissible action has the same probability content. -/
theorem pcaBoxAcceptanceProbability_eq
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (A B : PcaBoxAction d k) :
    E.pcaBoxAcceptanceProbability P A = E.pcaBoxAcceptanceProbability P B := by
  rw [E.pcaBoxAcceptanceProbability_eq_rawPcaBoxProbability P A,
    E.pcaBoxAcceptanceProbability_eq_rawPcaBoxProbability P B]
  exact E.rawPcaBoxProbability_eq_of_card_eq P (A.property.trans B.property.symm)

/-- Common fixed-`k` probability content, represented by the pettiest action. -/
noncomputable def pcaBoxCommonProbability
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k) :
    ENNReal :=
  E.pcaBoxAcceptanceProbability P (E.minimumVolumeTrailingAction P)

theorem pcaBoxAcceptanceProbability_eq_common
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k)
    (A : PcaBoxAction d k) :
    E.pcaBoxAcceptanceProbability P A = E.pcaBoxCommonProbability P :=
  E.pcaBoxAcceptanceProbability_eq P A (E.minimumVolumeTrailingAction P)

/-- The common cardinality-`k` PCA-box probability is at least `1 - k * alpha`. -/
theorem pcaBoxCommonProbability_lowerBound
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k) :
    1 - ENNReal.ofReal ((k : Real) * P.alpha) <=
      E.pcaBoxCommonProbability P := by
  unfold pcaBoxCommonProbability
  rw [E.pcaBoxAcceptanceProbability_eq_rawPcaBoxProbability]
  exact E.rawPcaBoxProbability_lowerBound P
    (E.minimumVolumeTrailingAction P).val
    (E.minimumVolumeTrailingAction P).property

/-- The pettiest action minimizes volume over all admissible actions. -/
theorem minimumVolumeTrailingAction_isMinOn
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k) :
    IsMinOn (E.pcaBoxVolumeLoss P) Set.univ (E.minimumVolumeTrailingAction P) := by
  rw [isMinOn_iff]
  intro A _hA
  exact (E.actualPcaBoxVolumeEndpoint P A.val A.property).1

/-- The leading action maximizes volume over all admissible actions. -/
theorem minimumVolumeLeadingAction_isMaxOn
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k) :
    IsMaxOn (E.pcaBoxVolumeLoss P) Set.univ (E.minimumVolumeLeadingAction P) := by
  rw [isMaxOn_iff]
  intro A _hA
  exact (E.actualPcaBoxVolumeEndpoint P A.val A.property).2

/--
Equal-probability minimum-volume PCA-box decision theorem.

All cardinality-`k` actions have one common probability content.  Among them,
the trailing (pettiest) coordinates minimize geometric volume, while the
leading coordinates maximize it.  No uniqueness is claimed under tied
eigenvalues.
-/
theorem equalProbability_minimumVolume
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k) :
    (∀ A : PcaBoxAction d k,
        E.pcaBoxAcceptanceProbability P A = E.pcaBoxCommonProbability P) ∧
      IsMinOn (E.pcaBoxVolumeLoss P) Set.univ (E.minimumVolumeTrailingAction P) ∧
      IsMaxOn (E.pcaBoxVolumeLoss P) Set.univ (E.minimumVolumeLeadingAction P) := by
  exact ⟨E.pcaBoxAcceptanceProbability_eq_common P,
    E.minimumVolumeTrailingAction_isMinOn P,
    E.minimumVolumeLeadingAction_isMaxOn P⟩

/--
Coverage-strengthened equal-probability minimum-volume theorem.  The first
conjunct is the explicit Bonferroni guarantee `1 - k * alpha`; the remaining
conjuncts retain the common-probability and volume endpoint conclusions.
-/
theorem equalProbability_minimumVolume_withCoverage
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k) :
    (1 - ENNReal.ofReal ((k : Real) * P.alpha) <=
        E.pcaBoxCommonProbability P) ∧
      (∀ A : PcaBoxAction d k,
        E.pcaBoxAcceptanceProbability P A = E.pcaBoxCommonProbability P) ∧
      IsMinOn (E.pcaBoxVolumeLoss P) Set.univ (E.minimumVolumeTrailingAction P) ∧
      IsMaxOn (E.pcaBoxVolumeLoss P) Set.univ (E.minimumVolumeLeadingAction P) := by
  exact ⟨E.pcaBoxCommonProbability_lowerBound P,
    E.pcaBoxAcceptanceProbability_eq_common P,
    E.minimumVolumeTrailingAction_isMinOn P,
    E.minimumVolumeLeadingAction_isMaxOn P⟩

end Representation

end

end Prim.Elliptical.LocationElliptical
