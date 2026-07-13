import Prim.Elliptical.StochasticRepresentation.PCACoordinate.ConditionalSecondMoment.Permutation

/-!
Rank-aware principal-box event reduction.

Selected zero-eigenvalue coordinates impose no condition almost everywhere:
their principal coordinate and principal half-width are both zero.  Therefore
the principal-box event depends only on selected coordinates with positive
eigenvalues.  This does not by itself give a fixed-total-cardinality affine
moment formula, because different coordinate sets may retain different numbers
of positive selected coordinates.
-/

namespace Prim.Elliptical

open MeasureTheory

noncomputable section

namespace StochasticPCACoordinateMomentProfile

variable {d : Nat}

/-- Selected coordinates that have a strictly positive principal eigenvalue. -/
def positiveSelectedCoordinates
    (P : StochasticPCACoordinateMomentProfile d)
    (I : Finset (Prim.Idx d)) : Finset (Prim.Idx d) :=
  I.filter fun i => 0 < P.core.profile.eigenvalue i

/-- Number of selected coordinates that impose a nontrivial principal constraint. -/
def effectiveSelectedCardinality
    (P : StochasticPCACoordinateMomentProfile d)
    (I : Finset (Prim.Idx d)) : Nat :=
  (P.positiveSelectedCoordinates I).card

@[simp] theorem mem_positiveSelectedCoordinates
    (P : StochasticPCACoordinateMomentProfile d)
    (I : Finset (Prim.Idx d)) (i : Prim.Idx d) :
    i ∈ P.positiveSelectedCoordinates I ↔
      i ∈ I ∧ 0 < P.core.profile.eigenvalue i := by
  simp [positiveSelectedCoordinates]

/--
Pointwise, under the principal representation, the scaled principal-box event
is the normalized event on the positive selected coordinates only.
-/
theorem mem_principalBoxEvent_iff_normalized_positiveSelected_of_rep
    (P : StochasticPCACoordinateMomentProfile d)
    (omega : P.core.Ω)
    (hrep : ∀ i,
      P.core.Y omega i =
        P.core.R omega * Real.sqrt (P.core.profile.eigenvalue i) * P.core.O omega i)
    (I : Finset (Prim.Idx d)) :
    omega ∈ P.principalBoxEvent I ↔
      omega ∈ P.normalizedPrincipalBoxEvent (P.positiveSelectedCoordinates I) := by
  simp only [principalBoxEvent, EllipticalCore.pcaPrincipalBoxEvent,
    Prim.Probability.CentralBoxData.mem_event, mem_normalizedPrincipalBoxEvent,
    mem_positiveSelectedCoordinates]
  constructor
  · intro h i hi
    exact (P.principalBoxCoordinate_iff_normalized_of_rep
      omega hrep i hi.2).mp (h i hi.1)
  · intro h i hi
    by_cases hpositive : 0 < P.core.profile.eigenvalue i
    · exact (P.principalBoxCoordinate_iff_normalized_of_rep
        omega hrep i hpositive).mpr (h i ⟨hi, hpositive⟩)
    · have hzero : P.core.profile.eigenvalue i = 0 := by
        exact le_antisymm (le_of_not_gt hpositive) (P.core.profile.lambda_nonneg i)
      rw [hrep i]
      simp [EllipticalCore.principalBoxData, EllipticalCore.halfWidth, hzero]

/-- The principal box is almost everywhere the normalized positive-coordinate event. -/
theorem principalBoxEvent_ae_eq_normalized_positiveSelected
    (P : StochasticPCACoordinateMomentProfile d)
    (I : Finset (Prim.Idx d)) :
    P.principalBoxEvent I =ᵐ[P.core.μ]
      P.normalizedPrincipalBoxEvent (P.positiveSelectedCoordinates I) := by
  filter_upwards [P.core.principal_rep] with omega hrep
  exact propext
    (P.mem_principalBoxEvent_iff_normalized_positiveSelected_of_rep omega hrep I)

/-- Conditioning on a principal box is conditioning on its positive-coordinate reduction. -/
theorem condOn_principalBox_eq_normalized_positiveSelected
    (P : StochasticPCACoordinateMomentProfile d)
    (I : Finset (Prim.Idx d)) :
    Prim.Probability.condOn P.core.μ (P.principalBoxEvent I) =
      Prim.Probability.condOn P.core.μ
        (P.normalizedPrincipalBoxEvent (P.positiveSelectedCoordinates I)) :=
  Prim.Probability.condOn_congr_set P.core.μ
    (P.principalBoxEvent_ae_eq_normalized_positiveSelected I)

/-- Effective selected cardinality never exceeds the nominal selected cardinality. -/
theorem effectiveSelectedCardinality_le_card
    (P : StochasticPCACoordinateMomentProfile d)
    (I : Finset (Prim.Idx d)) :
    P.effectiveSelectedCardinality I <= I.card := by
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Under a strictly positive spectrum, no selected coordinate is discarded. -/
theorem positiveSelectedCoordinates_eq_self
    (P : StochasticPCACoordinateMomentProfile d)
    (H : EllipticalCore.StrictlyPositiveSpectrumSource P.core)
    (I : Finset (Prim.Idx d)) :
    P.positiveSelectedCoordinates I = I := by
  ext i
  simp [H.eigenvalue_pos i]

/-- Effective and nominal cardinalities agree under a strictly positive spectrum. -/
theorem effectiveSelectedCardinality_eq_card
    (P : StochasticPCACoordinateMomentProfile d)
    (H : EllipticalCore.StrictlyPositiveSpectrumSource P.core)
    (I : Finset (Prim.Idx d)) :
    P.effectiveSelectedCardinality I = I.card := by
  simp [effectiveSelectedCardinality, P.positiveSelectedCoordinates_eq_self H I]

end StochasticPCACoordinateMomentProfile

namespace EllipticalPCACoordinateConditionalSecondMomentSource

variable {d : Nat} {P : StochasticPCACoordinateMomentProfile d}

/--
Within one effective-cardinality stratum, all coordinates selected by the
reduced positive-coordinate event have the same conditional square moment.
-/
theorem conditionalRadialAngularSqMoment_eq_of_effective_mem
    (Hperm : EllipticalCore.RadialAngularPermutationActionSource P.core)
    {I J : Finset (Prim.Idx d)}
    (hcard : P.effectiveSelectedCardinality I =
      P.effectiveSelectedCardinality J)
    {i j : Prim.Idx d}
    (hi : i ∈ P.positiveSelectedCoordinates I)
    (hj : j ∈ P.positiveSelectedCoordinates J) :
    P.conditionalRadialAngularSqMoment I i =
      P.conditionalRadialAngularSqMoment J j := by
  have hcard' :
      (P.positiveSelectedCoordinates I).card =
        (P.positiveSelectedCoordinates J).card := by
    exact hcard
  rcases exists_pointedPermutation_of_mem hcard' hi hj with
    ⟨sigma, himage, hsigma⟩
  change
    (∫ omega, P.radialAngularSq i omega ∂
        Prim.Probability.condOn P.core.μ (P.principalBoxEvent I)) =
      ∫ omega, P.radialAngularSq j omega ∂
        Prim.Probability.condOn P.core.μ (P.principalBoxEvent J)
  rw [P.condOn_principalBox_eq_normalized_positiveSelected I,
    P.condOn_principalBox_eq_normalized_positiveSelected J]
  simpa [himage, hsigma] using
    (normalizedConditionalRadialAngularSqMoment_image Hperm sigma
      (P.positiveSelectedCoordinates I) i).symm

/--
Within one effective-cardinality stratum, all coordinates outside the reduced
positive-coordinate event have the same conditional square moment.
-/
theorem conditionalRadialAngularSqMoment_eq_of_effective_not_mem
    (Hperm : EllipticalCore.RadialAngularPermutationActionSource P.core)
    {I J : Finset (Prim.Idx d)}
    (hcard : P.effectiveSelectedCardinality I =
      P.effectiveSelectedCardinality J)
    {i j : Prim.Idx d}
    (hi : i ∉ P.positiveSelectedCoordinates I)
    (hj : j ∉ P.positiveSelectedCoordinates J) :
    P.conditionalRadialAngularSqMoment I i =
      P.conditionalRadialAngularSqMoment J j := by
  have hcard' :
      (P.positiveSelectedCoordinates I).card =
        (P.positiveSelectedCoordinates J).card := by
    exact hcard
  rcases exists_pointedPermutation_of_not_mem hcard' hi hj with
    ⟨sigma, himage, hsigma⟩
  change
    (∫ omega, P.radialAngularSq i omega ∂
        Prim.Probability.condOn P.core.μ (P.principalBoxEvent I)) =
      ∫ omega, P.radialAngularSq j omega ∂
        Prim.Probability.condOn P.core.μ (P.principalBoxEvent J)
  rw [P.condOn_principalBox_eq_normalized_positiveSelected I,
    P.condOn_principalBox_eq_normalized_positiveSelected J]
  simpa [himage, hsigma] using
    (normalizedConditionalRadialAngularSqMoment_image Hperm sigma
      (P.positiveSelectedCoordinates I) i).symm

end EllipticalPCACoordinateConditionalSecondMomentSource

end

end Prim.Elliptical
