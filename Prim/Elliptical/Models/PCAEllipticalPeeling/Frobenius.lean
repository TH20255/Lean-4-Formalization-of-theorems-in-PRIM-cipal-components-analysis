import Prim.Elliptical.Models.PCAEllipticalPeeling
import Prim.Elliptical.StochasticRepresentation.PCACoordinate.ConditionalSecondMoment.Frobenius

/-!
Exact-alpha Frobenius-square endpoints for the centered full-rank elliptical
PCA model.
-/

namespace Prim.Elliptical.PCAEllipticalPeelingModel

open MeasureTheory
open IndependentRadialAngularModel

noncomputable section

namespace CenteredModel

variable {d k : Nat} [NeZero d] (M : CenteredModel d)

/-- Interior representative profile at the paper's exact marginal radius. -/
noncomputable def interiorFrobeniusMomentProfile
    (P : PeelingParameters (d := d) k) (hk_lt : k < d) :
    StochasticPCACoordinateMomentProfile d :=
  StochasticPCACoordinateMomentProfile.ofRepresentativeMoments
    M.toPositiveModel.core (M.principalRadius P.alpha) (M.principalRadius_nonneg P)
    (PCACoordinateRepresentative.set (d := d) (k := k))
    (PCACoordinateRepresentative.selected P.k_pos hk_lt)
    (PCACoordinateRepresentative.outside hk_lt)

/-- Derived interior conditional-moment source used by the Frobenius theorem. -/
noncomputable def interiorFrobeniusMomentSource
    (P : PeelingParameters (d := d) k) (hk_lt : k < d) :
  EllipticalPCACoordinateConditionalSecondMomentSource
      (M.interiorFrobeniusMomentProfile P hk_lt) k :=
  EllipticalPCACoordinateConditionalSecondMomentSource.ofRepresentativeMomentsAndPermutationSignFlipActions
      M.toPositiveModel.core (M.principalRadius P.alpha) (M.principalRadius_nonneg P)
      (PCACoordinateRepresentative.set (d := d) (k := k))
      (PCACoordinateRepresentative.card hk_lt)
      (PCACoordinateRepresentative.selected P.k_pos hk_lt)
      (PCACoordinateRepresentative.outside hk_lt)
      (PCACoordinateRepresentative.selected_mem P.k_pos hk_lt)
      (PCACoordinateRepresentative.outside_not_mem hk_lt)
      M.eigenvalue_pos M.toPositiveModel.radialAngularPermutationActionSource
      M.toPositiveModel.radialAngularSignFlipActionSource
      M.toPositiveModel.integrable_radius_sq

/-- The unselected interior conditional square-moment coefficient is nonnegative. -/
theorem interiorFrobeniusMomentProfile_a_nonneg
    (P : PeelingParameters (d := d) k) (hk_lt : k < d) :
    0 <= (M.interiorFrobeniusMomentProfile P hk_lt).a := by
  simpa [interiorFrobeniusMomentProfile] using
    (M.interiorFrobeniusMomentProfile P hk_lt).conditionalRadialAngularSqMoment_nonneg
      (PCACoordinateRepresentative.set (d := d) (k := k))
      (PCACoordinateRepresentative.outside hk_lt)

/-- The selected interior conditional square-moment coefficient is nonnegative. -/
theorem interiorFrobeniusMomentProfile_b_nonneg
    (P : PeelingParameters (d := d) k) (hk_lt : k < d) :
    0 <= (M.interiorFrobeniusMomentProfile P hk_lt).b := by
  simpa [interiorFrobeniusMomentProfile] using
    (M.interiorFrobeniusMomentProfile P hk_lt).conditionalRadialAngularSqMoment_nonneg
      (PCACoordinateRepresentative.set (d := d) (k := k))
      (PCACoordinateRepresentative.selected P.k_pos hk_lt)

/-- Preserved Frobenius-square on the exact-alpha PCA quantile interval event. -/
noncomputable def pcaFrobeniusSq
    (P : PeelingParameters (d := d) k) (I : Finset (Prim.Idx d)) : Real :=
  Prim.Probability.preservedFrobSq d M.toPositiveModel.core.μ
    ((M.principalCentralQuantileSource P).toCentralQuantileBoxData.intervalEvent I)
    M.toPositiveModel.core.Y

/-- The exact-alpha objective is the core principal-box Frobenius-square at the same radius. -/
theorem pcaFrobeniusSq_eq_preservedFrobSqOn
    (P : PeelingParameters (d := d) k) (I : Finset (Prim.Idx d)) :
    M.pcaFrobeniusSq P I =
      M.toPositiveModel.core.preservedFrobSqOn
        (M.principalRadius P.alpha) (M.principalRadius_nonneg P) I := by
  unfold pcaFrobeniusSq
  rw [(M.principalCentralQuantileSource P).intervalEvent_eq_corePeelSetEvent I]
  exact (M.toPositiveModel.core.preservedFrobSqOn_eq
    (M.principalRadius P.alpha) (M.principalRadius_nonneg P) I).symm

/-- Interior exact-alpha affine Frobenius-square formula. -/
theorem pcaFrobeniusSq_formula_of_lt
    (P : PeelingParameters (d := d) k) (hk_lt : k < d)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    let Q := M.interiorFrobeniusMomentProfile P hk_lt
    M.pcaFrobeniusSq P I =
      Q.a ^ 2 * Finset.sum Finset.univ
        (fun j => (M.profile.eigenvalue j) ^ (2 : Nat)) +
        (Q.b ^ 2 - Q.a ^ 2) * M.toPositiveModel.core.selectedEigenSqSum I := by
  dsimp only
  rw [M.pcaFrobeniusSq_eq_preservedFrobSqOn P I]
  exact (M.interiorFrobeniusMomentSource P hk_lt).preservedFrobSq_formula
    M.toPositiveModel.radialAngularSignFlipActionSource I hI

/-- Interior fixed-cardinality exact-alpha Frobenius-square endpoints. -/
theorem pcaFrobeniusSqEndpoint_of_lt
    (P : PeelingParameters (d := d) k) (hk_lt : k < d)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    M.pcaFrobeniusSq P
        (M.toPositiveModel.core.toPrincipalBasisData.leadingSet k) <=
      M.pcaFrobeniusSq P I /\
      M.pcaFrobeniusSq P I <=
        M.pcaFrobeniusSq P
          (M.toPositiveModel.core.toPrincipalBasisData.trailingSet k) := by
  rw [M.pcaFrobeniusSq_eq_preservedFrobSqOn,
    M.pcaFrobeniusSq_eq_preservedFrobSqOn,
    M.pcaFrobeniusSq_eq_preservedFrobSqOn]
  exact (M.interiorFrobeniusMomentSource P hk_lt).preservedFrobSq_endpointSandwich
    M.toPositiveModel.radialAngularSignFlipActionSource
    (M.interiorFrobeniusMomentProfile_a_nonneg P hk_lt)
    (M.interiorFrobeniusMomentProfile_b_nonneg P hk_lt)
    P.k_le_dimension I hI

/--
Paper-model Frobenius-square theorem for every `0 < k <= d`: leading PCA
coordinates minimize the objective and trailing coordinates maximize it.
-/
theorem pcaFrobeniusSqEndpoint
    (P : PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    M.pcaFrobeniusSq P
        (M.toPositiveModel.core.toPrincipalBasisData.leadingSet k) <=
      M.pcaFrobeniusSq P I /\
      M.pcaFrobeniusSq P I <=
        M.pcaFrobeniusSq P
          (M.toPositiveModel.core.toPrincipalBasisData.trailingSet k) := by
  by_cases hk_lt : k < d
  · exact M.pcaFrobeniusSqEndpoint_of_lt P hk_lt I hI
  · have hk_eq : k = d := Nat.le_antisymm P.k_le_dimension (Nat.le_of_not_gt hk_lt)
    have hIuniv : I = Finset.univ := Finset.eq_univ_of_card I (by simpa [hk_eq] using hI)
    have hlead : M.toPositiveModel.core.toPrincipalBasisData.leadingSet k = Finset.univ := by
      rw [hk_eq]
      exact M.toPositiveModel.core.toPrincipalBasisData.leadingSet_all
    have htrail : M.toPositiveModel.core.toPrincipalBasisData.trailingSet k = Finset.univ := by
      rw [hk_eq]
      exact M.toPositiveModel.core.toPrincipalBasisData.trailingSet_all
    rw [hlead, hIuniv, htrail]
    exact ⟨le_rfl, le_rfl⟩

/-- Frobenius norm on the exact-alpha PCA quantile interval event. -/
noncomputable def pcaFrobeniusNorm
    (P : PeelingParameters (d := d) k) (I : Finset (Prim.Idx d)) : Real :=
  Real.sqrt (M.pcaFrobeniusSq P I)

/--
Paper-model Frobenius-norm theorem for every `0 < k <= d`, obtained from the
checked Frobenius-square endpoints by monotonicity of the square root.
-/
theorem pcaFrobeniusNormEndpoint
    (P : PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    M.pcaFrobeniusNorm P
        (M.toPositiveModel.core.toPrincipalBasisData.leadingSet k) <=
      M.pcaFrobeniusNorm P I /\
      M.pcaFrobeniusNorm P I <=
        M.pcaFrobeniusNorm P
          (M.toPositiveModel.core.toPrincipalBasisData.trailingSet k) := by
  rcases M.pcaFrobeniusSqEndpoint P I hI with ⟨hlead, htrail⟩
  exact ⟨Real.sqrt_le_sqrt hlead, Real.sqrt_le_sqrt htrail⟩

end CenteredModel

end

end Prim.Elliptical.PCAEllipticalPeelingModel
