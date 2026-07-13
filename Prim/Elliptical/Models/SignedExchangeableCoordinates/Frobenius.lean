import Prim.Elliptical.Models.SignedExchangeableCoordinates.BoxVolume
import Prim.Probability.ConditionalCovariance.CentralBox.UpperConstructors
import Prim.Probability.ConditionalCovariance.CentralBox.Metrics
import Prim.Probability.ConditionalCovariance.Preserved.SignSymmetry
import Prim.LinearAlgebra.Majorization.Finite

/-!
Frobenius endpoints for signed-exchangeable actual laws. Conditional sign
symmetry makes every principal-box preserved covariance diagonal, while the
fixed-cardinality moment source controls its diagonal entries.
-/

namespace Prim.Elliptical.SignedExchangeableCoordinates

noncomputable section

namespace Model

open MeasureTheory
open scoped BigOperators

variable {d : Nat} (M : Model d)

/-- A coordinate sign flip kills every off-diagonal principal-box centered product. -/
theorem principalBox_centeredProductMoment_eq_zero
    (q : Real) (hq : 0 <= q) (I : Finset (Prim.Idx d))
    {i j : Prim.Idx d} (hij : i ≠ j) :
    (M.core.principalBoxData q hq).preservedCenteredProductMoment
      M.μ M.Y I i j = 0 := by
  let tau := M.signFlipEquiv i
  have hset : tau ⁻¹' M.core.peelSetEvent q I = M.core.peelSetEvent q I := by
    rw [M.principalBoxEvent_eq_normalizedBoxEvent q I,
      M.signFlip_preimage_normalizedBoxEvent i q I]
  apply Prim.Probability.preservedCenteredProductMoment_eq_zero_of_measurePreserving_odd_even
    d M.μ (M.core.peelSetEvent q I) M.Y tau
      (M.signFlip_measurePreserving i)
  · exact Filter.Eventually.of_forall fun omega => by
      change (omega ∈ tau ⁻¹' M.core.peelSetEvent q I) =
        (omega ∈ M.core.peelSetEvent q I)
      rw [hset]
      rfl
  · exact Filter.Eventually.of_forall fun omega => by
      simp [tau, Y]
  · exact Filter.Eventually.of_forall fun omega => by
      simp [tau, Y, M.standardizedZ_signFlip_of_ne hij.symm]

/-- Squared eigenvalues inherit the antitone order of the positive spectrum. -/
theorem eigenvalue_sq_antitone :
    Antitone (fun i : Prim.Idx d => (M.profile.eigenvalue i) ^ (2 : Nat)) := by
  intro i j hij
  have hle := M.profile.lambda_antitone hij
  nlinarith [M.eigenvalue_pos i, M.eigenvalue_pos j]

/--
The signed-exchangeable moment package and conditional sign symmetry give the
fixed-cardinality affine Frobenius-square formula.
-/
theorem preservedFrobSq_formula [NeZero d]
    (q : Real) (hq : 0 <= q) (k : Nat) (hk_pos : 0 < k) (hk_le : k <= d)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    let Pkg := M.conditionalSecondMomentPackage q hq k hk_pos hk_le
    M.core.preservedFrobSqOn q hq I =
      Pkg.profile.a ^ 2 *
          (∑ j, (M.profile.eigenvalue j) ^ (2 : Nat)) +
        (Pkg.profile.b ^ 2 - Pkg.profile.a ^ 2) *
          (∑ j ∈ I, (M.profile.eigenvalue j) ^ (2 : Nat)) := by
  let Pkg := M.conditionalSecondMomentPackage q hq k hk_pos hk_le
  have hdiag : forall j,
      (M.core.principalBoxData q hq).preservedCenteredProductMoment
          M.core.μ M.core.Y I j j =
        (if j ∈ I then Pkg.profile.b else Pkg.profile.a) *
          M.core.profile.eigenvalue j := by
    intro j
    rw [← Pkg.profile_core]
    simpa only [Pkg.profile_q] using
      Pkg.source.centeredProductMoment_formula I hI j
  let D :=
    (M.core.principalBoxData q hq)
      |>.diagonalPreservedCovarianceOfCenteredProductMomentAndUpperCenteredProductMoment
        M.μ M.Y I
        (fun j => (if j ∈ I then Pkg.profile.b else Pkg.profile.a) *
          M.profile.eigenvalue j)
        hdiag (fun {_i _j} hij =>
          M.principalBox_centeredProductMoment_eq_zero q hq I hij.ne)
  calc
    M.core.preservedFrobSqOn q hq I =
        ∑ j, (D.diagVal j) ^ (2 : Nat) := by
      exact D.preservedFrobSq_eq_sum_sq_diagVal
    _ = ∑ j, (((if j ∈ I then Pkg.profile.b else Pkg.profile.a) *
          M.profile.eigenvalue j) ^ (2 : Nat)) := by
      apply Finset.sum_congr rfl
      intro j _hj
      rfl
    _ = Pkg.profile.a ^ 2 *
          (∑ j, (M.profile.eigenvalue j) ^ (2 : Nat)) +
        (Pkg.profile.b ^ 2 - Pkg.profile.a ^ 2) *
          (∑ j ∈ I, (M.profile.eigenvalue j) ^ (2 : Nat)) := by
      simp_rw [show forall j : Prim.Idx d,
          (((if j ∈ I then Pkg.profile.b else Pkg.profile.a) *
            M.profile.eigenvalue j) ^ (2 : Nat)) =
            Pkg.profile.a ^ 2 * (M.profile.eigenvalue j) ^ (2 : Nat) +
              (Pkg.profile.b ^ 2 - Pkg.profile.a ^ 2) *
                if j ∈ I then (M.profile.eigenvalue j) ^ (2 : Nat) else 0
        from fun j => by split_ifs <;> ring,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      simp

/-- The affine squared-moment coefficient is nonpositive. -/
theorem frobeniusCoeff_nonpos [NeZero d]
    (q : Real) (hq : 0 <= q) (k : Nat) (hk_pos : 0 < k) (hk_le : k <= d) :
    let Pkg := M.conditionalSecondMomentPackage q hq k hk_pos hk_le
    Pkg.profile.b ^ 2 - Pkg.profile.a ^ 2 <= 0 := by
  let Pkg := M.conditionalSecondMomentPackage q hq k hk_pos hk_le
  have hba : Pkg.profile.b <= Pkg.profile.a := sub_nonpos.mp Pkg.source.coeff_nonpos
  nlinarith [Pkg.profile_a_nonneg, Pkg.profile_b_nonneg]

end Model

namespace Representation

open MeasureTheory ProbabilityTheory Prim.LinearAlgebra

variable {d : Nat} {Omega : Type*} [MeasurableSpace Omega]
    {mu : Measure Omega} {X : Omega -> Prim.Vec d}
    (E : Representation mu X)

/-- Actual preserved covariance Frobenius square on the canonical PCA box. -/
noncomputable def actualPcaFrobeniusSq [NeZero d]
    (alpha : Real) (I : Finset (Prim.Idx d)) : Real :=
  Prim.Probability.preservedFrobSq d mu
    (E.actualPcaCoordinates ⁻¹' E.pcaTargetSet alpha I) E.actualPcaCoordinates

/-- Actual and model Frobenius squares agree by identical distribution. -/
theorem actualPcaFrobeniusSq_eq_model [NeZero d]
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2)
    (I : Finset (Prim.Idx d)) :
    E.actualPcaFrobeniusSq alpha I = E.model.core.preservedFrobSqOn
      (E.model.centralQuantileRadius alpha)
      (E.model.centralQuantileRadius_nonneg hpos hhalf) I := by
  have h := Prim.Probability.preservedFrobSq_preimage_eq
    E.principalCoordinates_identDistrib_modelY
    (E.measurableSet_pcaTargetSet alpha I)
  simpa only [actualPcaFrobeniusSq, actualPcaCoordinates, pcaTargetSet,
    PCACoordinateCore.preservedFrobSqOn, PCACoordinateCore.peelSetEvent,
    Prim.Probability.CentralBoxData.preservedFrobSq,
    Prim.Probability.peelEvent_eq_preimage_peelTargetSet] using h

/-- Leading and pettiest covariance-PCA sets are the actual Frobenius-square endpoints. -/
theorem actualPcaFrobeniusSqEndpoint [NeZero d]
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2)
    (k : Nat) (hk_pos : 0 < k) (hk_le : k <= d)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    E.actualPcaFrobeniusSq alpha
        (E.toCovariancePrincipalBasisData.leadingSet k) <=
      E.actualPcaFrobeniusSq alpha I /\
    E.actualPcaFrobeniusSq alpha I <=
      E.actualPcaFrobeniusSq alpha
        (E.toCovariancePrincipalBasisData.trailingSet k) := by
  let q := E.model.centralQuantileRadius alpha
  let hq := E.model.centralQuantileRadius_nonneg hpos hhalf
  let Pkg := E.model.conditionalSecondMomentPackage q hq k hk_pos hk_le
  have hcoeff : Pkg.profile.b ^ 2 - Pkg.profile.a ^ 2 <= 0 :=
    E.model.frobeniusCoeff_nonpos q hq k hk_pos hk_le
  have hsquare :
      (∑ j ∈ E.toCovariancePrincipalBasisData.trailingSet k,
          (E.model.profile.eigenvalue j) ^ (2 : Nat)) <=
        (∑ j ∈ I, (E.model.profile.eigenvalue j) ^ (2 : Nat)) /\
      (∑ j ∈ I, (E.model.profile.eigenvalue j) ^ (2 : Nat)) <=
        (∑ j ∈ E.toCovariancePrincipalBasisData.leadingSet k,
          (E.model.profile.eigenvalue j) ^ (2 : Nat)) := by
    constructor
    · simpa [E.toCovariancePrincipalBasisData.trailingSet_eq_trailingIndexSet,
        trailingPartialSum] using
        trailingPartialSum_le_sum_of_card_eq
          (fun j => (E.model.profile.eigenvalue j) ^ (2 : Nat))
          E.model.eigenvalue_sq_antitone hI
    · simpa [E.toCovariancePrincipalBasisData.leadingSet_eq_leadingIndexSet,
        leadingPartialSum] using
        sum_le_leadingPartialSum_of_card_eq
          (fun j => (E.model.profile.eigenvalue j) ^ (2 : Nat))
          E.model.eigenvalue_sq_antitone hI
  rw [E.actualPcaFrobeniusSq_eq_model alpha hpos hhalf
      (E.toCovariancePrincipalBasisData.leadingSet k),
    E.actualPcaFrobeniusSq_eq_model alpha hpos hhalf I,
    E.actualPcaFrobeniusSq_eq_model alpha hpos hhalf
      (E.toCovariancePrincipalBasisData.trailingSet k),
    E.model.preservedFrobSq_formula q hq k hk_pos hk_le _
      (E.toCovariancePrincipalBasisData.leadingSet_card hk_le),
    E.model.preservedFrobSq_formula q hq k hk_pos hk_le I hI,
    E.model.preservedFrobSq_formula q hq k hk_pos hk_le _
      (E.toCovariancePrincipalBasisData.trailingSet_card hk_le)]
  let offset := Pkg.profile.a ^ 2 *
    (∑ j, (E.model.profile.eigenvalue j) ^ (2 : Nat))
  constructor
  · simpa [Pkg, offset, add_comm] using
      add_le_add_left (mul_le_mul_of_nonpos_left hsquare.2 hcoeff) offset
  · simpa [Pkg, offset, add_comm] using
      add_le_add_left (mul_le_mul_of_nonpos_left hsquare.1 hcoeff) offset

/-- Actual preserved covariance Frobenius norm on the canonical PCA box. -/
noncomputable def actualPcaFrobeniusNorm [NeZero d]
    (alpha : Real) (I : Finset (Prim.Idx d)) : Real :=
  Real.sqrt (E.actualPcaFrobeniusSq alpha I)

/-- Leading and pettiest covariance-PCA sets are the actual Frobenius-norm endpoints. -/
theorem actualPcaFrobeniusNormEndpoint [NeZero d]
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2)
    (k : Nat) (hk_pos : 0 < k) (hk_le : k <= d)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    E.actualPcaFrobeniusNorm alpha
        (E.toCovariancePrincipalBasisData.leadingSet k) <=
      E.actualPcaFrobeniusNorm alpha I /\
    E.actualPcaFrobeniusNorm alpha I <=
      E.actualPcaFrobeniusNorm alpha
        (E.toCovariancePrincipalBasisData.trailingSet k) := by
  have h := E.actualPcaFrobeniusSqEndpoint alpha hpos hhalf k hk_pos hk_le I hI
  exact ⟨Real.sqrt_le_sqrt h.1, Real.sqrt_le_sqrt h.2⟩

/-- Leading PCA coordinates minimize the actual Frobenius norm. -/
theorem actualPcaFrobeniusNorm_leading_isMinOn [NeZero d]
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2)
    (k : Nat) (hk_pos : 0 < k) (hk_le : k <= d) :
    IsMinOn (E.actualPcaFrobeniusNorm alpha) (coordinateSelections d k)
      (E.toCovariancePrincipalBasisData.leadingSet k) := by
  rw [isMinOn_iff]
  intro I hI
  exact (E.actualPcaFrobeniusNormEndpoint alpha hpos hhalf k hk_pos hk_le I hI).1

/-- Pettiest PCA coordinates maximize the actual Frobenius norm. -/
theorem actualPcaFrobeniusNorm_trailing_isMaxOn [NeZero d]
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2)
    (k : Nat) (hk_pos : 0 < k) (hk_le : k <= d) :
    IsMaxOn (E.actualPcaFrobeniusNorm alpha) (coordinateSelections d k)
      (E.toCovariancePrincipalBasisData.trailingSet k) := by
  rw [isMaxOn_iff]
  intro I hI
  exact (E.actualPcaFrobeniusNormEndpoint alpha hpos hhalf k hk_pos hk_le I hI).2

/--
Publication-facing actual-law Frobenius theorem under signed exchangeability,
without independence or ellipticity.
-/
theorem actualPcaFrobeniusNormSelectionOptimality [NeZero d]
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2)
    (k : Nat) (hk_pos : 0 < k) (hk_le : k <= d) :
    E.toCovariancePrincipalBasisData.leadingSet k ∈ coordinateSelections d k /\
    E.toCovariancePrincipalBasisData.trailingSet k ∈ coordinateSelections d k /\
    IsMinOn (E.actualPcaFrobeniusNorm alpha) (coordinateSelections d k)
      (E.toCovariancePrincipalBasisData.leadingSet k) /\
    IsMaxOn (E.actualPcaFrobeniusNorm alpha) (coordinateSelections d k)
      (E.toCovariancePrincipalBasisData.trailingSet k) := by
  exact ⟨E.toCovariancePrincipalBasisData.leadingSet_card hk_le,
    E.toCovariancePrincipalBasisData.trailingSet_card hk_le,
    E.actualPcaFrobeniusNorm_leading_isMinOn alpha hpos hhalf k hk_pos hk_le,
    E.actualPcaFrobeniusNorm_trailing_isMaxOn alpha hpos hhalf k hk_pos hk_le⟩

end Representation

end

end Prim.Elliptical.SignedExchangeableCoordinates
