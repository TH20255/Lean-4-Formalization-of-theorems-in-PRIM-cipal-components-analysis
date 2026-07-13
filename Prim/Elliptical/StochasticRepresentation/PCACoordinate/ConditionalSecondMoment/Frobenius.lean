import Prim.Elliptical.Core.Frobenius
import Prim.Elliptical.StochasticRepresentation.PCACoordinate.ConditionalSecondMoment.Conversions
import Prim.Elliptical.Core.Quantile.RadialAngularSignFlipSources.Action.Separated
import Prim.LinearAlgebra.Majorization.Finite
import Prim.Probability.ConditionalCovariance.CentralBox.SignSymmetry

/-!
Frobenius-square consequences of the fixed-cardinality PCA conditional-moment
source. Coordinate sign flips eliminate off-diagonal centered products, while
the source's selected/unselected diagonal moments give the affine squared-
eigenvalue formula.
-/

namespace Prim.Elliptical

open MeasureTheory
open Prim.LinearAlgebra
open scoped BigOperators

noncomputable section

namespace StochasticPCACoordinateMomentProfile

variable {d : Nat}

/-- Every conditional radial/angular coordinate-square moment is nonnegative. -/
theorem conditionalRadialAngularSqMoment_nonneg
    (P : StochasticPCACoordinateMomentProfile d)
    (I : Finset (Prim.Idx d)) (j : Prim.Idx d) :
    0 <= P.conditionalRadialAngularSqMoment I j := by
  apply integral_nonneg
  intro omega
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

end StochasticPCACoordinateMomentProfile

namespace EllipticalPCACoordinateConditionalSecondMomentSource

variable {d k : Nat} {P : StochasticPCACoordinateMomentProfile d}

/-- A coordinate sign flip kills every upper off-diagonal centered product. -/
theorem principalBox_upperCenteredProductMoment_eq_zero_of_signFlip
    (Hflip : EllipticalCore.RadialAngularSignFlipActionSource P.core)
    (I : Finset (Prim.Idx d)) {i j : Prim.Idx d} (hij : i < j) :
    (P.core.principalBoxData P.q P.q_nonneg).preservedCenteredProductMoment
        P.core.μ P.core.Y I i j = 0 := by
  rcases Hflip.principalSelectedAbsUpperSignSymmetry I hij with
    ⟨tau, htau, habs, hodd, heven⟩
  exact
    (P.core.principalBoxData P.q P.q_nonneg)
      |>.preservedCenteredProductMoment_eq_zero_of_measurePreserving_abs_odd_even
        P.core.μ P.core.Y I tau htau habs i j hodd heven

/-- The source and sign-flip action give the fixed-cardinality affine Frobenius-square formula. -/
theorem preservedFrobSq_formula
    (S : EllipticalPCACoordinateConditionalSecondMomentSource P k)
    (Hflip : EllipticalCore.RadialAngularSignFlipActionSource P.core)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    P.core.preservedFrobSqOn P.q P.q_nonneg I =
      P.a ^ 2 * (Finset.sum Finset.univ
        (fun j => (P.core.profile.eigenvalue j) ^ (2 : Nat))) +
        (P.b ^ 2 - P.a ^ 2) * P.core.selectedEigenSqSum I := by
  exact P.core.preservedFrobSqOn_eq_affine_selectedEigenSqSum_ofCenteredProductMomentAndUpperCenteredProductMoment
    P.q P.q_nonneg I P.a P.b
    (fun j => S.centeredProductMoment_formula I hI j)
    (fun {_i _j} hij =>
      principalBox_upperCenteredProductMoment_eq_zero_of_signFlip Hflip I hij)

/-- Nonnegative selected and unselected moments make the squared affine coefficient nonpositive. -/
theorem frobeniusCoeff_nonpos
    (S : EllipticalPCACoordinateConditionalSecondMomentSource P k)
    (ha : 0 <= P.a) (hb : 0 <= P.b) :
    P.b ^ 2 - P.a ^ 2 <= 0 := by
  have hba : P.b <= P.a := sub_nonpos.mp S.coeff_nonpos
  nlinarith

/--
At fixed cardinality, leading PCA coordinates minimize preserved
Frobenius-square and trailing coordinates maximize it.
-/
theorem preservedFrobSq_endpointSandwich
    (S : EllipticalPCACoordinateConditionalSecondMomentSource P k)
    (Hflip : EllipticalCore.RadialAngularSignFlipActionSource P.core)
    (ha : 0 <= P.a) (hb : 0 <= P.b) (hk : k <= d)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    P.core.preservedFrobSqOn P.q P.q_nonneg
        (P.core.toPrincipalBasisData.leadingSet k) <=
      P.core.preservedFrobSqOn P.q P.q_nonneg I /\
      P.core.preservedFrobSqOn P.q P.q_nonneg I <=
        P.core.preservedFrobSqOn P.q P.q_nonneg
          (P.core.toPrincipalBasisData.trailingSet k) := by
  let offset := P.a ^ 2 * Finset.sum Finset.univ
    (fun j => (P.core.profile.eigenvalue j) ^ (2 : Nat))
  let coeff := P.b ^ 2 - P.a ^ 2
  have hcoeff : coeff <= 0 := by
    exact S.frobeniusCoeff_nonpos ha hb
  have hlead_card :
      (P.core.toPrincipalBasisData.leadingSet k).card = k :=
    P.core.toPrincipalBasisData.leadingSet_card hk
  have htrail_card :
      (P.core.toPrincipalBasisData.trailingSet k).card = k :=
    P.core.toPrincipalBasisData.trailingSet_card hk
  have hlead := S.preservedFrobSq_formula Hflip
    (P.core.toPrincipalBasisData.leadingSet k) hlead_card
  have hselected := S.preservedFrobSq_formula Hflip I hI
  have htrail := S.preservedFrobSq_formula Hflip
    (P.core.toPrincipalBasisData.trailingSet k) htrail_card
  have hsq :
      P.core.selectedEigenSqSum (P.core.toPrincipalBasisData.trailingSet k) <=
        P.core.selectedEigenSqSum I /\
      P.core.selectedEigenSqSum I <=
        P.core.selectedEigenSqSum (P.core.toPrincipalBasisData.leadingSet k) := by
    constructor
    · simpa [EllipticalCore.selectedEigenSqSum, trailingPartialSum,
        P.core.toPrincipalBasisData.trailingSet_eq_trailingIndexSet] using
        trailingPartialSum_le_sum_of_card_eq
          (fun j => (P.core.profile.eigenvalue j) ^ (2 : Nat))
          (fun {_i _j} hij => P.core.eigenvalue_sq_antitone hij) hI
    · simpa [EllipticalCore.selectedEigenSqSum, leadingPartialSum,
        P.core.toPrincipalBasisData.leadingSet_eq_leadingIndexSet] using
        sum_le_leadingPartialSum_of_card_eq
          (fun j => (P.core.profile.eigenvalue j) ^ (2 : Nat))
          (fun {_i _j} hij => P.core.eigenvalue_sq_antitone hij) hI
  rw [hlead, hselected, htrail]
  constructor
  · simpa [offset, coeff, add_comm] using
      add_le_add_left (mul_le_mul_of_nonpos_left hsq.2 hcoeff) offset
  · simpa [offset, coeff, add_comm] using
      add_le_add_left (mul_le_mul_of_nonpos_left hsq.1 hcoeff) offset

end EllipticalPCACoordinateConditionalSecondMomentSource

end

end Prim.Elliptical
