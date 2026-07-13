import Prim.Elliptical.StochasticRepresentation.PCACoordinate.Basic
import Prim.Elliptical.StochasticRepresentation.PCACoordinate.ConditionalSecondMoment.MeanZero
import Prim.Elliptical.StochasticRepresentation.AmbientAngular.ConditionalSphericalSource.Basic
import Prim.Elliptical.StochasticRepresentation.DiagonalProfile.Basic
import Prim.Elliptical.Core.TraceFormula.Base.Affine
import Prim.Proofs.RotationOptimality.CovarianceLanding.Basics.Representation.EventEquiv

/-!
Conversions from primitive PCA conditional moments to the public endpoint
source, plus one-way compatibility conversions from stronger ambient sources.
-/

namespace Prim.Elliptical

open Prim.LinearAlgebra
open Prim.LinearAlgebra.DoublyStochasticKernel
open Prim.Proofs
open Prim.Proofs.CardinalOrderedValueKDimensionalRotationConExpProfile
open MeasureTheory
open scoped BigOperators

noncomputable section

namespace StochasticDiagonalProfile

variable {d : Nat}

/-- Nonnegativity transported to the diagonal profile radius. -/
theorem diagonal_q_nonneg (D : StochasticDiagonalProfile d) : 0 <= D.diagonal.q := by
  rw [D.same_radius]
  exact D.radius_nonneg

end StochasticDiagonalProfile

namespace StochasticPCACoordinateMomentProfile

variable {d : Nat}

/-- Forget the already-packaged diagonal formula and retain only primitive moment data. -/
noncomputable def ofStochasticDiagonalProfile (D : StochasticDiagonalProfile d) :
    StochasticPCACoordinateMomentProfile d where
  core := D.diagonal.core
  q := D.diagonal.q
  q_nonneg := D.diagonal_q_nonneg
  a := D.diagonal.a
  b := D.diagonal.b

@[simp] theorem ofStochasticDiagonalProfile_core (D : StochasticDiagonalProfile d) :
    (ofStochasticDiagonalProfile D).core = D.diagonal.core := rfl

@[simp] theorem ofStochasticDiagonalProfile_q (D : StochasticDiagonalProfile d) :
    (ofStochasticDiagonalProfile D).q = D.diagonal.q := rfl

@[simp] theorem ofStochasticDiagonalProfile_a (D : StochasticDiagonalProfile d) :
    (ofStochasticDiagonalProfile D).a = D.diagonal.a := rfl

@[simp] theorem ofStochasticDiagonalProfile_b (D : StochasticDiagonalProfile d) :
    (ofStochasticDiagonalProfile D).b = D.diagonal.b := rfl

end StochasticPCACoordinateMomentProfile

namespace EllipticalPCACoordinateConditionalSecondMomentSource

variable {d : Nat} {P : StochasticPCACoordinateMomentProfile d} {k : Nat}

/-- A principal-box conditioned measure is the identity representation event. -/
theorem condOn_principalBox_eq_identityRep
    (D : StochasticDiagonalProfile d) (I : Finset (Prim.Idx d)) :
    Prim.Probability.condOn D.diagonal.core.μ
        ((D.diagonal.core.principalBoxData D.diagonal.q
          D.diagonal_q_nonneg).event D.diagonal.core.Y I) =
      Prim.Probability.condOn D.diagonal.core.μ
        (rotatedRepPeelEvent D.diagonal
          (OrthogonalMatrixRotation.identity d) I) := by
  rw [D.diagonal.core.principalBoxData_event_eq_peelSetEvent]
  rw [← rotatedPeelEvent_identity]
  exact condOn_rotatedPeelEvent_eq_rep D.diagonal
    (OrthogonalMatrixRotation.identity d) I

/--
Specialize the stronger arbitrary-rotation source to the primitive PCA moment
profile. This compatibility conversion is intentionally one-way.
-/
noncomputable def ofAmbientConditionalSphericalSource
    {D : StochasticDiagonalProfile d}
    (A : StochasticAmbientConditionalSphericalSecondMomentSource D k)
    (hcoeff : D.diagonal.b - D.diagonal.a <= 0)
    (hmean :
      forall I, I.card = k -> forall j,
        Prim.Probability.meanVec d
          (Prim.Probability.condOn D.diagonal.core.μ
            ((D.diagonal.core.principalBoxData D.diagonal.q
              D.diagonal_q_nonneg).event D.diagonal.core.Y I))
          D.diagonal.core.Y j = 0) :
    EllipticalPCACoordinateConditionalSecondMomentSource
      (StochasticPCACoordinateMomentProfile.ofStochasticDiagonalProfile D) k where
  coeff_nonpos := hcoeff
  mean_zero := hmean
  weightedSecondMoment_not_mem := by
    intro I hI j hj
    change D.diagonal.core.profile.eigenvalue j *
        (∫ omega,
          (D.diagonal.core.R omega) ^ (2 : Nat) *
            (D.diagonal.core.O omega j) ^ (2 : Nat) ∂
          Prim.Probability.condOn D.diagonal.core.μ
            ((D.diagonal.core.principalBoxData D.diagonal.q
              D.diagonal_q_nonneg).event D.diagonal.core.Y I)) =
      D.diagonal.a * D.diagonal.core.profile.eigenvalue j
    rw [condOn_principalBox_eq_identityRep D I]
    exact A.weightedSecondMoment_not_mem
      (OrthogonalMatrixRotation.identity d) I hI hj
  weightedSecondMoment_mem := by
    intro I hI j hj
    change D.diagonal.core.profile.eigenvalue j *
        (∫ omega,
          (D.diagonal.core.R omega) ^ (2 : Nat) *
            (D.diagonal.core.O omega j) ^ (2 : Nat) ∂
          Prim.Probability.condOn D.diagonal.core.μ
            ((D.diagonal.core.principalBoxData D.diagonal.q
              D.diagonal_q_nonneg).event D.diagonal.core.Y I)) =
      D.diagonal.b * D.diagonal.core.profile.eigenvalue j
    rw [condOn_principalBox_eq_identityRep D I]
    have hmoment := A.weightedSecondMoment_mem
      (OrthogonalMatrixRotation.identity d) I hI hj
    have hdiag := A.sphericalDiagonalMoment_eq_matrix
      (OrthogonalMatrixRotation.identity d) j
    calc
      D.diagonal.core.profile.eigenvalue j *
          (∫ omega,
            (D.diagonal.core.R omega) ^ (2 : Nat) *
              (D.diagonal.core.O omega j) ^ (2 : Nat) ∂
            Prim.Probability.condOn D.diagonal.core.μ
              (rotatedRepPeelEvent D.diagonal
                (OrthogonalMatrixRotation.identity d) I)) =
        D.diagonal.a * D.diagonal.core.profile.eigenvalue j +
          (D.diagonal.b - D.diagonal.a) *
            D.diagonal.core.profile.eigenvalue j := by
          simpa [hdiag, OrthogonalMatrixRotation.identity_matrix,
            Matrix.one_apply] using hmoment
      _ = D.diagonal.b * D.diagonal.core.profile.eigenvalue j := by
        ring

/--
Ambient compatibility conversion with the conditional mean derived from a
radial/angular coordinate sign-flip action.
-/
noncomputable def ofAmbientConditionalSphericalSourceAndRadialAngularSignFlipAction
    {D : StochasticDiagonalProfile d}
    (A : StochasticAmbientConditionalSphericalSecondMomentSource D k)
    (hcoeff : D.diagonal.b - D.diagonal.a <= 0)
    (Hflip :
      EllipticalCore.RadialAngularSignFlipActionSource D.diagonal.core) :
    EllipticalPCACoordinateConditionalSecondMomentSource
      (StochasticPCACoordinateMomentProfile.ofStochasticDiagonalProfile D) k :=
  ofAmbientConditionalSphericalSource A hcoeff
    (fun I _hI j =>
      principalBox_mean_zero_of_radialAngularSignFlipAction
        (P := StochasticPCACoordinateMomentProfile.ofStochasticDiagonalProfile D)
        Hflip I j)

/-- The weighted radial/angular law gives the raw principal-coordinate moment. -/
theorem rawSecondMoment_formula
    (S : EllipticalPCACoordinateConditionalSecondMomentSource P k)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) (j : Prim.Idx d) :
    (∫ omega, P.core.Y omega j * P.core.Y omega j ∂
      Prim.Probability.condOn P.core.μ
        ((P.core.principalBoxData P.q P.q_nonneg).event P.core.Y I)) =
      (if j ∈ I then P.b else P.a) * P.core.profile.eigenvalue j := by
  rw [P.core.rawSecondIntegral_eq_eigenvalue_mul_radialAngularSqIntegral]
  exact S.weightedSecondMoment_formula I hI j

/-- The source gives the fixed-cardinality centered diagonal formula. -/
theorem centeredProductMoment_formula
    (S : EllipticalPCACoordinateConditionalSecondMomentSource P k)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) (j : Prim.Idx d) :
    (P.core.principalBoxData P.q P.q_nonneg).preservedCenteredProductMoment
        P.core.μ P.core.Y I j j =
      (if j ∈ I then P.b else P.a) * P.core.profile.eigenvalue j := by
  simpa [Prim.Probability.CentralBoxData.preservedCenteredProductMoment] using
    Prim.Probability.preservedCenteredProductMoment_diag_eq_of_mean_zero_and_integral
      d P.core.μ
      ((P.core.principalBoxData P.q P.q_nonneg).event P.core.Y I)
      P.core.Y j (S.mean_zero I hI j) (S.rawSecondMoment_formula I hI j)

/-- The conditional source yields the affine trace formula at cardinality `k`. -/
theorem preservedTrace_formula
    (S : EllipticalPCACoordinateConditionalSecondMomentSource P k)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    P.core.preservedTraceOn P.q I =
      P.a * (Finset.sum Finset.univ P.core.profile.eigenvalue) +
        (P.b - P.a) * eigenSum P.core I := by
  exact P.core.preservedTraceOn_eq_affine_eigenSum_ofCenteredProductMomentDiag
    P.q P.q_nonneg I P.a P.b
    (fun j => S.centeredProductMoment_formula I hI j)

/-- Package the fixed-cardinality conditional calculation as the public PCA source. -/
noncomputable def toPCACoordinateEndpointSource
    (S : EllipticalPCACoordinateConditionalSecondMomentSource P k)
    (quantileSource : EllipticalCore.PrincipalCentralQuantileSource P.core)
    (same_radius : P.q = quantileSource.radius) :
    StochasticPCACoordinateEndpointSource d where
  core := P.core.toPCACoordinateCore
  q := P.q
  k := k
  offset := P.a * Finset.sum Finset.univ P.core.profile.eigenvalue
  coeff := P.b - P.a
  coeff_nonpos := S.coeff_nonpos
  trace_formula := by
    intro I hI
    simpa [PCACoordinateCore.eigenSum, eigenSum] using S.preservedTrace_formula I hI
  quantileSource := quantileSource.toPCACoordinateSource
  quantile_same_radius := same_radius

/-- End-to-end PCA-coordinate endpoint theorem from the conditional source. -/
theorem endpointSandwich
    (S : EllipticalPCACoordinateConditionalSecondMomentSource P k)
    (quantileSource : EllipticalCore.PrincipalCentralQuantileSource P.core)
    (same_radius : P.q = quantileSource.radius)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    (S.toPCACoordinateEndpointSource quantileSource same_radius).leadingQuantileTrace <=
        (S.toPCACoordinateEndpointSource quantileSource same_radius).selectedPrincipalTrace I /\
      (S.toPCACoordinateEndpointSource quantileSource same_radius).selectedPrincipalTrace I <=
        (S.toPCACoordinateEndpointSource quantileSource same_radius).trailingQuantileTrace :=
  (S.toPCACoordinateEndpointSource quantileSource same_radius).endpointSandwich I hI

end EllipticalPCACoordinateConditionalSecondMomentSource

end


end Prim.Elliptical
