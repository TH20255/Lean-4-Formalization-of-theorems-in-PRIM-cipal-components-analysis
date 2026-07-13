import Prim.Elliptical.StochasticRepresentation.DiagonalProfile.Basic
import Prim.Proofs.RotationOptimality.CovarianceLanding.Basics.Representation.Basic

/-!
Definition owner for the arbitrary-rotation conditional spherical source.

This source remains an opt-in source-admissible boundary. The paper-facing
identity/PCA bridge is owned separately under `PCACoordinate`.
-/

namespace Prim.Elliptical

open Prim.LinearAlgebra
open Prim.LinearAlgebra.DoublyStochasticKernel
open Prim.Proofs.CardinalOrderedValueKDimensionalRotationConExpProfile
open MeasureTheory

noncomputable section

/--
Lower conditional spherical source for an explicit arbitrary-rotation formula.

The stochastic selected/unselected fields and the spherical matrix identity are
separate so downstream conversions do not obscure the assumption boundary.
-/
structure StochasticAmbientConditionalSphericalSecondMomentSource {d : Nat}
    (D : StochasticDiagonalProfile d) (k : Nat) where
  sphericalDiagonalMoment :
    OrthogonalMatrixRotation d -> Prim.Idx d -> Real
  weightedSecondMoment_not_mem :
    forall U I, I.card = k ->
      forall {j : Prim.Idx d}, j ∉ I ->
        D.diagonal.core.profile.eigenvalue j *
            (∫ omega,
              (D.diagonal.core.R omega) ^ (2 : Nat) *
                (D.diagonal.core.O omega j) ^ (2 : Nat) ∂
              Prim.Probability.condOn D.diagonal.core.μ
                (rotatedRepPeelEvent D.diagonal U I)) =
          D.diagonal.a * D.diagonal.core.profile.eigenvalue j
  weightedSecondMoment_mem :
    forall U I, I.card = k ->
      forall {j : Prim.Idx d}, j ∈ I ->
        D.diagonal.core.profile.eigenvalue j *
            (∫ omega,
              (D.diagonal.core.R omega) ^ (2 : Nat) *
                (D.diagonal.core.O omega j) ^ (2 : Nat) ∂
              Prim.Probability.condOn D.diagonal.core.μ
                (rotatedRepPeelEvent D.diagonal U I)) =
          D.diagonal.a * D.diagonal.core.profile.eigenvalue j +
            (D.diagonal.b - D.diagonal.a) *
              sphericalDiagonalMoment U j
  sphericalDiagonalMoment_eq_matrix :
    forall U j,
      sphericalDiagonalMoment U j =
        (U.matrix * Matrix.diagonal D.diagonal.core.profile.eigenvalue *
          U.matrix.transpose) j j

end

end Prim.Elliptical
