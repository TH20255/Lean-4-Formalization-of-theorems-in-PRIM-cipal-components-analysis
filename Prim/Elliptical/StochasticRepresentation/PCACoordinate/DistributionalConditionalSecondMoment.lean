import Prim.Elliptical.StochasticRepresentation.PCACoordinate.Basic
import Prim.Probability.ConditionalCovariance.Preserved.Core.Diagonal

/-!
Conditional second-moment source for general laws in principal coordinates.

This is the distributional counterpart of the older radial/angular source. It
mentions only the observed principal-coordinate vector and therefore applies to
non-elliptical models such as independent symmetric coordinates.
-/

namespace Prim.Elliptical

open MeasureTheory
open scoped BigOperators

noncomputable section

/-- Primitive coefficients and central-box radius for a general PCA-coordinate law. -/
structure DistributionalPCACoordinateMomentProfile (d : Nat) where
  core : PCACoordinateCore d
  q : Real
  q_nonneg : 0 <= q
  a : Real
  b : Real

namespace DistributionalPCACoordinateMomentProfile

variable {d : Nat} (P : DistributionalPCACoordinateMomentProfile d)

def principalBoxEvent (I : Finset (Prim.Idx d)) : Set P.core.Ω :=
  P.core.peelSetEvent P.q I

noncomputable def conditionalSqMoment
    (I : Finset (Prim.Idx d)) (j : Prim.Idx d) : Real :=
  ∫ omega, P.core.Y omega j * P.core.Y omega j ∂
    Prim.Probability.condOn P.core.μ (P.principalBoxEvent I)

end DistributionalPCACoordinateMomentProfile

/--
Fixed-cardinality conditional moments sufficient for the PCA trace endpoint.

The source is deliberately free of radial/angular fields. Its selected and
unselected moments are stated directly for the observed principal coordinates.
-/
structure StochasticPCACoordinateConditionalSecondMomentSource
    {d : Nat} (P : DistributionalPCACoordinateMomentProfile d) (k : Nat) where
  coeff_nonpos : P.b - P.a <= 0
  mean_zero :
    forall (I : Finset (Prim.Idx d)), I.card = k -> forall j,
      Prim.Probability.meanVec d
        (Prim.Probability.condOn P.core.μ (P.principalBoxEvent I))
        P.core.Y j = 0
  rawSecondMoment_not_mem :
    forall (I : Finset (Prim.Idx d)), I.card = k -> forall {j : Prim.Idx d}, j ∉ I ->
      P.conditionalSqMoment I j = P.a * P.core.profile.eigenvalue j
  rawSecondMoment_mem :
    forall (I : Finset (Prim.Idx d)), I.card = k -> forall {j : Prim.Idx d}, j ∈ I ->
      P.conditionalSqMoment I j = P.b * P.core.profile.eigenvalue j

namespace StochasticPCACoordinateConditionalSecondMomentSource

variable {d k : Nat} {P : DistributionalPCACoordinateMomentProfile d}

theorem rawSecondMoment_formula
    (S : StochasticPCACoordinateConditionalSecondMomentSource P k)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) (j : Prim.Idx d) :
    P.conditionalSqMoment I j =
      (if j ∈ I then P.b else P.a) * P.core.profile.eigenvalue j := by
  by_cases hj : j ∈ I
  · simpa [hj] using S.rawSecondMoment_mem I hI hj
  · simpa [hj] using S.rawSecondMoment_not_mem I hI hj

theorem centeredProductMoment_formula
    (S : StochasticPCACoordinateConditionalSecondMomentSource P k)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) (j : Prim.Idx d) :
    (P.core.principalBoxData P.q P.q_nonneg).preservedCenteredProductMoment
        P.core.μ P.core.Y I j j =
      (if j ∈ I then P.b else P.a) * P.core.profile.eigenvalue j := by
  simpa [Prim.Probability.CentralBoxData.preservedCenteredProductMoment,
    DistributionalPCACoordinateMomentProfile.conditionalSqMoment,
    DistributionalPCACoordinateMomentProfile.principalBoxEvent] using
      Prim.Probability.preservedCenteredProductMoment_diag_eq_of_mean_zero_and_integral
        d P.core.μ (P.core.peelSetEvent P.q I) P.core.Y j
        (S.mean_zero I hI j) (S.rawSecondMoment_formula I hI j)

theorem preservedTrace_formula
    (S : StochasticPCACoordinateConditionalSecondMomentSource P k)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    P.core.preservedTraceOn P.q I =
      P.a * Finset.sum Finset.univ P.core.profile.eigenvalue +
        (P.b - P.a) * P.core.eigenSum I :=
  P.core.preservedTraceOn_eq_affine_eigenSum_ofCenteredProductMomentDiag
    P.q P.q_nonneg I P.a P.b (S.centeredProductMoment_formula I hI)

noncomputable def toPCACoordinateEndpointSource
    (S : StochasticPCACoordinateConditionalSecondMomentSource P k)
    (quantileSource : P.core.CentralQuantileSource)
    (same_radius : P.q = quantileSource.radius) :
    StochasticPCACoordinateEndpointSource d where
  core := P.core
  q := P.q
  k := k
  offset := P.a * Finset.sum Finset.univ P.core.profile.eigenvalue
  coeff := P.b - P.a
  coeff_nonpos := S.coeff_nonpos
  trace_formula := S.preservedTrace_formula
  quantileSource := quantileSource
  quantile_same_radius := same_radius

end StochasticPCACoordinateConditionalSecondMomentSource

end

end Prim.Elliptical
