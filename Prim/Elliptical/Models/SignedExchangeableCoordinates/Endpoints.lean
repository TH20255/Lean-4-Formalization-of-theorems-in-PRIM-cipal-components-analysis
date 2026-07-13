import Prim.Elliptical.Models.SignedExchangeableCoordinates.Quantile
import Prim.Elliptical.Models.SignedExchangeableCoordinates.Representation
import Prim.Probability.ConditionalCovariance.Preserved.IdentDistrib

/-!
Fixed-cardinality PCA-coordinate endpoint theorems for signed-exchangeable
coordinates, using the canonical common marginal quantile.
-/

namespace Prim.Elliptical.SignedExchangeableCoordinates

noncomputable section

namespace Model

variable {d : Nat} (M : Model d)

private theorem transportedCentralQuantileSource_radius
    {C D : PCACoordinateCore d} (h : C = D)
    (Q : D.CentralQuantileSource) :
    (h.symm ▸ Q).radius = Q.radius := by
  subst D
  rfl

private theorem conditionalEndpointSource_k
    {P : DistributionalPCACoordinateMomentProfile d} {k : Nat}
    (S : StochasticPCACoordinateConditionalSecondMomentSource P k)
    (Q : P.core.CentralQuantileSource) (h : P.q = Q.radius) :
    (S.toPCACoordinateEndpointSource Q h).k = k := rfl

/--
The canonical common quantile and the fixed-cardinality conditional moments
jointly supply the PCA-coordinate endpoint source.
-/
noncomputable def endpointSource [NeZero d]
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2)
    (k : Nat) (hk_pos : 0 < k) (hk_le : k <= d) :
    StochasticPCACoordinateEndpointSource d := by
  let quantile := M.centralQuantileSource alpha hpos hhalf
  let moments := M.conditionalSecondMomentPackage
    quantile.radius quantile.hradius k hk_pos hk_le
  let profileQuantile : moments.profile.core.CentralQuantileSource :=
    moments.profile_core.symm ▸ quantile
  have hradius : moments.profile.q = profileQuantile.radius := by
    rw [moments.profile_q]
    exact (transportedCentralQuantileSource_radius
      moments.profile_core quantile).symm
  exact moments.source.toPCACoordinateEndpointSource profileQuantile hradius

@[simp] theorem endpointSource_k [NeZero d]
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2)
    (k : Nat) (hk_pos : 0 < k) (hk_le : k <= d) :
    (M.endpointSource alpha hpos hhalf k hk_pos hk_le).k = k := by
  unfold endpointSource
  apply conditionalEndpointSource_k

@[simp] theorem endpointSource_core [NeZero d]
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2)
    (k : Nat) (hk_pos : 0 < k) (hk_le : k <= d) :
    (M.endpointSource alpha hpos hhalf k hk_pos hk_le).core = M.core := by
  unfold endpointSource
  exact (M.conditionalSecondMomentPackage
    (M.centralQuantileSource alpha hpos hhalf).radius
    (M.centralQuantileSource alpha hpos hhalf).hradius
    k hk_pos hk_le).profile_core

@[simp] theorem endpointSource_q [NeZero d]
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2)
    (k : Nat) (hk_pos : 0 < k) (hk_le : k <= d) :
    (M.endpointSource alpha hpos hhalf k hk_pos hk_le).q =
      M.centralQuantileRadius alpha := by
  unfold endpointSource
  exact (M.conditionalSecondMomentPackage
    (M.centralQuantileSource alpha hpos hhalf).radius
    (M.centralQuantileSource alpha hpos hhalf).hradius
    k hk_pos hk_le).profile_q

/-- Principal coordinate subsets of size `k` lie between the endpoint traces. -/
theorem endpointSandwich [NeZero d]
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2)
    (k : Nat) (hk_pos : 0 < k) (hk_le : k <= d)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    let S := M.endpointSource alpha hpos hhalf k hk_pos hk_le
    S.leadingQuantileTrace <= S.selectedPrincipalTrace I /\
      S.selectedPrincipalTrace I <= S.trailingQuantileTrace := by
  apply (M.endpointSource alpha hpos hhalf k hk_pos hk_le).endpointSandwich I
  simpa using hI

end Model

namespace Representation

variable {d : Nat} {Omega : Type*} [MeasurableSpace Omega]
    {mu : MeasureTheory.Measure Omega} {X : Omega -> Prim.Vec d}
    (E : Representation mu X)

open MeasureTheory ProbabilityTheory Prim.LinearAlgebra

/-- Feasible fixed-cardinality selections among the covariance-PCA coordinates. -/
def coordinateSelections (d k : Nat) : Set (Finset (Prim.Idx d)) :=
  {I | I.card = k}

/-- Actual centered covariance-PCA coordinates of the represented random vector. -/
noncomputable def actualPcaCoordinates : Omega -> Prim.Vec d :=
  E.principalCoordinates

/-- Central-box target at the canonical common signed-exchangeable cutoff. -/
noncomputable def pcaTargetSet [NeZero d]
    (alpha : Real) (I : Finset (Prim.Idx d)) : Set (Prim.Vec d) :=
  Prim.Probability.peelTargetSet d
    (E.model.core.halfWidth (E.model.centralQuantileRadius alpha)) I

theorem measurableSet_pcaTargetSet [NeZero d]
    (alpha : Real) (I : Finset (Prim.Idx d)) :
    MeasurableSet (E.pcaTargetSet alpha I) :=
  Prim.Probability.measurableSet_peelTargetSet d _ I

/-- Preserved covariance trace of the actual PCA coordinates on their central box. -/
noncomputable def actualPcaTrace [NeZero d]
    (alpha : Real) (I : Finset (Prim.Idx d)) : Real :=
  Prim.Probability.preservedTrace d mu
    (E.actualPcaCoordinates ⁻¹' E.pcaTargetSet alpha I) E.actualPcaCoordinates

/-- The actual conditional trace is exactly the signed-exchangeable model trace. -/
theorem actualPcaTrace_eq_model [NeZero d]
    (alpha : Real) (I : Finset (Prim.Idx d)) :
    E.actualPcaTrace alpha I = E.model.core.preservedTraceOn
      (E.model.centralQuantileRadius alpha) I := by
  have h := Prim.Probability.preservedTrace_preimage_eq
    E.principalCoordinates_identDistrib_modelY
    (E.measurableSet_pcaTargetSet alpha I)
  simpa only [actualPcaTrace, actualPcaCoordinates, pcaTargetSet,
    PCACoordinateCore.preservedTraceOn, PCACoordinateCore.peelSetEvent,
    Prim.Probability.peelEvent_eq_preimage_peelTargetSet] using h

/-- Endpoint source attached directly to the represented random vector. -/
noncomputable def toEndpointSource [NeZero d]
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2)
    (k : Nat) (hk_pos : 0 < k) (hk_le : k <= d) :
    StochasticPCACoordinateEndpointSource d :=
  E.model.endpointSource alpha hpos hhalf k hk_pos hk_le

/-- The represented model inherits the fixed-cardinality endpoint sandwich. -/
theorem endpointSandwich [NeZero d]
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2)
    (k : Nat) (hk_pos : 0 < k) (hk_le : k <= d)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    let S := E.toEndpointSource alpha hpos hhalf k hk_pos hk_le
    S.leadingQuantileTrace <= S.selectedPrincipalTrace I /\
      S.selectedPrincipalTrace I <= S.trailingQuantileTrace :=
  E.model.endpointSandwich alpha hpos hhalf k hk_pos hk_le I hI

/-- Leading and pettiest covariance-PCA coordinates are the actual trace endpoints. -/
theorem actualPcaTraceEndpoint [NeZero d]
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2)
    (k : Nat) (hk_pos : 0 < k) (hk_le : k <= d)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    E.actualPcaTrace alpha (E.toCovariancePrincipalBasisData.leadingSet k) <=
        E.actualPcaTrace alpha I /\
      E.actualPcaTrace alpha I <=
        E.actualPcaTrace alpha (E.toCovariancePrincipalBasisData.trailingSet k) := by
  let S := E.toEndpointSource alpha hpos hhalf k hk_pos hk_le
  have hcard : I.card = S.k := by simpa [S] using hI
  have h := S.principalTrace_sandwich I hcard
  rw [E.actualPcaTrace_eq_model alpha
      (E.toCovariancePrincipalBasisData.leadingSet k),
    E.actualPcaTrace_eq_model alpha I,
    E.actualPcaTrace_eq_model alpha
      (E.toCovariancePrincipalBasisData.trailingSet k)]
  simpa [S, toEndpointSource,
    StochasticPCACoordinateEndpointSource.leadingPrincipalTrace,
    StochasticPCACoordinateEndpointSource.selectedPrincipalTrace,
    StochasticPCACoordinateEndpointSource.trailingPrincipalTrace,
    E.toCovariancePrincipalBasisData.leadingSet_eq_leadingIndexSet,
    E.toCovariancePrincipalBasisData.trailingSet_eq_trailingIndexSet] using h

/-- Leading PCA coordinates minimize the actual preserved covariance trace. -/
theorem actualPcaTrace_leading_isMinOn [NeZero d]
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2)
    (k : Nat) (hk_pos : 0 < k) (hk_le : k <= d) :
    IsMinOn (E.actualPcaTrace alpha) (coordinateSelections d k)
      (E.toCovariancePrincipalBasisData.leadingSet k) := by
  rw [isMinOn_iff]
  intro I hI
  exact (E.actualPcaTraceEndpoint alpha hpos hhalf k hk_pos hk_le I hI).1

/-- Pettiest PCA coordinates maximize the actual preserved covariance trace. -/
theorem actualPcaTrace_trailing_isMaxOn [NeZero d]
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2)
    (k : Nat) (hk_pos : 0 < k) (hk_le : k <= d) :
    IsMaxOn (E.actualPcaTrace alpha) (coordinateSelections d k)
      (E.toCovariancePrincipalBasisData.trailingSet k) := by
  rw [isMaxOn_iff]
  intro I hI
  exact (E.actualPcaTraceEndpoint alpha hpos hhalf k hk_pos hk_le I hI).2

/--
Publication-facing actual-law theorem: after covariance PCA, leading coordinates
minimize and pettiest coordinates maximize the fixed-cardinality preserved trace.
No uniqueness is asserted when covariance eigenvalues are tied.
-/
theorem actualPcaTraceSelectionOptimality [NeZero d]
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2)
    (k : Nat) (hk_pos : 0 < k) (hk_le : k <= d) :
    E.toCovariancePrincipalBasisData.leadingSet k ∈ coordinateSelections d k /\
      E.toCovariancePrincipalBasisData.trailingSet k ∈ coordinateSelections d k /\
      IsMinOn (E.actualPcaTrace alpha) (coordinateSelections d k)
        (E.toCovariancePrincipalBasisData.leadingSet k) /\
      IsMaxOn (E.actualPcaTrace alpha) (coordinateSelections d k)
        (E.toCovariancePrincipalBasisData.trailingSet k) := by
  exact ⟨E.toCovariancePrincipalBasisData.leadingSet_card hk_le,
    E.toCovariancePrincipalBasisData.trailingSet_card hk_le,
    E.actualPcaTrace_leading_isMinOn alpha hpos hhalf k hk_pos hk_le,
    E.actualPcaTrace_trailing_isMaxOn alpha hpos hhalf k hk_pos hk_le⟩

end Representation

end

end Prim.Elliptical.SignedExchangeableCoordinates
