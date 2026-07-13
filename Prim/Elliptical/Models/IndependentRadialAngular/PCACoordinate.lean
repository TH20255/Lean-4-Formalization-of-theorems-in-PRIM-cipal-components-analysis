import Prim.Elliptical.Models.IndependentRadialAngular.Quantile
import Prim.Elliptical.StochasticRepresentation.PCACoordinate.ConditionalSecondMoment.Constructors
import Prim.Elliptical.StochasticRepresentation.PCACoordinate.Representative

/-! No-witness PCA-coordinate endpoint route for independent product models. -/

namespace Prim.Elliptical.IndependentRadialAngularModel.PositiveModel

open MeasureTheory

noncomputable section

variable {d k : Nat} (M : PositiveModel d)

section RepresentativeWitnessAPI

def strictlyPositiveSpectrumSource :
    EllipticalCore.StrictlyPositiveSpectrumSource M.core where
  eigenvalue_pos := M.eigenvalue_pos

/-- Lower-level constructor with an externally derived principal quantile source. -/
noncomputable def endpointSourceOfRepresentativeMomentsWithQuantileSource
    (I : Finset (Prim.Idx d)) (hI : I.card = k)
    (selected outside : Prim.Idx d)
    (hselected : selected ∈ I) (houtside : outside ∉ I)
    (quantileSource : EllipticalCore.PrincipalCentralQuantileSource M.core) :
    StochasticPCACoordinateEndpointSource d :=
  EllipticalPCACoordinateConditionalSecondMomentSource.positiveSpectrumEndpointSourceOfRepresentativeMomentsAndActions
    M.core I hI selected outside hselected houtside
    M.strictlyPositiveSpectrumSource M.radialAngularPermutationActionSource
    M.radialAngularSignFlipActionSource M.integrable_radius_sq
    quantileSource

/-- Lower-level constructor from a chosen representative set and pair. -/
noncomputable def endpointSourceOfRepresentativeMoments
    (I : Finset (Prim.Idx d)) (hI : I.card = k)
    (selected outside : Prim.Idx d)
    (hselected : selected ∈ I) (houtside : outside ∉ I) :
    StochasticPCACoordinateEndpointSource d :=
  M.endpointSourceOfRepresentativeMomentsWithQuantileSource
    I hI selected outside hselected houtside M.principalCentralQuantileSource

end RepresentativeWitnessAPI

/-- Interior endpoint source with an externally derived quantile source. -/
noncomputable def endpointSourceWithQuantileSource
    (hk_pos : 0 < k) (hk_lt : k < d)
    (quantileSource : EllipticalCore.PrincipalCentralQuantileSource M.core) :
    StochasticPCACoordinateEndpointSource d :=
  M.endpointSourceOfRepresentativeMomentsWithQuantileSource
    (PCACoordinateRepresentative.set (d := d) (k := k))
    (PCACoordinateRepresentative.card hk_lt)
    (PCACoordinateRepresentative.selected hk_pos hk_lt)
    (PCACoordinateRepresentative.outside hk_lt)
    (PCACoordinateRepresentative.selected_mem hk_pos hk_lt)
    (PCACoordinateRepresentative.outside_not_mem hk_lt)
    quantileSource

/-- Endpoint source whose only cardinality inputs are `0 < k < d`. -/
noncomputable def endpointSource (hk_pos : 0 < k) (hk_lt : k < d) :
    StochasticPCACoordinateEndpointSource d :=
  M.endpointSourceWithQuantileSource hk_pos hk_lt M.principalCentralQuantileSource

/-- Endpoint trace sandwich with no representative witnesses. -/
theorem endpointSandwich
    (hk_pos : 0 < k) (hk_lt : k < d)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    let S := M.endpointSource hk_pos hk_lt
    S.leadingQuantileTrace <= S.selectedPrincipalTrace I /\
      S.selectedPrincipalTrace I <= S.trailingQuantileTrace := by
  dsimp only
  exact (M.endpointSource hk_pos hk_lt).endpointSandwich I hI

/--
Endpoint source for selecting every principal coordinate.  This boundary case
does not need a selected/unselected representative pair because the only
cardinality-`d` coordinate set is `Finset.univ`.
-/
noncomputable def fullEndpointSourceWithQuantileSource
    (quantileSource : EllipticalCore.PrincipalCentralQuantileSource M.core) :
    StochasticPCACoordinateEndpointSource d where
  core := M.core.toPCACoordinateCore
  q := quantileSource.radius
  k := d
  offset := M.core.toPCACoordinateCore.preservedTraceOn quantileSource.radius Finset.univ
  coeff := 0
  coeff_nonpos := le_rfl
  trace_formula := by
    intro I hI
    have hIuniv : I = Finset.univ := Finset.eq_univ_of_card I (by simpa using hI)
    subst I
    simp
  quantileSource := quantileSource.toPCACoordinateSource
  quantile_same_radius := rfl

/-- Full-cardinality source using the product-tail quantile route. -/
noncomputable def fullEndpointSource :
    StochasticPCACoordinateEndpointSource d :=
  M.fullEndpointSourceWithQuantileSource M.principalCentralQuantileSource

/--
Endpoint source under the paper's inclusive cardinality condition
`0 < k <= d`.  The interior case uses representative moments; the full case
uses the unique coordinate set.
-/
noncomputable def endpointSourceInclusiveWithQuantileSource
    (hk_pos : 0 < k)
    (quantileSource : EllipticalCore.PrincipalCentralQuantileSource M.core) :
    StochasticPCACoordinateEndpointSource d :=
  if hk_lt : k < d then
    M.endpointSourceWithQuantileSource hk_pos hk_lt quantileSource
  else M.fullEndpointSourceWithQuantileSource quantileSource

noncomputable def endpointSourceInclusive
    (hk_pos : 0 < k) : StochasticPCACoordinateEndpointSource d :=
  M.endpointSourceInclusiveWithQuantileSource hk_pos M.principalCentralQuantileSource

@[simp] theorem endpointSourceInclusiveWithQuantileSource_core
    (hk_pos : 0 < k)
    (quantileSource : EllipticalCore.PrincipalCentralQuantileSource M.core) :
    (M.endpointSourceInclusiveWithQuantileSource hk_pos quantileSource).core =
      M.core.toPCACoordinateCore := by
  rw [endpointSourceInclusiveWithQuantileSource]
  split_ifs <;> rfl

@[simp] theorem endpointSourceInclusiveWithQuantileSource_q
    (hk_pos : 0 < k)
    (quantileSource : EllipticalCore.PrincipalCentralQuantileSource M.core) :
    (M.endpointSourceInclusiveWithQuantileSource hk_pos quantileSource).q =
      quantileSource.radius := by
  rw [endpointSourceInclusiveWithQuantileSource]
  split_ifs <;> rfl

@[simp] theorem endpointSourceInclusiveWithQuantileSource_k
    (hk_pos : 0 < k) (hk_le : k <= d)
    (quantileSource : EllipticalCore.PrincipalCentralQuantileSource M.core) :
    (M.endpointSourceInclusiveWithQuantileSource hk_pos quantileSource).k = k := by
  rw [endpointSourceInclusiveWithQuantileSource]
  split_ifs with hk_lt
  · rfl
  · have hk_eq : k = d := Nat.le_antisymm hk_le (Nat.le_of_not_gt hk_lt)
    subst k
    rfl

@[simp] theorem endpointSourceInclusive_k
    (hk_pos : 0 < k) (hk_le : k <= d) :
    (M.endpointSourceInclusive hk_pos).k = k := by
  rw [endpointSourceInclusive]
  exact M.endpointSourceInclusiveWithQuantileSource_k
    hk_pos hk_le M.principalCentralQuantileSource

@[simp] theorem endpointSourceInclusiveWithQuantileSource_quantileTailAlpha
    (hk_pos : 0 < k)
    (quantileSource : EllipticalCore.PrincipalCentralQuantileSource M.core) :
    (M.endpointSourceInclusiveWithQuantileSource hk_pos quantileSource).quantileSource.tailAlpha =
      quantileSource.tailAlpha := by
  by_cases hk_lt : k < d
  · rw [endpointSourceInclusiveWithQuantileSource, dif_pos hk_lt]
    rfl
  · rw [endpointSourceInclusiveWithQuantileSource, dif_neg hk_lt]
    rfl

@[simp] theorem endpointSourceInclusive_quantileTailAlpha
    (hk_pos : 0 < k) :
    (M.endpointSourceInclusive hk_pos).quantileSource.tailAlpha =
      M.principalTailAlpha := by
  rw [endpointSourceInclusive]
  exact M.endpointSourceInclusiveWithQuantileSource_quantileTailAlpha
    hk_pos M.principalCentralQuantileSource

/-- Inclusive endpoint theorem with an externally derived quantile source. -/
theorem endpointSandwichInclusiveWithQuantileSource
    (hk_pos : 0 < k) (hk_le : k <= d)
    (quantileSource : EllipticalCore.PrincipalCentralQuantileSource M.core)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    let S := M.endpointSourceInclusiveWithQuantileSource hk_pos quantileSource
    S.leadingQuantileTrace <= S.selectedPrincipalTrace I /\
      S.selectedPrincipalTrace I <= S.trailingQuantileTrace := by
  dsimp only
  apply (M.endpointSourceInclusiveWithQuantileSource hk_pos quantileSource).endpointSandwich I
  rw [M.endpointSourceInclusiveWithQuantileSource_k hk_pos hk_le quantileSource]
  exact hI

/-- PCA-coordinate endpoint sandwich for every paper-admissible `0 < k <= d`. -/
theorem endpointSandwichInclusive
    (hk_pos : 0 < k) (hk_le : k <= d)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    let S := M.endpointSourceInclusive hk_pos
    S.leadingQuantileTrace <= S.selectedPrincipalTrace I /\
      S.selectedPrincipalTrace I <= S.trailingQuantileTrace := by
  dsimp only
  apply (M.endpointSourceInclusive hk_pos).endpointSandwich I
  rw [M.endpointSourceInclusive_k hk_pos hk_le]
  exact hI

end

end Prim.Elliptical.IndependentRadialAngularModel.PositiveModel
