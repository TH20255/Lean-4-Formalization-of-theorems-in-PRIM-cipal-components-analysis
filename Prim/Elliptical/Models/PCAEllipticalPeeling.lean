import Prim.Elliptical.Models.IndependentRadialAngular.GaussianSphere
import Prim.Elliptical.Models.IndependentRadialAngular.PCACoordinate
import Prim.Elliptical.Core.Quantile.CDFConstructors.RadialAngular.Source
import Prim.Elliptical.Core.Quantile.RadialAngularMapExchangeSources.SymmetryAction.Reference
import Prim.LinearAlgebra.PrincipalBasis.ProductBounds
import Prim.Proofs.BoxVolume.Handoff.Basic

/-!
The centered full-rank elliptical model used by the paper's PCA-coordinate
peeling theorem.

The stochastic representation is `Y i = R * sqrt (lambda i) * U i`, where `R`
is an arbitrary nonnegative square-integrable radial variable and `U` is the
normalized-standard-Gaussian realization of a spherical direction, independent
of `R`. The paper parameter `alpha` is supplied directly; the common principal
radius is the canonical upper CDF quantile of the reference marginal `R * U 0`
at one-sided level `alpha / 2`.
-/

namespace Prim.Elliptical.PCAEllipticalPeelingModel

open MeasureTheory
open Prim.Elliptical.IndependentRadialAngularModel

noncomputable section

/-- The radial probability law required by the paper model, without a chosen tail. -/
structure RadialLaw where
  Omega : Type
  instMeasurableSpace : MeasurableSpace Omega
  mu : Measure Omega
  probability : IsProbabilityMeasure mu
  R : Omega -> Real
  measurable_R : Measurable R
  R_nonneg : ∀ᵐ omega ∂mu, 0 <= R omega
  integrable_sq : Integrable (fun omega => (R omega) ^ (2 : Nat)) mu

attribute [instance] RadialLaw.instMeasurableSpace

namespace RadialLaw

/-- Embed a bare radial law into the product model; the dummy tail is unused by the CDF route. -/
noncomputable def toRadialSource (L : RadialLaw) : RadialSource := by
  letI : IsProbabilityMeasure L.mu := L.probability
  exact RadialSource.atZero L.Omega L.mu L.R L.measurable_R L.R_nonneg L.integrable_sq

end RadialLaw

/-- Centered full-rank elliptical data in principal coordinates. -/
structure CenteredModel (d : Nat) where
  radial : RadialLaw
  profile : PrincipalProfile d
  eigenvalue_pos : forall i, 0 < profile.eigenvalue i

namespace CenteredModel

variable {d k : Nat} [NeZero d] (M : CenteredModel d)

/-- Product-space realization of the paper's radial/spherical representation. -/
noncomputable def toPositiveModel : PositiveModel d where
  radial := M.radial.toRadialSource
  angular := GaussianSphere.source
  profile := M.profile
  eigenvalue_pos := M.eigenvalue_pos

/-- Reference principal-coordinate law before multiplication by `sqrt lambda`. -/
noncomputable def referenceLaw : Measure Real :=
  EllipticalCore.radialAngularCoordinateLaw M.toPositiveModel.core (0 : Fin d)

/-- Canonical standardized half-width at paper peeling level `alpha`. -/
noncomputable def principalRadius (alpha : Real) : Real :=
  Prim.Probability.upperCDFQuantileCutoff M.referenceLaw (alpha / 2)

/-- Paper-side parameters at the user-specified total peeling level `alpha`. -/
structure PeelingParameters (k : Nat) where
  alpha : Real
  alpha_pos : 0 < alpha
  alpha_lt_one : alpha < 1
  k_pos : 0 < k
  k_le_dimension : k <= d
  total_tail_budget : (k : Real) * alpha <= 1

namespace PeelingParameters

variable (P : PeelingParameters (d := d) k)

omit [NeZero d] in
theorem perTailAlpha_pos : 0 < P.alpha / 2 :=
  div_pos P.alpha_pos (by norm_num)

omit [NeZero d] in
theorem perTailAlpha_lt_one : P.alpha / 2 < 1 := by
  calc
    P.alpha / 2 < 1 / 2 := div_lt_div_of_pos_right P.alpha_lt_one (by norm_num)
    _ < 1 := by norm_num

omit [NeZero d] in
theorem perTailAlpha_le_half : P.alpha / 2 <= 1 / 2 :=
  (div_le_div_iff_of_pos_right (by norm_num)).2 P.alpha_lt_one.le

end PeelingParameters

/-- The central upper marginal quantile is automatically a nonnegative radius. -/
theorem principalRadius_nonneg (P : PeelingParameters (d := d) k) :
    0 <= M.principalRadius P.alpha := by
  letI : IsProbabilityMeasure M.toPositiveModel.core.μ :=
    M.toPositiveModel.radialAngularSymmetryActionSource.probability
  letI : IsProbabilityMeasure M.referenceLaw :=
    EllipticalCore.radialAngularCoordinateLaw_probability (0 : Fin d)
  apply Prim.Probability.upperCDFQuantileCutoff_nonneg_of_negInvariant
    M.referenceLaw P.perTailAlpha_pos P.perTailAlpha_le_half
  exact M.toPositiveModel.radialAngularSymmetryActionSource
    |>.radialAngularCoordinateLaw_negInvariant (0 : Fin d)

/-- Symmetric two-sided reference quantile at the canonical upper cutoff. -/
noncomputable def referenceRadiusSource (P : PeelingParameters (d := d) k) :
    Prim.Probability.DistributionCDFQuantileReferenceRadiusSource
      M.referenceLaw (P.alpha / 2) (M.principalRadius P.alpha) :=
  Prim.Probability.DistributionCDFQuantileReferenceRadiusSource.ofUpperReferenceAndNegInvariant
    (M.toPositiveModel.radialAngularSymmetryActionSource
      |>.radialAngularCoordinateLaw_negInvariant (0 : Fin d)) rfl

/-- Exact common-marginal CDF package at the user-specified paper level `alpha`. -/
noncomputable def radialAngularCDFQuantileSource (P : PeelingParameters (d := d) k) :
    EllipticalCore.RadialAngularCDFQuantileSource M.toPositiveModel.core where
  probability := M.toPositiveModel.radialAngularSymmetryActionSource.probability
  nu := M.referenceLaw
  alpha := P.alpha / 2
  radius := M.principalRadius P.alpha
  hpos := P.perTailAlpha_pos
  halpha := P.perTailAlpha_lt_one
  hradius := M.principalRadius_nonneg P
  radialAngularLaw :=
    M.toPositiveModel.radialAngularSymmetryActionSource
      |>.toRadialAngularReferenceLawSource (0 : Fin d)
  referenceRadius := M.referenceRadiusSource P

/-- Exact central quantile source for the paper's selected `alpha`. -/
noncomputable def principalCentralQuantileSource (P : PeelingParameters (d := d) k) :
    EllipticalCore.PrincipalCentralQuantileSource M.toPositiveModel.core :=
  EllipticalCore.PrincipalCentralQuantileSource.ofRadialAngularCDFQuantileSource
    (M.radialAngularCDFQuantileSource P)

@[simp] theorem principalCentralQuantileSource_radius
    (P : PeelingParameters (d := d) k) :
    (M.principalCentralQuantileSource P).radius = M.principalRadius P.alpha := by
  rfl

@[simp] theorem principalCentralQuantileSource_tailAlpha
    (P : PeelingParameters (d := d) k) :
    (M.principalCentralQuantileSource P).tailAlpha = P.alpha / 2 := by
  rfl

/-- Volume of the exact-alpha central quantile box on a PCA-coordinate set. -/
noncomputable def pcaBoxVolume (P : PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) : Real :=
  (M.principalCentralQuantileSource P).toCentralQuantileBoxData.toCentralBoxData.boxVolume I

/-- Closed paper-model formula for a fixed-cardinality PCA-coordinate box. -/
theorem pcaBoxVolume_formula
    (P : PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    M.pcaBoxVolume P I =
      ((2 : Real) * M.principalRadius P.alpha) ^ k *
        M.toPositiveModel.core.toPrincipalBasisData.selectedEigenSqrtProd I := by
  unfold pcaBoxVolume
  rw [Prim.Proofs.PrincipalBoxHandoff.principalCentralQuantileSourceBoxVolume_eq_fixedCard_pow_mul_selectedEigenSqrtProd
    M.toPositiveModel.core (M.principalCentralQuantileSource P) hI]
  rfl

/--
Paper-model box-volume theorem: among PCA-coordinate sets of cardinality `k`,
the trailing (pettiest) coordinates minimize volume and the leading principal
coordinates maximize it.
-/
theorem pcaBoxVolumeEndpoint
    (P : PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    M.pcaBoxVolume P (M.toPositiveModel.core.toPrincipalBasisData.trailingSet k) <=
        M.pcaBoxVolume P I /\
      M.pcaBoxVolume P I <=
        M.pcaBoxVolume P (M.toPositiveModel.core.toPrincipalBasisData.leadingSet k) := by
  have hfactor : 0 <= ((2 : Real) * M.principalRadius P.alpha) ^ k := by
    exact pow_nonneg (mul_nonneg (by norm_num) (M.principalRadius_nonneg P)) k
  rw [M.pcaBoxVolume_formula P _ (M.toPositiveModel.core.toPrincipalBasisData.trailingSet_card
      P.k_le_dimension),
    M.pcaBoxVolume_formula P I hI,
    M.pcaBoxVolume_formula P _ (M.toPositiveModel.core.toPrincipalBasisData.leadingSet_card
      P.k_le_dimension)]
  constructor
  · exact mul_le_mul_of_nonneg_left
      (M.toPositiveModel.core.toPrincipalBasisData.selectedEigenSqrtProd_trailingSet_le_of_card_eq
        M.eigenvalue_pos hI) hfactor
  · exact mul_le_mul_of_nonneg_left
      (M.toPositiveModel.core.toPrincipalBasisData.selectedEigenSqrtProd_le_leadingSet_of_card_eq
        M.eigenvalue_pos hI) hfactor

/-- Endpoint source for the exact-alpha centered elliptical PCA model. -/
noncomputable def endpointSource (P : PeelingParameters (d := d) k) :
    StochasticPCACoordinateEndpointSource d :=
  M.toPositiveModel.endpointSourceInclusiveWithQuantileSource
    P.k_pos (M.principalCentralQuantileSource P)

@[simp] theorem endpointSource_core (P : PeelingParameters (d := d) k) :
    (M.endpointSource P).core = M.toPositiveModel.core.toPCACoordinateCore := by
  exact M.toPositiveModel.endpointSourceInclusiveWithQuantileSource_core
    P.k_pos (M.principalCentralQuantileSource P)

@[simp] theorem endpointSource_q (P : PeelingParameters (d := d) k) :
    (M.endpointSource P).q = M.principalRadius P.alpha := by
  rw [endpointSource]
  exact M.toPositiveModel.endpointSourceInclusiveWithQuantileSource_q
    P.k_pos (M.principalCentralQuantileSource P)

@[simp] theorem endpointSource_k (P : PeelingParameters (d := d) k) :
    (M.endpointSource P).k = k := by
  exact M.toPositiveModel.endpointSourceInclusiveWithQuantileSource_k
    P.k_pos P.k_le_dimension (M.principalCentralQuantileSource P)

@[simp] theorem endpointSource_quantile_tailAlpha
    (P : PeelingParameters (d := d) k) :
    (M.endpointSource P).quantileSource.tailAlpha = P.alpha / 2 := by
  rw [endpointSource]
  exact M.toPositiveModel.endpointSourceInclusiveWithQuantileSource_quantileTailAlpha
    P.k_pos (M.principalCentralQuantileSource P)

/--
Paper-model theorem: among PCA-coordinate sets of cardinality `k`, peeling the
leading coordinates gives the lower preserved-trace endpoint and peeling the
trailing (pettiest) coordinates gives the upper endpoint.
-/
theorem pcaCoordinateEndpoint
    (P : PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    let S := M.endpointSource P
    S.leadingQuantileTrace <= S.selectedPrincipalTrace I /\
      S.selectedPrincipalTrace I <= S.trailingQuantileTrace := by
  dsimp only
  exact M.toPositiveModel.endpointSandwichInclusiveWithQuantileSource
    P.k_pos P.k_le_dimension (M.principalCentralQuantileSource P) I hI

end CenteredModel

end

end Prim.Elliptical.PCAEllipticalPeelingModel
