import Prim.Elliptical.Models.PCAEllipticalPeeling.Frobenius

/-! Stable citation surface for the paper's centered elliptical PCA model. -/

namespace Prim.Release.StochasticRepresentation

noncomputable section

abbrev PCAEllipticalPeelingRadialLaw :=
  Prim.Elliptical.PCAEllipticalPeelingModel.RadialLaw

abbrev PCAEllipticalPeelingModel (d : Nat) :=
  Prim.Elliptical.PCAEllipticalPeelingModel.CenteredModel d

abbrev PCAEllipticalPeelingParameters (d k : Nat) :=
  Prim.Elliptical.PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k

/-- Derived fixed-cardinality endpoint source for the paper model. -/
abbrev pcaEllipticalPeelingEndpointSourceConst :=
  @Prim.Elliptical.PCAEllipticalPeelingModel.CenteredModel.endpointSource

/-- Paper-model PCA-coordinate endpoint theorem, including the `k = d` case. -/
abbrev pcaEllipticalPeelingEndpointConst :=
  @Prim.Elliptical.PCAEllipticalPeelingModel.CenteredModel.pcaCoordinateEndpoint

/-- Exact-alpha PCA-coordinate box volume in the paper model. -/
abbrev pcaEllipticalPeelingBoxVolumeConst :=
  @Prim.Elliptical.PCAEllipticalPeelingModel.CenteredModel.pcaBoxVolume

/-- Closed formula for the paper-model box volume on a fixed-cardinality set. -/
abbrev pcaEllipticalPeelingBoxVolumeFormulaConst :=
  @Prim.Elliptical.PCAEllipticalPeelingModel.CenteredModel.pcaBoxVolume_formula

/-- PCA-coordinate box-volume endpoints, including the `k = d` case. -/
abbrev pcaEllipticalPeelingBoxVolumeEndpointConst :=
  @Prim.Elliptical.PCAEllipticalPeelingModel.CenteredModel.pcaBoxVolumeEndpoint

/-- Exact-alpha preserved Frobenius-square objective in the paper model. -/
abbrev pcaEllipticalPeelingFrobeniusSqConst :=
  @Prim.Elliptical.PCAEllipticalPeelingModel.CenteredModel.pcaFrobeniusSq

/-- Interior affine Frobenius-square formula for the paper model. -/
abbrev pcaEllipticalPeelingFrobeniusSqFormulaConst :=
  @Prim.Elliptical.PCAEllipticalPeelingModel.CenteredModel.pcaFrobeniusSq_formula_of_lt

/-- Exact-alpha PCA-coordinate Frobenius-square endpoints, including `k = d`. -/
abbrev pcaEllipticalPeelingFrobeniusSqEndpointConst :=
  @Prim.Elliptical.PCAEllipticalPeelingModel.CenteredModel.pcaFrobeniusSqEndpoint

/-- Exact-alpha preserved Frobenius norm in the paper model. -/
abbrev pcaEllipticalPeelingFrobeniusNormConst :=
  @Prim.Elliptical.PCAEllipticalPeelingModel.CenteredModel.pcaFrobeniusNorm

/-- Exact-alpha PCA-coordinate Frobenius-norm endpoints, including `k = d`. -/
abbrev pcaEllipticalPeelingFrobeniusNormEndpointConst :=
  @Prim.Elliptical.PCAEllipticalPeelingModel.CenteredModel.pcaFrobeniusNormEndpoint

end

end Prim.Release.StochasticRepresentation
