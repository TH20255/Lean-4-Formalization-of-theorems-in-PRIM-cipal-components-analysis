import Prim.Elliptical.Models.CenteredElliptical.Endpoints

/-!
Stable citation surface for endpoint theorems on actual centered elliptical
random vectors after covariance PCA.
-/

namespace Prim.Release.StochasticRepresentation

noncomputable section

abbrev CenteredEllipticalRepresentation
    {d : Nat} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (X : Ω → Prim.Vec d) :=
  Prim.Elliptical.CenteredElliptical.Representation μ X

/-- Preserved-trace endpoints for fixed-cardinality covariance-PCA coordinates. -/
abbrev centeredEllipticalPcaTraceEndpointConst :=
  @Prim.Elliptical.CenteredElliptical.Representation.actualPcaTraceEndpoint

/-- Geometric box-volume endpoints for fixed-cardinality covariance-PCA coordinates. -/
abbrev centeredEllipticalPcaBoxVolumeEndpointConst :=
  @Prim.Elliptical.CenteredElliptical.Representation.actualPcaBoxVolumeEndpoint

/-- Preserved Frobenius-norm endpoints for fixed-cardinality covariance-PCA coordinates. -/
abbrev centeredEllipticalPcaFrobeniusNormEndpointConst :=
  @Prim.Elliptical.CenteredElliptical.Representation.actualPcaFrobeniusNormEndpoint

end

end Prim.Release.StochasticRepresentation
