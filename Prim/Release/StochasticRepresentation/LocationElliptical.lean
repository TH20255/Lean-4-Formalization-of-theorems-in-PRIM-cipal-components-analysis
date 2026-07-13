import Prim.Elliptical.Models.LocationElliptical.MinimumVolumeDecision

/-!
Stable citation surface for endpoint theorems on full-rank elliptical random
vectors with arbitrary location after covariance PCA.
-/

namespace Prim.Release.StochasticRepresentation

noncomputable section

abbrev LocationEllipticalRepresentation
    {d : Nat} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (X : Ω → Prim.Vec d) :=
  Prim.Elliptical.LocationElliptical.Representation μ X

/-- Preserved-trace endpoints for location-centered covariance-PCA coordinates. -/
abbrev locationEllipticalPcaTraceEndpointConst :=
  @Prim.Elliptical.LocationElliptical.Representation.actualPcaTraceEndpoint

/-- Box-volume endpoints for location-centered covariance-PCA coordinates. -/
abbrev locationEllipticalPcaBoxVolumeEndpointConst :=
  @Prim.Elliptical.LocationElliptical.Representation.actualPcaBoxVolumeEndpoint

/-- Frobenius-norm endpoints for location-centered covariance-PCA coordinates. -/
abbrev locationEllipticalPcaFrobeniusNormEndpointConst :=
  @Prim.Elliptical.LocationElliptical.Representation.actualPcaFrobeniusNormEndpoint

/-- Joint fixed-cardinality optimizer theorem for trace, volume, and Frobenius norm. -/
abbrev locationEllipticalPcaSelectionOptimalityConst :=
  @Prim.Elliptical.LocationElliptical.Representation.actualPcaSelectionOptimality

/-- Equal-probability minimum-volume decision among fixed-cardinality PCA boxes. -/
abbrev locationEllipticalEqualProbabilityMinimumVolumeConst :=
  @Prim.Elliptical.LocationElliptical.Representation.equalProbability_minimumVolume

/-- Equal-probability minimum-volume decision with explicit `1 - k * alpha` coverage. -/
abbrev locationEllipticalEqualProbabilityMinimumVolumeCoverageConst :=
  @Prim.Elliptical.LocationElliptical.Representation.equalProbability_minimumVolume_withCoverage

end


end Prim.Release.StochasticRepresentation
