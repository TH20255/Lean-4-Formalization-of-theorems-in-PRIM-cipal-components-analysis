import Prim.Elliptical.Models.RawMatrixElliptical.Endpoints

/-!
Stable citation surface for the raw-matrix law `X =d m + A (R U)`.
-/

namespace Prim.Release.StochasticRepresentation

noncomputable section

abbrev RawMatrixEllipticalRepresentation
    {d : Nat} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (X : Ω → Prim.Vec d) :=
  Prim.Elliptical.RawMatrixElliptical.Representation μ X

/-- Construct the existing principal-axis representation from a raw invertible shape matrix. -/
abbrev rawMatrixEllipticalToLocationRepresentationConst :=
  @Prim.Elliptical.RawMatrixElliptical.Representation.toLocationRepresentation

/-- Joint fixed-cardinality PCA-coordinate optimizer from `X =d m + A (R U)`. -/
abbrev rawMatrixEllipticalPcaSelectionOptimalityConst :=
  @Prim.Elliptical.RawMatrixElliptical.Representation.actualPcaSelectionOptimality

/-- Coverage-strengthened minimum-volume decision from `X =d m + A (R U)`. -/
abbrev rawMatrixEllipticalEqualProbabilityMinimumVolumeCoverageConst :=
  @Prim.Elliptical.RawMatrixElliptical.Representation.equalProbability_minimumVolume_withCoverage

end

end Prim.Release.StochasticRepresentation
