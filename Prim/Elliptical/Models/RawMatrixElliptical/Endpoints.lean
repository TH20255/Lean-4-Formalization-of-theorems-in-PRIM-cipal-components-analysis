import Prim.Elliptical.Models.RawMatrixElliptical
import Prim.Elliptical.Models.LocationElliptical.MinimumVolumeDecision

/-!
Direct endpoint applications for raw-matrix elliptical representations.
-/

namespace Prim.Elliptical.RawMatrixElliptical.Representation

open MeasureTheory

noncomputable section

variable {d k : Nat} [NeZero d]
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Prim.Vec d}
  (E : RawMatrixElliptical.Representation μ X)

/-- Joint trace, volume, and Frobenius PCA-coordinate optimization from `X =d m + A (R U)`. -/
abbrev actualPcaSelectionOptimality
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k) :=
  E.toLocationRepresentation.actualPcaSelectionOptimality P

/--
Equal-probability minimum-volume PCA box decision, including the explicit
`1 - k * alpha` coverage bound, directly from `X =d m + A (R U)`.
-/
abbrev equalProbability_minimumVolume_withCoverage
    (P : PCAEllipticalPeelingModel.CenteredModel.PeelingParameters (d := d) k) :=
  E.toLocationRepresentation.equalProbability_minimumVolume_withCoverage P

end

end Prim.Elliptical.RawMatrixElliptical.Representation
