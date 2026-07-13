import Prim.Probability.ConditionalMeasure.IdentDistrib
import Prim.Probability.CovarianceMatrix
import Prim.Probability.ConditionalCovariance.Preserved.Metrics

/-!
Conditional means, covariance matrices, and covariance metrics transported
through identical distributions on matching target events.
-/

open MeasureTheory ProbabilityTheory

namespace Prim.Probability

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {d : Nat} {μ : Measure Ω} {ν : Measure Ω'}
  {X : Ω → Prim.Vec d} {Y : Ω' → Prim.Vec d}

/-- Matching target-event conditioning preserves the coordinate mean vector. -/
theorem meanVec_condOn_preimage_eq (h : IdentDistrib X Y μ ν)
    {s : Set (Prim.Vec d)} (hs : MeasurableSet s) :
    meanVec d (condOn μ (X ⁻¹' s)) X =
      meanVec d (condOn ν (Y ⁻¹' s)) Y :=
  meanVec_eq_of_identDistrib (h.condOn_preimage hs)

/-- Matching target-event conditioning preserves the full covariance matrix. -/
theorem preservedCov_preimage_eq (h : IdentDistrib X Y μ ν)
    {s : Set (Prim.Vec d)} (hs : MeasurableSet s) :
    preservedCov d μ (X ⁻¹' s) X = preservedCov d ν (Y ⁻¹' s) Y :=
  covarianceMatrix_eq_of_identDistrib (h.condOn_preimage hs)

/-- Matching target-event conditioning preserves every centered product moment. -/
theorem preservedCenteredProductMoment_preimage_eq
    (h : IdentDistrib X Y μ ν) {s : Set (Prim.Vec d)} (hs : MeasurableSet s)
    (i j : Prim.Idx d) :
    preservedCenteredProductMoment d μ (X ⁻¹' s) X i j =
      preservedCenteredProductMoment d ν (Y ⁻¹' s) Y i j := by
  change preservedCov d μ (X ⁻¹' s) X i j = preservedCov d ν (Y ⁻¹' s) Y i j
  rw [preservedCov_preimage_eq h hs]

/-- Matching target-event conditioning preserves covariance trace. -/
theorem preservedTrace_preimage_eq (h : IdentDistrib X Y μ ν)
    {s : Set (Prim.Vec d)} (hs : MeasurableSet s) :
    preservedTrace d μ (X ⁻¹' s) X = preservedTrace d ν (Y ⁻¹' s) Y := by
  rw [preservedTrace, preservedTrace, preservedCov_preimage_eq h hs]

/-- Matching target-event conditioning preserves covariance Frobenius square. -/
theorem preservedFrobSq_preimage_eq (h : IdentDistrib X Y μ ν)
    {s : Set (Prim.Vec d)} (hs : MeasurableSet s) :
    preservedFrobSq d μ (X ⁻¹' s) X = preservedFrobSq d ν (Y ⁻¹' s) Y := by
  rw [preservedFrobSq, preservedFrobSq, preservedCov_preimage_eq h hs]

/-- Matching target-event conditioning preserves covariance determinant. -/
theorem preservedDet_preimage_eq (h : IdentDistrib X Y μ ν)
    {s : Set (Prim.Vec d)} (hs : MeasurableSet s) :
    preservedDet d μ (X ⁻¹' s) X = preservedDet d ν (Y ⁻¹' s) Y := by
  rw [preservedDet, preservedDet, preservedCov_preimage_eq h hs]

end Prim.Probability
