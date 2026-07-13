import Prim.Elliptical.Models.PCAEllipticalPeeling
import Prim.Elliptical.Core.Quantile.Coverage
import Prim.Elliptical.Core.Quantile.CDFRadiusNormalization.Reference

/-!
Explicit probability coverage for the paper model's exact marginal CDF boxes.
-/

namespace Prim.Elliptical.PCAEllipticalPeelingModel

open MeasureTheory
open Prim.Elliptical.IndependentRadialAngularModel

noncomputable section

namespace CenteredModel

variable {d k : Nat} [NeZero d] (M : CenteredModel d)

/--
Before simplifying the one-sided level `alpha / 2`, the finite union bound for
an arbitrary selected coordinate set has budget `|I| * 2 * (alpha / 2)`.
-/
theorem pcaBoxProbability_lowerBound_perTail
    (P : PeelingParameters (d := d) k) (I : Finset (Prim.Idx d)) :
    1 - (I.card : ENNReal) * (2 * ENNReal.ofReal (P.alpha / 2)) <=
      M.toPositiveModel.core.μ
        (M.toPositiveModel.core.peelSetEvent (M.principalRadius P.alpha) I) := by
  let S := M.radialAngularCDFQuantileSource P
  letI : IsProbabilityMeasure M.toPositiveModel.core.μ := S.probability
  have hnormalization :=
    EllipticalCore.cdfQuantileRadiusNormalization_pair_of_radialAngularReferenceLaw_and_referenceRadiusSource
      (E := M.toPositiveModel.core) S.alpha S.radius S.hpos S.halpha
        S.radialAngularLaw S.referenceRadius
  simpa [S] using
    M.toPositiveModel.core.peelSetEvent_measure_lowerBound_of_cdfQuantileRadiusNormalization
      S.alpha S.radius S.hpos hnormalization.2 hnormalization.1 I

/-- Every cardinality-`k` paper-model PCA box has coverage at least `1 - k * alpha`. -/
theorem pcaBoxProbability_lowerBound
    (P : PeelingParameters (d := d) k)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    1 - ENNReal.ofReal ((k : Real) * P.alpha) <=
      M.toPositiveModel.core.μ
        (M.toPositiveModel.core.peelSetEvent (M.principalRadius P.alpha) I) := by
  have hbudget :
      (I.card : ENNReal) * (2 * ENNReal.ofReal (P.alpha / 2)) =
        ENNReal.ofReal ((k : Real) * P.alpha) := by
    rw [hI]
    calc
      (k : ENNReal) * (2 * ENNReal.ofReal (P.alpha / 2)) =
          ENNReal.ofReal (k : Real) *
            (ENNReal.ofReal 2 * ENNReal.ofReal (P.alpha / 2)) := by norm_num
      _ = ENNReal.ofReal ((k : Real) * (2 * (P.alpha / 2))) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg k),
          ENNReal.ofReal_mul (by norm_num : (0 : Real) <= 2)]
      _ = ENNReal.ofReal ((k : Real) * P.alpha) := by ring_nf
  rw [← hbudget]
  exact M.pcaBoxProbability_lowerBound_perTail P I

end CenteredModel

end

end Prim.Elliptical.PCAEllipticalPeelingModel
