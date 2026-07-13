import Prim.Elliptical.Models.IndependentRadialAngular.Basic
import Prim.Elliptical.Core.Quantile.RadialAngularMapExchangeSources.SymmetryAction.Basic

/-! Lift angular symmetries over an independent radial factor. -/

namespace Prim.Elliptical.IndependentRadialAngularModel.PositiveModel

open MeasureTheory

noncomputable section

variable {d : Nat} (M : PositiveModel d)

/-- Leave the radial sample fixed and apply an angular measurable equivalence. -/
def liftAngularMeasurableEquiv (tau : MeasurableEquiv M.angular.Ω M.angular.Ω) :
    MeasurableEquiv M.Sample M.Sample :=
  (MeasurableEquiv.refl M.radial.Ω).prodCongr tau

theorem measurePreserving_liftAngularMeasurableEquiv
    (tau : MeasurableEquiv M.angular.Ω M.angular.Ω)
    (htau : MeasurePreserving tau M.angular.μ M.angular.μ) :
    MeasurePreserving (M.liftAngularMeasurableEquiv tau) M.measure M.measure := by
  letI : IsProbabilityMeasure M.radial.μ := M.radial.probability
  letI : IsProbabilityMeasure M.angular.μ := M.angular.probability
  simpa [liftAngularMeasurableEquiv, measure] using
    ((MeasurePreserving.id M.radial.μ).prod htau)

/-- Product model supplies all radial-preserving permutation and sign-flip actions. -/
noncomputable def radialAngularSymmetryActionSource :
    EllipticalCore.RadialAngularSymmetryActionSource M.core where
  probability := by
    letI : IsProbabilityMeasure M.radial.μ := M.radial.probability
    letI : IsProbabilityMeasure M.angular.μ := M.angular.probability
    change IsProbabilityMeasure (M.radial.μ.prod M.angular.μ)
    infer_instance
  exists_perm_action := by
    intro sigma
    rcases M.angular.exists_perm_action sigma with ⟨tau, htau, hO⟩
    let lifted := M.liftAngularMeasurableEquiv tau
    refine ⟨lifted, M.measurePreserving_liftAngularMeasurableEquiv tau htau, ?_, ?_⟩
    · filter_upwards with omega
      rfl
    · letI : IsProbabilityMeasure M.radial.μ := M.radial.probability
      letI : IsProbabilityMeasure M.angular.μ := M.angular.probability
      simpa [lifted, liftAngularMeasurableEquiv, O, measure] using
        measurePreserving_snd.quasiMeasurePreserving.ae hO
  exists_signFlip_action := by
    intro i
    rcases M.angular.exists_signFlip_action i with ⟨tau, htau, hO⟩
    let lifted := M.liftAngularMeasurableEquiv tau
    refine ⟨lifted, M.measurePreserving_liftAngularMeasurableEquiv tau htau, ?_, ?_⟩
    · filter_upwards with omega
      rfl
    · letI : IsProbabilityMeasure M.radial.μ := M.radial.probability
      letI : IsProbabilityMeasure M.angular.μ := M.angular.probability
      simpa [lifted, liftAngularMeasurableEquiv, O, measure] using
        measurePreserving_snd.quasiMeasurePreserving.ae hO

noncomputable def radialAngularPermutationActionSource :
    EllipticalCore.RadialAngularPermutationActionSource M.core :=
  M.radialAngularSymmetryActionSource.toRadialAngularPermutationActionSource

noncomputable def radialAngularSignFlipActionSource :
    EllipticalCore.RadialAngularSignFlipActionSource M.core :=
  M.radialAngularSymmetryActionSource.toRadialAngularSignFlipActionSource

end

end Prim.Elliptical.IndependentRadialAngularModel.PositiveModel
