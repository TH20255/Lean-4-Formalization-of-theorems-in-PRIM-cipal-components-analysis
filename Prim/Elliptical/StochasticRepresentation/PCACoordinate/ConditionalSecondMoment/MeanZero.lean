import Prim.Elliptical.StochasticRepresentation.PCACoordinate.ConditionalSecondMoment.Basic
import Prim.Elliptical.Core.Quantile.RadialAngularSignFlipSources.Action.Separated
import Prim.Probability.ConditionalCovariance.CentralBox.SignSymmetry

/-!
Principal-box conditional mean zero from coordinate sign-flip actions.

This lowers the `mean_zero` field of the fixed-cardinality PCA conditional
second-moment source to an event-preserving symmetry of the underlying
radial/angular representation.
-/

namespace Prim.Elliptical

open MeasureTheory

noncomputable section

namespace EllipticalPCACoordinateConditionalSecondMomentSource

variable {d : Nat} {P : StochasticPCACoordinateMomentProfile d} {k : Nat}

/--
A radial/angular coordinate sign-flip action makes every principal coordinate
mean zero after conditioning on any principal box.
-/
theorem principalBox_mean_zero_of_radialAngularSignFlipAction
    (Hflip : EllipticalCore.RadialAngularSignFlipActionSource P.core)
    (I : Finset (Prim.Idx d)) (j : Prim.Idx d) :
    Prim.Probability.meanVec d
        (Prim.Probability.condOn P.core.μ
          ((P.core.principalBoxData P.q P.q_nonneg).event P.core.Y I))
        P.core.Y j = 0 := by
  rcases Hflip.principalSelectedAbsMeanSignSymmetry I j with
    ⟨τ, hτ, habs, hodd⟩
  exact
    (P.core.principalBoxData P.q
        P.q_nonneg).meanVec_eq_zero_of_measurePreserving_abs_comp_eq_neg
      P.core.μ P.core.Y I τ hτ habs j hodd

/--
Build the fixed-cardinality PCA source from the two weighted second-moment
branches and a radial/angular sign-flip action. The conditional mean is then a
theorem rather than an accepted input.
-/
noncomputable def ofWeightedSecondMomentsAndRadialAngularSignFlipAction
    (hcoeff : P.b - P.a <= 0)
    (Hflip : EllipticalCore.RadialAngularSignFlipActionSource P.core)
    (hnot :
      forall I : Finset (Prim.Idx d), I.card = k ->
        forall {j : Prim.Idx d}, j ∉ I ->
          P.core.profile.eigenvalue j *
              (∫ omega,
                (P.core.R omega) ^ (2 : Nat) *
                  (P.core.O omega j) ^ (2 : Nat) ∂
                Prim.Probability.condOn P.core.μ
                  ((P.core.principalBoxData P.q P.q_nonneg).event P.core.Y I)) =
            P.a * P.core.profile.eigenvalue j)
    (hmem :
      forall I : Finset (Prim.Idx d), I.card = k ->
        forall {j : Prim.Idx d}, j ∈ I ->
          P.core.profile.eigenvalue j *
              (∫ omega,
                (P.core.R omega) ^ (2 : Nat) *
                  (P.core.O omega j) ^ (2 : Nat) ∂
                Prim.Probability.condOn P.core.μ
                  ((P.core.principalBoxData P.q P.q_nonneg).event P.core.Y I)) =
            P.b * P.core.profile.eigenvalue j) :
    EllipticalPCACoordinateConditionalSecondMomentSource P k where
  coeff_nonpos := hcoeff
  mean_zero := by
    intro I _hI j
    exact principalBox_mean_zero_of_radialAngularSignFlipAction Hflip I j
  weightedSecondMoment_not_mem := hnot
  weightedSecondMoment_mem := hmem

end EllipticalPCACoordinateConditionalSecondMomentSource

end


end Prim.Elliptical
