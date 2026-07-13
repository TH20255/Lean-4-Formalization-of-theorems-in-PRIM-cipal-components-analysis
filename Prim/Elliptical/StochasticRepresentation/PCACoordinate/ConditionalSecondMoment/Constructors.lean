import Prim.Elliptical.StochasticRepresentation.PCACoordinate.ConditionalSecondMoment.Coefficient
import Prim.Elliptical.StochasticRepresentation.PCACoordinate.ConditionalSecondMoment.Conversions

/-!
End-to-end constructors from symmetric PCA-coordinate conditional moments to
the public endpoint source.
-/

namespace Prim.Elliptical

open MeasureTheory

noncomputable section

namespace EllipticalPCACoordinateConditionalSecondMomentSource

variable {d k : Nat}

/--
Build the public PCA-coordinate endpoint source, under an explicit strictly
positive spectrum source, from a representative selected/unselected pair,
permutation/sign-flip actions, and a finite radial second moment. The quantile
source supplies the common principal-box radius.
-/
noncomputable def positiveSpectrumEndpointSourceOfRepresentativeMomentsAndActions
    (E : EllipticalCore d) (I : Finset (Prim.Idx d)) (hI : I.card = k)
    (selected unselected : Prim.Idx d)
    (hselected : selected ∈ I) (hunselected : unselected ∉ I)
    (spectrum : EllipticalCore.StrictlyPositiveSpectrumSource E)
    (Hperm : EllipticalCore.RadialAngularPermutationActionSource E)
    (Hflip : EllipticalCore.RadialAngularSignFlipActionSource E)
    (hradial : Integrable (fun omega => (E.R omega) ^ (2 : Nat)) E.μ)
    (quantileSource : EllipticalCore.PrincipalCentralQuantileSource E) :
    StochasticPCACoordinateEndpointSource d :=
  (ofRepresentativeMomentsAndPermutationSignFlipActions
      E quantileSource.radius quantileSource.hradius I hI
      selected unselected hselected hunselected spectrum.eigenvalue_pos
      Hperm Hflip hradial)
    |>.toPCACoordinateEndpointSource quantileSource rfl

/--
The checked endpoint sandwich obtained from the representative-moment
constructor.  This theorem quantifies only over PCA coordinate sets.
-/
theorem positiveSpectrumEndpointSandwichOfRepresentativeMomentsAndActions
    (E : EllipticalCore d) (I₀ : Finset (Prim.Idx d)) (hI₀ : I₀.card = k)
    (selected unselected : Prim.Idx d)
    (hselected : selected ∈ I₀) (hunselected : unselected ∉ I₀)
    (spectrum : EllipticalCore.StrictlyPositiveSpectrumSource E)
    (Hperm : EllipticalCore.RadialAngularPermutationActionSource E)
    (Hflip : EllipticalCore.RadialAngularSignFlipActionSource E)
    (hradial : Integrable (fun omega => (E.R omega) ^ (2 : Nat)) E.μ)
    (quantileSource : EllipticalCore.PrincipalCentralQuantileSource E)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) :
    let S :=
      positiveSpectrumEndpointSourceOfRepresentativeMomentsAndActions
        E I₀ hI₀ selected unselected hselected hunselected spectrum
        Hperm Hflip hradial quantileSource
    S.leadingQuantileTrace <= S.selectedPrincipalTrace I ∧
      S.selectedPrincipalTrace I <= S.trailingQuantileTrace := by
  dsimp only
  exact
    (positiveSpectrumEndpointSourceOfRepresentativeMomentsAndActions
      E I₀ hI₀ selected unselected hselected hunselected spectrum
      Hperm Hflip hradial quantileSource).endpointSandwich I hI

end EllipticalPCACoordinateConditionalSecondMomentSource

end

end Prim.Elliptical
