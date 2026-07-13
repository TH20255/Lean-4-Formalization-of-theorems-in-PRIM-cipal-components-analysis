import Prim.Elliptical.Core.Quantile.RadialAngularMapExchangeSources.AngularModel.Basic
import Prim.Elliptical.Core.Quantile.RadialAngularPermutationSources.MeasurePreserving.Law

/-!
Conversions from external angular permutation models to angular-law sources.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

namespace AngularPermutationModelSource

variable (S : AngularPermutationModelSource d)

/--
An external angular model gives the named measure-preserving angular law source
once the stochastic core's angular law is identified with the model law.
-/
noncomputable def toAngularMarginalPermutationMeasurePreservingSource
    (hprob : IsProbabilityMeasure E.μ)
    (hangular : Measure.map E.O E.μ = S.angularLaw) :
    AngularMarginalPermutationMeasurePreservingSource E S.angularLaw where
  probability := hprob
  angular_law_eq := hangular
  measurePreserving_perm := by
    intro sigma
    exact S.measurePreserving_angularPerm sigma

/-- An external angular model gives a named invariant angular marginal law source. -/
noncomputable def toAngularMarginalPermutationLawSource
    (hprob : IsProbabilityMeasure E.μ)
    (hangular : Measure.map E.O E.μ = S.angularLaw) :
    AngularMarginalPermutationLawSource E S.angularLaw :=
  (S.toAngularMarginalPermutationMeasurePreservingSource
    (E := E) hprob hangular).toAngularMarginalPermutationLawSource

/-- An external angular model gives angular law invariance for the stochastic core. -/
noncomputable def toAngularPermutationLawSource
    (hprob : IsProbabilityMeasure E.μ)
    (hangular : Measure.map E.O E.μ = S.angularLaw) :
    AngularPermutationLawSource E :=
  (S.toAngularMarginalPermutationLawSource
    (E := E) hprob hangular).toAngularPermutationLawSource

end AngularPermutationModelSource

end EllipticalCore

end Prim.Elliptical
