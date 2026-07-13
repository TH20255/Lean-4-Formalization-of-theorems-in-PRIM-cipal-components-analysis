import Prim.Elliptical.Core.Quantile.CDFSources.Cutoffs
import Prim.Elliptical.Core.Quantile.CDFRadiusNormalization.Basic
import Prim.Elliptical.Core.Quantile.Marginal
import Prim.Elliptical.Core.Quantile.RadialAngularPermutationSources.Reference.Basic

/-!
Basic CDF radius source packages for the principal central quantile
handoff.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}


/--
Named principal-radius source for the upper CDF quantile route.

This packages the only remaining geometry/probability matching datum below the
checked CDF quantile constructor: the canonical coordinate upper CDF quantile
cutoffs must be the principal half-widths for a common scalar radius.
-/
structure PrincipalUpperCDFQuantileRadiusSource (E : EllipticalCore d) where
  probability : IsProbabilityMeasure E.μ
  alpha : Real
  radius : Real
  halpha : alpha < 1
  hradius : 0 <= radius
  cutoff_eq_halfWidth :
    letI : IsProbabilityMeasure E.μ := probability
    forall i : Fin d,
      ((coordinateUpperCDFQuantileLtOneSource (E := E) alpha halpha).source i).cutoff =
        E.halfWidth radius i

/--
Named principal-radius source for the lower CDF quantile route.

This is the lower-tail counterpart of
`PrincipalUpperCDFQuantileRadiusSource`: the canonical coordinate lower CDF
quantile cutoffs must be the negative principal half-widths for a common
nonnegative scalar radius.
-/
structure PrincipalLowerCDFQuantileRadiusSource (E : EllipticalCore d) where
  probability : IsProbabilityMeasure E.μ
  alpha : Real
  radius : Real
  halpha : alpha < 1
  hradius : 0 <= radius
  cutoff_eq_neg_halfWidth :
    letI : IsProbabilityMeasure E.μ := probability
    forall i : Fin d,
      ((coordinateLowerCDFQuantileLtOneSource (E := E) alpha halpha).source i).cutoff =
        -E.halfWidth radius i

/--
Exact paper-level source below the checked CDF quantile handoff.

It packages the remaining quantile/source data after the one-dimensional CDF
work and the deterministic stochastic-representation transport have been
checked:

* `nu` is a common probability law for every stochastic coordinate `R * O_i`;
* the reference-law CDF cutoffs are `radius` and `-radius`;
* the probability level lies in `0 < alpha < 1`;
* the selected scalar radius is nonnegative.
-/
structure RadialAngularCDFQuantileSource (E : EllipticalCore d) where
  probability : IsProbabilityMeasure E.μ
  nu : Measure Real
  alpha : Real
  radius : Real
  hpos : 0 < alpha
  halpha : alpha < 1
  hradius : 0 <= radius
  radialAngularLaw : RadialAngularReferenceLawSource E nu
  referenceRadius :
    Prim.Probability.DistributionCDFQuantileReferenceRadiusSource
      nu alpha radius


end EllipticalCore

end Prim.Elliptical
