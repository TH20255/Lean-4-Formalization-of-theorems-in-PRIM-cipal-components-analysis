import Prim.Elliptical.Core.Quantile.RadialAngularPermutationSources.Reference.Basic

/-!
Coordinate-law exchange sources for radial-angular coordinates.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

/--
Direct exchangeability source for the source-facing coordinates `R * O_i`.

It says that every `R * O_i` has the same law as a fixed reference coordinate
`R * O_ref`. This is a lower-level source for
`RadialAngularReferenceLawSource` that exposes the concrete reference law.
-/
structure RadialAngularCoordinateLawExchangeSource
    (E : EllipticalCore d) (ref : Fin d) where
  probability : IsProbabilityMeasure E.μ
  law_eq_ref : forall i : Fin d,
    radialAngularCoordinateLaw E i = radialAngularCoordinateLaw E ref

namespace RadialAngularCoordinateLawExchangeSource

variable {ref : Fin d}

/-- Convert direct coordinate-law exchangeability into the common-law source. -/
noncomputable def toRadialAngularReferenceLawSource
    (S : RadialAngularCoordinateLawExchangeSource E ref) :
    RadialAngularReferenceLawSource E (radialAngularCoordinateLaw E ref) := by
  letI : IsProbabilityMeasure E.μ := S.probability
  exact
    { probability := radialAngularCoordinateLaw_probability (E := E) ref
      law_eq := by
        intro i
        exact S.law_eq_ref i }

end RadialAngularCoordinateLawExchangeSource

end EllipticalCore

end Prim.Elliptical
