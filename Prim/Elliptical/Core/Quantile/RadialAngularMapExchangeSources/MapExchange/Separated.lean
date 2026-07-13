import Prim.Elliptical.Core.Quantile.RadialAngularMapExchangeSources.MapExchange.Coordinate

/-!
Separated radial/angular map-exchange sources.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

/--
Separated radial/angular coordinate-exchange source.

For each coordinate `i`, it supplies a measure-preserving transformation that
keeps the radial factor `R` fixed and sends the angular coordinate `O_i` to the
fixed reference angular coordinate `O_ref`, both almost everywhere. This is the
next lower source shape below `RadialAngularCoordinateMapExchangeSource`.
-/
structure RadialAngularSeparatedMapExchangeSource
    (E : EllipticalCore d) (ref : Fin d) where
  probability : IsProbabilityMeasure E.μ
  exists_exchange : forall i : Fin d,
    exists τ : MeasurableEquiv E.Ω E.Ω,
      MeasurePreserving τ E.μ E.μ ∧
      (fun omega => E.R (τ omega)) =ᵐ[E.μ] (fun omega => E.R omega) ∧
      (fun omega => E.O (τ omega) i) =ᵐ[E.μ] (fun omega => E.O omega ref)

namespace RadialAngularSeparatedMapExchangeSource

variable {ref : Fin d}

/--
Separated radial invariance and angular coordinate exchange give the
source-facing coordinate-map exchange for `R * O_i`.
-/
noncomputable def toCoordinateMapExchangeSource
    (S : RadialAngularSeparatedMapExchangeSource E ref) :
    RadialAngularCoordinateMapExchangeSource E ref where
  probability := S.probability
  exists_exchange := by
    intro i
    rcases S.exists_exchange i with ⟨τ, hτ, hR, hO⟩
    refine ⟨τ, hτ, ?_⟩
    filter_upwards [hR, hO] with omega hRomega hOomega
    rw [hRomega, hOomega]

/-- Convert separated radial/angular exchange into direct law exchange. -/
noncomputable def toCoordinateLawExchangeSource
    (S : RadialAngularSeparatedMapExchangeSource E ref) :
    RadialAngularCoordinateLawExchangeSource E ref :=
  S.toCoordinateMapExchangeSource.toCoordinateLawExchangeSource

/-- Convert separated radial/angular exchange into the common-law source. -/
noncomputable def toRadialAngularReferenceLawSource
    (S : RadialAngularSeparatedMapExchangeSource E ref) :
    RadialAngularReferenceLawSource E (radialAngularCoordinateLaw E ref) :=
  S.toCoordinateMapExchangeSource.toRadialAngularReferenceLawSource

end RadialAngularSeparatedMapExchangeSource

end EllipticalCore

end Prim.Elliptical
