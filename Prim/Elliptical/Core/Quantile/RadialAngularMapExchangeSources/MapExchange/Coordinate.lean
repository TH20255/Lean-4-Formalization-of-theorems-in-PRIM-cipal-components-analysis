import Prim.Elliptical.Core.Quantile.RadialAngularPermutationSources.Reference.Exchange

/-!
Coordinate map-exchange sources for radial-angular coordinates.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

/--
Measure-preserving coordinate-exchange source for the stochastic coordinates
`R * O_i`.

For each coordinate `i`, it supplies a measure-preserving measurable
equivalence of the sample space that transports `R * O_i` to the fixed
reference coordinate `R * O_ref`, almost everywhere. This is the natural
formal shape of an angular exchangeability argument.
-/
structure RadialAngularCoordinateMapExchangeSource
    (E : EllipticalCore d) (ref : Fin d) where
  probability : IsProbabilityMeasure E.μ
  exists_exchange : forall i : Fin d,
    exists τ : MeasurableEquiv E.Ω E.Ω,
      MeasurePreserving τ E.μ E.μ ∧
      (fun omega => E.R (τ omega) * E.O (τ omega) i) =ᵐ[E.μ]
        (fun omega => E.R omega * E.O omega ref)

namespace RadialAngularCoordinateMapExchangeSource

variable {ref : Fin d}

/--
A measure-preserving coordinate exchange gives equality with the reference
radial-angular coordinate law.
-/
theorem law_eq_ref_of_measurePreserving_exchange
    (i ref : Fin d) (τ : MeasurableEquiv E.Ω E.Ω)
    (hτ : MeasurePreserving τ E.μ E.μ)
    (hex : (fun omega => E.R (τ omega) * E.O (τ omega) i) =ᵐ[E.μ]
      (fun omega => E.R omega * E.O omega ref)) :
    radialAngularCoordinateLaw E i = radialAngularCoordinateLaw E ref := by
  have hcoord_meas : Measurable (fun omega => E.R omega * E.O omega i) :=
    E.measurable_R.mul (E.measurable_O_coord i)
  calc
    radialAngularCoordinateLaw E i =
        Measure.map (fun omega => E.R omega * E.O omega i) (Measure.map τ E.μ) := by
      dsimp [radialAngularCoordinateLaw]
      rw [hτ.map_eq]
    _ = Measure.map ((fun omega => E.R omega * E.O omega i) ∘ τ) E.μ := by
      exact Measure.map_map hcoord_meas τ.measurable
    _ = Measure.map (fun omega => E.R (τ omega) * E.O (τ omega) i) E.μ := rfl
    _ = radialAngularCoordinateLaw E ref := by
      dsimp [radialAngularCoordinateLaw]
      exact Measure.map_congr hex

/-- Convert measure-preserving coordinate exchange into direct law exchange. -/
noncomputable def toCoordinateLawExchangeSource
    (S : RadialAngularCoordinateMapExchangeSource E ref) :
    RadialAngularCoordinateLawExchangeSource E ref where
  probability := S.probability
  law_eq_ref := by
    intro i
    rcases S.exists_exchange i with ⟨τ, hτ, hex⟩
    exact law_eq_ref_of_measurePreserving_exchange (E := E) i ref τ hτ hex

/-- Convert measure-preserving coordinate exchange into the common-law source. -/
noncomputable def toRadialAngularReferenceLawSource
    (S : RadialAngularCoordinateMapExchangeSource E ref) :
    RadialAngularReferenceLawSource E (radialAngularCoordinateLaw E ref) :=
  S.toCoordinateLawExchangeSource.toRadialAngularReferenceLawSource

end RadialAngularCoordinateMapExchangeSource

end EllipticalCore

end Prim.Elliptical
