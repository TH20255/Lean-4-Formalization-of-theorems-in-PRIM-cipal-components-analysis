import Prim.Elliptical.Core.Quantile.RadialAngularMapExchangeSources.MapExchange.Separated

/-!
Permutation map-exchange sources for radial-angular coordinates.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

/--
Vector-level radial/angular permutation exchange source.

For each target coordinate `i`, it supplies a measure-preserving transformation
and a finite coordinate permutation `sigma` with `sigma i = ref`. The
transformation keeps `R` fixed and sends the whole angular vector to the
coordinate-permuted angular vector, both almost everywhere. This is the
structured source shape expected from permutation invariance of the angular
distribution.
-/
structure RadialAngularPermutationMapExchangeSource
    (E : EllipticalCore d) (ref : Fin d) where
  probability : IsProbabilityMeasure E.μ
  exists_exchange : forall i : Fin d,
    exists τ : MeasurableEquiv E.Ω E.Ω,
      exists σ : Equiv.Perm (Fin d),
        MeasurePreserving τ E.μ E.μ ∧
        σ i = ref ∧
        (fun omega => E.R (τ omega)) =ᵐ[E.μ] (fun omega => E.R omega) ∧
        (fun omega => E.O (τ omega)) =ᵐ[E.μ]
          (fun omega => fun j : Fin d => E.O omega (σ j))

namespace RadialAngularPermutationMapExchangeSource

variable {ref : Fin d}

/--
Vector-level angular permutation exchange implies the separated radial/angular
exchange source by evaluating the angular vector identity at the target
coordinate.
-/
noncomputable def toSeparatedMapExchangeSource
    (S : RadialAngularPermutationMapExchangeSource E ref) :
    RadialAngularSeparatedMapExchangeSource E ref where
  probability := S.probability
  exists_exchange := by
    intro i
    rcases S.exists_exchange i with ⟨τ, σ, hτ, hσ, hR, hOvec⟩
    refine ⟨τ, hτ, hR, ?_⟩
    filter_upwards [hOvec] with omega hOomega
    calc
      E.O (τ omega) i = (fun j : Fin d => E.O omega (σ j)) i := by
        rw [hOomega]
      _ = E.O omega ref := by
        simp [hσ]

/-- Convert vector-level permutation exchange into coordinate-map exchange. -/
noncomputable def toCoordinateMapExchangeSource
    (S : RadialAngularPermutationMapExchangeSource E ref) :
    RadialAngularCoordinateMapExchangeSource E ref :=
  S.toSeparatedMapExchangeSource.toCoordinateMapExchangeSource

/-- Convert vector-level permutation exchange into direct law exchange. -/
noncomputable def toCoordinateLawExchangeSource
    (S : RadialAngularPermutationMapExchangeSource E ref) :
    RadialAngularCoordinateLawExchangeSource E ref :=
  S.toCoordinateMapExchangeSource.toCoordinateLawExchangeSource

/-- Convert vector-level permutation exchange into the common-law source. -/
noncomputable def toRadialAngularReferenceLawSource
    (S : RadialAngularPermutationMapExchangeSource E ref) :
    RadialAngularReferenceLawSource E (radialAngularCoordinateLaw E ref) :=
  S.toCoordinateMapExchangeSource.toRadialAngularReferenceLawSource

end RadialAngularPermutationMapExchangeSource

end EllipticalCore

end Prim.Elliptical
