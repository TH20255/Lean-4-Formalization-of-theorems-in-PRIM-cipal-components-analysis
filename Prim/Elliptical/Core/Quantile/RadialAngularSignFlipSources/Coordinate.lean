import Prim.Elliptical.Core.Quantile.RadialAngularBasic
import Prim.Elliptical.Core.Quantile.TailMass

/-!
Coordinate-level sample-space radial-angular sign-flip sources.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

/--
Sample-space sign-flip source for one source-facing radial-angular coordinate
`R * O_i`.

This is the natural lower source for symmetry of the one-dimensional reference
law used by the CDF quantile handoff.
-/
structure RadialAngularCoordinateSignFlipSource
    (E : EllipticalCore d) (ref : Fin d) where
  exists_flip :
    exists τ : MeasurableEquiv E.Ω E.Ω,
      MeasurePreserving τ E.μ E.μ ∧
      (fun omega => E.R (τ omega) * E.O (τ omega) ref) =ᵐ[E.μ]
        (fun omega => -(E.R omega * E.O omega ref))

namespace RadialAngularCoordinateSignFlipSource

variable {ref : Fin d}

/-- Build the a.e. radial-angular coordinate sign-flip source from exact flips. -/
def ofExact
    (hflip :
      exists τ : MeasurableEquiv E.Ω E.Ω,
        MeasurePreserving τ E.μ E.μ ∧
        forall omega, E.R (τ omega) * E.O (τ omega) ref =
          -(E.R omega * E.O omega ref)) :
    RadialAngularCoordinateSignFlipSource E ref where
  exists_flip := by
    rcases hflip with ⟨τ, hτ, hτflip⟩
    exact ⟨τ, hτ, Filter.Eventually.of_forall hτflip⟩

/-- A sample-space sign flip makes the reference radial-angular coordinate law symmetric. -/
theorem radialAngularCoordinateLaw_negInvariant
    (S : RadialAngularCoordinateSignFlipSource E ref) :
    Measure.map Neg.neg (radialAngularCoordinateLaw E ref) =
      radialAngularCoordinateLaw E ref := by
  rcases S.exists_flip with ⟨τ, hτ, hflip⟩
  have hcoord_meas : Measurable (fun omega => E.R omega * E.O omega ref) :=
    E.measurable_R.mul (E.measurable_O_coord ref)
  calc
    Measure.map Neg.neg (radialAngularCoordinateLaw E ref) =
        Measure.map (fun omega => -(E.R omega * E.O omega ref)) E.μ := by
      dsimp [radialAngularCoordinateLaw]
      exact Measure.map_map measurable_neg hcoord_meas
    _ = Measure.map (fun omega => E.R (τ omega) * E.O (τ omega) ref) E.μ := by
      exact Measure.map_congr hflip.symm
    _ = Measure.map (fun omega => E.R omega * E.O omega ref) (Measure.map τ E.μ) := by
      exact (Measure.map_map hcoord_meas τ.measurable).symm
    _ = radialAngularCoordinateLaw E ref := by
      dsimp [radialAngularCoordinateLaw]
      rw [hτ.map_eq]

end RadialAngularCoordinateSignFlipSource

/--
Coordinatewise sample-space sign flips for all source-facing radial-angular
coordinates `R * O_i`.
-/
structure RadialAngularCoordinateSignFlipFamily
    (E : EllipticalCore d) where
  exists_flip :
    forall i : Fin d, exists τ : MeasurableEquiv E.Ω E.Ω,
      MeasurePreserving τ E.μ E.μ ∧
      (fun omega => E.R (τ omega) * E.O (τ omega) i) =ᵐ[E.μ]
        (fun omega => -(E.R omega * E.O omega i))

namespace RadialAngularCoordinateSignFlipFamily

/-- Select the one-coordinate radial-angular sign-flip source. -/
def toSource
    (S : RadialAngularCoordinateSignFlipFamily E) (ref : Fin d) :
    RadialAngularCoordinateSignFlipSource E ref where
  exists_flip := S.exists_flip ref

/-- A coordinatewise sign-flip family makes each radial-angular coordinate law symmetric. -/
theorem radialAngularCoordinateLaw_negInvariant
    (S : RadialAngularCoordinateSignFlipFamily E) (ref : Fin d) :
    Measure.map Neg.neg (radialAngularCoordinateLaw E ref) =
      radialAngularCoordinateLaw E ref :=
  (S.toSource ref).radialAngularCoordinateLaw_negInvariant

end RadialAngularCoordinateSignFlipFamily

end EllipticalCore

end Prim.Elliptical
