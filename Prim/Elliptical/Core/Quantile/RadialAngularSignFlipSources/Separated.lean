import Prim.Elliptical.Core.Quantile.RadialAngularSignFlipSources.Coordinate

/-!
Separated radial/angular sign-flip sources and conversions.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

/--
Separated sample-space sign-flip source for one radial-angular coordinate.

The transformation preserves the radial factor and flips one angular coordinate;
therefore it flips the source-facing scalar coordinate `R * O_i`.
-/
structure RadialAngularSeparatedSignFlipSource
    (E : EllipticalCore d) (ref : Fin d) where
  exists_flip :
    exists τ : MeasurableEquiv E.Ω E.Ω,
      MeasurePreserving τ E.μ E.μ ∧
      (fun omega => E.R (τ omega)) =ᵐ[E.μ] (fun omega => E.R omega) ∧
      (fun omega => E.O (τ omega) ref) =ᵐ[E.μ]
        (fun omega => -E.O omega ref)

namespace RadialAngularSeparatedSignFlipSource

variable {ref : Fin d}

/-- Convert separated radial/angular sign flip into source-coordinate sign flip. -/
noncomputable def toCoordinateSignFlipSource
    (S : RadialAngularSeparatedSignFlipSource E ref) :
    RadialAngularCoordinateSignFlipSource E ref where
  exists_flip := by
    rcases S.exists_flip with ⟨τ, hτ, hR, hO⟩
    refine ⟨τ, hτ, ?_⟩
    filter_upwards [hR, hO] with omega hRomega hOomega
    calc
      E.R (τ omega) * E.O (τ omega) ref =
          E.R omega * (-E.O omega ref) := by
        rw [hRomega, hOomega]
      _ = -(E.R omega * E.O omega ref) := by ring

/-- A separated radial/angular sign flip makes the scalar coordinate law symmetric. -/
theorem radialAngularCoordinateLaw_negInvariant
    (S : RadialAngularSeparatedSignFlipSource E ref) :
    Measure.map Neg.neg (radialAngularCoordinateLaw E ref) =
      radialAngularCoordinateLaw E ref :=
  S.toCoordinateSignFlipSource.radialAngularCoordinateLaw_negInvariant

end RadialAngularSeparatedSignFlipSource

/--
Coordinatewise separated radial/angular sign flips.

For every angular coordinate there is a measure-preserving transformation that
preserves `R` and flips that coordinate of `O`.
-/
structure RadialAngularSeparatedSignFlipFamily
    (E : EllipticalCore d) where
  exists_flip :
    forall i : Fin d, exists τ : MeasurableEquiv E.Ω E.Ω,
      MeasurePreserving τ E.μ E.μ ∧
      (fun omega => E.R (τ omega)) =ᵐ[E.μ] (fun omega => E.R omega) ∧
      (fun omega => E.O (τ omega) i) =ᵐ[E.μ]
        (fun omega => -E.O omega i)

namespace RadialAngularSeparatedSignFlipFamily

/-- Select the one-coordinate separated radial/angular sign-flip source. -/
def toSource
    (S : RadialAngularSeparatedSignFlipFamily E) (ref : Fin d) :
    RadialAngularSeparatedSignFlipSource E ref where
  exists_flip := S.exists_flip ref

/-- Convert a separated sign-flip family into source-coordinate sign flips. -/
noncomputable def toCoordinateSignFlipFamily
    (S : RadialAngularSeparatedSignFlipFamily E) :
    RadialAngularCoordinateSignFlipFamily E where
  exists_flip := by
    intro i
    exact (S.toSource i).toCoordinateSignFlipSource.exists_flip

/--
Convert separated radial/angular sign flips into principal-coordinate sign
flips.  The stochastic representation
`Y_i = R * sqrt(lambda_i) * O_i` transports the sample-space flip from
`(R, O_i)` to `Y_i`.
-/
noncomputable def toPrincipalCoordinateSignFlipFamily
    (S : RadialAngularSeparatedSignFlipFamily E) :
    CoordinateSignFlipFamily E where
  exists_flip := by
    intro i
    rcases S.exists_flip i with ⟨tau, htau, hR, hO⟩
    refine ⟨tau, htau, ?_⟩
    have hrep_tau := htau.quasiMeasurePreserving.ae E.principal_rep
    filter_upwards [hrep_tau, E.principal_rep, hR, hO] with
      omega hrep_tau_omega hrep_omega hRomega hOomega
    calc
      E.Y (tau omega) i =
          E.R (tau omega) * Real.sqrt (E.profile.eigenvalue i) * E.O (tau omega) i := by
        exact hrep_tau_omega i
      _ = E.R omega * Real.sqrt (E.profile.eigenvalue i) * (-E.O omega i) := by
        rw [hRomega, hOomega]
      _ = -(E.R omega * Real.sqrt (E.profile.eigenvalue i) * E.O omega i) := by
        ring
      _ = -E.Y omega i := by
        rw [← hrep_omega i]

/-- A separated sign-flip family makes each scalar radial-angular coordinate law symmetric. -/
theorem radialAngularCoordinateLaw_negInvariant
    (S : RadialAngularSeparatedSignFlipFamily E) (ref : Fin d) :
    Measure.map Neg.neg (radialAngularCoordinateLaw E ref) =
      radialAngularCoordinateLaw E ref :=
  (S.toSource ref).radialAngularCoordinateLaw_negInvariant

end RadialAngularSeparatedSignFlipFamily

end EllipticalCore

end Prim.Elliptical
