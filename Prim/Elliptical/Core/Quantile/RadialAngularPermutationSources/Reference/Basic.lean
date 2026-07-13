import Prim.Elliptical.Core.Quantile.RadialAngularBasic

/-!
Reference-law sources for radial-angular coordinates.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

/--
Reference-law source at the stochastic-representation level.

The common reference law is the law of each source-facing coordinate
`R * O_i`, before multiplying by the principal scale `sqrt(lambda_i)`. This is
the next lower boundary below `coordinateLawScalesFromReference`: it still
requires a common radial-angular coordinate law, but the deterministic
`Y_i = R * sqrt(lambda_i) * O_i` transport is now checked here.
-/
structure RadialAngularReferenceLawSource
    (E : EllipticalCore d) (nu : Measure Real) where
  probability : IsProbabilityMeasure nu
  law_eq : forall i : Fin d,
    Measure.map (fun omega => E.R omega * E.O omega i) E.μ = nu

namespace RadialAngularReferenceLawSource

variable {nu : Measure Real}

/--
The stochastic representation transports the common law of `R * O_i` to the
coordinate law of `Y_i` by multiplication with `sqrt(lambda_i)`.
-/
theorem toCoordinateLawScalesFromReference
    (S : RadialAngularReferenceLawSource E nu) :
    coordinateLawScalesFromReference E nu := by
  intro i
  let scale : Real := Real.sqrt (E.profile.eigenvalue i)
  have href_meas : Measurable (fun omega => E.R omega * E.O omega i) :=
    E.measurable_R.mul (E.measurable_O_coord i)
  have hscale_meas : Measurable (fun x : Real => scale * x) :=
    measurable_const.mul measurable_id
  have hae : (fun omega => E.Y omega i) =ᵐ[E.μ]
      (fun omega => scale * (E.R omega * E.O omega i)) := by
    filter_upwards [E.principal_rep] with omega hrep
    calc
      E.Y omega i = E.R omega * Real.sqrt (E.profile.eigenvalue i) * E.O omega i := hrep i
      _ = scale * (E.R omega * E.O omega i) := by
        dsimp [scale]
        ring
  calc
    Measure.map (fun omega => E.Y omega i) E.μ =
        Measure.map (fun omega => scale * (E.R omega * E.O omega i)) E.μ :=
      Measure.map_congr hae
    _ = Measure.map (fun x : Real => scale * x)
        (Measure.map (fun omega => E.R omega * E.O omega i) E.μ) := by
      exact (Measure.map_map hscale_meas href_meas).symm
    _ = Measure.map (fun x : Real => Real.sqrt (E.profile.eigenvalue i) * x) nu := by
      dsimp [scale]
      rw [S.law_eq i]

end RadialAngularReferenceLawSource

end EllipticalCore

end Prim.Elliptical
