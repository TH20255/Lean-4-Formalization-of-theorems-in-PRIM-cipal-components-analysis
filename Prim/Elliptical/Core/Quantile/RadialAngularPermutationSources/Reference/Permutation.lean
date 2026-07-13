import Prim.Elliptical.Core.Quantile.RadialAngularPermutationSources.Reference.Exchange

/-!
Permutation-law exchange sources for radial-angular coordinates.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

/--
Distribution-level radial-angular permutation-law source.

This is lower than a sample-space permutation action: it only says that the
joint law of `(R, O)` is invariant when the angular coordinates are permuted.
It already implies the common laws of the scalar stochastic coordinates
`R * O_i`.
-/
structure RadialAngularPermutationLawSource
    (E : EllipticalCore d) where
  probability : IsProbabilityMeasure E.μ
  law_invariant : forall sigma : Equiv.Perm (Fin d),
    Measure.map (radialAngularPairPerm (d := d) sigma)
      (radialAngularPairLaw E) = radialAngularPairLaw E

namespace RadialAngularPermutationLawSource

/--
Permutation invariance of the joint `(R, O)` law makes every scalar coordinate
law `R * O_i` equal to the reference coordinate law.
-/
theorem radialAngularCoordinateLaw_eq_ref
    (S : RadialAngularPermutationLawSource E)
    (i ref : Fin d) :
    radialAngularCoordinateLaw E i = radialAngularCoordinateLaw E ref := by
  let sigma : Equiv.Perm (Fin d) := Equiv.swap i ref
  have hcoord : Measurable (fun p : Real × Prim.Vec d => p.1 * p.2 i) :=
    measurable_fst.mul
      (Measurable.eval (a := i)
        (g := fun p : Real × Prim.Vec d => p.2) measurable_snd)
  have hperm : Measurable (radialAngularPairPerm (d := d) sigma) :=
    measurable_radialAngularPairPerm sigma
  calc
    radialAngularCoordinateLaw E i =
        Measure.map (fun p : Real × Prim.Vec d => p.1 * p.2 i)
          (radialAngularPairLaw E) := by
      exact radialAngularCoordinateLaw_eq_map_pairLaw E i
    _ = Measure.map (fun p : Real × Prim.Vec d => p.1 * p.2 i)
        (Measure.map (radialAngularPairPerm (d := d) sigma)
          (radialAngularPairLaw E)) := by
      rw [S.law_invariant sigma]
    _ = Measure.map
        ((fun p : Real × Prim.Vec d => p.1 * p.2 i) ∘
          radialAngularPairPerm (d := d) sigma)
        (radialAngularPairLaw E) := by
      exact Measure.map_map hcoord hperm
    _ = Measure.map (fun p : Real × Prim.Vec d => p.1 * p.2 ref)
        (radialAngularPairLaw E) := by
      congr 1
      funext p
      simp [radialAngularPairPerm, angularPerm, sigma]
    _ = radialAngularCoordinateLaw E ref := by
      exact (radialAngularCoordinateLaw_eq_map_pairLaw E ref).symm

/-- Convert distribution-level permutation invariance into direct law exchange. -/
noncomputable def toCoordinateLawExchangeSource
    (S : RadialAngularPermutationLawSource E) (ref : Fin d) :
    RadialAngularCoordinateLawExchangeSource E ref where
  probability := S.probability
  law_eq_ref := by
    intro i
    exact S.radialAngularCoordinateLaw_eq_ref i ref

/-- Convert distribution-level permutation invariance into the common-law source. -/
noncomputable def toRadialAngularReferenceLawSource
    (S : RadialAngularPermutationLawSource E) (ref : Fin d) :
    RadialAngularReferenceLawSource E (radialAngularCoordinateLaw E ref) :=
  (S.toCoordinateLawExchangeSource ref).toRadialAngularReferenceLawSource

end RadialAngularPermutationLawSource

end EllipticalCore

end Prim.Elliptical
