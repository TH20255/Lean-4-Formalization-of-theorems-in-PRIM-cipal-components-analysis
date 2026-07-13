import Prim.Elliptical.Core.Quantile.RadialAngularMapExchangeSources.PermutationAction.Angular

/-!
Law-level consequences of radial-angular permutation action sources.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

namespace RadialAngularPermutationActionSource

/--
A global sample-space permutation action makes the joint radial-angular law
invariant under the corresponding angular coordinate permutation.
-/
theorem radialAngularPairLaw_invariant
    (S : RadialAngularPermutationActionSource E)
    (sigma : Equiv.Perm (Fin d)) :
    Measure.map (radialAngularPairPerm (d := d) sigma)
      (radialAngularPairLaw E) = radialAngularPairLaw E := by
  rcases S.exists_action sigma with ⟨τ, hτ, hR, hO⟩
  have hpair_meas : Measurable (fun omega => (E.R omega, E.O omega)) :=
    E.measurable_radialAngularPair
  have hperm : Measurable (radialAngularPairPerm (d := d) sigma) :=
    measurable_radialAngularPairPerm sigma
  have hpair_ae :
      (fun omega => radialAngularPairPerm (d := d) sigma (E.R omega, E.O omega)) =ᵐ[E.μ]
        (fun omega => (E.R (τ omega), E.O (τ omega))) := by
    filter_upwards [hR, hO] with omega hRomega hOomega
    apply Prod.ext
    · simp [radialAngularPairPerm, hRomega]
    · ext j
      simp [radialAngularPairPerm, angularPerm, hOomega]
  calc
    Measure.map (radialAngularPairPerm (d := d) sigma)
        (radialAngularPairLaw E) =
        Measure.map
          ((radialAngularPairPerm (d := d) sigma) ∘
            fun omega => (E.R omega, E.O omega)) E.μ := by
      dsimp [radialAngularPairLaw]
      exact Measure.map_map hperm hpair_meas
    _ = Measure.map (fun omega => (E.R (τ omega), E.O (τ omega))) E.μ := by
      exact Measure.map_congr hpair_ae
    _ = Measure.map (fun omega => (E.R omega, E.O omega)) (Measure.map τ E.μ) := by
      exact (Measure.map_map hpair_meas τ.measurable).symm
    _ = radialAngularPairLaw E := by
      dsimp [radialAngularPairLaw]
      rw [hτ.map_eq]

/-- Convert a global permutation action into distribution-level permutation invariance. -/
noncomputable def toPermutationLawSource
    (S : RadialAngularPermutationActionSource E) :
    RadialAngularPermutationLawSource E where
  probability := S.probability
  law_invariant := by
    intro sigma
    exact S.radialAngularPairLaw_invariant sigma

end RadialAngularPermutationActionSource

end EllipticalCore

end Prim.Elliptical
