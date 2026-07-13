import Prim.Elliptical.Core.Quantile.RadialAngularPermutationSources.Action.Marginal.Basic

/-!
Measure-preserving consequences of named angular permutation actions.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

namespace AngularMarginalPermutationActionSource

variable {nu : Measure (Prim.Vec d)}

/-- A sample-space angular permutation action preserves the named angular law. -/
theorem measurePreserving_angularPerm
    (S : AngularMarginalPermutationActionSource E nu)
    (sigma : Equiv.Perm (Fin d)) :
    MeasurePreserving (angularPerm (d := d) sigma) nu nu := by
  rcases S.exists_action sigma with ⟨τ, hτ, hO⟩
  refine ⟨measurable_angularPerm sigma, ?_⟩
  have hperm : Measurable (angularPerm (d := d) sigma) :=
    measurable_angularPerm sigma
  calc
    Measure.map (angularPerm (d := d) sigma) nu =
        Measure.map (angularPerm (d := d) sigma) (Measure.map E.O E.μ) := by
      rw [S.angular_law_eq]
    _ = Measure.map ((angularPerm (d := d) sigma) ∘ E.O) E.μ := by
      exact Measure.map_map hperm E.measurable_O
    _ = Measure.map (fun omega => E.O (τ omega)) E.μ := by
      exact Measure.map_congr hO.symm
    _ = Measure.map E.O (Measure.map τ E.μ) := by
      exact (Measure.map_map E.measurable_O τ.measurable).symm
    _ = Measure.map E.O E.μ := by
      rw [hτ.map_eq]
    _ = nu := S.angular_law_eq

/-- A sample-space angular action gives the measure-preserving angular law source. -/
noncomputable def toAngularMarginalPermutationMeasurePreservingSource
    (S : AngularMarginalPermutationActionSource E nu) :
    AngularMarginalPermutationMeasurePreservingSource E nu where
  probability := S.probability
  angular_law_eq := S.angular_law_eq
  measurePreserving_perm := by
    intro sigma
    exact S.measurePreserving_angularPerm sigma

end AngularMarginalPermutationActionSource

end EllipticalCore

end Prim.Elliptical
