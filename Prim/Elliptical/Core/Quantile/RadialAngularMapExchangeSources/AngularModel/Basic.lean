import Prim.Elliptical.Core.Quantile.AngularActions.Basic

/-!
Basic external angular permutation models for the CDF handoff.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

/--
External angular model with a coordinate-permutation action.

This is the boundary expected from a concrete spherical-coordinate model: a
separate probability space carries the angular random vector, and coordinate
permutations are realized by measure-preserving transformations on that angular
space.
-/
structure AngularPermutationModelSource (d : Nat) where
  Ω : Type
  instMeasurableSpace : MeasurableSpace Ω
  μ : Measure Ω
  O : Ω -> Prim.Vec d
  measurable_O : Measurable O
  exists_action : forall sigma : Equiv.Perm (Fin d),
    exists τ : MeasurableEquiv Ω Ω,
      MeasurePreserving τ μ μ ∧
      (fun omega => O (τ omega)) =ᵐ[μ]
        (fun omega => angularPerm (d := d) sigma (O omega))

attribute [instance] AngularPermutationModelSource.instMeasurableSpace

namespace AngularPermutationModelSource

variable (S : AngularPermutationModelSource d)

/-- The angular law of an external angular model. -/
noncomputable def angularLaw : Measure (Prim.Vec d) :=
  Measure.map S.O S.μ

/-- A model-level permutation action preserves the induced angular law. -/
theorem measurePreserving_angularPerm
    (sigma : Equiv.Perm (Fin d)) :
    MeasurePreserving (angularPerm (d := d) sigma) S.angularLaw S.angularLaw := by
  rcases S.exists_action sigma with ⟨τ, hτ, hO⟩
  refine ⟨measurable_angularPerm sigma, ?_⟩
  have hperm : Measurable (angularPerm (d := d) sigma) :=
    measurable_angularPerm sigma
  calc
    Measure.map (angularPerm (d := d) sigma) S.angularLaw =
        Measure.map (angularPerm (d := d) sigma) (Measure.map S.O S.μ) := rfl
    _ = Measure.map ((angularPerm (d := d) sigma) ∘ S.O) S.μ := by
      exact Measure.map_map hperm S.measurable_O
    _ = Measure.map (fun omega => angularPerm (d := d) sigma (S.O omega)) S.μ := rfl
    _ = Measure.map (fun omega => S.O (τ omega)) S.μ := by
      exact Measure.map_congr hO.symm
    _ = Measure.map S.O (Measure.map τ S.μ) := by
      exact (Measure.map_map S.measurable_O τ.measurable).symm
    _ = Measure.map S.O S.μ := by
      rw [hτ.map_eq]
    _ = S.angularLaw := rfl

/--
Build the external angular model directly on `Prim.Vec d` from a
measure-preserving angular law.
-/
noncomputable def ofMeasurePreservingLaw
    (nu : Measure (Prim.Vec d))
    (hperm : forall sigma : Equiv.Perm (Fin d),
      MeasurePreserving (angularPerm (d := d) sigma) nu nu) :
    AngularPermutationModelSource d where
  Ω := Prim.Vec d
  instMeasurableSpace := inferInstance
  μ := nu
  O := id
  measurable_O := measurable_id
  exists_action := by
    intro sigma
    refine ⟨angularPermEquiv (d := d) sigma, hperm sigma, ?_⟩
    filter_upwards with o
    rfl

/--
Build the external angular model directly on `Prim.Vec d` from law invariance
under every coordinate permutation.
-/
noncomputable def ofInvariantLaw
    (nu : Measure (Prim.Vec d))
    (hperm : forall sigma : Equiv.Perm (Fin d),
      Measure.map (angularPerm (d := d) sigma) nu = nu) :
    AngularPermutationModelSource d :=
  ofMeasurePreservingLaw (d := d) nu
    (fun sigma => ⟨measurable_angularPerm sigma, hperm sigma⟩)

end AngularPermutationModelSource

end EllipticalCore

end Prim.Elliptical
