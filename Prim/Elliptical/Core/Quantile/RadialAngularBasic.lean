import Prim.Elliptical.Core.Quantile.AngularActions.Basic
import Prim.Elliptical.Core.Quantile.RadialAngularCoordinateLaw

/-!
Radial-angular quantile basics.

This owner layer contains the joint `(R, O)` law, angular actions on that
joint law, and the lowest law-level sign-flip sources used by the CDF
constructors.  It is intentionally below the broader `CDFConstructors`
compatibility leaf.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

/-- Joint law of the radial factor and angular vector `(R, O)`. -/
noncomputable def radialAngularPairLaw (E : EllipticalCore d) :
    Measure (Real × Prim.Vec d) :=
  Measure.map (fun omega => (E.R omega, E.O omega)) E.μ

/-- Coordinate permutation acting on the angular component of `(R, O)`. -/
def radialAngularPairPerm {d : Nat} (sigma : Equiv.Perm (Fin d)) :
    Real × Prim.Vec d → Real × Prim.Vec d :=
  Prod.map id (angularPerm sigma)

/-- Sign flip acting on the angular component of `(R, O)`. -/
def radialAngularPairSignFlip {d : Nat} (i : Fin d) :
    Real × Prim.Vec d → Real × Prim.Vec d :=
  Prod.map id (angularSignFlip i)

/-- Measurability of the radial-angular pair map. -/
theorem measurable_radialAngularPair (E : EllipticalCore d) :
    Measurable (fun omega => (E.R omega, E.O omega)) :=
  E.measurable_R.prodMk E.measurable_O

/-- Measurability of angular coordinate permutation on radial-angular pairs. -/
theorem measurable_radialAngularPairPerm
    (sigma : Equiv.Perm (Fin d)) :
    Measurable (radialAngularPairPerm (d := d) sigma) := by
  exact measurable_id.prodMap (measurable_angularPerm sigma)

/-- Measurability of angular sign flip on radial-angular pairs. -/
theorem measurable_radialAngularPairSignFlip
    (i : Fin d) :
    Measurable (radialAngularPairSignFlip (d := d) i) := by
  exact measurable_id.prodMap (measurable_angularSignFlip i)

/--
The stochastic core's independence field identifies the joint `(R, O)` law
with the product of the radial and angular marginal laws.
-/
theorem radialAngularPairLaw_eq_prod
    [IsProbabilityMeasure E.μ] :
    radialAngularPairLaw E =
      (Measure.map E.R E.μ).prod (Measure.map E.O E.μ) := by
  dsimp [radialAngularPairLaw]
  exact
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      E.measurable_R.aemeasurable E.measurable_O.aemeasurable).1 E.indep_R_O

/--
The law of `R * O_i` is the pushforward of the joint radial-angular pair law by
the coordinate product map.
-/
theorem radialAngularCoordinateLaw_eq_map_pairLaw
    (E : EllipticalCore d) (i : Fin d) :
    radialAngularCoordinateLaw E i =
      Measure.map (fun p : Real × Prim.Vec d => p.1 * p.2 i)
        (radialAngularPairLaw E) := by
  have hcoord : Measurable (fun p : Real × Prim.Vec d => p.1 * p.2 i) :=
    measurable_fst.mul
      (Measurable.eval (a := i)
        (g := fun p : Real × Prim.Vec d => p.2) measurable_snd)
  calc
    radialAngularCoordinateLaw E i =
        Measure.map
          ((fun p : Real × Prim.Vec d => p.1 * p.2 i) ∘
            fun omega => (E.R omega, E.O omega)) E.μ := rfl
    _ = Measure.map (fun p : Real × Prim.Vec d => p.1 * p.2 i)
        (radialAngularPairLaw E) := by
      dsimp [radialAngularPairLaw]
      exact (Measure.map_map hcoord (E.measurable_radialAngularPair)).symm

/-- Probability-measure instance for the law of a radial-angular coordinate. -/
theorem radialAngularCoordinateLaw_probability
    [IsProbabilityMeasure E.μ] (i : Fin d) :
    IsProbabilityMeasure (radialAngularCoordinateLaw E i) := by
  dsimp [radialAngularCoordinateLaw]
  exact Measure.isProbabilityMeasure_map
    (E.measurable_R.mul (E.measurable_O_coord i)).aemeasurable

/--
Invariance of the joint `(R, O)` law under an angular sign flip makes the
selected scalar coordinate law invariant under `x ↦ -x`.
-/
theorem radialAngularCoordinateLaw_negInvariant_of_pairLaw_signFlip
    (ref : Fin d)
    (hflip :
      Measure.map (radialAngularPairSignFlip (d := d) ref)
        (radialAngularPairLaw E) = radialAngularPairLaw E) :
    Measure.map Neg.neg (radialAngularCoordinateLaw E ref) =
      radialAngularCoordinateLaw E ref := by
  let coord : Real × Prim.Vec d → Real := fun p => p.1 * p.2 ref
  have hcoord : Measurable coord := by
    dsimp [coord]
    exact measurable_fst.mul
      (Measurable.eval (a := ref)
        (g := fun p : Real × Prim.Vec d => p.2) measurable_snd)
  have hpairflip : Measurable (radialAngularPairSignFlip (d := d) ref) :=
    measurable_radialAngularPairSignFlip ref
  calc
    Measure.map Neg.neg (radialAngularCoordinateLaw E ref) =
        Measure.map Neg.neg (Measure.map coord (radialAngularPairLaw E)) := by
      rw [radialAngularCoordinateLaw_eq_map_pairLaw E ref]
    _ = Measure.map (fun p : Real × Prim.Vec d => -(coord p))
        (radialAngularPairLaw E) := by
      exact Measure.map_map measurable_neg hcoord
    _ = Measure.map (coord ∘ radialAngularPairSignFlip (d := d) ref)
        (radialAngularPairLaw E) := by
      congr 1
      funext p
      dsimp [coord, radialAngularPairSignFlip, angularSignFlip]
      simp
    _ = Measure.map coord
        (Measure.map (radialAngularPairSignFlip (d := d) ref)
          (radialAngularPairLaw E)) := by
      exact (Measure.map_map hcoord hpairflip).symm
    _ = Measure.map coord (radialAngularPairLaw E) := by
      rw [hflip]
    _ = radialAngularCoordinateLaw E ref := by
      exact (radialAngularCoordinateLaw_eq_map_pairLaw E ref).symm

/--
Distribution-level sign-flip source for one source-facing radial-angular
coordinate `R * O_i`.

This is lower than a sample-space sign flip: it only asserts invariance of the
joint `(R, O)` law under the corresponding angular coordinate sign flip.
-/
structure RadialAngularCoordinateSignFlipLawSource
    (E : EllipticalCore d) (ref : Fin d) where
  probability : IsProbabilityMeasure E.μ
  law_invariant :
    Measure.map (radialAngularPairSignFlip (d := d) ref)
      (radialAngularPairLaw E) = radialAngularPairLaw E

namespace RadialAngularCoordinateSignFlipLawSource

variable {ref : Fin d}

/-- A law-level radial-angular sign flip makes the scalar coordinate law symmetric. -/
theorem radialAngularCoordinateLaw_negInvariant
    (S : RadialAngularCoordinateSignFlipLawSource E ref) :
    Measure.map Neg.neg (radialAngularCoordinateLaw E ref) =
      radialAngularCoordinateLaw E ref :=
  radialAngularCoordinateLaw_negInvariant_of_pairLaw_signFlip
    (E := E) ref S.law_invariant

end RadialAngularCoordinateSignFlipLawSource

/--
Coordinatewise distribution-level sign-flip source for the joint `(R, O)` law.
-/
structure RadialAngularSignFlipLawSource
    (E : EllipticalCore d) where
  probability : IsProbabilityMeasure E.μ
  law_invariant : forall i : Fin d,
    Measure.map (radialAngularPairSignFlip (d := d) i)
      (radialAngularPairLaw E) = radialAngularPairLaw E

namespace RadialAngularSignFlipLawSource

/-- Select the one-coordinate law-level sign-flip source. -/
def toSource
    (S : RadialAngularSignFlipLawSource E) (ref : Fin d) :
    RadialAngularCoordinateSignFlipLawSource E ref where
  probability := S.probability
  law_invariant := S.law_invariant ref

/-- A coordinatewise law-level sign-flip source makes each scalar law symmetric. -/
theorem radialAngularCoordinateLaw_negInvariant
    (S : RadialAngularSignFlipLawSource E) (ref : Fin d) :
    Measure.map Neg.neg (radialAngularCoordinateLaw E ref) =
      radialAngularCoordinateLaw E ref :=
  (S.toSource ref).radialAngularCoordinateLaw_negInvariant

end RadialAngularSignFlipLawSource

end EllipticalCore

end Prim.Elliptical
