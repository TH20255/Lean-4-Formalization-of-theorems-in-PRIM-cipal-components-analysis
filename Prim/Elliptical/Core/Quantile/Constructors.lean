import Prim.Elliptical.Core.Quantile

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

namespace PrincipalCentralQuantileSource

variable {d : Nat} {E : EllipticalCore d}

/--
A measure-preserving coordinate sign flip identifies the lower and upper tail
events at any principal half-width.

The sign-flip identity is allowed to hold almost everywhere, matching the
usual stochastic-representation boundary.
-/
theorem lowerTail_measure_eq_upperTail_measure_of_measurePreserving_coordSignFlip_ae
    (radius : Real) (i : Prim.Idx d)
    (τ : MeasurableEquiv E.Ω E.Ω) (hτ : MeasurePreserving τ E.μ E.μ)
    (hflip : ∀ᵐ ω ∂ E.μ, E.Y (τ ω) i = -E.Y ω i) :
    E.μ {ω | E.Y ω i ≤ -E.halfWidth radius i} =
      E.μ {ω | E.halfWidth radius i ≤ E.Y ω i} := by
  let lower : Set E.Ω := {ω | E.Y ω i ≤ -E.halfWidth radius i}
  let upper : Set E.Ω := {ω | E.halfWidth radius i ≤ E.Y ω i}
  have hYcoord : Measurable fun ω => E.Y ω i := E.measurable_Y.eval
  have hlower_meas : MeasurableSet lower := by
    dsimp [lower]
    exact measurableSet_le hYcoord measurable_const
  have hpre_ae : (τ ⁻¹' lower) =ᵐ[E.μ] upper := by
    filter_upwards [hflip] with ω hω
    apply propext
    change (E.Y (τ ω) i ≤ -E.halfWidth radius i) ↔
      (E.halfWidth radius i ≤ E.Y ω i)
    rw [hω]
    exact neg_le_neg_iff
  have hpre_measure : E.μ (τ ⁻¹' lower) = E.μ lower :=
    hτ.measure_preimage hlower_meas.nullMeasurableSet
  have hupper_measure : E.μ (τ ⁻¹' lower) = E.μ upper := hpre_ae.measure_eq
  exact hpre_measure.symm.trans hupper_measure

/--
Exact coordinate sign flips are a special case of the a.e. sign-flip tail
measure equality.
-/
theorem lowerTail_measure_eq_upperTail_measure_of_measurePreserving_coordSignFlip
    (radius : Real) (i : Prim.Idx d)
    (τ : MeasurableEquiv E.Ω E.Ω) (hτ : MeasurePreserving τ E.μ E.μ)
    (hflip : ∀ ω, E.Y (τ ω) i = -E.Y ω i) :
    E.μ {ω | E.Y ω i ≤ -E.halfWidth radius i} =
      E.μ {ω | E.halfWidth radius i ≤ E.Y ω i} :=
  lowerTail_measure_eq_upperTail_measure_of_measurePreserving_coordSignFlip_ae
    radius i τ hτ (Filter.Eventually.of_forall hflip)

/-- Family version of the a.e. coordinate sign-flip tail equality. -/
theorem tailMeasureEq_of_measurePreserving_coordSignFlip_ae
    (radius : Real)
    (hsymm :
      ∀ i, ∃ τ : MeasurableEquiv E.Ω E.Ω,
        MeasurePreserving τ E.μ E.μ ∧
          ∀ᵐ ω ∂ E.μ, E.Y (τ ω) i = -E.Y ω i) :
    ∀ i,
      E.μ {ω | E.Y ω i ≤ -E.halfWidth radius i} =
        E.μ {ω | E.halfWidth radius i ≤ E.Y ω i} := by
  intro i
  rcases hsymm i with ⟨τ, hτ, hflip⟩
  exact lowerTail_measure_eq_upperTail_measure_of_measurePreserving_coordSignFlip_ae
    radius i τ hτ hflip

/-- Family version of the exact coordinate sign-flip tail equality. -/
theorem tailMeasureEq_of_measurePreserving_coordSignFlip
    (radius : Real)
    (hsymm :
      ∀ i, ∃ τ : MeasurableEquiv E.Ω E.Ω,
        MeasurePreserving τ E.μ E.μ ∧
          ∀ ω, E.Y (τ ω) i = -E.Y ω i) :
    ∀ i,
      E.μ {ω | E.Y ω i ≤ -E.halfWidth radius i} =
        E.μ {ω | E.halfWidth radius i ≤ E.Y ω i} := by
  exact tailMeasureEq_of_measurePreserving_coordSignFlip_ae radius
    (fun i => by
      rcases hsymm i with ⟨τ, hτ, hflip⟩
      exact ⟨τ, hτ, Filter.Eventually.of_forall hflip⟩)

/--
Build a scalar-radius quantile source from upper-tail mass bounds and equality
of the lower and upper coordinate tail masses.

This is the next smaller source shape below `PrincipalCentralQuantileSource`:
a future symmetry argument only has to identify the two tail masses, while the
actual quantile lower bound is required on one side.
-/
noncomputable def ofUpperTailMassAndTailMeasureEq
    (tailAlpha radius : Real) (hradius : 0 ≤ radius)
    (hupper :
      ∀ i, ENNReal.ofReal tailAlpha ≤
        E.μ {ω | E.halfWidth radius i ≤ E.Y ω i})
    (htail_eq :
      ∀ i,
        E.μ {ω | E.Y ω i ≤ -E.halfWidth radius i} =
          E.μ {ω | E.halfWidth radius i ≤ E.Y ω i}) :
    PrincipalCentralQuantileSource E where
  tailAlpha := tailAlpha
  radius := radius
  hradius := hradius
  lower_tail_mass := by
    intro i
    rw [htail_eq i]
    exact hupper i
  upper_tail_mass := hupper

/--
Build a scalar-radius quantile source from lower-tail mass bounds and equality
of the lower and upper coordinate tail masses.
-/
noncomputable def ofLowerTailMassAndTailMeasureEq
    (tailAlpha radius : Real) (hradius : 0 ≤ radius)
    (hlower :
      ∀ i, ENNReal.ofReal tailAlpha ≤
        E.μ {ω | E.Y ω i ≤ -E.halfWidth radius i})
    (htail_eq :
      ∀ i,
        E.μ {ω | E.Y ω i ≤ -E.halfWidth radius i} =
          E.μ {ω | E.halfWidth radius i ≤ E.Y ω i}) :
    PrincipalCentralQuantileSource E where
  tailAlpha := tailAlpha
  radius := radius
  hradius := hradius
  lower_tail_mass := hlower
  upper_tail_mass := by
    intro i
    rw [← htail_eq i]
    exact hlower i

/--
Build a scalar-radius quantile source from upper-tail mass bounds and an a.e.
measure-preserving coordinate sign flip for each coordinate.
-/
noncomputable def ofUpperTailMassAndMeasurePreservingCoordSignFlipAE
    (tailAlpha radius : Real) (hradius : 0 ≤ radius)
    (hupper :
      ∀ i, ENNReal.ofReal tailAlpha ≤
        E.μ {ω | E.halfWidth radius i ≤ E.Y ω i})
    (hsymm :
      ∀ i, ∃ τ : MeasurableEquiv E.Ω E.Ω,
        MeasurePreserving τ E.μ E.μ ∧
          ∀ᵐ ω ∂ E.μ, E.Y (τ ω) i = -E.Y ω i) :
    PrincipalCentralQuantileSource E :=
  ofUpperTailMassAndTailMeasureEq tailAlpha radius hradius hupper
    (tailMeasureEq_of_measurePreserving_coordSignFlip_ae radius hsymm)

/--
Build a scalar-radius quantile source from lower-tail mass bounds and an a.e.
measure-preserving coordinate sign flip for each coordinate.
-/
noncomputable def ofLowerTailMassAndMeasurePreservingCoordSignFlipAE
    (tailAlpha radius : Real) (hradius : 0 ≤ radius)
    (hlower :
      ∀ i, ENNReal.ofReal tailAlpha ≤
        E.μ {ω | E.Y ω i ≤ -E.halfWidth radius i})
    (hsymm :
      ∀ i, ∃ τ : MeasurableEquiv E.Ω E.Ω,
        MeasurePreserving τ E.μ E.μ ∧
          ∀ᵐ ω ∂ E.μ, E.Y (τ ω) i = -E.Y ω i) :
    PrincipalCentralQuantileSource E :=
  ofLowerTailMassAndTailMeasureEq tailAlpha radius hradius hlower
    (tailMeasureEq_of_measurePreserving_coordSignFlip_ae radius hsymm)

/--
Exact coordinate sign flips give the upper-tail constructor as a special case
of the a.e. sign-flip constructor.
-/
noncomputable def ofUpperTailMassAndMeasurePreservingCoordSignFlip
    (tailAlpha radius : Real) (hradius : 0 ≤ radius)
    (hupper :
      ∀ i, ENNReal.ofReal tailAlpha ≤
        E.μ {ω | E.halfWidth radius i ≤ E.Y ω i})
    (hsymm :
      ∀ i, ∃ τ : MeasurableEquiv E.Ω E.Ω,
        MeasurePreserving τ E.μ E.μ ∧
          ∀ ω, E.Y (τ ω) i = -E.Y ω i) :
    PrincipalCentralQuantileSource E :=
  ofUpperTailMassAndMeasurePreservingCoordSignFlipAE
    tailAlpha radius hradius hupper
    (fun i => by
      rcases hsymm i with ⟨τ, hτ, hflip⟩
      exact ⟨τ, hτ, Filter.Eventually.of_forall hflip⟩)

/--
Exact coordinate sign flips give the lower-tail constructor as a special case
of the a.e. sign-flip constructor.
-/
noncomputable def ofLowerTailMassAndMeasurePreservingCoordSignFlip
    (tailAlpha radius : Real) (hradius : 0 ≤ radius)
    (hlower :
      ∀ i, ENNReal.ofReal tailAlpha ≤
        E.μ {ω | E.Y ω i ≤ -E.halfWidth radius i})
    (hsymm :
      ∀ i, ∃ τ : MeasurableEquiv E.Ω E.Ω,
        MeasurePreserving τ E.μ E.μ ∧
          ∀ ω, E.Y (τ ω) i = -E.Y ω i) :
    PrincipalCentralQuantileSource E :=
  ofLowerTailMassAndMeasurePreservingCoordSignFlipAE
    tailAlpha radius hradius hlower
    (fun i => by
      rcases hsymm i with ⟨τ, hτ, hflip⟩
      exact ⟨τ, hτ, Filter.Eventually.of_forall hflip⟩)

@[simp] theorem ofUpperTailMassAndTailMeasureEq_radius
    (tailAlpha radius : Real) (hradius : 0 ≤ radius)
    (hupper :
      ∀ i, ENNReal.ofReal tailAlpha ≤
        E.μ {ω | E.halfWidth radius i ≤ E.Y ω i})
    (htail_eq :
      ∀ i,
        E.μ {ω | E.Y ω i ≤ -E.halfWidth radius i} =
          E.μ {ω | E.halfWidth radius i ≤ E.Y ω i}) :
    (ofUpperTailMassAndTailMeasureEq tailAlpha radius hradius hupper htail_eq).radius =
      radius := rfl

@[simp] theorem ofLowerTailMassAndTailMeasureEq_radius
    (tailAlpha radius : Real) (hradius : 0 ≤ radius)
    (hlower :
      ∀ i, ENNReal.ofReal tailAlpha ≤
        E.μ {ω | E.Y ω i ≤ -E.halfWidth radius i})
    (htail_eq :
      ∀ i,
        E.μ {ω | E.Y ω i ≤ -E.halfWidth radius i} =
          E.μ {ω | E.halfWidth radius i ≤ E.Y ω i}) :
    (ofLowerTailMassAndTailMeasureEq tailAlpha radius hradius hlower htail_eq).radius =
      radius := rfl

end PrincipalCentralQuantileSource

end EllipticalCore

end Prim.Elliptical
