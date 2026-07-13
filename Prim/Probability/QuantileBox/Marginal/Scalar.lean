import Prim.Probability.QuantileBox.Marginal

namespace Prim.Probability

open MeasureTheory

/--
One-dimensional upper-tail cutoff source for a real-valued random variable.

This is the scalar target for a future marginal quantile/tail theorem: produce
a cutoff whose upper tail has at least the requested mass.
-/
structure ScalarUpperTailCutoffSource {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : Ω → Real) where
  alpha : Real
  cutoff : Real
  upper_tail_mass : ENNReal.ofReal alpha ≤ μ {ω | cutoff ≤ Z ω}

/--
One-dimensional lower-tail cutoff source for a real-valued random variable.

This is the lower-tail sibling of `ScalarUpperTailCutoffSource`.
-/
structure ScalarLowerTailCutoffSource {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : Ω → Real) where
  alpha : Real
  cutoff : Real
  lower_tail_mass : ENNReal.ofReal alpha ≤ μ {ω | Z ω ≤ cutoff}

namespace ScalarUpperTailCutoffSource

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → Real}
  (S : ScalarUpperTailCutoffSource μ Z)

/-- The packaged upper-tail mass condition. -/
theorem upper_tail_mass_at_least :
    ENNReal.ofReal S.alpha ≤ μ {ω | S.cutoff ≤ Z ω} :=
  S.upper_tail_mass

end ScalarUpperTailCutoffSource

namespace ScalarLowerTailCutoffSource

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → Real}
  (S : ScalarLowerTailCutoffSource μ Z)

/-- The packaged lower-tail mass condition. -/
theorem lower_tail_mass_at_least :
    ENNReal.ofReal S.alpha ≤ μ {ω | Z ω ≤ S.cutoff} :=
  S.lower_tail_mass

end ScalarLowerTailCutoffSource

/--
Coordinate family of scalar upper-tail cutoff sources with a common tail mass
level.
-/
structure CoordinateUpperTailCutoffSource {Ω : Type*} [MeasurableSpace Ω]
    (d : Nat) (μ : Measure Ω) (X : Ω → Prim.Vec d) where
  alpha : Real
  source : ∀ i, ScalarUpperTailCutoffSource μ (fun ω => X ω i)
  same_alpha : ∀ i, (source i).alpha = alpha

/--
Coordinate family of scalar lower-tail cutoff sources with a common tail mass
level.
-/
structure CoordinateLowerTailCutoffSource {Ω : Type*} [MeasurableSpace Ω]
    (d : Nat) (μ : Measure Ω) (X : Ω → Prim.Vec d) where
  alpha : Real
  source : ∀ i, ScalarLowerTailCutoffSource μ (fun ω => X ω i)
  same_alpha : ∀ i, (source i).alpha = alpha

namespace CoordinateUpperTailCutoffSource

variable {Ω : Type*} [MeasurableSpace Ω] {d : Nat} {μ : Measure Ω}
  {X : Ω → Prim.Vec d} (S : CoordinateUpperTailCutoffSource d μ X)

/-- Coordinate upper cutoffs extracted from the scalar sources. -/
def upper : Fin d → Real :=
  fun i => (S.source i).cutoff

/-- Build the coordinate family from raw coordinate upper-tail bounds. -/
def ofTailMass (alpha : Real) (upper : Fin d → Real)
    (hupper : ∀ i, ENNReal.ofReal alpha ≤ μ {ω | upper i ≤ X ω i}) :
    CoordinateUpperTailCutoffSource d μ X where
  alpha := alpha
  source := fun i =>
    { alpha := alpha
      cutoff := upper i
      upper_tail_mass := hupper i }
  same_alpha := fun _i => rfl

/--
Forget the scalar-source packaging to the probability-level marginal
upper-tail source.
-/
def toMarginalUpperTailMassSource :
    MarginalUpperTailMassSource d μ X where
  alpha := S.alpha
  upper := S.upper
  upper_tail_mass := by
    intro i
    simpa [CoordinateUpperTailCutoffSource.upper, S.same_alpha i] using
      (S.source i).upper_tail_mass

@[simp] theorem toMarginalUpperTailMassSource_alpha :
    S.toMarginalUpperTailMassSource.alpha = S.alpha := rfl

@[simp] theorem toMarginalUpperTailMassSource_upper (i : Fin d) :
    S.toMarginalUpperTailMassSource.upper i = (S.source i).cutoff := rfl

end CoordinateUpperTailCutoffSource

namespace CoordinateLowerTailCutoffSource

variable {Ω : Type*} [MeasurableSpace Ω] {d : Nat} {μ : Measure Ω}
  {X : Ω → Prim.Vec d} (S : CoordinateLowerTailCutoffSource d μ X)

/-- Coordinate lower cutoffs extracted from the scalar sources. -/
def lower : Fin d → Real :=
  fun i => (S.source i).cutoff

/-- Build the coordinate family from raw coordinate lower-tail bounds. -/
def ofTailMass (alpha : Real) (lower : Fin d → Real)
    (hlower : ∀ i, ENNReal.ofReal alpha ≤ μ {ω | X ω i ≤ lower i}) :
    CoordinateLowerTailCutoffSource d μ X where
  alpha := alpha
  source := fun i =>
    { alpha := alpha
      cutoff := lower i
      lower_tail_mass := hlower i }
  same_alpha := fun _i => rfl

/--
Forget the scalar-source packaging to the probability-level marginal
lower-tail source.
-/
def toMarginalLowerTailMassSource :
    MarginalLowerTailMassSource d μ X where
  alpha := S.alpha
  lower := S.lower
  lower_tail_mass := by
    intro i
    simpa [CoordinateLowerTailCutoffSource.lower, S.same_alpha i] using
      (S.source i).lower_tail_mass

@[simp] theorem toMarginalLowerTailMassSource_alpha :
    S.toMarginalLowerTailMassSource.alpha = S.alpha := rfl

@[simp] theorem toMarginalLowerTailMassSource_lower (i : Fin d) :
    S.toMarginalLowerTailMassSource.lower i = (S.source i).cutoff := rfl

end CoordinateLowerTailCutoffSource

end Prim.Probability
