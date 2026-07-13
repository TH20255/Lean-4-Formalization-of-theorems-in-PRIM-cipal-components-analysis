import Prim.Probability.QuantileBox.Event

namespace Prim.Probability

open MeasureTheory

/--
One-sided upper marginal tail-mass data for a coordinate random vector.

This is the probability-level target below the principal quantile source: a
future marginal quantile theorem can prove this object for arbitrary coordinate
cutoffs before a geometry layer identifies those cutoffs with principal
half-widths.
-/
structure MarginalUpperTailMassSource {Ω : Type*} [MeasurableSpace Ω] (d : Nat)
    (μ : Measure Ω) (X : Ω → Prim.Vec d) where
  alpha : Real
  upper : Fin d → Real
  upper_tail_mass :
    ∀ i, ENNReal.ofReal alpha ≤ μ {ω | upper i ≤ X ω i}

/--
One-sided lower marginal tail-mass data for a coordinate random vector.

This is the lower-tail sibling of `MarginalUpperTailMassSource`.
-/
structure MarginalLowerTailMassSource {Ω : Type*} [MeasurableSpace Ω] (d : Nat)
    (μ : Measure Ω) (X : Ω → Prim.Vec d) where
  alpha : Real
  lower : Fin d → Real
  lower_tail_mass :
    ∀ i, ENNReal.ofReal alpha ≤ μ {ω | X ω i ≤ lower i}

namespace MarginalUpperTailMassSource

variable {Ω : Type*} [MeasurableSpace Ω] {d : Nat} {μ : Measure Ω}
  {X : Ω → Prim.Vec d} (S : MarginalUpperTailMassSource d μ X)

/-- The packaged upper-tail mass condition for one coordinate. -/
theorem upper_tail_mass_at_least (i : Fin d) :
    ENNReal.ofReal S.alpha ≤ μ {ω | S.upper i ≤ X ω i} :=
  S.upper_tail_mass i

end MarginalUpperTailMassSource

namespace MarginalLowerTailMassSource

variable {Ω : Type*} [MeasurableSpace Ω] {d : Nat} {μ : Measure Ω}
  {X : Ω → Prim.Vec d} (S : MarginalLowerTailMassSource d μ X)

/-- The packaged lower-tail mass condition for one coordinate. -/
theorem lower_tail_mass_at_least (i : Fin d) :
    ENNReal.ofReal S.alpha ≤ μ {ω | X ω i ≤ S.lower i} :=
  S.lower_tail_mass i

end MarginalLowerTailMassSource

end Prim.Probability
