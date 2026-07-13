import Prim.Elliptical.Core.Quantile

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} (E : EllipticalCore d)

/--
Coordinatewise sign-flip symmetry for the principal-coordinate random vector.

This is independent of the quantile radius.  For each coordinate there is a
measure-preserving measurable equivalence that flips exactly that coordinate
almost everywhere.
-/
structure CoordinateSignFlipFamily (E : EllipticalCore d) where
  exists_flip :
    ∀ i, ∃ τ : MeasurableEquiv E.Ω E.Ω,
      MeasurePreserving τ E.μ E.μ ∧
        ∀ᵐ ω ∂ E.μ, E.Y (τ ω) i = -E.Y ω i

namespace CoordinateSignFlipFamily

variable {E}

/-- Build the a.e. sign-flip family from exact coordinate sign flips. -/
def ofExact
    (hsymm :
      ∀ i, ∃ τ : MeasurableEquiv E.Ω E.Ω,
        MeasurePreserving τ E.μ E.μ ∧
          ∀ ω, E.Y (τ ω) i = -E.Y ω i) :
    CoordinateSignFlipFamily E where
  exists_flip := by
    intro i
    rcases hsymm i with ⟨τ, hτ, hflip⟩
    exact ⟨τ, hτ, Filter.Eventually.of_forall hflip⟩

end CoordinateSignFlipFamily

/--
Upper-side scalar-radius tail-mass source.

This is the remaining one-sided quantile obligation after coordinate sign-flip
symmetry has supplied lower/upper tail equality.
-/
structure PrincipalUpperTailMassSource (E : EllipticalCore d) where
  tailAlpha : Real
  radius : Real
  hradius : 0 ≤ radius
  upper_tail_mass :
    ∀ i, ENNReal.ofReal tailAlpha ≤
      E.μ {ω | E.halfWidth radius i ≤ E.Y ω i}

/--
Lower-side scalar-radius tail-mass source.

This is the lower-tail sibling of `PrincipalUpperTailMassSource`.
-/
structure PrincipalLowerTailMassSource (E : EllipticalCore d) where
  tailAlpha : Real
  radius : Real
  hradius : 0 ≤ radius
  lower_tail_mass :
    ∀ i, ENNReal.ofReal tailAlpha ≤
      E.μ {ω | E.Y ω i ≤ -E.halfWidth radius i}

end EllipticalCore

end Prim.Elliptical
