import Prim.Elliptical.Core.CenteredFormula.Diag.RawSecond

/-!
Fixed-cardinality conditional radial/angular source in PCA coordinates.

The profile below is deliberately independent of `KDimensionalDiagonalProfile`:
it contains only the stochastic core, the principal-box radius, and the two
candidate conditional second-moment coefficients. Consequently this source can
be used to derive the fixed-cardinality trace formula without assuming a
stronger all-cardinalities diagonal formula first.
-/

namespace Prim.Elliptical

open MeasureTheory

noncomputable section

/-- Primitive data for a fixed-cardinality PCA conditional moment calculation. -/
structure StochasticPCACoordinateMomentProfile (d : Nat) where
  core : EllipticalCore d
  q : Real
  q_nonneg : 0 <= q
  a : Real
  b : Real

namespace EllipticalCore

variable {d : Nat}

/--
Explicit scope witness for the reduced PCA conditional-moment constructor.

Strict positivity is stronger than the nonnegative spectrum stored in a
`PrincipalProfile`: it is exactly what permits cancelling every principal
scale from a selected box inequality.
-/
structure StrictlyPositiveSpectrumSource (E : EllipticalCore d) : Prop where
  eigenvalue_pos : ∀ i, 0 < E.profile.eigenvalue i

/-- Coordinates with a strictly positive principal eigenvalue. -/
def positiveEigenvalueCoordinates (E : EllipticalCore d) : Finset (Prim.Idx d) :=
  Finset.univ.filter fun i => 0 < E.profile.eigenvalue i

@[simp] theorem mem_positiveEigenvalueCoordinates
    (E : EllipticalCore d) (i : Prim.Idx d) :
    i ∈ E.positiveEigenvalueCoordinates ↔ 0 < E.profile.eigenvalue i := by
  simp [positiveEigenvalueCoordinates]

/-- The principal-coordinate box event used by the fixed-cardinality bridge. -/
def pcaPrincipalBoxEvent (E : EllipticalCore d)
    (q : Real) (q_nonneg : 0 <= q)
    (I : Finset (Prim.Idx d)) : Set E.Ω :=
  (E.principalBoxData q q_nonneg).event E.Y I

/-- The radial/angular coordinate-square integrand. -/
def radialAngularSq (E : EllipticalCore d)
    (j : Prim.Idx d) (omega : E.Ω) : Real :=
  (E.R omega) ^ (2 : Nat) * (E.O omega j) ^ (2 : Nat)

/-- A coordinate-square moment conditioned on a principal-coordinate box. -/
noncomputable def pcaConditionalRadialAngularSqMoment
    (E : EllipticalCore d) (q : Real) (q_nonneg : 0 <= q)
    (I : Finset (Prim.Idx d)) (j : Prim.Idx d) : Real :=
  ∫ omega, E.radialAngularSq j omega ∂
    Prim.Probability.condOn E.μ (E.pcaPrincipalBoxEvent q q_nonneg I)

end EllipticalCore

namespace StochasticPCACoordinateMomentProfile

variable {d : Nat}

/-- The principal-box event owned by the primitive PCA moment profile. -/
def principalBoxEvent (P : StochasticPCACoordinateMomentProfile d)
    (I : Finset (Prim.Idx d)) : Set P.core.Ω :=
  P.core.pcaPrincipalBoxEvent P.q P.q_nonneg I

/-- The radial/angular coordinate-square integrand owned by the profile. -/
def radialAngularSq (P : StochasticPCACoordinateMomentProfile d)
    (j : Prim.Idx d) (omega : P.core.Ω) : Real :=
  P.core.radialAngularSq j omega

/-- A radial/angular coordinate-square moment conditioned on a principal box. -/
noncomputable def conditionalRadialAngularSqMoment
    (P : StochasticPCACoordinateMomentProfile d)
    (I : Finset (Prim.Idx d)) (j : Prim.Idx d) : Real :=
  P.core.pcaConditionalRadialAngularSqMoment P.q P.q_nonneg I j

/--
Choose the coefficients from one selected and one unselected representative
moment.  Symmetry constructors can then propagate these values to every
coordinate of the same membership type.
-/
noncomputable def ofRepresentativeMoments
    (E : EllipticalCore d) (q : Real) (q_nonneg : 0 <= q)
    (I : Finset (Prim.Idx d)) (selected unselected : Prim.Idx d) :
    StochasticPCACoordinateMomentProfile d where
  core := E
  q := q
  q_nonneg := q_nonneg
  a := E.pcaConditionalRadialAngularSqMoment q q_nonneg I unselected
  b := E.pcaConditionalRadialAngularSqMoment q q_nonneg I selected

@[simp] theorem ofRepresentativeMoments_core
    (E : EllipticalCore d) (q : Real) (q_nonneg : 0 <= q)
    (I : Finset (Prim.Idx d)) (selected unselected : Prim.Idx d) :
    (ofRepresentativeMoments E q q_nonneg I selected unselected).core = E := rfl

@[simp] theorem ofRepresentativeMoments_q
    (E : EllipticalCore d) (q : Real) (q_nonneg : 0 <= q)
    (I : Finset (Prim.Idx d)) (selected unselected : Prim.Idx d) :
    (ofRepresentativeMoments E q q_nonneg I selected unselected).q = q := rfl

@[simp] theorem ofRepresentativeMoments_a
    (E : EllipticalCore d) (q : Real) (q_nonneg : 0 <= q)
    (I : Finset (Prim.Idx d)) (selected unselected : Prim.Idx d) :
    (ofRepresentativeMoments E q q_nonneg I selected unselected).a =
      E.pcaConditionalRadialAngularSqMoment q q_nonneg I unselected := rfl

@[simp] theorem ofRepresentativeMoments_b
    (E : EllipticalCore d) (q : Real) (q_nonneg : 0 <= q)
    (I : Finset (Prim.Idx d)) (selected unselected : Prim.Idx d) :
    (ofRepresentativeMoments E q q_nonneg I selected unselected).b =
      E.pcaConditionalRadialAngularSqMoment q q_nonneg I selected := rfl

end StochasticPCACoordinateMomentProfile

/--
Radial/angular conditional second-moment source for selecting `k` principal coordinates.

Every field is restricted to principal-box events and coordinate sets of one
cardinality. The selected and unselected moment laws are kept separate because
their probabilistic proofs use different membership branches.
-/
structure EllipticalPCACoordinateConditionalSecondMomentSource {d : Nat}
    (P : StochasticPCACoordinateMomentProfile d) (k : Nat) where
  coeff_nonpos : P.b - P.a <= 0
  mean_zero :
    forall I, I.card = k -> forall j,
      Prim.Probability.meanVec d
        (Prim.Probability.condOn P.core.μ
          ((P.core.principalBoxData P.q P.q_nonneg).event P.core.Y I))
        P.core.Y j = 0
  weightedSecondMoment_not_mem :
    forall I, I.card = k -> forall {j : Prim.Idx d}, j ∉ I ->
      P.core.profile.eigenvalue j *
          (∫ omega,
            (P.core.R omega) ^ (2 : Nat) *
              (P.core.O omega j) ^ (2 : Nat) ∂
            Prim.Probability.condOn P.core.μ
              ((P.core.principalBoxData P.q P.q_nonneg).event P.core.Y I)) =
        P.a * P.core.profile.eigenvalue j
  weightedSecondMoment_mem :
    forall I, I.card = k -> forall {j : Prim.Idx d}, j ∈ I ->
      P.core.profile.eigenvalue j *
          (∫ omega,
            (P.core.R omega) ^ (2 : Nat) *
              (P.core.O omega j) ^ (2 : Nat) ∂
            Prim.Probability.condOn P.core.μ
              ((P.core.principalBoxData P.q P.q_nonneg).event P.core.Y I)) =
        P.b * P.core.profile.eigenvalue j

namespace EllipticalPCACoordinateConditionalSecondMomentSource

variable {d : Nat} {P : StochasticPCACoordinateMomentProfile d} {k : Nat}

/-- Combine the selected and unselected branches into the coordinate formula. -/
theorem weightedSecondMoment_formula
    (S : EllipticalPCACoordinateConditionalSecondMomentSource P k)
    (I : Finset (Prim.Idx d)) (hI : I.card = k) (j : Prim.Idx d) :
    P.core.profile.eigenvalue j *
        (∫ omega,
          (P.core.R omega) ^ (2 : Nat) *
            (P.core.O omega j) ^ (2 : Nat) ∂
          Prim.Probability.condOn P.core.μ
            ((P.core.principalBoxData P.q P.q_nonneg).event P.core.Y I)) =
      (if j ∈ I then P.b else P.a) * P.core.profile.eigenvalue j := by
  by_cases hj : j ∈ I
  · simpa [hj] using S.weightedSecondMoment_mem I hI hj
  · simpa [hj] using S.weightedSecondMoment_not_mem I hI hj

end EllipticalPCACoordinateConditionalSecondMomentSource

end


end Prim.Elliptical
