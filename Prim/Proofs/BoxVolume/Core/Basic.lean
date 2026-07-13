import Prim.Elliptical.Core.BoxOps.Basic
import Prim.Elliptical.Core.PrincipalBasis
import Prim.LinearAlgebra.PrincipalBasis.Sets

namespace Prim.Proofs

open scoped BigOperators
open MeasureTheory
open Prim.Elliptical
open Prim.LinearAlgebra

/--
The product of the coordinate half-widths over a peeled index set.

This is the geometric core of the box-volume expression.
-/
noncomputable def halfWidthProduct {d : Nat} (core : EllipticalCore d)
    (q : ℝ) (I : Finset (Prim.Idx d)) : ℝ :=
  Finset.prod I (fun i => core.halfWidth q i)

/--
The peeled box volume in the selected coordinate subspace.

The factor `2 ^ |I|` accounts for symmetric left and right half-widths.
-/
noncomputable def boxVolume {d : Nat} (core : EllipticalCore d)
    (q : ℝ) (I : Finset (Prim.Idx d)) : ℝ :=
  (2 : ℝ) ^ I.card * halfWidthProduct core q I

/--
Explicit formula for the product of coordinate half-widths.
-/
theorem halfWidthProduct_eq_sqrt_prod_mul_q_pow {d : Nat} (core : EllipticalCore d)
    (q : ℝ) (I : Finset (Prim.Idx d)) :
    halfWidthProduct core q I =
      (Finset.prod I (fun i => Real.sqrt (core.profile.eigenvalue i))) * q ^ I.card := by
  unfold halfWidthProduct EllipticalCore.halfWidth
  rw [Finset.prod_mul_distrib]
  simp [Finset.prod_const, mul_comm]

/--
Concrete box-volume formula in principal coordinates.

This is the direct Lean version of the formula used in the paper's volume
argument.
-/
theorem boxVolume_eq_pow_mul_sqrt_prod {d : Nat} (core : EllipticalCore d)
    (q : ℝ) (I : Finset (Prim.Idx d)) :
    boxVolume core q I =
      ((2 : ℝ) * q) ^ I.card *
        Finset.prod I (fun i => Real.sqrt (core.profile.eigenvalue i)) := by
  rw [boxVolume, halfWidthProduct_eq_sqrt_prod_mul_q_pow]
  calc
    (2 : ℝ) ^ I.card *
        (Finset.prod I (fun i => Real.sqrt (core.profile.eigenvalue i)) * q ^ I.card)
      = ((2 : ℝ) ^ I.card * q ^ I.card) *
          Finset.prod I (fun i => Real.sqrt (core.profile.eigenvalue i)) := by
            ring
    _ = ((2 : ℝ) * q) ^ I.card *
          Finset.prod I (fun i => Real.sqrt (core.profile.eigenvalue i)) := by
            rw [← mul_pow]

/--
Fixed-cardinality specialization of the box-volume formula.

This is the form most convenient for comparing peeled boxes when all admissible
sets have the same number of coordinates.
-/
theorem boxVolume_eq_fixedCard_pow_mul_sqrt_prod {d k : Nat} (core : EllipticalCore d)
    (q : ℝ) {I : Finset (Prim.Idx d)} (hI : I.card = k) :
    boxVolume core q I =
      ((2 : ℝ) * q) ^ k *
        Finset.prod I (fun i => Real.sqrt (core.profile.eigenvalue i)) := by
  simpa [hI] using boxVolume_eq_pow_mul_sqrt_prod core q I

/--
Fixed-cardinality box-volume formula rewritten using principal-basis square-root
products.
-/
theorem boxVolume_eq_fixedCard_pow_mul_selectedEigenSqrtProd {d k : Nat}
    (core : EllipticalCore d) (basis : PrincipalBasisData d)
    (hbasis : ∀ i, basis.eigenvalue i = core.profile.eigenvalue i)
    (q : ℝ) {I : Finset (Prim.Idx d)} (hI : I.card = k) :
    boxVolume core q I =
      ((2 : ℝ) * q) ^ k * basis.selectedEigenSqrtProd I := by
  rw [boxVolume_eq_fixedCard_pow_mul_sqrt_prod core q hI]
  congr 1
  dsimp [PrincipalBasisData.selectedEigenSqrtProd]
  refine Finset.prod_congr rfl ?_
  intro i hi
  rw [hbasis i]

/-- The principal-coordinate box volume agrees with the generic central-box volume. -/
theorem boxVolume_eq_centralBoxData_boxVolume {d : Nat} (core : EllipticalCore d)
    {q : ℝ} (hq : 0 ≤ q) (I : Finset (Prim.Idx d)) :
    boxVolume core q I = (core.principalBoxData q hq).boxVolume I := by
  rfl

/--
Landing object for the quantile/half-width scaling step.

Future probabilistic quantile work can stop at this interface: once a concrete
central box has half-widths `sqrt(lambda_i) * q` in principal coordinates, the
checked volume formulas below become available without reopening the
box-volume proof stack.
-/
structure PrincipalBoxScaleLaw (d : Nat) where
  box : Prim.Probability.CentralBoxData d
  basis : PrincipalBasisData d
  q : Real
  halfWidth_eq : forall i, box.q i = Real.sqrt (basis.eigenvalue i) * q

namespace PrincipalBoxScaleLaw

variable {d : Nat} (S : PrincipalBoxScaleLaw d)

/-- The selected half-width product under a principal square-root scaling law. -/
theorem halfWidthProduct_eq_selectedEigenSqrtProd_mul_q_pow
    (I : Finset (Prim.Idx d)) :
    S.box.halfWidthProduct I =
      S.basis.selectedEigenSqrtProd I * S.q ^ I.card := by
  unfold Prim.Probability.CentralBoxData.halfWidthProduct
  unfold PrincipalBasisData.selectedEigenSqrtProd
  calc
    Finset.prod I (fun i => S.box.q i)
        = Finset.prod I (fun i => Real.sqrt (S.basis.eigenvalue i) * S.q) := by
          refine Finset.prod_congr rfl ?_
          intro i _hi
          exact S.halfWidth_eq i
    _ = Finset.prod I (fun i => Real.sqrt (S.basis.eigenvalue i)) * S.q ^ I.card := by
          rw [Finset.prod_mul_distrib]
          simp [Finset.prod_const]

/-- Box-volume formula under a principal square-root half-width scaling law. -/
theorem boxVolume_eq_pow_mul_selectedEigenSqrtProd
    (I : Finset (Prim.Idx d)) :
    S.box.boxVolume I =
      ((2 : Real) * S.q) ^ I.card * S.basis.selectedEigenSqrtProd I := by
  rw [Prim.Probability.CentralBoxData.boxVolume,
    S.halfWidthProduct_eq_selectedEigenSqrtProd_mul_q_pow I]
  calc
    (2 : Real) ^ I.card * (S.basis.selectedEigenSqrtProd I * S.q ^ I.card)
        = ((2 : Real) ^ I.card * S.q ^ I.card) *
            S.basis.selectedEigenSqrtProd I := by
          ring
    _ = ((2 : Real) * S.q) ^ I.card *
          S.basis.selectedEigenSqrtProd I := by
          rw [← mul_pow]

/-- Fixed-cardinality box-volume formula under a principal scaling law. -/
theorem boxVolume_eq_fixedCard_pow_mul_selectedEigenSqrtProd
    {k : Nat} {I : Finset (Prim.Idx d)} (hI : I.card = k) :
    S.box.boxVolume I =
      ((2 : Real) * S.q) ^ k * S.basis.selectedEigenSqrtProd I := by
  simpa [hI] using S.boxVolume_eq_pow_mul_selectedEigenSqrtProd I

/-- Leading-set box-volume formula under a principal scaling law. -/
theorem boxVolume_leadingSet_eq_fixedCard_pow_mul_selectedEigenSqrtProd
    {k : Nat} (hk : k ≤ d) :
    S.box.boxVolume (S.basis.leadingSet k) =
      ((2 : Real) * S.q) ^ k *
        S.basis.selectedEigenSqrtProd (S.basis.leadingSet k) := by
  exact S.boxVolume_eq_fixedCard_pow_mul_selectedEigenSqrtProd
    (S.basis.leadingSet_card hk)

/-- Trailing-set box-volume formula under a principal scaling law. -/
theorem boxVolume_trailingSet_eq_fixedCard_pow_mul_selectedEigenSqrtProd
    {k : Nat} (hk : k ≤ d) :
    S.box.boxVolume (S.basis.trailingSet k) =
      ((2 : Real) * S.q) ^ k *
        S.basis.selectedEigenSqrtProd (S.basis.trailingSet k) := by
  exact S.boxVolume_eq_fixedCard_pow_mul_selectedEigenSqrtProd
    (S.basis.trailingSet_card hk)

end PrincipalBoxScaleLaw

end Prim.Proofs
