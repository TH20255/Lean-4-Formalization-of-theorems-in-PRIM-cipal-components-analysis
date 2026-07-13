import Prim.Elliptical.Core.BoxOps.Metrics
import Prim.Elliptical.Core.DiagonalCovariance.Constructors.Pointwise

open scoped BigOperators
open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} (E : EllipticalCore d)

/--
Explicit affine Frobenius-square formula on a principal box from a packaged
diagonal covariance witness.
-/
theorem preservedFrobSqOn_eq_affine_selectedEigenSqSum_ofDiagonalCovariance
    (q : ℝ) (hq : 0 ≤ q) (I : Finset (Prim.Idx d)) (a b : ℝ)
    (D : (E.principalBoxData q hq).DiagonalPreservedCovariance E.μ E.Y I)
    (hdiag :
      ∀ i, D.diagVal i = (if i ∈ I then b else a) * E.profile.eigenvalue i) :
    E.preservedFrobSqOn q hq I =
      a ^ 2 * (∑ j, (E.profile.eigenvalue j) ^ (2 : Nat)) +
        (b ^ 2 - a ^ 2) * E.selectedEigenSqSum I := by
  calc
    E.preservedFrobSqOn q hq I = (E.principalBoxData q hq).preservedFrobSq E.μ E.Y I := by
      rw [EllipticalCore.preservedFrobSqOn_eq (E := E) q hq I,
        Prim.Probability.CentralBoxData.preservedFrobSq,
        E.principalBoxData_event_eq_peelSetEvent q hq I]
    _ = ∑ i, (D.diagVal i) ^ (2 : Nat) := by
      exact D.preservedFrobSq_eq_sum_sq_diagVal
    _ = ∑ i, (((if i ∈ I then b else a) * E.profile.eigenvalue i) ^ (2 : Nat)) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [hdiag i]
    _ = a ^ 2 * (∑ j, (E.profile.eigenvalue j) ^ (2 : Nat)) +
          (b ^ 2 - a ^ 2) * E.selectedEigenSqSum I := by
        simp_rw [show ∀ j : Prim.Idx d,
            (((if j ∈ I then b else a) * E.profile.eigenvalue j) ^ (2 : Nat)) =
              a ^ 2 * (E.profile.eigenvalue j) ^ (2 : Nat) +
                (b ^ 2 - a ^ 2) *
                  if j ∈ I then (E.profile.eigenvalue j) ^ (2 : Nat) else 0
            from fun j => by split_ifs <;> ring,
          Finset.sum_add_distrib, ← Finset.mul_sum]
        have hsum :
            (∑ j, if j ∈ I then (E.profile.eigenvalue j) ^ (2 : Nat) else 0) =
              E.selectedEigenSqSum I := by
          exact Finset.sum_ite_mem_eq I (fun j => (E.profile.eigenvalue j) ^ (2 : Nat))
        simp [selectedEigenSqSum, hsum]

/--
Explicit affine Frobenius-square formula on a principal box from diagonal
centered integrals and upper-triangular vanishing.
-/
theorem preservedFrobSqOn_eq_affine_selectedEigenSqSum_ofCenteredIntegralAndUpperCenteredIntegral
    (q : ℝ) (hq : 0 ≤ q) (I : Finset (Prim.Idx d)) (a b : ℝ)
    (hdiag :
      ∀ i,
        (∫ ω, (E.Y ω i -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) E.Y i) *
            (E.Y ω i -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) E.Y i) ∂
            Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) =
          (if i ∈ I then b else a) * E.profile.eigenvalue i)
    (hupper :
      ∀ {i j : Prim.Idx d}, i < j →
        (∫ ω, (E.Y ω i -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) E.Y i) *
            (E.Y ω j -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) E.Y j) ∂
            Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) = 0) :
    E.preservedFrobSqOn q hq I =
      a ^ 2 * (∑ j, (E.profile.eigenvalue j) ^ (2 : Nat)) +
        (b ^ 2 - a ^ 2) * E.selectedEigenSqSum I := by
  let D :=
    E.principalBoxDiagonalCovarianceOfCenteredIntegralAndUpperCenteredIntegral
      q hq I
      (fun i => (if i ∈ I then b else a) * E.profile.eigenvalue i)
      hdiag hupper
  exact E.preservedFrobSqOn_eq_affine_selectedEigenSqSum_ofDiagonalCovariance
    q hq I a b D (fun i => rfl)

/--
Explicit affine Frobenius-square formula on a principal box from diagonal
named centered product moments and upper-triangular vanishing.
-/
theorem preservedFrobSqOn_eq_affine_selectedEigenSqSum_ofCenteredProductMomentAndUpperCenteredProductMoment
    (q : ℝ) (hq : 0 ≤ q) (I : Finset (Prim.Idx d)) (a b : ℝ)
    (hdiag :
      ∀ i,
        (E.principalBoxData q hq).preservedCenteredProductMoment E.μ E.Y I i i =
          (if i ∈ I then b else a) * E.profile.eigenvalue i)
    (hupper :
      ∀ {i j : Prim.Idx d}, i < j →
        (E.principalBoxData q hq).preservedCenteredProductMoment E.μ E.Y I i j = 0) :
    E.preservedFrobSqOn q hq I =
      a ^ 2 * (∑ j, (E.profile.eigenvalue j) ^ (2 : Nat)) +
        (b ^ 2 - a ^ 2) * E.selectedEigenSqSum I := by
  let D :=
    E.principalBoxDiagonalCovarianceOfCenteredProductMomentAndUpperCenteredProductMoment
      q hq I
      (fun i => (if i ∈ I then b else a) * E.profile.eigenvalue i)
      hdiag hupper
  exact E.preservedFrobSqOn_eq_affine_selectedEigenSqSum_ofDiagonalCovariance
    q hq I a b D (fun i => rfl)

/--
Explicit affine singleton Frobenius-square formula from a packaged diagonal
covariance witness.
-/
theorem singlePreservedFrobSqOn_eq_affine_eigenvalueSq_ofDiagonalCovariance
    (q : ℝ) (hq : 0 ≤ q) (i : Prim.Idx d) (a b : ℝ)
    (D :
      (E.principalBoxData q hq).DiagonalPreservedCovariance E.μ E.Y
        ({i} : Finset (Prim.Idx d)))
    (hdiag :
      ∀ j, D.diagVal j = (if j = i then b else a) * E.profile.eigenvalue j) :
    E.preservedFrobSqOn q hq ({i} : Finset (Prim.Idx d)) =
      a ^ 2 * (∑ j, (E.profile.eigenvalue j) ^ (2 : Nat)) +
        (b ^ 2 - a ^ 2) * (E.profile.eigenvalue i) ^ (2 : Nat) := by
  calc
    E.preservedFrobSqOn q hq ({i} : Finset (Prim.Idx d)) =
        a ^ 2 * (∑ j, (E.profile.eigenvalue j) ^ (2 : Nat)) +
          (b ^ 2 - a ^ 2) * E.selectedEigenSqSum ({i} : Finset (Prim.Idx d)) := by
      exact E.preservedFrobSqOn_eq_affine_selectedEigenSqSum_ofDiagonalCovariance
        q hq ({i} : Finset (Prim.Idx d)) a b D
          (fun j => by
            simpa [Finset.mem_singleton] using hdiag j)
    _ = a ^ 2 * (∑ j, (E.profile.eigenvalue j) ^ (2 : Nat)) +
          (b ^ 2 - a ^ 2) * (E.profile.eigenvalue i) ^ (2 : Nat) := by
      simp [selectedEigenSqSum]

/--
Explicit affine singleton Frobenius-square formula from box-conditioned
centered integrals and upper-triangular vanishing.
-/
theorem singlePreservedFrobSqOn_eq_affine_eigenvalueSq_ofCenteredIntegralAndUpperCenteredIntegral
    (q : ℝ) (hq : 0 ≤ q) (i : Prim.Idx d) (a b : ℝ)
    (hdiag :
      ∀ j,
        (∫ ω, (E.Y ω j -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ
                  ((E.principalBoxData q hq).event E.Y ({i} : Finset (Prim.Idx d)))) E.Y j) *
            (E.Y ω j -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ
                  ((E.principalBoxData q hq).event E.Y ({i} : Finset (Prim.Idx d)))) E.Y j) ∂
            Prim.Probability.condOn E.μ
              ((E.principalBoxData q hq).event E.Y ({i} : Finset (Prim.Idx d)))) =
          (if j = i then b else a) * E.profile.eigenvalue j)
    (hupper :
      ∀ {j l : Prim.Idx d}, j < l →
        (∫ ω, (E.Y ω j -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ
                  ((E.principalBoxData q hq).event E.Y ({i} : Finset (Prim.Idx d)))) E.Y j) *
            (E.Y ω l -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ
                  ((E.principalBoxData q hq).event E.Y ({i} : Finset (Prim.Idx d)))) E.Y l) ∂
            Prim.Probability.condOn E.μ
              ((E.principalBoxData q hq).event E.Y ({i} : Finset (Prim.Idx d)))) = 0) :
    E.preservedFrobSqOn q hq ({i} : Finset (Prim.Idx d)) =
      a ^ 2 * (∑ j, (E.profile.eigenvalue j) ^ (2 : Nat)) +
        (b ^ 2 - a ^ 2) * (E.profile.eigenvalue i) ^ (2 : Nat) := by
  calc
    E.preservedFrobSqOn q hq ({i} : Finset (Prim.Idx d)) =
        a ^ 2 * (∑ j, (E.profile.eigenvalue j) ^ (2 : Nat)) +
          (b ^ 2 - a ^ 2) * E.selectedEigenSqSum ({i} : Finset (Prim.Idx d)) := by
      exact E.preservedFrobSqOn_eq_affine_selectedEigenSqSum_ofCenteredIntegralAndUpperCenteredIntegral
        q hq ({i} : Finset (Prim.Idx d)) a b
          (fun j => by
            simpa [Finset.mem_singleton] using hdiag j)
          hupper
    _ = a ^ 2 * (∑ j, (E.profile.eigenvalue j) ^ (2 : Nat)) +
          (b ^ 2 - a ^ 2) * (E.profile.eigenvalue i) ^ (2 : Nat) := by
      simp [selectedEigenSqSum]

/--
Explicit affine singleton Frobenius-square formula from box-conditioned
centered product moments and upper-triangular vanishing.
-/
theorem singlePreservedFrobSqOn_eq_affine_eigenvalueSq_ofCenteredProductMomentAndUpperCenteredProductMoment
    (q : ℝ) (hq : 0 ≤ q) (i : Prim.Idx d) (a b : ℝ)
    (hdiag :
      ∀ j,
        (E.principalBoxData q hq).preservedCenteredProductMoment E.μ E.Y
          ({i} : Finset (Prim.Idx d)) j j =
          (if j = i then b else a) * E.profile.eigenvalue j)
    (hupper :
      ∀ {j l : Prim.Idx d}, j < l →
        (E.principalBoxData q hq).preservedCenteredProductMoment E.μ E.Y
          ({i} : Finset (Prim.Idx d)) j l = 0) :
    E.preservedFrobSqOn q hq ({i} : Finset (Prim.Idx d)) =
      a ^ 2 * (∑ j, (E.profile.eigenvalue j) ^ (2 : Nat)) +
        (b ^ 2 - a ^ 2) * (E.profile.eigenvalue i) ^ (2 : Nat) := by
  calc
    E.preservedFrobSqOn q hq ({i} : Finset (Prim.Idx d)) =
        a ^ 2 * (∑ j, (E.profile.eigenvalue j) ^ (2 : Nat)) +
          (b ^ 2 - a ^ 2) * E.selectedEigenSqSum ({i} : Finset (Prim.Idx d)) := by
      exact E.preservedFrobSqOn_eq_affine_selectedEigenSqSum_ofCenteredProductMomentAndUpperCenteredProductMoment
        q hq ({i} : Finset (Prim.Idx d)) a b
          (fun j => by
            simpa [Finset.mem_singleton] using hdiag j)
          hupper
    _ = a ^ 2 * (∑ j, (E.profile.eigenvalue j) ^ (2 : Nat)) +
          (b ^ 2 - a ^ 2) * (E.profile.eigenvalue i) ^ (2 : Nat) := by
      simp [selectedEigenSqSum]

/--
Singleton box-event Frobenius-square is monotone whenever it is affine in the
ordered principal squared-eigenvalue profile with nonpositive coefficient.
-/
theorem singlePreservedFrobSqOn_monotone_of_formula
    {n : Nat} (E : EllipticalCore (n + 1)) (q : ℝ) (hq : 0 ≤ q) (offset coeff : ℝ)
    (hcoeff : coeff ≤ 0)
    (hfrob :
      ∀ i,
        E.preservedFrobSqOn q hq ({i} : Finset (Prim.Idx (n + 1))) =
          offset + coeff * (E.profile.eigenvalue i) ^ (2 : Nat)) :
    Monotone (fun i => E.preservedFrobSqOn q hq ({i} : Finset (Prim.Idx (n + 1)))) := by
  intro i j hij
  change E.preservedFrobSqOn q hq ({i} : Finset (Prim.Idx (n + 1))) ≤
    E.preservedFrobSqOn q hq ({j} : Finset (Prim.Idx (n + 1)))
  rw [hfrob i, hfrob j]
  have hEig : (E.profile.eigenvalue j) ^ (2 : Nat) ≤ (E.profile.eigenvalue i) ^ (2 : Nat) :=
    E.eigenvalue_sq_antitone hij
  have hMul :
      coeff * (E.profile.eigenvalue i) ^ (2 : Nat) ≤
        coeff * (E.profile.eigenvalue j) ^ (2 : Nat) :=
    mul_le_mul_of_nonpos_left hEig hcoeff
  linarith

/-- The first principal coordinate minimizes any affine singleton Frobenius
profile with nonpositive coefficient. -/
theorem singlePreservedFrobSqOn_first_le_of_formula
    {n : Nat} (E : EllipticalCore (n + 1)) (q : ℝ) (hq : 0 ≤ q)
    (offset coeff : ℝ) (hcoeff : coeff ≤ 0)
    (hfrob :
      ∀ i,
        E.preservedFrobSqOn q hq ({i} : Finset (Prim.Idx (n + 1))) =
          offset + coeff * (E.profile.eigenvalue i) ^ (2 : Nat))
    (i : Prim.Idx (n + 1)) :
    E.preservedFrobSqOn q hq ({0} : Finset (Prim.Idx (n + 1))) ≤
      E.preservedFrobSqOn q hq ({i} : Finset (Prim.Idx (n + 1))) := by
  exact E.singlePreservedFrobSqOn_monotone_of_formula q hq offset coeff hcoeff hfrob
    (Fin.zero_le i)

/-- The last principal coordinate maximizes any affine singleton Frobenius
profile with nonpositive coefficient. -/
theorem singlePreservedFrobSqOn_le_last_of_formula
    {n : Nat} (E : EllipticalCore (n + 1)) (q : ℝ) (hq : 0 ≤ q)
    (offset coeff : ℝ) (hcoeff : coeff ≤ 0)
    (hfrob :
      ∀ i,
        E.preservedFrobSqOn q hq ({i} : Finset (Prim.Idx (n + 1))) =
          offset + coeff * (E.profile.eigenvalue i) ^ (2 : Nat))
    (i : Prim.Idx (n + 1)) :
    E.preservedFrobSqOn q hq ({i} : Finset (Prim.Idx (n + 1))) ≤
      E.preservedFrobSqOn q hq ({Fin.last n} : Finset (Prim.Idx (n + 1))) := by
  exact E.singlePreservedFrobSqOn_monotone_of_formula q hq offset coeff hcoeff hfrob
    (Fin.le_last i)

/-- Diagonal covariance identities alone make the first principal coordinate
minimize singleton preserved Frobenius-square. -/
theorem singlePreservedFrobSqOn_first_le_ofDiagonalCovariance
    {n : Nat} (E : EllipticalCore (n + 1)) (q : ℝ) (hq : 0 ≤ q) (a b : ℝ)
    (hcoeff : b ^ 2 - a ^ 2 ≤ 0)
    (hdiag :
      ∀ i,
        (E.principalBoxData q hq).DiagonalPreservedCovariance E.μ E.Y
          ({i} : Finset (Prim.Idx (n + 1))))
    (hformula :
      ∀ i j, (hdiag i).diagVal j =
        (if j = i then b else a) * E.profile.eigenvalue j)
    (i : Prim.Idx (n + 1)) :
    E.preservedFrobSqOn q hq ({0} : Finset (Prim.Idx (n + 1))) ≤
      E.preservedFrobSqOn q hq ({i} : Finset (Prim.Idx (n + 1))) := by
  exact E.singlePreservedFrobSqOn_first_le_of_formula q hq
    (a ^ 2 * ∑ j, (E.profile.eigenvalue j) ^ (2 : Nat))
    (b ^ 2 - a ^ 2) hcoeff
    (fun j =>
      E.singlePreservedFrobSqOn_eq_affine_eigenvalueSq_ofDiagonalCovariance
        q hq j a b (hdiag j) (fun k => hformula j k))
    i

/-- Diagonal covariance identities alone make the last principal coordinate
maximize singleton preserved Frobenius-square. -/
theorem singlePreservedFrobSqOn_le_last_ofDiagonalCovariance
    {n : Nat} (E : EllipticalCore (n + 1)) (q : ℝ) (hq : 0 ≤ q) (a b : ℝ)
    (hcoeff : b ^ 2 - a ^ 2 ≤ 0)
    (hdiag :
      ∀ i,
        (E.principalBoxData q hq).DiagonalPreservedCovariance E.μ E.Y
          ({i} : Finset (Prim.Idx (n + 1))))
    (hformula :
      ∀ i j, (hdiag i).diagVal j =
        (if j = i then b else a) * E.profile.eigenvalue j)
    (i : Prim.Idx (n + 1)) :
    E.preservedFrobSqOn q hq ({i} : Finset (Prim.Idx (n + 1))) ≤
      E.preservedFrobSqOn q hq ({Fin.last n} : Finset (Prim.Idx (n + 1))) := by
  exact E.singlePreservedFrobSqOn_le_last_of_formula q hq
    (a ^ 2 * ∑ j, (E.profile.eigenvalue j) ^ (2 : Nat))
    (b ^ 2 - a ^ 2) hcoeff
    (fun j =>
      E.singlePreservedFrobSqOn_eq_affine_eigenvalueSq_ofDiagonalCovariance
        q hq j a b (hdiag j) (fun k => hformula j k))
    i

/-- Box-conditioned centered-integral formulas and upper-triangular vanishing
make the first principal coordinate minimize singleton preserved
Frobenius-square. -/
theorem singlePreservedFrobSqOn_first_le_ofCenteredIntegralAndUpperCenteredIntegral
    {n : Nat} (E : EllipticalCore (n + 1)) (q : ℝ) (hq : 0 ≤ q) (a b : ℝ)
    (hcoeff : b ^ 2 - a ^ 2 ≤ 0)
    (hdiag :
      ∀ i j,
        (∫ ω, (E.Y ω j -
              Prim.Probability.meanVec (n + 1)
                (Prim.Probability.condOn E.μ
                  ((E.principalBoxData q hq).event E.Y ({i} : Finset (Prim.Idx (n + 1))))) E.Y j) *
            (E.Y ω j -
              Prim.Probability.meanVec (n + 1)
                (Prim.Probability.condOn E.μ
                  ((E.principalBoxData q hq).event E.Y ({i} : Finset (Prim.Idx (n + 1))))) E.Y j) ∂
            Prim.Probability.condOn E.μ
              ((E.principalBoxData q hq).event E.Y ({i} : Finset (Prim.Idx (n + 1))))) =
          (if j = i then b else a) * E.profile.eigenvalue j)
    (hupper :
      ∀ i {j l : Prim.Idx (n + 1)}, j < l →
        (∫ ω, (E.Y ω j -
              Prim.Probability.meanVec (n + 1)
                (Prim.Probability.condOn E.μ
                  ((E.principalBoxData q hq).event E.Y ({i} : Finset (Prim.Idx (n + 1))))) E.Y j) *
            (E.Y ω l -
              Prim.Probability.meanVec (n + 1)
                (Prim.Probability.condOn E.μ
                  ((E.principalBoxData q hq).event E.Y ({i} : Finset (Prim.Idx (n + 1))))) E.Y l) ∂
            Prim.Probability.condOn E.μ
              ((E.principalBoxData q hq).event E.Y ({i} : Finset (Prim.Idx (n + 1))))) = 0)
    (i : Prim.Idx (n + 1)) :
    E.preservedFrobSqOn q hq ({0} : Finset (Prim.Idx (n + 1))) ≤
      E.preservedFrobSqOn q hq ({i} : Finset (Prim.Idx (n + 1))) := by
  exact E.singlePreservedFrobSqOn_first_le_of_formula q hq
    (a ^ 2 * ∑ j, (E.profile.eigenvalue j) ^ (2 : Nat))
    (b ^ 2 - a ^ 2) hcoeff
    (fun j =>
      E.singlePreservedFrobSqOn_eq_affine_eigenvalueSq_ofCenteredIntegralAndUpperCenteredIntegral
        q hq j a b (fun k => hdiag j k) (hupper j))
    i

/-- Box-conditioned centered-integral formulas and upper-triangular vanishing
make the last principal coordinate maximize singleton preserved
Frobenius-square. -/
theorem singlePreservedFrobSqOn_le_last_ofCenteredIntegralAndUpperCenteredIntegral
    {n : Nat} (E : EllipticalCore (n + 1)) (q : ℝ) (hq : 0 ≤ q) (a b : ℝ)
    (hcoeff : b ^ 2 - a ^ 2 ≤ 0)
    (hdiag :
      ∀ i j,
        (∫ ω, (E.Y ω j -
              Prim.Probability.meanVec (n + 1)
                (Prim.Probability.condOn E.μ
                  ((E.principalBoxData q hq).event E.Y ({i} : Finset (Prim.Idx (n + 1))))) E.Y j) *
            (E.Y ω j -
              Prim.Probability.meanVec (n + 1)
                (Prim.Probability.condOn E.μ
                  ((E.principalBoxData q hq).event E.Y ({i} : Finset (Prim.Idx (n + 1))))) E.Y j) ∂
            Prim.Probability.condOn E.μ
              ((E.principalBoxData q hq).event E.Y ({i} : Finset (Prim.Idx (n + 1))))) =
          (if j = i then b else a) * E.profile.eigenvalue j)
    (hupper :
      ∀ i {j l : Prim.Idx (n + 1)}, j < l →
        (∫ ω, (E.Y ω j -
              Prim.Probability.meanVec (n + 1)
                (Prim.Probability.condOn E.μ
                  ((E.principalBoxData q hq).event E.Y ({i} : Finset (Prim.Idx (n + 1))))) E.Y j) *
            (E.Y ω l -
              Prim.Probability.meanVec (n + 1)
                (Prim.Probability.condOn E.μ
                  ((E.principalBoxData q hq).event E.Y ({i} : Finset (Prim.Idx (n + 1))))) E.Y l) ∂
            Prim.Probability.condOn E.μ
              ((E.principalBoxData q hq).event E.Y ({i} : Finset (Prim.Idx (n + 1))))) = 0)
    (i : Prim.Idx (n + 1)) :
    E.preservedFrobSqOn q hq ({i} : Finset (Prim.Idx (n + 1))) ≤
      E.preservedFrobSqOn q hq ({Fin.last n} : Finset (Prim.Idx (n + 1))) := by
  exact E.singlePreservedFrobSqOn_le_last_of_formula q hq
    (a ^ 2 * ∑ j, (E.profile.eigenvalue j) ^ (2 : Nat))
    (b ^ 2 - a ^ 2) hcoeff
    (fun j =>
      E.singlePreservedFrobSqOn_eq_affine_eigenvalueSq_ofCenteredIntegralAndUpperCenteredIntegral
        q hq j a b (fun k => hdiag j k) (hupper j))
    i

/-- Box-conditioned centered-product formulas and upper-triangular vanishing
make the first principal coordinate minimize singleton preserved
Frobenius-square. -/
theorem singlePreservedFrobSqOn_first_le_ofCenteredProductMomentAndUpperCenteredProductMoment
    {n : Nat} (E : EllipticalCore (n + 1)) (q : ℝ) (hq : 0 ≤ q) (a b : ℝ)
    (hcoeff : b ^ 2 - a ^ 2 ≤ 0)
    (hdiag :
      ∀ i j,
        (E.principalBoxData q hq).preservedCenteredProductMoment E.μ E.Y
          ({i} : Finset (Prim.Idx (n + 1))) j j =
          (if j = i then b else a) * E.profile.eigenvalue j)
    (hupper :
      ∀ i {j l : Prim.Idx (n + 1)}, j < l →
        (E.principalBoxData q hq).preservedCenteredProductMoment E.μ E.Y
          ({i} : Finset (Prim.Idx (n + 1))) j l = 0)
    (i : Prim.Idx (n + 1)) :
    E.preservedFrobSqOn q hq ({0} : Finset (Prim.Idx (n + 1))) ≤
      E.preservedFrobSqOn q hq ({i} : Finset (Prim.Idx (n + 1))) := by
  exact E.singlePreservedFrobSqOn_first_le_of_formula q hq
    (a ^ 2 * ∑ j, (E.profile.eigenvalue j) ^ (2 : Nat))
    (b ^ 2 - a ^ 2) hcoeff
    (fun j =>
      E.singlePreservedFrobSqOn_eq_affine_eigenvalueSq_ofCenteredProductMomentAndUpperCenteredProductMoment
        q hq j a b (fun k => hdiag j k) (hupper j))
    i

/-- Box-conditioned centered-product formulas and upper-triangular vanishing
make the last principal coordinate maximize singleton preserved
Frobenius-square. -/
theorem singlePreservedFrobSqOn_le_last_ofCenteredProductMomentAndUpperCenteredProductMoment
    {n : Nat} (E : EllipticalCore (n + 1)) (q : ℝ) (hq : 0 ≤ q) (a b : ℝ)
    (hcoeff : b ^ 2 - a ^ 2 ≤ 0)
    (hdiag :
      ∀ i j,
        (E.principalBoxData q hq).preservedCenteredProductMoment E.μ E.Y
          ({i} : Finset (Prim.Idx (n + 1))) j j =
          (if j = i then b else a) * E.profile.eigenvalue j)
    (hupper :
      ∀ i {j l : Prim.Idx (n + 1)}, j < l →
        (E.principalBoxData q hq).preservedCenteredProductMoment E.μ E.Y
          ({i} : Finset (Prim.Idx (n + 1))) j l = 0)
    (i : Prim.Idx (n + 1)) :
    E.preservedFrobSqOn q hq ({i} : Finset (Prim.Idx (n + 1))) ≤
      E.preservedFrobSqOn q hq ({Fin.last n} : Finset (Prim.Idx (n + 1))) := by
  exact E.singlePreservedFrobSqOn_le_last_of_formula q hq
    (a ^ 2 * ∑ j, (E.profile.eigenvalue j) ^ (2 : Nat))
    (b ^ 2 - a ^ 2) hcoeff
    (fun j =>
      E.singlePreservedFrobSqOn_eq_affine_eigenvalueSq_ofCenteredProductMomentAndUpperCenteredProductMoment
        q hq j a b (fun k => hdiag j k) (hupper j))
    i

/--
If preserved Frobenius-square is affine in the selected ordered principal
squared-eigenvalue sum with nonpositive coefficient, then larger
squared-eigenvalue sums preserve no more Frobenius-square.
-/
theorem preservedFrobSqOn_le_of_selectedEigenSqSum_le_of_formula
    (q : ℝ) (hq : 0 ≤ q) (offset coeff : ℝ) (hcoeff : coeff ≤ 0)
    (hfrob :
      ∀ I, E.preservedFrobSqOn q hq I = offset + coeff * E.selectedEigenSqSum I)
    {I J : Finset (Prim.Idx d)} (hIJ : E.selectedEigenSqSum J ≤ E.selectedEigenSqSum I) :
    E.preservedFrobSqOn q hq I ≤ E.preservedFrobSqOn q hq J := by
  rw [hfrob I, hfrob J]
  have hMul : coeff * E.selectedEigenSqSum I ≤ coeff * E.selectedEigenSqSum J := by
    exact mul_le_mul_of_nonpos_left hIJ hcoeff
  simpa [add_comm, add_left_comm, add_assoc] using add_le_add_left hMul offset

/-- Canonical leading-set Frobenius anti-monotonicity from an affine
selected-squared-eigenvalue formula. -/
theorem preservedFrobSqOn_leadingIndexSet_anti_mono_of_formula
    (q : ℝ) (hq : 0 ≤ q) (offset coeff : ℝ) (hcoeff : coeff ≤ 0)
    (hfrob :
      ∀ I, E.preservedFrobSqOn q hq I = offset + coeff * E.selectedEigenSqSum I)
    {k l : Nat} (hkl : k ≤ l) :
    E.preservedFrobSqOn q hq (Prim.LinearAlgebra.leadingIndexSet d l) ≤
      E.preservedFrobSqOn q hq (Prim.LinearAlgebra.leadingIndexSet d k) := by
  apply E.preservedFrobSqOn_le_of_selectedEigenSqSum_le_of_formula q hq offset coeff hcoeff hfrob
  exact E.selectedEigenSqSum_le_of_subset
    (Prim.LinearAlgebra.leadingIndexSet_subset_leadingIndexSet hkl)

/-- Canonical trailing-set Frobenius anti-monotonicity from an affine
selected-squared-eigenvalue formula. -/
theorem preservedFrobSqOn_trailingIndexSet_anti_mono_of_formula
    (q : ℝ) (hq : 0 ≤ q) (offset coeff : ℝ) (hcoeff : coeff ≤ 0)
    (hfrob :
      ∀ I, E.preservedFrobSqOn q hq I = offset + coeff * E.selectedEigenSqSum I)
    {k l : Nat} (hkl : k ≤ l) :
    E.preservedFrobSqOn q hq (Prim.LinearAlgebra.trailingIndexSet d l) ≤
      E.preservedFrobSqOn q hq (Prim.LinearAlgebra.trailingIndexSet d k) := by
  apply E.preservedFrobSqOn_le_of_selectedEigenSqSum_le_of_formula q hq offset coeff hcoeff hfrob
  exact E.selectedEigenSqSum_le_of_subset
    (Prim.LinearAlgebra.trailingIndexSet_subset_trailingIndexSet hkl)

/-- Principal-basis leading-set Frobenius anti-monotonicity from an affine
selected-squared-eigenvalue formula. -/
theorem preservedFrobSqOn_leadingSet_anti_mono_of_formula
    (q : ℝ) (hq : 0 ≤ q) (offset coeff : ℝ) (hcoeff : coeff ≤ 0)
    (hfrob :
      ∀ I, E.preservedFrobSqOn q hq I = offset + coeff * E.selectedEigenSqSum I)
    (basis : Prim.LinearAlgebra.PrincipalBasisData d)
    (_hbasis : ∀ i, basis.eigenvalue i = E.profile.eigenvalue i)
    {k l : Nat} (hkl : k ≤ l) :
    E.preservedFrobSqOn q hq (basis.leadingSet l) ≤
      E.preservedFrobSqOn q hq (basis.leadingSet k) := by
  rw [basis.leadingSet_eq_leadingIndexSet, basis.leadingSet_eq_leadingIndexSet]
  exact E.preservedFrobSqOn_leadingIndexSet_anti_mono_of_formula q hq offset coeff hcoeff hfrob hkl

/-- Principal-basis trailing-set Frobenius anti-monotonicity from an affine
selected-squared-eigenvalue formula. -/
theorem preservedFrobSqOn_trailingSet_anti_mono_of_formula
    (q : ℝ) (hq : 0 ≤ q) (offset coeff : ℝ) (hcoeff : coeff ≤ 0)
    (hfrob :
      ∀ I, E.preservedFrobSqOn q hq I = offset + coeff * E.selectedEigenSqSum I)
    (basis : Prim.LinearAlgebra.PrincipalBasisData d)
    (_hbasis : ∀ i, basis.eigenvalue i = E.profile.eigenvalue i)
    {k l : Nat} (hkl : k ≤ l) :
    E.preservedFrobSqOn q hq (basis.trailingSet l) ≤
      E.preservedFrobSqOn q hq (basis.trailingSet k) := by
  rw [basis.trailingSet_eq_trailingIndexSet, basis.trailingSet_eq_trailingIndexSet]
  exact E.preservedFrobSqOn_trailingIndexSet_anti_mono_of_formula q hq offset coeff hcoeff hfrob hkl

/-- At fixed cardinality, the canonical leading set preserves no more
Frobenius-square than the canonical trailing set under an affine
selected-squared-eigenvalue formula with nonpositive coefficient. -/
theorem leadingIndexSet_frobSqOn_le_trailingIndexSet_frobSqOn_of_formula
    (q : ℝ) (hq : 0 ≤ q) (offset coeff : ℝ) (hcoeff : coeff ≤ 0)
    (hfrob :
      ∀ I, E.preservedFrobSqOn q hq I = offset + coeff * E.selectedEigenSqSum I)
    {k : Nat} (hk : k ≤ d) :
    E.preservedFrobSqOn q hq (Prim.LinearAlgebra.leadingIndexSet d k) ≤
      E.preservedFrobSqOn q hq (Prim.LinearAlgebra.trailingIndexSet d k) := by
  apply E.preservedFrobSqOn_le_of_selectedEigenSqSum_le_of_formula q hq offset coeff hcoeff hfrob
  simpa [selectedEigenSqSum, Prim.LinearAlgebra.leadingPartialSum] using
    (Prim.LinearAlgebra.sum_le_leadingPartialSum_of_card_eq
      (fun i => (E.profile.eigenvalue i) ^ (2 : Nat))
      (fun {i j} hij => E.eigenvalue_sq_antitone hij)
      (I := Prim.LinearAlgebra.trailingIndexSet d k)
      (Prim.LinearAlgebra.trailingIndexSet_card hk))

/-- Principal-basis fixed-cardinality leading-versus-trailing Frobenius
comparison under an affine selected-squared-eigenvalue formula with
nonpositive coefficient. -/
theorem leadingSet_frobSqOn_le_trailingSet_frobSqOn_of_formula
    (q : ℝ) (hq : 0 ≤ q) (offset coeff : ℝ) (hcoeff : coeff ≤ 0)
    (hfrob :
      ∀ I, E.preservedFrobSqOn q hq I = offset + coeff * E.selectedEigenSqSum I)
    (basis : Prim.LinearAlgebra.PrincipalBasisData d)
    (_hbasis : ∀ i, basis.eigenvalue i = E.profile.eigenvalue i)
    {k : Nat} (hk : k ≤ d) :
    E.preservedFrobSqOn q hq (basis.leadingSet k) ≤
      E.preservedFrobSqOn q hq (basis.trailingSet k) := by
  rw [basis.leadingSet_eq_leadingIndexSet, basis.trailingSet_eq_trailingIndexSet]
  exact E.leadingIndexSet_frobSqOn_le_trailingIndexSet_frobSqOn_of_formula q hq offset coeff hcoeff hfrob hk

/-- Stronger box centered-product families directly imply canonical
leading-set Frobenius anti-monotonicity. -/
theorem preservedFrobSqOn_leadingIndexSet_anti_mono_ofCenteredProductMomentAndUpperCenteredProductMoment
    (q : ℝ) (hq : 0 ≤ q) (a b : ℝ) (hcoeff : b ^ 2 - a ^ 2 ≤ 0)
    (hdiag :
      ∀ I j,
        (E.principalBoxData q hq).preservedCenteredProductMoment E.μ E.Y I j j =
          (if j ∈ I then b else a) * E.profile.eigenvalue j)
    (hupper :
      ∀ I, ∀ {i j : Prim.Idx d}, i < j →
        (E.principalBoxData q hq).preservedCenteredProductMoment E.μ E.Y I i j = 0)
    {k l : Nat} (hkl : k ≤ l) :
    E.preservedFrobSqOn q hq (Prim.LinearAlgebra.leadingIndexSet d l) ≤
      E.preservedFrobSqOn q hq (Prim.LinearAlgebra.leadingIndexSet d k) := by
  exact E.preservedFrobSqOn_leadingIndexSet_anti_mono_of_formula q hq
    (a ^ 2 * ∑ j, (E.profile.eigenvalue j) ^ (2 : Nat))
    (b ^ 2 - a ^ 2) hcoeff
    (fun I =>
      E.preservedFrobSqOn_eq_affine_selectedEigenSqSum_ofCenteredProductMomentAndUpperCenteredProductMoment
        q hq I a b (hdiag I) (hupper I))
    hkl

/-- Stronger box centered-product families directly imply canonical
trailing-set Frobenius anti-monotonicity. -/
theorem preservedFrobSqOn_trailingIndexSet_anti_mono_ofCenteredProductMomentAndUpperCenteredProductMoment
    (q : ℝ) (hq : 0 ≤ q) (a b : ℝ) (hcoeff : b ^ 2 - a ^ 2 ≤ 0)
    (hdiag :
      ∀ I j,
        (E.principalBoxData q hq).preservedCenteredProductMoment E.μ E.Y I j j =
          (if j ∈ I then b else a) * E.profile.eigenvalue j)
    (hupper :
      ∀ I, ∀ {i j : Prim.Idx d}, i < j →
        (E.principalBoxData q hq).preservedCenteredProductMoment E.μ E.Y I i j = 0)
    {k l : Nat} (hkl : k ≤ l) :
    E.preservedFrobSqOn q hq (Prim.LinearAlgebra.trailingIndexSet d l) ≤
      E.preservedFrobSqOn q hq (Prim.LinearAlgebra.trailingIndexSet d k) := by
  exact E.preservedFrobSqOn_trailingIndexSet_anti_mono_of_formula q hq
    (a ^ 2 * ∑ j, (E.profile.eigenvalue j) ^ (2 : Nat))
    (b ^ 2 - a ^ 2) hcoeff
    (fun I =>
      E.preservedFrobSqOn_eq_affine_selectedEigenSqSum_ofCenteredProductMomentAndUpperCenteredProductMoment
        q hq I a b (hdiag I) (hupper I))
    hkl

/-- Stronger box centered-product families directly imply principal-basis
leading-set Frobenius anti-monotonicity. -/
theorem preservedFrobSqOn_leadingSet_anti_mono_ofCenteredProductMomentAndUpperCenteredProductMoment
    (q : ℝ) (hq : 0 ≤ q) (a b : ℝ) (hcoeff : b ^ 2 - a ^ 2 ≤ 0)
    (hdiag :
      ∀ I j,
        (E.principalBoxData q hq).preservedCenteredProductMoment E.μ E.Y I j j =
          (if j ∈ I then b else a) * E.profile.eigenvalue j)
    (hupper :
      ∀ I, ∀ {i j : Prim.Idx d}, i < j →
        (E.principalBoxData q hq).preservedCenteredProductMoment E.μ E.Y I i j = 0)
    (basis : Prim.LinearAlgebra.PrincipalBasisData d)
    (hbasis : ∀ i, basis.eigenvalue i = E.profile.eigenvalue i)
    {k l : Nat} (hkl : k ≤ l) :
    E.preservedFrobSqOn q hq (basis.leadingSet l) ≤
      E.preservedFrobSqOn q hq (basis.leadingSet k) := by
  exact E.preservedFrobSqOn_leadingSet_anti_mono_of_formula q hq
    (a ^ 2 * ∑ j, (E.profile.eigenvalue j) ^ (2 : Nat))
    (b ^ 2 - a ^ 2) hcoeff
    (fun I =>
      E.preservedFrobSqOn_eq_affine_selectedEigenSqSum_ofCenteredProductMomentAndUpperCenteredProductMoment
        q hq I a b (hdiag I) (hupper I))
    basis hbasis hkl

/-- Stronger box centered-product families directly imply principal-basis
trailing-set Frobenius anti-monotonicity. -/
theorem preservedFrobSqOn_trailingSet_anti_mono_ofCenteredProductMomentAndUpperCenteredProductMoment
    (q : ℝ) (hq : 0 ≤ q) (a b : ℝ) (hcoeff : b ^ 2 - a ^ 2 ≤ 0)
    (hdiag :
      ∀ I j,
        (E.principalBoxData q hq).preservedCenteredProductMoment E.μ E.Y I j j =
          (if j ∈ I then b else a) * E.profile.eigenvalue j)
    (hupper :
      ∀ I, ∀ {i j : Prim.Idx d}, i < j →
        (E.principalBoxData q hq).preservedCenteredProductMoment E.μ E.Y I i j = 0)
    (basis : Prim.LinearAlgebra.PrincipalBasisData d)
    (hbasis : ∀ i, basis.eigenvalue i = E.profile.eigenvalue i)
    {k l : Nat} (hkl : k ≤ l) :
    E.preservedFrobSqOn q hq (basis.trailingSet l) ≤
      E.preservedFrobSqOn q hq (basis.trailingSet k) := by
  exact E.preservedFrobSqOn_trailingSet_anti_mono_of_formula q hq
    (a ^ 2 * ∑ j, (E.profile.eigenvalue j) ^ (2 : Nat))
    (b ^ 2 - a ^ 2) hcoeff
    (fun I =>
      E.preservedFrobSqOn_eq_affine_selectedEigenSqSum_ofCenteredProductMomentAndUpperCenteredProductMoment
        q hq I a b (hdiag I) (hupper I))
    basis hbasis hkl

/-- Stronger box centered-product families directly imply canonical
leading-versus-trailing Frobenius comparison. -/
theorem leadingIndexSet_frobSqOn_le_trailingIndexSet_frobSqOn_ofCenteredProductMomentAndUpperCenteredProductMoment
    (q : ℝ) (hq : 0 ≤ q) (a b : ℝ) (hcoeff : b ^ 2 - a ^ 2 ≤ 0)
    (hdiag :
      ∀ I j,
        (E.principalBoxData q hq).preservedCenteredProductMoment E.μ E.Y I j j =
          (if j ∈ I then b else a) * E.profile.eigenvalue j)
    (hupper :
      ∀ I, ∀ {i j : Prim.Idx d}, i < j →
        (E.principalBoxData q hq).preservedCenteredProductMoment E.μ E.Y I i j = 0)
    {k : Nat} (hk : k ≤ d) :
    E.preservedFrobSqOn q hq (Prim.LinearAlgebra.leadingIndexSet d k) ≤
      E.preservedFrobSqOn q hq (Prim.LinearAlgebra.trailingIndexSet d k) := by
  exact E.leadingIndexSet_frobSqOn_le_trailingIndexSet_frobSqOn_of_formula q hq
    (a ^ 2 * ∑ j, (E.profile.eigenvalue j) ^ (2 : Nat))
    (b ^ 2 - a ^ 2) hcoeff
    (fun I =>
      E.preservedFrobSqOn_eq_affine_selectedEigenSqSum_ofCenteredProductMomentAndUpperCenteredProductMoment
        q hq I a b (hdiag I) (hupper I))
    hk

/-- Stronger box centered-product families directly imply principal-basis
leading-versus-trailing Frobenius comparison. -/
theorem leadingSet_frobSqOn_le_trailingSet_frobSqOn_ofCenteredProductMomentAndUpperCenteredProductMoment
    (q : ℝ) (hq : 0 ≤ q) (a b : ℝ) (hcoeff : b ^ 2 - a ^ 2 ≤ 0)
    (hdiag :
      ∀ I j,
        (E.principalBoxData q hq).preservedCenteredProductMoment E.μ E.Y I j j =
          (if j ∈ I then b else a) * E.profile.eigenvalue j)
    (hupper :
      ∀ I, ∀ {i j : Prim.Idx d}, i < j →
        (E.principalBoxData q hq).preservedCenteredProductMoment E.μ E.Y I i j = 0)
    (basis : Prim.LinearAlgebra.PrincipalBasisData d)
    (hbasis : ∀ i, basis.eigenvalue i = E.profile.eigenvalue i)
    {k : Nat} (hk : k ≤ d) :
    E.preservedFrobSqOn q hq (basis.leadingSet k) ≤
      E.preservedFrobSqOn q hq (basis.trailingSet k) := by
  exact E.leadingSet_frobSqOn_le_trailingSet_frobSqOn_of_formula q hq
    (a ^ 2 * ∑ j, (E.profile.eigenvalue j) ^ (2 : Nat))
    (b ^ 2 - a ^ 2) hcoeff
    (fun I =>
      E.preservedFrobSqOn_eq_affine_selectedEigenSqSum_ofCenteredProductMomentAndUpperCenteredProductMoment
        q hq I a b (hdiag I) (hupper I))
    basis hbasis hk

/-- Stronger box centered-integral families directly imply canonical
leading-set Frobenius anti-monotonicity. -/
theorem preservedFrobSqOn_leadingIndexSet_anti_mono_ofCenteredIntegralAndUpperCenteredIntegral
    (q : ℝ) (hq : 0 ≤ q) (a b : ℝ) (hcoeff : b ^ 2 - a ^ 2 ≤ 0)
    (hdiag :
      ∀ I j,
        (∫ ω, (E.Y ω j -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) E.Y j) *
            (E.Y ω j -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) E.Y j) ∂
            Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) =
          (if j ∈ I then b else a) * E.profile.eigenvalue j)
    (hupper :
      ∀ I, ∀ {i j : Prim.Idx d}, i < j →
        (∫ ω, (E.Y ω i -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) E.Y i) *
            (E.Y ω j -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) E.Y j) ∂
            Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) = 0)
    {k l : Nat} (hkl : k ≤ l) :
    E.preservedFrobSqOn q hq (Prim.LinearAlgebra.leadingIndexSet d l) ≤
      E.preservedFrobSqOn q hq (Prim.LinearAlgebra.leadingIndexSet d k) := by
  exact E.preservedFrobSqOn_leadingIndexSet_anti_mono_of_formula q hq
    (a ^ 2 * ∑ j, (E.profile.eigenvalue j) ^ (2 : Nat))
    (b ^ 2 - a ^ 2) hcoeff
    (fun I =>
      E.preservedFrobSqOn_eq_affine_selectedEigenSqSum_ofCenteredIntegralAndUpperCenteredIntegral
        q hq I a b (hdiag I) (hupper I))
    hkl

/-- Stronger box centered-integral families directly imply canonical
trailing-set Frobenius anti-monotonicity. -/
theorem preservedFrobSqOn_trailingIndexSet_anti_mono_ofCenteredIntegralAndUpperCenteredIntegral
    (q : ℝ) (hq : 0 ≤ q) (a b : ℝ) (hcoeff : b ^ 2 - a ^ 2 ≤ 0)
    (hdiag :
      ∀ I j,
        (∫ ω, (E.Y ω j -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) E.Y j) *
            (E.Y ω j -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) E.Y j) ∂
            Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) =
          (if j ∈ I then b else a) * E.profile.eigenvalue j)
    (hupper :
      ∀ I, ∀ {i j : Prim.Idx d}, i < j →
        (∫ ω, (E.Y ω i -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) E.Y i) *
            (E.Y ω j -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) E.Y j) ∂
            Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) = 0)
    {k l : Nat} (hkl : k ≤ l) :
    E.preservedFrobSqOn q hq (Prim.LinearAlgebra.trailingIndexSet d l) ≤
      E.preservedFrobSqOn q hq (Prim.LinearAlgebra.trailingIndexSet d k) := by
  exact E.preservedFrobSqOn_trailingIndexSet_anti_mono_of_formula q hq
    (a ^ 2 * ∑ j, (E.profile.eigenvalue j) ^ (2 : Nat))
    (b ^ 2 - a ^ 2) hcoeff
    (fun I =>
      E.preservedFrobSqOn_eq_affine_selectedEigenSqSum_ofCenteredIntegralAndUpperCenteredIntegral
        q hq I a b (hdiag I) (hupper I))
    hkl

/-- Stronger box centered-integral families directly imply principal-basis
leading-set Frobenius anti-monotonicity. -/
theorem preservedFrobSqOn_leadingSet_anti_mono_ofCenteredIntegralAndUpperCenteredIntegral
    (q : ℝ) (hq : 0 ≤ q) (a b : ℝ) (hcoeff : b ^ 2 - a ^ 2 ≤ 0)
    (hdiag :
      ∀ I j,
        (∫ ω, (E.Y ω j -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) E.Y j) *
            (E.Y ω j -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) E.Y j) ∂
            Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) =
          (if j ∈ I then b else a) * E.profile.eigenvalue j)
    (hupper :
      ∀ I, ∀ {i j : Prim.Idx d}, i < j →
        (∫ ω, (E.Y ω i -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) E.Y i) *
            (E.Y ω j -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) E.Y j) ∂
            Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) = 0)
    (basis : Prim.LinearAlgebra.PrincipalBasisData d)
    (hbasis : ∀ i, basis.eigenvalue i = E.profile.eigenvalue i)
    {k l : Nat} (hkl : k ≤ l) :
    E.preservedFrobSqOn q hq (basis.leadingSet l) ≤
      E.preservedFrobSqOn q hq (basis.leadingSet k) := by
  exact E.preservedFrobSqOn_leadingSet_anti_mono_of_formula q hq
    (a ^ 2 * ∑ j, (E.profile.eigenvalue j) ^ (2 : Nat))
    (b ^ 2 - a ^ 2) hcoeff
    (fun I =>
      E.preservedFrobSqOn_eq_affine_selectedEigenSqSum_ofCenteredIntegralAndUpperCenteredIntegral
        q hq I a b (hdiag I) (hupper I))
    basis hbasis hkl

/-- Stronger box centered-integral families directly imply principal-basis
trailing-set Frobenius anti-monotonicity. -/
theorem preservedFrobSqOn_trailingSet_anti_mono_ofCenteredIntegralAndUpperCenteredIntegral
    (q : ℝ) (hq : 0 ≤ q) (a b : ℝ) (hcoeff : b ^ 2 - a ^ 2 ≤ 0)
    (hdiag :
      ∀ I j,
        (∫ ω, (E.Y ω j -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) E.Y j) *
            (E.Y ω j -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) E.Y j) ∂
            Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) =
          (if j ∈ I then b else a) * E.profile.eigenvalue j)
    (hupper :
      ∀ I, ∀ {i j : Prim.Idx d}, i < j →
        (∫ ω, (E.Y ω i -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) E.Y i) *
            (E.Y ω j -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) E.Y j) ∂
            Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) = 0)
    (basis : Prim.LinearAlgebra.PrincipalBasisData d)
    (hbasis : ∀ i, basis.eigenvalue i = E.profile.eigenvalue i)
    {k l : Nat} (hkl : k ≤ l) :
    E.preservedFrobSqOn q hq (basis.trailingSet l) ≤
      E.preservedFrobSqOn q hq (basis.trailingSet k) := by
  exact E.preservedFrobSqOn_trailingSet_anti_mono_of_formula q hq
    (a ^ 2 * ∑ j, (E.profile.eigenvalue j) ^ (2 : Nat))
    (b ^ 2 - a ^ 2) hcoeff
    (fun I =>
      E.preservedFrobSqOn_eq_affine_selectedEigenSqSum_ofCenteredIntegralAndUpperCenteredIntegral
        q hq I a b (hdiag I) (hupper I))
    basis hbasis hkl

/-- Stronger box centered-integral families directly imply canonical
leading-versus-trailing Frobenius comparison. -/
theorem leadingIndexSet_frobSqOn_le_trailingIndexSet_frobSqOn_ofCenteredIntegralAndUpperCenteredIntegral
    (q : ℝ) (hq : 0 ≤ q) (a b : ℝ) (hcoeff : b ^ 2 - a ^ 2 ≤ 0)
    (hdiag :
      ∀ I j,
        (∫ ω, (E.Y ω j -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) E.Y j) *
            (E.Y ω j -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) E.Y j) ∂
            Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) =
          (if j ∈ I then b else a) * E.profile.eigenvalue j)
    (hupper :
      ∀ I, ∀ {i j : Prim.Idx d}, i < j →
        (∫ ω, (E.Y ω i -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) E.Y i) *
            (E.Y ω j -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) E.Y j) ∂
            Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) = 0)
    {k : Nat} (hk : k ≤ d) :
    E.preservedFrobSqOn q hq (Prim.LinearAlgebra.leadingIndexSet d k) ≤
      E.preservedFrobSqOn q hq (Prim.LinearAlgebra.trailingIndexSet d k) := by
  exact E.leadingIndexSet_frobSqOn_le_trailingIndexSet_frobSqOn_of_formula q hq
    (a ^ 2 * ∑ j, (E.profile.eigenvalue j) ^ (2 : Nat))
    (b ^ 2 - a ^ 2) hcoeff
    (fun I =>
      E.preservedFrobSqOn_eq_affine_selectedEigenSqSum_ofCenteredIntegralAndUpperCenteredIntegral
        q hq I a b (hdiag I) (hupper I))
    hk

/-- Stronger box centered-integral families directly imply principal-basis
leading-versus-trailing Frobenius comparison. -/
theorem leadingSet_frobSqOn_le_trailingSet_frobSqOn_ofCenteredIntegralAndUpperCenteredIntegral
    (q : ℝ) (hq : 0 ≤ q) (a b : ℝ) (hcoeff : b ^ 2 - a ^ 2 ≤ 0)
    (hdiag :
      ∀ I j,
        (∫ ω, (E.Y ω j -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) E.Y j) *
            (E.Y ω j -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) E.Y j) ∂
            Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) =
          (if j ∈ I then b else a) * E.profile.eigenvalue j)
    (hupper :
      ∀ I, ∀ {i j : Prim.Idx d}, i < j →
        (∫ ω, (E.Y ω i -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) E.Y i) *
            (E.Y ω j -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) E.Y j) ∂
            Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) = 0)
    (basis : Prim.LinearAlgebra.PrincipalBasisData d)
    (hbasis : ∀ i, basis.eigenvalue i = E.profile.eigenvalue i)
    {k : Nat} (hk : k ≤ d) :
    E.preservedFrobSqOn q hq (basis.leadingSet k) ≤
      E.preservedFrobSqOn q hq (basis.trailingSet k) := by
  exact E.leadingSet_frobSqOn_le_trailingSet_frobSqOn_of_formula q hq
    (a ^ 2 * ∑ j, (E.profile.eigenvalue j) ^ (2 : Nat))
    (b ^ 2 - a ^ 2) hcoeff
    (fun I =>
      E.preservedFrobSqOn_eq_affine_selectedEigenSqSum_ofCenteredIntegralAndUpperCenteredIntegral
        q hq I a b (hdiag I) (hupper I))
    basis hbasis hk

end EllipticalCore

end Prim.Elliptical
