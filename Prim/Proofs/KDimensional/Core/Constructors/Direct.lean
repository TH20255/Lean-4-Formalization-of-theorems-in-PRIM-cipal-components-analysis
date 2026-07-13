import Prim.Elliptical.Core.TraceFormula.Base.Affine
import Prim.Proofs.KDimensional.Core.Base.Basic

namespace Prim.Proofs

open scoped BigOperators
open Prim.Elliptical

/--
Construct a `k`-dimensional trace profile directly from box-event trace-only
diagonal entries.

This is the lightest fixed-cardinality trace input after the analytic stage:
off-diagonal covariance information is not needed for the trace chain.
-/
noncomputable def KDimensionalProfile.ofBoxDiagonalEntries
    {d : Nat} (core : EllipticalCore d) (q a b : ℝ) (hq : 0 ≤ q)
    (hcoeff : b - a ≤ 0)
    (hentries :
      ∀ I,
        (core.principalBoxData q hq).PreservedCovarianceDiagonalEntries
          core.μ core.Y I)
    (hformula :
      ∀ I j, (hentries I).diagVal j =
        (if j ∈ I then b else a) * core.profile.eigenvalue j) :
    KDimensionalProfile d where
  core := core
  q := q
  offset := a * ∑ j, core.profile.eigenvalue j
  coeff := b - a
  coeff_nonpos := hcoeff
  trace_formula := by
    intro I
    let B := core.principalBoxData q hq
    calc
      core.preservedTraceOn q I = B.preservedTrace core.μ core.Y I := by
        rw [EllipticalCore.preservedTraceOn_eq (E := core) q hq I]
      _ = ∑ j, (hentries I).diagVal j := by
        exact (hentries I).preservedTrace_eq_sum_diagVal
      _ = ∑ j, ((if j ∈ I then b else a) * core.profile.eigenvalue j) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        exact hformula I j
      _ = a * ∑ j, core.profile.eigenvalue j + (b - a) * eigenSum core I := by
        simp_rw [show ∀ j : Prim.Idx d,
            (if j ∈ I then b else a) * core.profile.eigenvalue j =
              a * core.profile.eigenvalue j +
                (b - a) * if j ∈ I then core.profile.eigenvalue j else 0
            from fun j => by split_ifs <;> ring,
          Finset.sum_add_distrib, ← Finset.mul_sum]
        have hsum :
            (∑ j, if j ∈ I then core.profile.eigenvalue j else 0) =
              eigenSum core I := by
          rw [eigenSum]
          exact Finset.sum_ite_mem_eq I (fun j => core.profile.eigenvalue j)
        simp [hsum]
      _ = (a * ∑ j, core.profile.eigenvalue j) + (b - a) * eigenSum core I := by
        ring

/--
Construct a `k`-dimensional trace profile directly from box-conditioned
diagonal named centered-product formulas.
-/
noncomputable def KDimensionalProfile.ofBoxCenteredProductMomentDiag
    {d : Nat} (core : EllipticalCore d) (q a b : ℝ) (hq : 0 ≤ q)
    (hcoeff : b - a ≤ 0)
    (hdiag :
      ∀ I j,
        (core.principalBoxData q hq).preservedCenteredProductMoment
          core.μ core.Y I j j =
            (if j ∈ I then b else a) * core.profile.eigenvalue j) :
    KDimensionalProfile d where
  core := core
  q := q
  offset := a * ∑ j, core.profile.eigenvalue j
  coeff := b - a
  coeff_nonpos := hcoeff
  trace_formula := by
    intro I
    exact core.preservedTraceOn_eq_affine_eigenSum_ofCenteredProductMomentDiag
      q hq I a b (hdiag I)

/--
Construct a `k`-dimensional trace profile directly from box-conditioned
diagonal centered-integral formulas.
-/
noncomputable def KDimensionalProfile.ofBoxCenteredIntegralDiag
    {d : Nat} (core : EllipticalCore d) (q a b : ℝ) (hq : 0 ≤ q)
    (hcoeff : b - a ≤ 0)
    (hdiag :
      ∀ I j,
        (∫ ω,
            (core.Y ω j -
                Prim.Probability.meanVec d
                  (Prim.Probability.condOn core.μ
                    ((core.principalBoxData q hq).event core.Y I))
                  core.Y j) *
              (core.Y ω j -
                Prim.Probability.meanVec d
                  (Prim.Probability.condOn core.μ
                    ((core.principalBoxData q hq).event core.Y I))
                  core.Y j)
          ∂ Prim.Probability.condOn core.μ
              ((core.principalBoxData q hq).event core.Y I)) =
          (if j ∈ I then b else a) * core.profile.eigenvalue j) :
    KDimensionalProfile d where
  core := core
  q := q
  offset := a * ∑ j, core.profile.eigenvalue j
  coeff := b - a
  coeff_nonpos := hcoeff
  trace_formula := by
    intro I
    exact core.preservedTraceOn_eq_affine_eigenSum_ofCenteredIntegralDiag
      q hq I a b (hdiag I)

/--
Construct a `k`-dimensional trace profile directly from box-conditioned named
centered product moments together with upper-triangular vanishing.
-/
noncomputable def KDimensionalProfile.ofBoxCenteredProductMomentAndUpperCenteredProductMoment
    {d : Nat} (core : EllipticalCore d) (q a b : ℝ) (hq : 0 ≤ q)
    (hcoeff : b - a ≤ 0)
    (hdiag :
      ∀ I j,
        (core.principalBoxData q hq).preservedCenteredProductMoment
          core.μ core.Y I j j =
            (if j ∈ I then b else a) * core.profile.eigenvalue j)
    (_hupper :
      ∀ I {j l : Prim.Idx d}, j < l →
        (core.principalBoxData q hq).preservedCenteredProductMoment
          core.μ core.Y I j l = 0) :
    KDimensionalProfile d :=
  KDimensionalProfile.ofBoxCenteredProductMomentDiag core q a b hq hcoeff hdiag

/--
Construct a `k`-dimensional trace profile directly from box-conditioned
centered integrals together with upper-triangular vanishing.
-/
noncomputable def KDimensionalProfile.ofBoxCenteredIntegralAndUpperCenteredIntegral
    {d : Nat} (core : EllipticalCore d) (q a b : ℝ) (hq : 0 ≤ q)
    (hcoeff : b - a ≤ 0)
    (hdiag :
      ∀ I j,
        (∫ ω,
            (core.Y ω j -
                Prim.Probability.meanVec d
                  (Prim.Probability.condOn core.μ
                    ((core.principalBoxData q hq).event core.Y I))
                  core.Y j) *
              (core.Y ω j -
                Prim.Probability.meanVec d
                  (Prim.Probability.condOn core.μ
                    ((core.principalBoxData q hq).event core.Y I))
                  core.Y j)
          ∂ Prim.Probability.condOn core.μ
              ((core.principalBoxData q hq).event core.Y I)) =
          (if j ∈ I then b else a) * core.profile.eigenvalue j)
    (_hupper :
      ∀ I {j l : Prim.Idx d}, j < l →
        (∫ ω,
            (core.Y ω j -
                Prim.Probability.meanVec d
                  (Prim.Probability.condOn core.μ
                    ((core.principalBoxData q hq).event core.Y I))
                  core.Y j) *
              (core.Y ω l -
                Prim.Probability.meanVec d
                  (Prim.Probability.condOn core.μ
                    ((core.principalBoxData q hq).event core.Y I))
                  core.Y l)
          ∂ Prim.Probability.condOn core.μ
              ((core.principalBoxData q hq).event core.Y I)) = 0) :
    KDimensionalProfile d :=
  KDimensionalProfile.ofBoxCenteredIntegralDiag core q a b hq hcoeff hdiag

end Prim.Proofs
