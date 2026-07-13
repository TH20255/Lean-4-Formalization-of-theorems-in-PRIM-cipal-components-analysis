import Prim.Elliptical.Core.DiagonalCovariance.Basic
import Prim.Proofs.KDimensional.Core.Constructors.TraceFormula
import Prim.Proofs.KDimensional.Diagonal.Base

/-!
Shared stochastic diagonal profile and constructors from principal-box
formula packages.
-/

namespace Prim.Elliptical

open Prim.Proofs

noncomputable section

/-- Shared diagonal profile for stochastic-representation rotation targets. -/
structure StochasticDiagonalProfile (d : Nat) where
  core : EllipticalCore d
  radius : Real
  radius_nonneg : 0 <= radius
  diagonal : KDimensionalDiagonalProfile d
  same_core : diagonal.core = core
  same_radius : diagonal.q = radius

namespace StochasticDiagonalProfile

variable {d : Nat}

/--
View a central quantile source on the stochastic profile core as one on the
underlying diagonal profile core.
-/
noncomputable def diagonalQuantileSource
    (D : StochasticDiagonalProfile d)
    (quantileSource : EllipticalCore.PrincipalCentralQuantileSource D.core) :
    EllipticalCore.PrincipalCentralQuantileSource D.diagonal.core := by
  rw [D.same_core]
  exact quantileSource

@[simp] theorem diagonalQuantileSource_radius
    (D : StochasticDiagonalProfile d)
    (quantileSource : EllipticalCore.PrincipalCentralQuantileSource D.core) :
    (D.diagonalQuantileSource quantileSource).radius = quantileSource.radius := by
  cases D with
  | mk core radius radius_nonneg diagonal same_core same_radius =>
      cases same_core
      rfl

/-- Radius agreement transported to the underlying diagonal profile. -/
theorem diagonalQuantileSource_same_radius
    (D : StochasticDiagonalProfile d)
    (quantileSource : EllipticalCore.PrincipalCentralQuantileSource D.core)
    (same_radius : D.radius = quantileSource.radius) :
    D.diagonal.q = (D.diagonalQuantileSource quantileSource).radius := by
  rw [D.diagonalQuantileSource_radius]
  exact D.same_radius.trans same_radius

/-- Build a stochastic diagonal profile from an already packaged diagonal profile. -/
def ofKDimensionalDiagonalProfile
    (diagonal : KDimensionalDiagonalProfile d) (hq : 0 <= diagonal.q) :
    StochasticDiagonalProfile d where
  core := diagonal.core
  radius := diagonal.q
  radius_nonneg := hq
  diagonal := diagonal
  same_core := rfl
  same_radius := rfl

/-- Build the shared stochastic diagonal profile from a centered-product package. -/
def ofPrincipalBoxCenteredProductMomentDiagUpperFormula
    (core : EllipticalCore d) (q : Real) (hq : 0 <= q)
    (F : EllipticalCore.PrincipalBoxCenteredProductMomentDiagUpperFormula core q hq) :
    StochasticDiagonalProfile d :=
  let base := KDimensionalProfile.ofPrincipalBoxCenteredProductMomentDiagFormula F.diag
  { core := core
    radius := q
    radius_nonneg := hq
    diagonal :=
      KDimensionalDiagonalProfile.ofBoxCenteredProductMomentAndUpperCenteredProductMoment
        base F.diag.a F.diag.b hq F.diag.formula F.upper.formula
    same_core := by
      rfl
    same_radius := by
      rfl }

@[simp] theorem ofPrincipalBoxCenteredProductMomentDiagUpperFormula_diagonal_a
    {core : EllipticalCore d} {q : Real} {hq : 0 <= q}
    (F : EllipticalCore.PrincipalBoxCenteredProductMomentDiagUpperFormula core q hq) :
    (ofPrincipalBoxCenteredProductMomentDiagUpperFormula core q hq F).diagonal.a =
      F.diag.a := by
  rfl

@[simp] theorem ofPrincipalBoxCenteredProductMomentDiagUpperFormula_diagonal_b
    {core : EllipticalCore d} {q : Real} {hq : 0 <= q}
    (F : EllipticalCore.PrincipalBoxCenteredProductMomentDiagUpperFormula core q hq) :
    (ofPrincipalBoxCenteredProductMomentDiagUpperFormula core q hq F).diagonal.b =
      F.diag.b := by
  rfl

@[simp] theorem ofPrincipalBoxCenteredProductMomentDiagUpperFormula_diagonal_coeff
    {core : EllipticalCore d} {q : Real} {hq : 0 <= q}
    (F : EllipticalCore.PrincipalBoxCenteredProductMomentDiagUpperFormula core q hq) :
    (ofPrincipalBoxCenteredProductMomentDiagUpperFormula core q hq F).diagonal.b -
        (ofPrincipalBoxCenteredProductMomentDiagUpperFormula core q hq F).diagonal.a =
      F.diag.b - F.diag.a := by
  rfl

/-- Inherit the coefficient sign from a centered-product diagonal+upper package. -/
theorem ofPrincipalBoxCenteredProductMomentDiagUpperFormula_coeff_nonpos
    {core : EllipticalCore d} {q : Real} {hq : 0 <= q}
    (F : EllipticalCore.PrincipalBoxCenteredProductMomentDiagUpperFormula core q hq) :
    (ofPrincipalBoxCenteredProductMomentDiagUpperFormula core q hq F).diagonal.b -
        (ofPrincipalBoxCenteredProductMomentDiagUpperFormula core q hq F).diagonal.a <= 0 := by
  simpa [ofPrincipalBoxCenteredProductMomentDiagUpperFormula] using F.diag.coeff_nonpos

/-- Build the shared stochastic diagonal profile from a centered-integral package. -/
def ofPrincipalBoxCenteredIntegralDiagUpperFormula
    (core : EllipticalCore d) (q : Real) (hq : 0 <= q)
    (F : EllipticalCore.PrincipalBoxCenteredIntegralDiagUpperFormula core q hq) :
    StochasticDiagonalProfile d :=
  let base := KDimensionalProfile.ofPrincipalBoxCenteredIntegralDiagFormula F.diag
  { core := core
    radius := q
    radius_nonneg := hq
    diagonal :=
      KDimensionalDiagonalProfile.ofBoxCenteredIntegralAndUpperCenteredIntegral
        base F.diag.a F.diag.b hq F.diag.formula F.upper.formula
    same_core := by
      rfl
    same_radius := by
      rfl }

@[simp] theorem ofPrincipalBoxCenteredIntegralDiagUpperFormula_diagonal_a
    {core : EllipticalCore d} {q : Real} {hq : 0 <= q}
    (F : EllipticalCore.PrincipalBoxCenteredIntegralDiagUpperFormula core q hq) :
    (ofPrincipalBoxCenteredIntegralDiagUpperFormula core q hq F).diagonal.a =
      F.diag.a := by
  rfl

@[simp] theorem ofPrincipalBoxCenteredIntegralDiagUpperFormula_diagonal_b
    {core : EllipticalCore d} {q : Real} {hq : 0 <= q}
    (F : EllipticalCore.PrincipalBoxCenteredIntegralDiagUpperFormula core q hq) :
    (ofPrincipalBoxCenteredIntegralDiagUpperFormula core q hq F).diagonal.b =
      F.diag.b := by
  rfl

@[simp] theorem ofPrincipalBoxCenteredIntegralDiagUpperFormula_diagonal_coeff
    {core : EllipticalCore d} {q : Real} {hq : 0 <= q}
    (F : EllipticalCore.PrincipalBoxCenteredIntegralDiagUpperFormula core q hq) :
    (ofPrincipalBoxCenteredIntegralDiagUpperFormula core q hq F).diagonal.b -
        (ofPrincipalBoxCenteredIntegralDiagUpperFormula core q hq F).diagonal.a =
      F.diag.b - F.diag.a := by
  rfl

/-- Build the shared stochastic diagonal profile from one diagonal covariance family. -/
def ofPrincipalBoxDiagonalCovarianceFamily
    (core : EllipticalCore d) (q : Real) (hq : 0 <= q)
    (F : EllipticalCore.PrincipalBoxDiagonalCovarianceFamily core q hq) :
    StochasticDiagonalProfile d :=
  ofPrincipalBoxCenteredProductMomentDiagUpperFormula
    core q hq F.toProductMomentDiagUpperFormula

@[simp] theorem ofPrincipalBoxDiagonalCovarianceFamily_diagonal_a
    {core : EllipticalCore d} {q : Real} {hq : 0 <= q}
    (F : EllipticalCore.PrincipalBoxDiagonalCovarianceFamily core q hq) :
    (ofPrincipalBoxDiagonalCovarianceFamily core q hq F).diagonal.a = F.a := by
  rfl

@[simp] theorem ofPrincipalBoxDiagonalCovarianceFamily_diagonal_b
    {core : EllipticalCore d} {q : Real} {hq : 0 <= q}
    (F : EllipticalCore.PrincipalBoxDiagonalCovarianceFamily core q hq) :
    (ofPrincipalBoxDiagonalCovarianceFamily core q hq F).diagonal.b = F.b := by
  rfl

@[simp] theorem ofPrincipalBoxDiagonalCovarianceFamily_diagonal_coeff
    {core : EllipticalCore d} {q : Real} {hq : 0 <= q}
    (F : EllipticalCore.PrincipalBoxDiagonalCovarianceFamily core q hq) :
    (ofPrincipalBoxDiagonalCovarianceFamily core q hq F).diagonal.b -
        (ofPrincipalBoxDiagonalCovarianceFamily core q hq F).diagonal.a =
      F.b - F.a := by
  rfl

/-- Inherit the coefficient sign needed by rotated formula blocks. -/
theorem ofPrincipalBoxDiagonalCovarianceFamily_coeff_nonpos
    {core : EllipticalCore d} {q : Real} {hq : 0 <= q}
    (F : EllipticalCore.PrincipalBoxDiagonalCovarianceFamily core q hq) :
    (ofPrincipalBoxDiagonalCovarianceFamily core q hq F).diagonal.b -
        (ofPrincipalBoxDiagonalCovarianceFamily core q hq F).diagonal.a <= 0 := by
  simpa [ofPrincipalBoxDiagonalCovarianceFamily] using
    ofPrincipalBoxCenteredProductMomentDiagUpperFormula_coeff_nonpos
      F.toProductMomentDiagUpperFormula

end StochasticDiagonalProfile

end

end Prim.Elliptical
