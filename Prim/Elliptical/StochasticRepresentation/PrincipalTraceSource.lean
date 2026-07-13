import Prim.Proofs.BoxVolume.QuantileRadiusSource
import Prim.Elliptical.Core.CenteredFormula.IntegralDiagUpper.Basic
import Prim.Elliptical.Core.CenteredFormula.ProductDiagUpper.Basic
import Prim.Proofs.KDimensional.Core.Base.Comparisons
import Prim.Proofs.KDimensional.Core.Constructors.BoxDiagonal
import Prim.Proofs.KDimensional.Core.Constructors.TraceFormula

namespace Prim.Elliptical

open Prim.LinearAlgebra
open Prim.Proofs

noncomputable section

/--
A trace-only stochastic source for principal-coordinate boxes.

This is intentionally weaker than `StochasticTraceSource`: it proves the
principal-box trace sandwich without claiming a rotated objective theorem, so it
can be built from diagonal trace formulas alone.
-/
structure StochasticPrincipalTraceSource (d : Nat) where
  profile : KDimensionalProfile d
  k : Nat
  quantileSource : EllipticalCore.PrincipalCentralQuantileSource profile.core
  quantile_same_radius : profile.q = quantileSource.radius

namespace StochasticPrincipalTraceSource

variable {d : Nat}

def quantile (S : StochasticPrincipalTraceSource d) :
    PrincipalQuantileRadiusAssumption S.profile.core :=
  PrincipalQuantileRadiusAssumption.ofPrincipalCentralQuantileSource S.quantileSource

@[simp]
theorem quantile_radius (S : StochasticPrincipalTraceSource d) :
    S.quantile.radius = S.profile.q := by
  simpa [quantile] using S.quantile_same_radius.symm

def leadingPrincipalTrace (S : StochasticPrincipalTraceSource d) : Real :=
  S.profile.core.preservedTraceOn S.profile.q (leadingIndexSet d S.k)

def trailingPrincipalTrace (S : StochasticPrincipalTraceSource d) : Real :=
  S.profile.core.preservedTraceOn S.profile.q (trailingIndexSet d S.k)

def selectedPrincipalTrace (S : StochasticPrincipalTraceSource d)
    (I : Finset (Prim.Idx d)) : Real :=
  S.profile.core.preservedTraceOn S.profile.q I

def leadingQuantileTrace (S : StochasticPrincipalTraceSource d) : Real :=
  Prim.Probability.preservedTrace d S.profile.core.μ
    (S.quantile.Q.intervalEvent (leadingIndexSet d S.k)) S.profile.core.Y

def trailingQuantileTrace (S : StochasticPrincipalTraceSource d) : Real :=
  Prim.Probability.preservedTrace d S.profile.core.μ
    (S.quantile.Q.intervalEvent (trailingIndexSet d S.k)) S.profile.core.Y

def ofProfile (profile : KDimensionalProfile d) (k : Nat)
    (quantileSource : EllipticalCore.PrincipalCentralQuantileSource profile.core)
    (quantile_same_radius : profile.q = quantileSource.radius) :
    StochasticPrincipalTraceSource d :=
  { profile, k, quantileSource, quantile_same_radius }

def ofBoxDiagonalEntries (core : EllipticalCore d) (q a b : Real) (hq : 0 <= q)
    (hcoeff : b - a <= 0)
    (hentries :
      forall I,
        (core.principalBoxData q hq).PreservedCovarianceDiagonalEntries
          core.μ core.Y I)
    (hformula :
      forall I j, (hentries I).diagVal j =
        (if j ∈ I then b else a) * core.profile.eigenvalue j)
    (k : Nat)
    (quantileSource : EllipticalCore.PrincipalCentralQuantileSource core)
    (quantile_same_radius : q = quantileSource.radius) :
    StochasticPrincipalTraceSource d :=
  ofProfile
    (KDimensionalProfile.ofBoxDiagonalEntries core q a b hq hcoeff hentries hformula)
    k quantileSource quantile_same_radius

def ofPrincipalBoxTraceFormulaData {core : EllipticalCore d} {q : Real}
    {hq : 0 <= q}
    (P : EllipticalCore.PrincipalBoxTraceFormulaData core q hq)
    (k : Nat)
    (quantileSource : EllipticalCore.PrincipalCentralQuantileSource core)
    (quantile_same_radius : q = quantileSource.radius) :
    StochasticPrincipalTraceSource d :=
  ofProfile (KDimensionalProfile.ofPrincipalBoxTraceFormulaData P)
    k quantileSource quantile_same_radius

def ofPrincipalBoxCenteredProductMomentDiagFormula {core : EllipticalCore d}
    {q : Real} {hq : 0 <= q}
    (F : EllipticalCore.PrincipalBoxCenteredProductMomentDiagFormula core q hq)
    (k : Nat)
    (quantileSource : EllipticalCore.PrincipalCentralQuantileSource core)
    (quantile_same_radius : q = quantileSource.radius) :
    StochasticPrincipalTraceSource d :=
  ofProfile
    (KDimensionalProfile.ofPrincipalBoxCenteredProductMomentDiagFormula F)
    k quantileSource quantile_same_radius

def ofPrincipalBoxCenteredIntegralDiagFormula {core : EllipticalCore d}
    {q : Real} {hq : 0 <= q}
    (F : EllipticalCore.PrincipalBoxCenteredIntegralDiagFormula core q hq)
    (k : Nat)
    (quantileSource : EllipticalCore.PrincipalCentralQuantileSource core)
    (quantile_same_radius : q = quantileSource.radius) :
    StochasticPrincipalTraceSource d :=
  ofProfile
    (KDimensionalProfile.ofPrincipalBoxCenteredIntegralDiagFormula F)
    k quantileSource quantile_same_radius

def ofPrincipalBoxCenteredProductMomentDiagUpperFormula
    {core : EllipticalCore d} {q : Real} {hq : 0 <= q}
    (F : EllipticalCore.PrincipalBoxCenteredProductMomentDiagUpperFormula core q hq)
    (k : Nat)
    (quantileSource : EllipticalCore.PrincipalCentralQuantileSource core)
    (quantile_same_radius : q = quantileSource.radius) :
    StochasticPrincipalTraceSource d :=
  ofPrincipalBoxTraceFormulaData F.toTraceFormulaData
    k quantileSource quantile_same_radius

def ofPrincipalBoxCenteredIntegralDiagUpperFormula
    {core : EllipticalCore d} {q : Real} {hq : 0 <= q}
    (F : EllipticalCore.PrincipalBoxCenteredIntegralDiagUpperFormula core q hq)
    (k : Nat)
    (quantileSource : EllipticalCore.PrincipalCentralQuantileSource core)
    (quantile_same_radius : q = quantileSource.radius) :
    StochasticPrincipalTraceSource d :=
  ofPrincipalBoxTraceFormulaData F.toTraceFormulaData
    k quantileSource quantile_same_radius

theorem principalTrace_sandwich (S : StochasticPrincipalTraceSource d)
    (I : Finset (Prim.Idx d)) (hI : I.card = S.k) :
    S.leadingPrincipalTrace <= S.selectedPrincipalTrace I /\
      S.selectedPrincipalTrace I <= S.trailingPrincipalTrace := by
  simpa [leadingPrincipalTrace, selectedPrincipalTrace, trailingPrincipalTrace] using
    S.profile.trace_sandwich_of_card_eq hI

theorem principalTrace_sandwich_on_basis (S : StochasticPrincipalTraceSource d)
    (basis : Prim.LinearAlgebra.PrincipalBasisData d)
    (hbasis : forall i, basis.eigenvalue i = S.profile.core.profile.eigenvalue i)
    (I : Finset (Prim.Idx d)) (hI : I.card = S.k) :
    S.profile.core.preservedTraceOn S.profile.q (basis.leadingSet S.k) <=
        S.selectedPrincipalTrace I /\
      S.selectedPrincipalTrace I <=
        S.profile.core.preservedTraceOn S.profile.q (basis.trailingSet S.k) := by
  simpa [selectedPrincipalTrace] using
    S.profile.trace_sandwich_on_basis_of_card_eq basis hbasis hI

theorem leadingPrincipalTrace_le_trailingPrincipalTrace
    (S : StochasticPrincipalTraceSource d) (hk : S.k <= d) :
    S.leadingPrincipalTrace <= S.trailingPrincipalTrace := by
  simpa [leadingPrincipalTrace, trailingPrincipalTrace] using
    S.profile.leadingIndexSet_trace_le_trailingIndexSet_trace hk

theorem leadingQuantileTrace_eq_leadingPrincipalTrace
    (S : StochasticPrincipalTraceSource d) :
    S.leadingQuantileTrace = S.leadingPrincipalTrace := by
  calc
    S.leadingQuantileTrace =
        (S.profile.core.principalBoxData S.quantile.radius S.quantile.hradius).preservedTrace
          S.profile.core.μ S.profile.core.Y (leadingIndexSet d S.k) := by
      simpa [leadingQuantileTrace] using
        S.quantile.intervalPreservedTrace_eq_principalBoxData_preservedTrace
          (leadingIndexSet d S.k)
    _ = S.profile.core.preservedTraceOn S.quantile.radius
        (leadingIndexSet d S.k) := by
      exact (S.profile.core.preservedTraceOn_eq S.quantile.radius S.quantile.hradius
        (leadingIndexSet d S.k)).symm
    _ = S.leadingPrincipalTrace := by
      rw [S.quantile_radius]
      rfl

theorem trailingQuantileTrace_eq_trailingPrincipalTrace
    (S : StochasticPrincipalTraceSource d) :
    S.trailingQuantileTrace = S.trailingPrincipalTrace := by
  calc
    S.trailingQuantileTrace =
        (S.profile.core.principalBoxData S.quantile.radius S.quantile.hradius).preservedTrace
          S.profile.core.μ S.profile.core.Y (trailingIndexSet d S.k) := by
      simpa [trailingQuantileTrace] using
        S.quantile.intervalPreservedTrace_eq_principalBoxData_preservedTrace
          (trailingIndexSet d S.k)
    _ = S.profile.core.preservedTraceOn S.quantile.radius
        (trailingIndexSet d S.k) := by
      exact (S.profile.core.preservedTraceOn_eq S.quantile.radius S.quantile.hradius
        (trailingIndexSet d S.k)).symm
    _ = S.trailingPrincipalTrace := by
      rw [S.quantile_radius]
      rfl

theorem quantileTrace_sandwich (S : StochasticPrincipalTraceSource d)
    (I : Finset (Prim.Idx d)) (hI : I.card = S.k) :
    S.leadingQuantileTrace <= S.selectedPrincipalTrace I /\
      S.selectedPrincipalTrace I <= S.trailingQuantileTrace := by
  rw [S.leadingQuantileTrace_eq_leadingPrincipalTrace,
    S.trailingQuantileTrace_eq_trailingPrincipalTrace]
  exact S.principalTrace_sandwich I hI

theorem leadingQuantileTrace_le_trailingQuantileTrace
    (S : StochasticPrincipalTraceSource d) (hk : S.k <= d) :
    S.leadingQuantileTrace <= S.trailingQuantileTrace := by
  rw [S.leadingQuantileTrace_eq_leadingPrincipalTrace,
    S.trailingQuantileTrace_eq_trailingPrincipalTrace]
  exact S.leadingPrincipalTrace_le_trailingPrincipalTrace hk

end StochasticPrincipalTraceSource

end

end Prim.Elliptical
