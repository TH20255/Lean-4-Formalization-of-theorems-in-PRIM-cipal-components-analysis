import Prim.Proofs.KDimensional.Core.Base.Comparisons
import Prim.Proofs.KDimensional.Core.Constructors.Direct

namespace Prim.Proofs

open scoped BigOperators
open Prim.Elliptical

/--
Direct explicit affine trace formula from box-event trace-only diagonal
entries.
-/
theorem KDimensionalProfile.preservedTraceOn_eq_affine_eigenSum_ofBoxDiagonalEntries
    {d : Nat} (core : EllipticalCore d) (q a b : ℝ) (hq : 0 ≤ q)
    (hcoeff : b - a ≤ 0)
    (hentries :
      ∀ I,
        (core.principalBoxData q hq).PreservedCovarianceDiagonalEntries
          core.μ core.Y I)
    (hformula :
      ∀ I j, (hentries I).diagVal j =
        (if j ∈ I then b else a) * core.profile.eigenvalue j)
    (I : Finset (Prim.Idx d)) :
    core.preservedTraceOn q I =
      a * ∑ j, core.profile.eigenvalue j + (b - a) * eigenSum core I := by
  simpa using
    (KDimensionalProfile.ofBoxDiagonalEntries
      core q a b hq hcoeff hentries hformula).trace_formula I

/-- Direct canonical leading-set trace anti-monotonicity from box-event
trace-only diagonal entries. -/
theorem KDimensionalProfile.preservedTraceOn_leadingIndexSet_anti_mono_ofBoxDiagonalEntries
    {d : Nat} (core : EllipticalCore d) (q a b : ℝ) (hq : 0 ≤ q)
    (hcoeff : b - a ≤ 0)
    (hentries :
      ∀ I,
        (core.principalBoxData q hq).PreservedCovarianceDiagonalEntries
          core.μ core.Y I)
    (hformula :
      ∀ I j, (hentries I).diagVal j =
        (if j ∈ I then b else a) * core.profile.eigenvalue j)
    {k l : Nat} (hkl : k ≤ l) :
    core.preservedTraceOn q (Prim.LinearAlgebra.leadingIndexSet d l) ≤
      core.preservedTraceOn q (Prim.LinearAlgebra.leadingIndexSet d k) := by
  let P : KDimensionalProfile d :=
    KDimensionalProfile.ofBoxDiagonalEntries core q a b hq hcoeff hentries hformula
  exact P.preservedTraceOn_leadingIndexSet_anti_mono hkl

/-- Direct canonical trailing-set trace anti-monotonicity from box-event
trace-only diagonal entries. -/
theorem KDimensionalProfile.preservedTraceOn_trailingIndexSet_anti_mono_ofBoxDiagonalEntries
    {d : Nat} (core : EllipticalCore d) (q a b : ℝ) (hq : 0 ≤ q)
    (hcoeff : b - a ≤ 0)
    (hentries :
      ∀ I,
        (core.principalBoxData q hq).PreservedCovarianceDiagonalEntries
          core.μ core.Y I)
    (hformula :
      ∀ I j, (hentries I).diagVal j =
        (if j ∈ I then b else a) * core.profile.eigenvalue j)
    {k l : Nat} (hkl : k ≤ l) :
    core.preservedTraceOn q (Prim.LinearAlgebra.trailingIndexSet d l) ≤
      core.preservedTraceOn q (Prim.LinearAlgebra.trailingIndexSet d k) := by
  let P : KDimensionalProfile d :=
    KDimensionalProfile.ofBoxDiagonalEntries core q a b hq hcoeff hentries hformula
  exact P.preservedTraceOn_trailingIndexSet_anti_mono hkl

/-- Direct principal-basis leading-set trace anti-monotonicity from box-event
trace-only diagonal entries. -/
theorem KDimensionalProfile.preservedTraceOn_leadingSet_anti_mono_ofBoxDiagonalEntries
    {d : Nat} (core : EllipticalCore d) (q a b : ℝ) (hq : 0 ≤ q)
    (hcoeff : b - a ≤ 0)
    (hentries :
      ∀ I,
        (core.principalBoxData q hq).PreservedCovarianceDiagonalEntries
          core.μ core.Y I)
    (hformula :
      ∀ I j, (hentries I).diagVal j =
        (if j ∈ I then b else a) * core.profile.eigenvalue j)
    (basis : Prim.LinearAlgebra.PrincipalBasisData d)
    (hbasis : ∀ i, basis.eigenvalue i = core.profile.eigenvalue i)
    {k l : Nat} (hkl : k ≤ l) :
    core.preservedTraceOn q (basis.leadingSet l) ≤
      core.preservedTraceOn q (basis.leadingSet k) := by
  let P : KDimensionalProfile d :=
    KDimensionalProfile.ofBoxDiagonalEntries core q a b hq hcoeff hentries hformula
  exact P.preservedTraceOn_leadingSet_anti_mono basis hbasis hkl

/-- Direct principal-basis trailing-set trace anti-monotonicity from box-event
trace-only diagonal entries. -/
theorem KDimensionalProfile.preservedTraceOn_trailingSet_anti_mono_ofBoxDiagonalEntries
    {d : Nat} (core : EllipticalCore d) (q a b : ℝ) (hq : 0 ≤ q)
    (hcoeff : b - a ≤ 0)
    (hentries :
      ∀ I,
        (core.principalBoxData q hq).PreservedCovarianceDiagonalEntries
          core.μ core.Y I)
    (hformula :
      ∀ I j, (hentries I).diagVal j =
        (if j ∈ I then b else a) * core.profile.eigenvalue j)
    (basis : Prim.LinearAlgebra.PrincipalBasisData d)
    (hbasis : ∀ i, basis.eigenvalue i = core.profile.eigenvalue i)
    {k l : Nat} (hkl : k ≤ l) :
    core.preservedTraceOn q (basis.trailingSet l) ≤
      core.preservedTraceOn q (basis.trailingSet k) := by
  let P : KDimensionalProfile d :=
    KDimensionalProfile.ofBoxDiagonalEntries core q a b hq hcoeff hentries hformula
  exact P.preservedTraceOn_trailingSet_anti_mono basis hbasis hkl

/-- Direct fixed-cardinality trace sandwich from box-event trace-only diagonal
entries. -/
theorem KDimensionalProfile.trace_sandwich_of_card_eq_ofBoxDiagonalEntries
    {d : Nat} (core : EllipticalCore d) (q a b : ℝ) (hq : 0 ≤ q)
    (hcoeff : b - a ≤ 0)
    (hentries :
      ∀ I,
        (core.principalBoxData q hq).PreservedCovarianceDiagonalEntries
          core.μ core.Y I)
    (hformula :
      ∀ I j, (hentries I).diagVal j =
        (if j ∈ I then b else a) * core.profile.eigenvalue j)
    {k : Nat} {I : Finset (Prim.Idx d)} (hI : I.card = k) :
    core.preservedTraceOn q (Prim.LinearAlgebra.leadingIndexSet d k) ≤
        core.preservedTraceOn q I ∧
      core.preservedTraceOn q I ≤
        core.preservedTraceOn q (Prim.LinearAlgebra.trailingIndexSet d k) := by
  let P : KDimensionalProfile d :=
    KDimensionalProfile.ofBoxDiagonalEntries core q a b hq hcoeff hentries hformula
  exact P.trace_sandwich_of_card_eq hI

/-- Direct principal-basis fixed-cardinality trace sandwich from box-event
trace-only diagonal entries. -/
theorem KDimensionalProfile.trace_sandwich_on_basis_of_card_eq_ofBoxDiagonalEntries
    {d : Nat} (core : EllipticalCore d) (q a b : ℝ) (hq : 0 ≤ q)
    (hcoeff : b - a ≤ 0)
    (hentries :
      ∀ I,
        (core.principalBoxData q hq).PreservedCovarianceDiagonalEntries
          core.μ core.Y I)
    (hformula :
      ∀ I j, (hentries I).diagVal j =
        (if j ∈ I then b else a) * core.profile.eigenvalue j)
    (basis : Prim.LinearAlgebra.PrincipalBasisData d)
    (hbasis : ∀ i, basis.eigenvalue i = core.profile.eigenvalue i)
    {k : Nat} {I : Finset (Prim.Idx d)} (hI : I.card = k) :
    core.preservedTraceOn q (basis.leadingSet k) ≤
        core.preservedTraceOn q I ∧
      core.preservedTraceOn q I ≤
        core.preservedTraceOn q (basis.trailingSet k) := by
  let P : KDimensionalProfile d :=
    KDimensionalProfile.ofBoxDiagonalEntries core q a b hq hcoeff hentries hformula
  exact P.trace_sandwich_on_basis_of_card_eq basis hbasis hI

end Prim.Proofs
