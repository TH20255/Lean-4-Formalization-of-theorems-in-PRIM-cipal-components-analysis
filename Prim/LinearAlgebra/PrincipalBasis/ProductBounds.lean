import Prim.LinearAlgebra.Majorization.Finite
import Prim.LinearAlgebra.PrincipalBasis.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Prim.LinearAlgebra

open scoped BigOperators

namespace PrincipalBasisData

variable {d k : Nat} (B : PrincipalBasisData d)

/-- Logarithmic profile whose selected sums encode square-root eigenvalue products. -/
noncomputable def logEigenSqrt (i : Prim.Idx d) : Real :=
  Real.log (Real.sqrt (B.eigenvalue i))

/-- A strictly positive ordered spectrum has an antitone logarithmic square-root profile. -/
theorem logEigenSqrt_antitone (hpos : forall i, 0 < B.eigenvalue i) :
    Antitone B.logEigenSqrt := by
  intro i j hij
  exact Real.log_le_log (Real.sqrt_pos.2 (hpos j))
    (Real.sqrt_le_sqrt (B.lambda_antitone hij))

/-- A positive selected square-root product is the exponential of its logarithmic sum. -/
theorem selectedEigenSqrtProd_eq_exp_sum_logEigenSqrt
    (hpos : forall i, 0 < B.eigenvalue i)
    (I : Finset (Prim.Idx d)) :
    B.selectedEigenSqrtProd I = Real.exp (Finset.sum I B.logEigenSqrt) := by
  rw [Real.exp_sum]
  unfold selectedEigenSqrtProd
  apply Finset.prod_congr rfl
  intro i _hi
  exact (Real.exp_log (Real.sqrt_pos.2 (hpos i))).symm

/-- Among fixed-cardinality coordinate sets, the trailing set minimizes the square-root product. -/
theorem selectedEigenSqrtProd_trailingSet_le_of_card_eq
    (hpos : forall i, 0 < B.eigenvalue i)
    {I : Finset (Prim.Idx d)} (hI : I.card = k) :
    B.selectedEigenSqrtProd (B.trailingSet k) <= B.selectedEigenSqrtProd I := by
  rw [B.selectedEigenSqrtProd_eq_exp_sum_logEigenSqrt hpos,
    B.selectedEigenSqrtProd_eq_exp_sum_logEigenSqrt hpos]
  apply Real.exp_le_exp.mpr
  simpa [trailingPartialSum, B.trailingSet_eq_trailingIndexSet] using
    trailingPartialSum_le_sum_of_card_eq B.logEigenSqrt
      (B.logEigenSqrt_antitone hpos) hI

/-- Among fixed-cardinality coordinate sets, the leading set maximizes the square-root product. -/
theorem selectedEigenSqrtProd_le_leadingSet_of_card_eq
    (hpos : forall i, 0 < B.eigenvalue i)
    {I : Finset (Prim.Idx d)} (hI : I.card = k) :
    B.selectedEigenSqrtProd I <= B.selectedEigenSqrtProd (B.leadingSet k) := by
  rw [B.selectedEigenSqrtProd_eq_exp_sum_logEigenSqrt hpos,
    B.selectedEigenSqrtProd_eq_exp_sum_logEigenSqrt hpos]
  apply Real.exp_le_exp.mpr
  simpa [leadingPartialSum, B.leadingSet_eq_leadingIndexSet] using
    sum_le_leadingPartialSum_of_card_eq B.logEigenSqrt
      (B.logEigenSqrt_antitone hpos) hI

/-- Fixed-cardinality square-root products lie between trailing and leading endpoints. -/
theorem selectedEigenSqrtProd_endpointSandwich
    (hpos : forall i, 0 < B.eigenvalue i)
    {I : Finset (Prim.Idx d)} (hI : I.card = k) :
    B.selectedEigenSqrtProd (B.trailingSet k) <= B.selectedEigenSqrtProd I /\
      B.selectedEigenSqrtProd I <= B.selectedEigenSqrtProd (B.leadingSet k) :=
  ⟨B.selectedEigenSqrtProd_trailingSet_le_of_card_eq hpos hI,
    B.selectedEigenSqrtProd_le_leadingSet_of_card_eq hpos hI⟩

end PrincipalBasisData

end Prim.LinearAlgebra
