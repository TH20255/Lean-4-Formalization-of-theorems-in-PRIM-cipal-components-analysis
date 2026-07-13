import Prim.Elliptical.StochasticRepresentation.PrincipalTraceSource
import Prim.Elliptical.StochasticRepresentation.PCACoordinate.Core

/-!
Fixed-cardinality PCA-coordinate endpoint source and theorem.

Unlike `StochasticPrincipalTraceSource`, this source asks for the affine trace
formula only on coordinate sets of the selected cardinality.  This is the
minimal assumption footprint used by the paper-facing endpoint theorem.
-/

namespace Prim.Elliptical

open Prim.LinearAlgebra
open Prim.Proofs
open scoped BigOperators

noncomputable section

/-- Source package for the fixed-cardinality PCA-coordinate endpoint theorem. -/
structure StochasticPCACoordinateEndpointSource (d : Nat) where
  core : PCACoordinateCore d
  q : Real
  k : Nat
  offset : Real
  coeff : Real
  coeff_nonpos : coeff <= 0
  trace_formula :
    forall I, I.card = k ->
      core.preservedTraceOn q I =
        offset + coeff * core.eigenSum I
  quantileSource : core.CentralQuantileSource
  quantile_same_radius : q = quantileSource.radius

namespace StochasticPCACoordinateEndpointSource

variable {d : Nat}

def quantile (S : StochasticPCACoordinateEndpointSource d) :
    S.core.CentralQuantileSource :=
  S.quantileSource

@[simp] theorem quantile_radius (S : StochasticPCACoordinateEndpointSource d) :
    S.quantile.radius = S.q := by
  simpa [quantile] using S.quantile_same_radius.symm

def leadingPrincipalTrace (S : StochasticPCACoordinateEndpointSource d) : Real :=
  S.core.preservedTraceOn S.q (leadingIndexSet d S.k)

def trailingPrincipalTrace (S : StochasticPCACoordinateEndpointSource d) : Real :=
  S.core.preservedTraceOn S.q (trailingIndexSet d S.k)

def selectedPrincipalTrace (S : StochasticPCACoordinateEndpointSource d)
    (I : Finset (Prim.Idx d)) : Real :=
  S.core.preservedTraceOn S.q I

def leadingQuantileTrace (S : StochasticPCACoordinateEndpointSource d) : Real :=
  Prim.Probability.preservedTrace d S.core.μ
    (S.quantile.toCentralQuantileBoxData.intervalEvent (leadingIndexSet d S.k)) S.core.Y

def trailingQuantileTrace (S : StochasticPCACoordinateEndpointSource d) : Real :=
  Prim.Probability.preservedTrace d S.core.μ
    (S.quantile.toCentralQuantileBoxData.intervalEvent (trailingIndexSet d S.k)) S.core.Y

/-- A selected set witnesses that the requested cardinality fits in the dimension. -/
theorem k_le_dimension (S : StochasticPCACoordinateEndpointSource d)
    (I : Finset (Prim.Idx d)) (hI : I.card = S.k) : S.k <= d := by
  rw [<- hI]
  simpa using Finset.card_le_card (Finset.subset_univ I)

/-- Fixed-cardinality trace sandwich in principal coordinates. -/
theorem principalTrace_sandwich
    (S : StochasticPCACoordinateEndpointSource d)
    (I : Finset (Prim.Idx d)) (hI : I.card = S.k) :
    S.leadingPrincipalTrace <= S.selectedPrincipalTrace I /\
      S.selectedPrincipalTrace I <= S.trailingPrincipalTrace := by
  have hk : S.k <= d := S.k_le_dimension I hI
  have hleading : (leadingIndexSet d S.k).card = S.k := leadingIndexSet_card hk
  have htrailing : (trailingIndexSet d S.k).card = S.k := trailingIndexSet_card hk
  constructor
  · rw [leadingPrincipalTrace, selectedPrincipalTrace,
      S.trace_formula (leadingIndexSet d S.k) hleading,
      S.trace_formula I hI]
    apply add_le_add_right
    apply mul_le_mul_of_nonpos_left _ S.coeff_nonpos
    simpa [PCACoordinateCore.eigenSum, leadingPartialSum] using
      (sum_le_leadingPartialSum_of_card_eq
        S.core.profile.eigenvalue S.core.profile.lambda_antitone hI)
  · rw [selectedPrincipalTrace, trailingPrincipalTrace,
      S.trace_formula I hI,
      S.trace_formula (trailingIndexSet d S.k) htrailing]
    apply add_le_add_right
    apply mul_le_mul_of_nonpos_left _ S.coeff_nonpos
    simpa [PCACoordinateCore.eigenSum, trailingPartialSum] using
      (trailingPartialSum_le_sum_of_card_eq
        S.core.profile.eigenvalue S.core.profile.lambda_antitone hI)

theorem leadingQuantileTrace_eq_leadingPrincipalTrace
    (S : StochasticPCACoordinateEndpointSource d) :
    S.leadingQuantileTrace = S.leadingPrincipalTrace := by
  calc
    S.leadingQuantileTrace =
        (S.core.principalBoxData S.quantile.radius S.quantile.hradius).preservedTrace
          S.core.μ S.core.Y (leadingIndexSet d S.k) := by
      unfold leadingQuantileTrace
      rw [S.quantile.intervalEvent_eq_peelSetEvent]
      exact S.core.preservedTraceOn_eq S.quantile.radius S.quantile.hradius
        (leadingIndexSet d S.k)
    _ = S.core.preservedTraceOn S.quantile.radius (leadingIndexSet d S.k) := by
      exact (S.core.preservedTraceOn_eq S.quantile.radius S.quantile.hradius
        (leadingIndexSet d S.k)).symm
    _ = S.leadingPrincipalTrace := by
      rw [S.quantile_radius]
      rfl

theorem trailingQuantileTrace_eq_trailingPrincipalTrace
    (S : StochasticPCACoordinateEndpointSource d) :
    S.trailingQuantileTrace = S.trailingPrincipalTrace := by
  calc
    S.trailingQuantileTrace =
        (S.core.principalBoxData S.quantile.radius S.quantile.hradius).preservedTrace
          S.core.μ S.core.Y (trailingIndexSet d S.k) := by
      unfold trailingQuantileTrace
      rw [S.quantile.intervalEvent_eq_peelSetEvent]
      exact S.core.preservedTraceOn_eq S.quantile.radius S.quantile.hradius
        (trailingIndexSet d S.k)
    _ = S.core.preservedTraceOn S.quantile.radius (trailingIndexSet d S.k) := by
      exact (S.core.preservedTraceOn_eq S.quantile.radius S.quantile.hradius
        (trailingIndexSet d S.k)).symm
    _ = S.trailingPrincipalTrace := by
      rw [S.quantile_radius]
      rfl

/-- Quantile-facing fixed-cardinality PCA-coordinate endpoint sandwich. -/
theorem endpointSandwich
    (S : StochasticPCACoordinateEndpointSource d)
    (I : Finset (Prim.Idx d)) (hI : I.card = S.k) :
    S.leadingQuantileTrace <= S.selectedPrincipalTrace I /\
      S.selectedPrincipalTrace I <= S.trailingQuantileTrace := by
  rw [S.leadingQuantileTrace_eq_leadingPrincipalTrace,
    S.trailingQuantileTrace_eq_trailingPrincipalTrace]
  exact S.principalTrace_sandwich I hI

end StochasticPCACoordinateEndpointSource

/-- Paper-facing theorem restricted by type to fixed-cardinality PCA-coordinate sets. -/
theorem stochasticPCACoordinateEndpointSource_endpointSandwich
    (S : StochasticPCACoordinateEndpointSource d)
    (I : Finset (Prim.Idx d)) (hI : I.card = S.k) :
    S.leadingQuantileTrace <= S.selectedPrincipalTrace I /\
      S.selectedPrincipalTrace I <= S.trailingQuantileTrace :=
  S.endpointSandwich I hI

end

end Prim.Elliptical
