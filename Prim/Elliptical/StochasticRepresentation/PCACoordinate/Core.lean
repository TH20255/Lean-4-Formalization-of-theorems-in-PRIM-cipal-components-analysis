import Prim.Elliptical.Core.BoxOps.Metrics
import Prim.Probability.QuantileBox.Quantile

/-!
Distribution-agnostic stochastic data in principal coordinates.

Unlike `EllipticalCore`, this interface does not assume a radial/angular
factorization.  It is the common owner for coordinate-selection arguments that
use only the law of `Y`, its ordered principal spectrum, and central boxes.
-/

open scoped BigOperators
open MeasureTheory

namespace Prim.Elliptical

noncomputable section

/-- Minimal stochastic interface for PCA-coordinate conditioning arguments. -/
structure PCACoordinateCore (d : Nat) where
  Ω : Type
  instMeasurableSpace : MeasurableSpace Ω
  μ : Measure Ω
  Y : Ω -> Prim.Vec d
  profile : PrincipalProfile d
  measurable_Y : Measurable Y

attribute [instance] PCACoordinateCore.instMeasurableSpace

namespace PCACoordinateCore

variable {d : Nat} (E : PCACoordinateCore d)

/-- Sum of principal eigenvalues over one coordinate set. -/
def eigenSum (I : Finset (Prim.Idx d)) : Real :=
  Finset.sum I E.profile.eigenvalue

/-- Coordinate half-widths obtained by scaling one standardized radius. -/
noncomputable def halfWidth (q : Real) : Prim.Idx d -> Real :=
  fun i => Real.sqrt (E.profile.eigenvalue i) * q

/-- Central-box data at a standardized coordinate radius. -/
noncomputable def principalBoxData (q : Real) (hq : 0 <= q) :
    Prim.Probability.CentralBoxData d where
  alpha := q
  q := E.halfWidth q
  q_nonneg := fun _ => mul_nonneg (Real.sqrt_nonneg _) hq

/-- Simultaneous central conditioning event on a finite coordinate set. -/
def peelSetEvent (q : Real) (I : Finset (Prim.Idx d)) : Set E.Ω :=
  Prim.Probability.peelEvent d E.Y (E.halfWidth q) I

/-- Conditional covariance trace on a principal-coordinate box. -/
noncomputable def preservedTraceOn (q : Real) (I : Finset (Prim.Idx d)) : Real :=
  Prim.Probability.preservedTrace d E.μ (E.peelSetEvent q I) E.Y

/-- Conditional covariance Frobenius square on a principal-coordinate box. -/
noncomputable def preservedFrobSqOn
    (q : Real) (hq : 0 <= q) (I : Finset (Prim.Idx d)) : Real :=
  (E.principalBoxData q hq).preservedFrobSq E.μ E.Y I

@[simp] theorem principalBoxData_event_eq_peelSetEvent
    (q : Real) (hq : 0 <= q) (I : Finset (Prim.Idx d)) :
    (E.principalBoxData q hq).event E.Y I = E.peelSetEvent q I := rfl

@[simp] theorem preservedTraceOn_eq
    (q : Real) (hq : 0 <= q) (I : Finset (Prim.Idx d)) :
    E.preservedTraceOn q I =
      (E.principalBoxData q hq).preservedTrace E.μ E.Y I := by
  rw [preservedTraceOn, Prim.Probability.CentralBoxData.preservedTrace]
  rw [E.principalBoxData_event_eq_peelSetEvent q hq I]

/-- Affine trace formula from diagonal centered conditional moments. -/
theorem preservedTraceOn_eq_affine_eigenSum_ofCenteredProductMomentDiag
    (q : Real) (hq : 0 <= q) (I : Finset (Prim.Idx d)) (a b : Real)
    (hdiag :
      forall i,
        (E.principalBoxData q hq).preservedCenteredProductMoment E.μ E.Y I i i =
          (if i ∈ I then b else a) * E.profile.eigenvalue i) :
    E.preservedTraceOn q I =
      a * (Finset.sum Finset.univ E.profile.eigenvalue) +
        (b - a) * E.eigenSum I := by
  calc
    E.preservedTraceOn q I =
        Finset.sum Finset.univ
          (fun i => (if i ∈ I then b else a) * E.profile.eigenvalue i) := by
      rw [E.preservedTraceOn_eq q hq I]
      rw [(E.principalBoxData q hq).preservedTrace_eq_sum_diag]
      apply Finset.sum_congr rfl
      intro i _
      rw [(E.principalBoxData q hq).preservedCov_eq_centeredProductMoment]
      exact hdiag i
    _ = a * (Finset.sum Finset.univ E.profile.eigenvalue) +
          (b - a) * E.eigenSum I := by
      simp_rw [show forall j : Prim.Idx d,
          (if j ∈ I then b else a) * E.profile.eigenvalue j =
            a * E.profile.eigenvalue j +
              (b - a) * if j ∈ I then E.profile.eigenvalue j else 0
          from fun j => by split_ifs <;> ring,
        Finset.sum_add_distrib, <- Finset.mul_sum]
      have hsum :
          (Finset.sum Finset.univ
            (fun j => if j ∈ I then E.profile.eigenvalue j else 0)) =
            E.eigenSum I := by
        exact Finset.sum_ite_mem_eq I E.profile.eigenvalue
      rw [hsum]

/-- Scalar-radius central quantile assumptions for a general PCA-coordinate law. -/
structure CentralQuantileSource where
  tailAlpha : Real
  radius : Real
  hradius : 0 <= radius
  lower_tail_mass :
    forall i, ENNReal.ofReal tailAlpha <=
      E.μ {omega | E.Y omega i <= -E.halfWidth radius i}
  upper_tail_mass :
    forall i, ENNReal.ofReal tailAlpha <=
      E.μ {omega | E.halfWidth radius i <= E.Y omega i}

namespace CentralQuantileSource

variable {E : PCACoordinateCore d} (S : E.CentralQuantileSource)

/-- Quantile-box data induced by a common standardized radius. -/
noncomputable def toCentralQuantileBoxData :
    Prim.Probability.CentralQuantileBoxData d E.μ E.Y where
  alpha := S.tailAlpha
  lower := fun i => -E.halfWidth S.radius i
  upper := E.halfWidth S.radius
  q := E.halfWidth S.radius
  q_nonneg := fun _ => mul_nonneg (Real.sqrt_nonneg _) S.hradius
  lower_eq_neg_q := fun _ => rfl
  upper_eq_q := fun _ => rfl
  lower_tail_mass := S.lower_tail_mass
  upper_tail_mass := S.upper_tail_mass

@[simp] theorem toCentralQuantileBoxData_q (i : Prim.Idx d) :
    S.toCentralQuantileBoxData.q i = E.halfWidth S.radius i := rfl

theorem intervalEvent_eq_peelSetEvent (I : Finset (Prim.Idx d)) :
    S.toCentralQuantileBoxData.intervalEvent I = E.peelSetEvent S.radius I := by
  exact S.toCentralQuantileBoxData.intervalEvent_eq_peelEvent I

end CentralQuantileSource

end PCACoordinateCore

namespace EllipticalCore

variable {d : Nat} (E : EllipticalCore d)

/-- Forget the radial/angular factorization and retain principal-coordinate data. -/
def toPCACoordinateCore : PCACoordinateCore d where
  Ω := E.Ω
  instMeasurableSpace := E.instMeasurableSpace
  μ := E.μ
  Y := E.Y
  profile := E.profile
  measurable_Y := E.measurable_Y

@[simp] theorem toPCACoordinateCore_mu : E.toPCACoordinateCore.μ = E.μ := rfl
@[simp] theorem toPCACoordinateCore_Y : E.toPCACoordinateCore.Y = E.Y := rfl
@[simp] theorem toPCACoordinateCore_profile : E.toPCACoordinateCore.profile = E.profile := rfl
@[simp] theorem toPCACoordinateCore_halfWidth (q : Real) :
    E.toPCACoordinateCore.halfWidth q = E.halfWidth q := rfl
@[simp] theorem toPCACoordinateCore_peelSetEvent
    (q : Real) (I : Finset (Prim.Idx d)) :
    E.toPCACoordinateCore.peelSetEvent q I = E.peelSetEvent q I := rfl
@[simp] theorem toPCACoordinateCore_preservedTraceOn
    (q : Real) (I : Finset (Prim.Idx d)) :
    E.toPCACoordinateCore.preservedTraceOn q I = E.preservedTraceOn q I := rfl

/-- Forgetful conversion for the existing elliptical quantile source. -/
def PrincipalCentralQuantileSource.toPCACoordinateSource
    (S : E.PrincipalCentralQuantileSource) :
    E.toPCACoordinateCore.CentralQuantileSource where
  tailAlpha := S.tailAlpha
  radius := S.radius
  hradius := S.hradius
  lower_tail_mass := S.lower_tail_mass
  upper_tail_mass := S.upper_tail_mass

end EllipticalCore

end

end Prim.Elliptical
