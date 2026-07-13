import Prim.Elliptical.StochasticRepresentation.PCACoordinate.DistributionalConditionalSecondMoment

/-!
Jointly signed-exchangeable coordinate laws with a common positive second moment.

No independence or product-space representation is assumed. The supplied
measure-preserving actions express exactly the permutation and coordinate-sign
symmetries used by the PCA-coordinate argument.
-/

namespace Prim.Elliptical.SignedExchangeableCoordinates

open MeasureTheory

noncomputable section

/--
A jointly signed-exchangeable coordinate law and an ordered positive PCA
profile. The raw coordinates may have any common positive second moment.
-/
structure Model (d : Nat) where
  Ω : Type
  instMeasurableSpace : MeasurableSpace Ω
  μ : Measure Ω
  probability : IsProbabilityMeasure μ
  Z : Ω -> Prim.Vec d
  measurable_Z : Measurable Z
  commonSecondMoment : Real
  commonSecondMoment_pos : 0 < commonSecondMoment
  integrable_Z_sq : forall i, Integrable (fun omega => (Z omega i) ^ (2 : Nat)) μ
  integral_Z_sq_eq : forall i,
    (∫ omega, (Z omega i) ^ (2 : Nat) ∂μ) = commonSecondMoment
  profile : PrincipalProfile d
  eigenvalue_pos : forall i, 0 < profile.eigenvalue i
  permutationEquiv : Equiv.Perm (Prim.Idx d) -> MeasurableEquiv Ω Ω
  permutation_measurePreserving : forall sigma,
    MeasurePreserving (permutationEquiv sigma) μ μ
  permutation_Z : forall sigma omega i,
    Z (permutationEquiv sigma omega) i = Z omega (sigma i)
  signFlipEquiv : Prim.Idx d -> MeasurableEquiv Ω Ω
  signFlip_measurePreserving : forall i,
    MeasurePreserving (signFlipEquiv i) μ μ
  signFlip_Z_same : forall i omega,
    Z (signFlipEquiv i omega) i = -Z omega i
  signFlip_Z_of_ne : forall {i j}, j ≠ i -> forall omega,
    Z (signFlipEquiv i omega) j = Z omega j

attribute [instance] Model.instMeasurableSpace Model.probability

namespace Model

variable {d : Nat} (M : Model d)

/-- Raw coordinates divided by their common standard deviation. -/
noncomputable def standardizedZ (omega : M.Ω) : Prim.Vec d :=
  fun i => M.Z omega i / Real.sqrt M.commonSecondMoment

theorem measurable_standardizedZ : Measurable M.standardizedZ := by
  apply measurable_pi_lambda
  intro i
  exact ((measurable_pi_apply i).comp M.measurable_Z).div_const _

/-- Principal-coordinate realization with covariance profile `λ`. -/
noncomputable def Y (omega : M.Ω) : Prim.Vec d :=
  fun i => Real.sqrt (M.profile.eigenvalue i) * M.standardizedZ omega i

theorem measurable_Y : Measurable M.Y := by
  apply measurable_pi_lambda
  intro i
  exact measurable_const.mul ((measurable_pi_apply i).comp M.measurable_standardizedZ)

/-- Distribution-agnostic PCA-coordinate core of the signed-exchangeable law. -/
def core : PCACoordinateCore d where
  Ω := M.Ω
  instMeasurableSpace := M.instMeasurableSpace
  μ := M.μ
  Y := M.Y
  profile := M.profile
  measurable_Y := M.measurable_Y

@[simp] theorem core_mu : M.core.μ = M.μ := rfl
@[simp] theorem core_Y : M.core.Y = M.Y := rfl
@[simp] theorem core_profile : M.core.profile = M.profile := rfl

@[simp] theorem standardizedZ_permutation
    (sigma : Equiv.Perm (Prim.Idx d)) (omega : M.Ω) (i : Prim.Idx d) :
    M.standardizedZ (M.permutationEquiv sigma omega) i =
      M.standardizedZ omega (sigma i) := by
  simp [standardizedZ, M.permutation_Z]

@[simp] theorem standardizedZ_signFlip_same
    (i : Prim.Idx d) (omega : M.Ω) :
    M.standardizedZ (M.signFlipEquiv i omega) i =
      -M.standardizedZ omega i := by
  rw [standardizedZ, standardizedZ, M.signFlip_Z_same]
  ring

@[simp] theorem standardizedZ_signFlip_of_ne
    {i j : Prim.Idx d} (hji : j ≠ i) (omega : M.Ω) :
    M.standardizedZ (M.signFlipEquiv i omega) j =
      M.standardizedZ omega j := by
  simp [standardizedZ, M.signFlip_Z_of_ne hji]

end Model

end

end Prim.Elliptical.SignedExchangeableCoordinates
