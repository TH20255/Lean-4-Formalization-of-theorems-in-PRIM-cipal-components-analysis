import Prim.Elliptical.Core.Base
import Prim.Elliptical.Core.Quantile.AngularActions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-!
Elliptical models formed from independent radial and angular probability
spaces.  Both factors may be discrete or continuous.
-/

namespace Prim.Elliptical.IndependentRadialAngularModel

open MeasureTheory

noncomputable section

/-- Nonnegative radial law with finite second moment and a selected upper tail. -/
structure RadialSource where
  Ω : Type
  instMeasurableSpace : MeasurableSpace Ω
  μ : Measure Ω
  probability : IsProbabilityMeasure μ
  R : Ω -> Real
  measurable_R : Measurable R
  R_nonneg : ∀ᵐ omega ∂μ, 0 <= R omega
  integrable_sq : Integrable (fun omega => (R omega) ^ (2 : Nat)) μ
  radius : Real
  radius_nonneg : 0 <= radius
  tailAlpha : Real
  tailAlpha_pos : 0 < tailAlpha
  upper_tail_mass : ENNReal.ofReal tailAlpha <= μ {omega | radius <= R omega}

attribute [instance] RadialSource.instMeasurableSpace

namespace RadialSource

/-- Deterministic nonnegative radius with its full-mass upper tail. -/
noncomputable def constant (radius : Real) (radius_nonneg : 0 <= radius) :
    RadialSource where
  Ω := Unit
  instMeasurableSpace := ⊤
  μ := Measure.dirac ()
  probability := inferInstance
  R := fun _ => radius
  measurable_R := measurable_const
  R_nonneg := Filter.Eventually.of_forall fun _ => radius_nonneg
  integrable_sq := integrable_const _
  radius := radius
  radius_nonneg := radius_nonneg
  tailAlpha := 1
  tailAlpha_pos := zero_lt_one
  upper_tail_mass := by simp

@[simp] theorem constant_radius (radius : Real) (radius_nonneg : 0 <= radius) :
    (constant radius radius_nonneg).radius = radius := rfl

@[simp] theorem constant_tailAlpha (radius : Real) (radius_nonneg : 0 <= radius) :
    (constant radius radius_nonneg).tailAlpha = 1 := rfl

/-- Closed radius-zero source for any nonnegative square-integrable radial law. -/
noncomputable def atZero
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : Ω -> Real) (measurable_R : Measurable R)
    (R_nonneg : ∀ᵐ omega ∂μ, 0 <= R omega)
    (integrable_sq : Integrable (fun omega => (R omega) ^ (2 : Nat)) μ) :
    RadialSource where
  Ω := Ω
  instMeasurableSpace := inferInstance
  μ := μ
  probability := inferInstance
  R := R
  measurable_R := measurable_R
  R_nonneg := R_nonneg
  integrable_sq := integrable_sq
  radius := 0
  radius_nonneg := le_rfl
  tailAlpha := 1
  tailAlpha_pos := zero_lt_one
  upper_tail_mass := by
    have hmass : μ {omega | 0 <= R omega} = 1 :=
      (ae_iff_prob_eq_one (measurable_const.le' measurable_R)).mp R_nonneg
    simp [hmass]

end RadialSource

/--
Angular unit-sphere law with common positive-coordinate tail data and concrete
coordinate permutation/sign-flip actions.
-/
structure AngularSource (d : Nat) where
  Ω : Type
  instMeasurableSpace : MeasurableSpace Ω
  μ : Measure Ω
  probability : IsProbabilityMeasure μ
  O : Ω -> Prim.Vec d
  measurable_O : Measurable O
  unit_sphere : ∀ᵐ omega ∂μ, ∑ i, (O omega i) ^ (2 : Nat) = 1
  cutoff : Real
  cutoff_nonneg : 0 <= cutoff
  tailAlpha : Real
  tailAlpha_pos : 0 < tailAlpha
  upper_tail_mass :
    forall i, ENNReal.ofReal tailAlpha <= μ {omega | cutoff <= O omega i}
  exists_perm_action : forall sigma : Equiv.Perm (Fin d),
    exists tau : MeasurableEquiv Ω Ω,
      MeasurePreserving tau μ μ ∧
        (fun omega => O (tau omega)) =ᵐ[μ]
          (fun omega => EllipticalCore.angularPerm (d := d) sigma (O omega))
  exists_signFlip_action : forall i : Fin d,
    exists tau : MeasurableEquiv Ω Ω,
      MeasurePreserving tau μ μ ∧
        (fun omega => O (tau omega)) =ᵐ[μ]
          (fun omega => EllipticalCore.angularSignFlip (d := d) i (O omega))

attribute [instance] AngularSource.instMeasurableSpace

/-- Positive principal spectrum coupled to independent radial/angular sources. -/
structure PositiveModel (d : Nat) where
  radial : RadialSource
  angular : AngularSource d
  profile : PrincipalProfile d
  eigenvalue_pos : forall i, 0 < profile.eigenvalue i

namespace PositiveModel

variable {d : Nat} (M : PositiveModel d)

abbrev Sample := M.radial.Ω × M.angular.Ω

def measure : Measure M.Sample := M.radial.μ.prod M.angular.μ

def R : M.Sample -> Real := fun omega => M.radial.R omega.1

def O : M.Sample -> Prim.Vec d := fun omega => M.angular.O omega.2

def Y : M.Sample -> Prim.Vec d := fun omega i =>
  M.R omega * Real.sqrt (M.profile.eigenvalue i) * M.O omega i

/-- Product-space elliptical stochastic representation. -/
noncomputable def core : EllipticalCore d := by
  letI : IsProbabilityMeasure M.radial.μ := M.radial.probability
  letI : IsProbabilityMeasure M.angular.μ := M.angular.probability
  exact
    { Ω := M.Sample
      instMeasurableSpace := inferInstance
      μ := M.measure
      Y := M.Y
      R := M.R
      O := M.O
      profile := M.profile
      measurable_Y := by
        exact measurable_pi_lambda _ fun i =>
          (((M.radial.measurable_R.comp measurable_fst).mul measurable_const).mul
            ((measurable_pi_apply i).comp
              (M.angular.measurable_O.comp measurable_snd)))
      measurable_R := M.radial.measurable_R.comp measurable_fst
      measurable_O := M.angular.measurable_O.comp measurable_snd
      indep_R_O := by
        simpa [R, O, measure] using
          (ProbabilityTheory.indepFun_prod
            M.radial.measurable_R M.angular.measurable_O)
      angular_unit_sphere := by
        exact measurePreserving_snd.quasiMeasurePreserving.ae M.angular.unit_sphere
      principal_rep := by
        filter_upwards with omega i
        rfl }

@[simp] theorem core_profile : M.core.profile = M.profile := rfl

@[simp] theorem core_R (omega : M.Sample) : M.core.R omega = M.radial.R omega.1 := rfl

@[simp] theorem core_O (omega : M.Sample) : M.core.O omega = M.angular.O omega.2 := rfl

@[simp] theorem core_Y (omega : M.Sample) (i : Fin d) :
    M.core.Y omega i =
      M.radial.R omega.1 * Real.sqrt (M.profile.eigenvalue i) *
        M.angular.O omega.2 i := rfl

/-- Radial second-moment finiteness lifts through the product measure. -/
theorem integrable_radius_sq :
    Integrable (fun omega => (M.core.R omega) ^ (2 : Nat)) M.core.μ := by
  letI : IsProbabilityMeasure M.angular.μ := M.angular.probability
  change Integrable
    (fun omega : M.Sample => (M.radial.R omega.1) ^ (2 : Nat)) M.measure
  simpa [measure] using M.radial.integrable_sq.comp_fst M.angular.μ

end PositiveModel

end

end Prim.Elliptical.IndependentRadialAngularModel
