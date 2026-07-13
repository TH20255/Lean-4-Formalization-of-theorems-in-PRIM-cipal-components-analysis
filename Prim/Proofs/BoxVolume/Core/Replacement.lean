import Prim.Proofs.BoxVolume.Core.Basic
import Prim.Probability.ConditionalCovariance.CentralBox.Metrics

/-!
Public replacement lemmas comparing scale-law boxes with EllipticalCore principal boxes.
-/

namespace Prim.Proofs

open scoped BigOperators
open MeasureTheory
open Prim.Elliptical
open Prim.LinearAlgebra

namespace PrincipalBoxScaleLaw

variable {d : Nat} (S : PrincipalBoxScaleLaw d)
/-- A scale-law box has the same volume as the matching `EllipticalCore` principal box. -/
theorem boxVolume_eq_ellipticalCore_principalBoxData_boxVolume
    (core : EllipticalCore d)
    (same_eigenvalues : forall i, S.basis.eigenvalue i = core.profile.eigenvalue i)
    (hq : 0 ≤ S.q) (I : Finset (Prim.Idx d)) :
    S.box.boxVolume I = (core.principalBoxData S.q hq).boxVolume I := by
  exact S.box.boxVolume_congr_all (core.principalBoxData S.q hq)
    (fun i => by
      rw [S.halfWidth_eq i]
      unfold EllipticalCore.principalBoxData EllipticalCore.halfWidth
      rw [same_eigenvalues i])
    I

/-- A scale-law box has the same event as the matching `EllipticalCore` principal box. -/
theorem event_eq_ellipticalCore_principalBoxData_event
    {Ω : Type*} [MeasurableSpace Ω] (core : EllipticalCore d)
    (same_eigenvalues : forall i, S.basis.eigenvalue i = core.profile.eigenvalue i)
    (hq : 0 ≤ S.q) (X : Ω → Prim.Vec d) (I : Finset (Prim.Idx d)) :
    S.box.event X I = (core.principalBoxData S.q hq).event X I := by
  exact S.box.event_congr_all (core.principalBoxData S.q hq) X
    (fun i => by
      rw [S.halfWidth_eq i]
      unfold EllipticalCore.principalBoxData EllipticalCore.halfWidth
      rw [same_eigenvalues i])
    I

/-- Raw core half-width scaling gives volume equality with the core principal box. -/
theorem boxVolume_eq_ellipticalCore_principalBoxData_boxVolume_ofHalfWidthEq
    (core : EllipticalCore d) (box : Prim.Probability.CentralBoxData d)
    (q : Real) (hq : 0 ≤ q)
    (hscale : forall i, box.q i = core.halfWidth q i)
    (I : Finset (Prim.Idx d)) :
    box.boxVolume I = (core.principalBoxData q hq).boxVolume I :=
  box.boxVolume_congr_all (core.principalBoxData q hq)
    (fun i => by
      rw [hscale i]
      rfl)
    I

/-- Raw core half-width scaling gives event equality with the core principal box. -/
theorem event_eq_ellipticalCore_principalBoxData_event_ofHalfWidthEq
    {Ω : Type*} [MeasurableSpace Ω] (core : EllipticalCore d)
    (box : Prim.Probability.CentralBoxData d) (q : Real) (hq : 0 ≤ q)
    (hscale : forall i, box.q i = core.halfWidth q i)
    (X : Ω → Prim.Vec d) (I : Finset (Prim.Idx d)) :
    box.event X I = (core.principalBoxData q hq).event X I :=
  box.event_congr_all (core.principalBoxData q hq) X
    (fun i => by
      rw [hscale i]
      rfl)
    I

/-- Raw core half-width scaling gives conditioned-measure equality with the core principal box. -/
theorem condMeasure_eq_ellipticalCore_principalBoxData_condMeasure_ofHalfWidthEq
    {Ω : Type*} [MeasurableSpace Ω] (core : EllipticalCore d)
    (box : Prim.Probability.CentralBoxData d) (μ : Measure Ω)
    (q : Real) (hq : 0 ≤ q)
    (hscale : forall i, box.q i = core.halfWidth q i)
    (X : Ω → Prim.Vec d) (I : Finset (Prim.Idx d)) :
    box.condMeasure μ X I = (core.principalBoxData q hq).condMeasure μ X I :=
  box.condMeasure_congr_all (core.principalBoxData q hq) μ X
    (fun i => by
      rw [hscale i]
      rfl)
    I

/-- Raw core half-width scaling gives conditional-integral equality with the core principal box. -/
theorem condIntegral_eq_ellipticalCore_principalBoxData_condIntegral_ofHalfWidthEq
    {Ω : Type*} [MeasurableSpace Ω]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (core : EllipticalCore d) (box : Prim.Probability.CentralBoxData d)
    (μ : Measure Ω) (q : Real) (hq : 0 ≤ q)
    (hscale : forall i, box.q i = core.halfWidth q i)
    (X : Ω → Prim.Vec d) (I : Finset (Prim.Idx d)) (f : Ω → G) :
    box.condIntegral μ X I f =
      (core.principalBoxData q hq).condIntegral μ X I f :=
  box.condIntegral_congr_all (core.principalBoxData q hq) μ X
    (fun i => by
      rw [hscale i]
      rfl)
    I f

/-- Raw core half-width scaling gives preserved-covariance equality with the core principal box. -/
theorem preservedCov_eq_ellipticalCore_principalBoxData_preservedCov_ofHalfWidthEq
    {Ω : Type*} [MeasurableSpace Ω] (core : EllipticalCore d)
    (box : Prim.Probability.CentralBoxData d) (μ : Measure Ω)
    (q : Real) (hq : 0 ≤ q)
    (hscale : forall i, box.q i = core.halfWidth q i)
    (X : Ω → Prim.Vec d) (I : Finset (Prim.Idx d)) :
    box.preservedCov μ X I = (core.principalBoxData q hq).preservedCov μ X I :=
  box.preservedCov_congr_all (core.principalBoxData q hq) μ X
    (fun i => by
      rw [hscale i]
      rfl)
    I

/-- Raw core half-width scaling gives preserved-trace equality with the core principal box. -/
theorem preservedTrace_eq_ellipticalCore_principalBoxData_preservedTrace_ofHalfWidthEq
    {Ω : Type*} [MeasurableSpace Ω] (core : EllipticalCore d)
    (box : Prim.Probability.CentralBoxData d) (μ : Measure Ω)
    (q : Real) (hq : 0 ≤ q)
    (hscale : forall i, box.q i = core.halfWidth q i)
    (X : Ω → Prim.Vec d) (I : Finset (Prim.Idx d)) :
    box.preservedTrace μ X I = (core.principalBoxData q hq).preservedTrace μ X I :=
  box.preservedTrace_congr_all (core.principalBoxData q hq) μ X
    (fun i => by
      rw [hscale i]
      rfl)
    I

/-- Raw core half-width scaling gives preserved-Frobenius-square equality with the core principal box. -/
theorem preservedFrobSq_eq_ellipticalCore_principalBoxData_preservedFrobSq_ofHalfWidthEq
    {Ω : Type*} [MeasurableSpace Ω] (core : EllipticalCore d)
    (box : Prim.Probability.CentralBoxData d) (μ : Measure Ω)
    (q : Real) (hq : 0 ≤ q)
    (hscale : forall i, box.q i = core.halfWidth q i)
    (X : Ω → Prim.Vec d) (I : Finset (Prim.Idx d)) :
    box.preservedFrobSq μ X I =
      (core.principalBoxData q hq).preservedFrobSq μ X I :=
  box.preservedFrobSq_congr_all (core.principalBoxData q hq) μ X
    (fun i => by
      rw [hscale i]
      rfl)
    I

/-- Raw core half-width scaling gives preserved-determinant equality with the core principal box. -/
theorem preservedDet_eq_ellipticalCore_principalBoxData_preservedDet_ofHalfWidthEq
    {Ω : Type*} [MeasurableSpace Ω] (core : EllipticalCore d)
    (box : Prim.Probability.CentralBoxData d) (μ : Measure Ω)
    (q : Real) (hq : 0 ≤ q)
    (hscale : forall i, box.q i = core.halfWidth q i)
    (X : Ω → Prim.Vec d) (I : Finset (Prim.Idx d)) :
    box.preservedDet μ X I = (core.principalBoxData q hq).preservedDet μ X I :=
  box.preservedDet_congr_all (core.principalBoxData q hq) μ X
    (fun i => by
      rw [hscale i]
      rfl)
    I

/-- Raw core half-width scaling gives centered-product-moment equality with the core principal box. -/
theorem preservedCenteredProductMoment_eq_ellipticalCore_principalBoxData_preservedCenteredProductMoment_ofHalfWidthEq
    {Ω : Type*} [MeasurableSpace Ω] (core : EllipticalCore d)
    (box : Prim.Probability.CentralBoxData d) (μ : Measure Ω)
    (q : Real) (hq : 0 ≤ q)
    (hscale : forall i, box.q i = core.halfWidth q i)
    (X : Ω → Prim.Vec d) (I : Finset (Prim.Idx d))
    (i j : Prim.Idx d) :
    box.preservedCenteredProductMoment μ X I i j =
      (core.principalBoxData q hq).preservedCenteredProductMoment μ X I i j :=
  box.preservedCenteredProductMoment_congr_all (core.principalBoxData q hq) μ X
    (fun k => by
      rw [hscale k]
      rfl)
    I i j

/-- The built-in `EllipticalCore.principalBoxData` satisfies the scale-law interface. -/
noncomputable def ofEllipticalCore
    (core : EllipticalCore d) (basis : PrincipalBasisData d)
    (same_eigenvalues : forall i, basis.eigenvalue i = core.profile.eigenvalue i)
    (q : Real) (hq : 0 ≤ q) : PrincipalBoxScaleLaw d where
  box := core.principalBoxData q hq
  basis := basis
  q := q
  halfWidth_eq := by
    intro i
    unfold EllipticalCore.principalBoxData EllipticalCore.halfWidth
    rw [same_eigenvalues i]

end PrincipalBoxScaleLaw

end Prim.Proofs
