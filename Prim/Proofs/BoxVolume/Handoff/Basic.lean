import Prim.Proofs.BoxVolume.Core.Replacement

namespace Prim.Proofs

open scoped BigOperators
open MeasureTheory
open Prim.Elliptical
open Prim.LinearAlgebra

/--
Handoff object for the future actual-quantile half-width theorem.

Once a probabilistic argument proves that a concrete central box has the
principal-coordinate half-widths `core.halfWidth q`, this object packages the
result together with the nonnegativity and basis-identification data needed by
the checked scale-law and principal-box replacement layers.
-/
structure PrincipalBoxHandoff (d : Nat) where
  core : EllipticalCore d
  basis : PrincipalBasisData d
  box : Prim.Probability.CentralBoxData d
  q : Real
  hq : 0 ≤ q
  same_eigenvalues : forall i, basis.eigenvalue i = core.profile.eigenvalue i
  halfWidth_eq : forall i, box.q i = core.halfWidth q i

namespace PrincipalBoxHandoff

variable {d : Nat} (H : PrincipalBoxHandoff d)

/--
Build the proof-side handoff directly from a core-side half-width equality.

This is the expected target shape for the future actual-quantile theorem:
after proving `box.q i = core.halfWidth q i`, no separate principal-basis
package or eigenvalue-alignment proof has to be supplied.
-/
noncomputable def ofCoreHalfWidthEq
    (core : EllipticalCore d) (box : Prim.Probability.CentralBoxData d)
    (q : Real) (hq : 0 ≤ q)
    (hscale : forall i, box.q i = core.halfWidth q i) :
    PrincipalBoxHandoff d where
  core := core
  basis := core.toPrincipalBasisData
  box := box
  q := q
  hq := hq
  same_eigenvalues := fun i => core.toPrincipalBasisData_eigenvalue i
  halfWidth_eq := hscale

/-- The built-in core principal box is itself a completed handoff. -/
noncomputable def ofEllipticalCore
    (core : EllipticalCore d) (q : Real) (hq : 0 ≤ q) :
    PrincipalBoxHandoff d :=
  ofCoreHalfWidthEq core (core.principalBoxData q hq) q hq (fun _i => rfl)

/--
Build the proof-side principal-box handoff from distributional central-quantile
box data.

The remaining analytic/probabilistic obligation is the coordinate half-width
identity `Q.q i = core.halfWidth q i`; the quantile tail and symmetry facts
stay attached to `Q`, while the downstream proof architecture consumes the
resulting `CentralBoxData`.
-/
noncomputable def ofCentralQuantileBoxData
    {Ω : Type*} [MeasurableSpace Ω]
    (core : EllipticalCore d) (μ : Measure Ω) (X : Ω → Prim.Vec d)
    (Q : Prim.Probability.CentralQuantileBoxData d μ X)
    (q : Real) (hq : 0 ≤ q)
    (hscale : forall i, Q.q i = core.halfWidth q i) :
    PrincipalBoxHandoff d :=
  ofCoreHalfWidthEq core Q.toCentralBoxData q hq hscale

/--
Build the principal-box handoff from the core principal central-quantile source.

This constructor removes the manual half-width matching step: the quantile
box is built with half-widths `core.halfWidth radius` from the start, so the
handoff follows directly from the supplied tail-mass inequalities.
-/
noncomputable def ofEllipticalCoreCentralQuantileBoxData
    (core : EllipticalCore d)
    (tailAlpha radius : Real) (hradius : 0 ≤ radius)
    (hlower :
      forall i, ENNReal.ofReal tailAlpha ≤
        core.μ {ω | core.Y ω i ≤ -core.halfWidth radius i})
    (hupper :
      forall i, ENNReal.ofReal tailAlpha ≤
        core.μ {ω | core.halfWidth radius i ≤ core.Y ω i}) :
    PrincipalBoxHandoff d :=
  ofCentralQuantileBoxData core core.μ core.Y
    (core.principalCentralQuantileBoxData tailAlpha radius hradius hlower hupper)
    radius hradius (fun _i => rfl)

/--
Build the principal-box handoff from a named scalar-radius quantile source.

This is the proof-side assembly entry point for future paper-level quantile
lemmas: once they produce `core.PrincipalCentralQuantileSource`, the checked
principal-box handoff follows without exposing the raw tail-mass fields again.
-/
noncomputable def ofEllipticalCorePrincipalCentralQuantileSource
    (core : EllipticalCore d)
    (S : EllipticalCore.PrincipalCentralQuantileSource core) :
    PrincipalBoxHandoff d :=
  ofCentralQuantileBoxData core core.μ core.Y
    S.toCentralQuantileBoxData S.radius S.hradius (fun _i => rfl)

/--
The interval event of the core principal central-quantile source is the core
principal-box event.
-/
theorem principalCentralQuantileIntervalEvent_eq_principalBoxData_event
    (core : EllipticalCore d)
    (tailAlpha radius : Real) (hradius : 0 ≤ radius)
    (hlower :
      forall i, ENNReal.ofReal tailAlpha ≤
        core.μ {ω | core.Y ω i ≤ -core.halfWidth radius i})
    (hupper :
      forall i, ENNReal.ofReal tailAlpha ≤
        core.μ {ω | core.halfWidth radius i ≤ core.Y ω i})
    (I : Finset (Prim.Idx d)) :
    (core.principalCentralQuantileBoxData tailAlpha radius hradius hlower hupper).intervalEvent I =
      (core.principalBoxData radius hradius).event core.Y I :=
  calc
    (core.principalCentralQuantileBoxData tailAlpha radius hradius hlower hupper).intervalEvent I =
        core.peelSetEvent radius I := by
          exact core.principalCentralQuantileBoxData_intervalEvent_eq_corePeelSetEvent
            tailAlpha radius hradius hlower hupper I
    _ = (core.principalBoxData radius hradius).event core.Y I := by
          exact (core.principalBoxData_event_eq_peelSetEvent radius hradius I).symm

/-- The interval event of a named quantile source is the core principal-box event. -/
theorem principalCentralQuantileSourceIntervalEvent_eq_principalBoxData_event
    (core : EllipticalCore d)
    (S : EllipticalCore.PrincipalCentralQuantileSource core)
    (I : Finset (Prim.Idx d)) :
    S.toCentralQuantileBoxData.intervalEvent I =
      (core.principalBoxData S.radius S.hradius).event core.Y I :=
  principalCentralQuantileIntervalEvent_eq_principalBoxData_event core
    S.tailAlpha S.radius S.hradius S.lower_tail_mass S.upper_tail_mass I

/--
Quantile interval events become the core principal-box events once the quantile
half-widths match the core principal half-widths.
-/
theorem quantileIntervalEvent_eq_principalBoxData_event_ofHalfWidthEq
    {Ω : Type*} [MeasurableSpace Ω]
    (core : EllipticalCore d) (μ : Measure Ω) (X : Ω → Prim.Vec d)
    (Q : Prim.Probability.CentralQuantileBoxData d μ X)
    (q : Real) (hq : 0 ≤ q)
    (hscale : forall i, Q.q i = core.halfWidth q i)
    (I : Finset (Prim.Idx d)) :
    Q.intervalEvent I = (core.principalBoxData q hq).event X I := by
  calc
    Q.intervalEvent I = Prim.Probability.peelEvent d X Q.q I := by
      exact Q.intervalEvent_eq_peelEvent I
    _ = (Q.toCentralBoxData).event X I := by
      rfl
    _ = (core.principalBoxData q hq).event X I := by
      exact PrincipalBoxScaleLaw.event_eq_ellipticalCore_principalBoxData_event_ofHalfWidthEq
        core Q.toCentralBoxData q hq hscale X I

/--
Quantile interval conditioning is the same conditioned measure as the core
principal box once the quantile half-widths match the core principal
half-widths.
-/
theorem quantileIntervalCondMeasure_eq_principalBoxData_condMeasure_ofHalfWidthEq
    {Ω : Type*} [MeasurableSpace Ω]
    (core : EllipticalCore d) (μ : Measure Ω) (X : Ω → Prim.Vec d)
    (Q : Prim.Probability.CentralQuantileBoxData d μ X)
    (q : Real) (hq : 0 ≤ q)
    (hscale : forall i, Q.q i = core.halfWidth q i)
    (I : Finset (Prim.Idx d)) :
    Prim.Probability.condOn μ (Q.intervalEvent I) =
      (core.principalBoxData q hq).condMeasure μ X I := by
  rw [quantileIntervalEvent_eq_principalBoxData_event_ofHalfWidthEq
    core μ X Q q hq hscale I]
  rfl

/--
Conditional integrals over quantile interval events are the same as the core
principal-box conditional integrals once half-widths match.
-/
theorem quantileIntervalCondIntegral_eq_principalBoxData_condIntegral_ofHalfWidthEq
    {Ω : Type*} [MeasurableSpace Ω]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (core : EllipticalCore d) (μ : Measure Ω) (X : Ω → Prim.Vec d)
    (Q : Prim.Probability.CentralQuantileBoxData d μ X)
    (q : Real) (hq : 0 ≤ q)
    (hscale : forall i, Q.q i = core.halfWidth q i)
    (I : Finset (Prim.Idx d)) (f : Ω → G) :
    Prim.Probability.condOnIntegral μ (Q.intervalEvent I) f =
      (core.principalBoxData q hq).condIntegral μ X I f := by
  rw [quantileIntervalEvent_eq_principalBoxData_event_ofHalfWidthEq
    core μ X Q q hq hscale I]
  rfl

/--
Preserved covariance over a quantile interval event is the core principal-box
preserved covariance once half-widths match.
-/
theorem quantileIntervalPreservedCov_eq_principalBoxData_preservedCov_ofHalfWidthEq
    {Ω : Type*} [MeasurableSpace Ω]
    (core : EllipticalCore d) (μ : Measure Ω) (X : Ω → Prim.Vec d)
    (Q : Prim.Probability.CentralQuantileBoxData d μ X)
    (q : Real) (hq : 0 ≤ q)
    (hscale : forall i, Q.q i = core.halfWidth q i)
    (I : Finset (Prim.Idx d)) :
    Prim.Probability.preservedCov d μ (Q.intervalEvent I) X =
      (core.principalBoxData q hq).preservedCov μ X I := by
  rw [quantileIntervalEvent_eq_principalBoxData_event_ofHalfWidthEq
    core μ X Q q hq hscale I]
  rfl

/--
Preserved trace over a quantile interval event is the core principal-box
preserved trace once half-widths match.
-/
theorem quantileIntervalPreservedTrace_eq_principalBoxData_preservedTrace_ofHalfWidthEq
    {Ω : Type*} [MeasurableSpace Ω]
    (core : EllipticalCore d) (μ : Measure Ω) (X : Ω → Prim.Vec d)
    (Q : Prim.Probability.CentralQuantileBoxData d μ X)
    (q : Real) (hq : 0 ≤ q)
    (hscale : forall i, Q.q i = core.halfWidth q i)
    (I : Finset (Prim.Idx d)) :
    Prim.Probability.preservedTrace d μ (Q.intervalEvent I) X =
      (core.principalBoxData q hq).preservedTrace μ X I := by
  rw [quantileIntervalEvent_eq_principalBoxData_event_ofHalfWidthEq
    core μ X Q q hq hscale I]
  rfl

/--
Preserved Frobenius-square over a quantile interval event is the core
principal-box preserved Frobenius-square once half-widths match.
-/
theorem quantileIntervalPreservedFrobSq_eq_principalBoxData_preservedFrobSq_ofHalfWidthEq
    {Ω : Type*} [MeasurableSpace Ω]
    (core : EllipticalCore d) (μ : Measure Ω) (X : Ω → Prim.Vec d)
    (Q : Prim.Probability.CentralQuantileBoxData d μ X)
    (q : Real) (hq : 0 ≤ q)
    (hscale : forall i, Q.q i = core.halfWidth q i)
    (I : Finset (Prim.Idx d)) :
    Prim.Probability.preservedFrobSq d μ (Q.intervalEvent I) X =
      (core.principalBoxData q hq).preservedFrobSq μ X I := by
  rw [quantileIntervalEvent_eq_principalBoxData_event_ofHalfWidthEq
    core μ X Q q hq hscale I]
  rfl

/--
Preserved determinant over a quantile interval event is the core principal-box
preserved determinant once half-widths match.
-/
theorem quantileIntervalPreservedDet_eq_principalBoxData_preservedDet_ofHalfWidthEq
    {Ω : Type*} [MeasurableSpace Ω]
    (core : EllipticalCore d) (μ : Measure Ω) (X : Ω → Prim.Vec d)
    (Q : Prim.Probability.CentralQuantileBoxData d μ X)
    (q : Real) (hq : 0 ≤ q)
    (hscale : forall i, Q.q i = core.halfWidth q i)
    (I : Finset (Prim.Idx d)) :
    Prim.Probability.preservedDet d μ (Q.intervalEvent I) X =
      (core.principalBoxData q hq).preservedDet μ X I := by
  rw [quantileIntervalEvent_eq_principalBoxData_event_ofHalfWidthEq
    core μ X Q q hq hscale I]
  rfl

/--
Centered product moments over a quantile interval event are the core
principal-box centered product moments once half-widths match.
-/
theorem quantileIntervalCenteredProductMoment_eq_principalBoxData_preservedCenteredProductMoment_ofHalfWidthEq
    {Ω : Type*} [MeasurableSpace Ω]
    (core : EllipticalCore d) (μ : Measure Ω) (X : Ω → Prim.Vec d)
    (Q : Prim.Probability.CentralQuantileBoxData d μ X)
    (q : Real) (hq : 0 ≤ q)
    (hscale : forall i, Q.q i = core.halfWidth q i)
    (I : Finset (Prim.Idx d)) (i j : Prim.Idx d) :
    Prim.Probability.preservedCenteredProductMoment d μ (Q.intervalEvent I) X i j =
      (core.principalBoxData q hq).preservedCenteredProductMoment μ X I i j := by
  rw [quantileIntervalEvent_eq_principalBoxData_event_ofHalfWidthEq
    core μ X Q q hq hscale I]
  rfl

/-- The core-side half-width equality rewritten against the packaged basis. -/
theorem halfWidth_eq_basis (i : Prim.Idx d) :
    H.box.q i = Real.sqrt (H.basis.eigenvalue i) * H.q := by
  rw [H.halfWidth_eq i]
  unfold EllipticalCore.halfWidth
  rw [← H.same_eigenvalues i]

/-- The packaged handoff satisfies the reusable scale-law interface. -/
noncomputable def toScaleLaw : PrincipalBoxScaleLaw d where
  box := H.box
  basis := H.basis
  q := H.q
  halfWidth_eq := H.halfWidth_eq_basis

/-- The handoff immediately gives the selected box-volume closed form. -/
theorem boxVolume_eq_pow_mul_selectedEigenSqrtProd
    (I : Finset (Prim.Idx d)) :
    H.box.boxVolume I =
      ((2 : Real) * H.q) ^ I.card * H.basis.selectedEigenSqrtProd I :=
  H.toScaleLaw.boxVolume_eq_pow_mul_selectedEigenSqrtProd I

/-- The handoff immediately gives the fixed-cardinality box-volume closed form. -/
theorem boxVolume_eq_fixedCard_pow_mul_selectedEigenSqrtProd
    {k : Nat} {I : Finset (Prim.Idx d)} (hI : I.card = k) :
    H.box.boxVolume I =
      ((2 : Real) * H.q) ^ k * H.basis.selectedEigenSqrtProd I :=
  H.toScaleLaw.boxVolume_eq_fixedCard_pow_mul_selectedEigenSqrtProd hI

/-- The handoff replaces the concrete box volume by the core principal-box volume. -/
theorem boxVolume_eq_principalBoxData_boxVolume
    (I : Finset (Prim.Idx d)) :
    H.box.boxVolume I = (H.core.principalBoxData H.q H.hq).boxVolume I :=
  PrincipalBoxScaleLaw.boxVolume_eq_ellipticalCore_principalBoxData_boxVolume_ofHalfWidthEq
    H.core H.box H.q H.hq H.halfWidth_eq I

/-- A named quantile source has the principal-box volume. -/
theorem principalCentralQuantileSourceBoxVolume_eq_principalBoxData_boxVolume
    (core : EllipticalCore d)
    (S : EllipticalCore.PrincipalCentralQuantileSource core)
    (I : Finset (Prim.Idx d)) :
    S.toCentralQuantileBoxData.toCentralBoxData.boxVolume I =
      (core.principalBoxData S.radius S.hradius).boxVolume I :=
  (ofEllipticalCorePrincipalCentralQuantileSource core S).boxVolume_eq_principalBoxData_boxVolume I

/-- A named quantile source satisfies the selected square-root product volume formula. -/
theorem principalCentralQuantileSourceBoxVolume_eq_pow_mul_selectedEigenSqrtProd
    (core : EllipticalCore d)
    (S : EllipticalCore.PrincipalCentralQuantileSource core)
    (I : Finset (Prim.Idx d)) :
    S.toCentralQuantileBoxData.toCentralBoxData.boxVolume I =
      ((2 : Real) * S.radius) ^ I.card *
        core.toPrincipalBasisData.selectedEigenSqrtProd I :=
  (ofEllipticalCorePrincipalCentralQuantileSource core S).boxVolume_eq_pow_mul_selectedEigenSqrtProd I

/-- Fixed-cardinality version of the named-source volume formula. -/
theorem principalCentralQuantileSourceBoxVolume_eq_fixedCard_pow_mul_selectedEigenSqrtProd
    (core : EllipticalCore d)
    (S : EllipticalCore.PrincipalCentralQuantileSource core)
    {k : Nat} {I : Finset (Prim.Idx d)} (hI : I.card = k) :
    S.toCentralQuantileBoxData.toCentralBoxData.boxVolume I =
      ((2 : Real) * S.radius) ^ k *
        core.toPrincipalBasisData.selectedEigenSqrtProd I :=
  (ofEllipticalCorePrincipalCentralQuantileSource core S).boxVolume_eq_fixedCard_pow_mul_selectedEigenSqrtProd hI

/-- The handoff replaces the concrete event by the core principal-box event. -/
theorem event_eq_principalBoxData_event
    {Ω : Type*} [MeasurableSpace Ω] (X : Ω → Prim.Vec d)
    (I : Finset (Prim.Idx d)) :
    H.box.event X I = (H.core.principalBoxData H.q H.hq).event X I :=
  PrincipalBoxScaleLaw.event_eq_ellipticalCore_principalBoxData_event_ofHalfWidthEq
    H.core H.box H.q H.hq H.halfWidth_eq X I

/-- The handoff replaces the concrete conditioned measure by the core principal-box one. -/
theorem condMeasure_eq_principalBoxData_condMeasure
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → Prim.Vec d)
    (I : Finset (Prim.Idx d)) :
    H.box.condMeasure μ X I =
      (H.core.principalBoxData H.q H.hq).condMeasure μ X I :=
  PrincipalBoxScaleLaw.condMeasure_eq_ellipticalCore_principalBoxData_condMeasure_ofHalfWidthEq
    H.core H.box μ H.q H.hq H.halfWidth_eq X I

/-- The handoff replaces concrete conditional integrals by core principal-box ones. -/
theorem condIntegral_eq_principalBoxData_condIntegral
    {Ω : Type*} [MeasurableSpace Ω]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (μ : Measure Ω) (X : Ω → Prim.Vec d) (I : Finset (Prim.Idx d)) (f : Ω → G) :
    H.box.condIntegral μ X I f =
      (H.core.principalBoxData H.q H.hq).condIntegral μ X I f :=
  PrincipalBoxScaleLaw.condIntegral_eq_ellipticalCore_principalBoxData_condIntegral_ofHalfWidthEq
    H.core H.box μ H.q H.hq H.halfWidth_eq X I f

/-- The handoff replaces concrete preserved covariance by the core principal-box one. -/
theorem preservedCov_eq_principalBoxData_preservedCov
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → Prim.Vec d)
    (I : Finset (Prim.Idx d)) :
    H.box.preservedCov μ X I =
      (H.core.principalBoxData H.q H.hq).preservedCov μ X I :=
  PrincipalBoxScaleLaw.preservedCov_eq_ellipticalCore_principalBoxData_preservedCov_ofHalfWidthEq
    H.core H.box μ H.q H.hq H.halfWidth_eq X I

/-- The handoff replaces concrete preserved trace by the core principal-box one. -/
theorem preservedTrace_eq_principalBoxData_preservedTrace
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → Prim.Vec d)
    (I : Finset (Prim.Idx d)) :
    H.box.preservedTrace μ X I =
      (H.core.principalBoxData H.q H.hq).preservedTrace μ X I :=
  PrincipalBoxScaleLaw.preservedTrace_eq_ellipticalCore_principalBoxData_preservedTrace_ofHalfWidthEq
    H.core H.box μ H.q H.hq H.halfWidth_eq X I

/-- The handoff replaces concrete preserved Frobenius-square by the core principal-box one. -/
theorem preservedFrobSq_eq_principalBoxData_preservedFrobSq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → Prim.Vec d)
    (I : Finset (Prim.Idx d)) :
    H.box.preservedFrobSq μ X I =
      (H.core.principalBoxData H.q H.hq).preservedFrobSq μ X I :=
  PrincipalBoxScaleLaw.preservedFrobSq_eq_ellipticalCore_principalBoxData_preservedFrobSq_ofHalfWidthEq
    H.core H.box μ H.q H.hq H.halfWidth_eq X I

/-- The handoff replaces concrete preserved determinant by the core principal-box one. -/
theorem preservedDet_eq_principalBoxData_preservedDet
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → Prim.Vec d)
    (I : Finset (Prim.Idx d)) :
    H.box.preservedDet μ X I =
      (H.core.principalBoxData H.q H.hq).preservedDet μ X I :=
  PrincipalBoxScaleLaw.preservedDet_eq_ellipticalCore_principalBoxData_preservedDet_ofHalfWidthEq
    H.core H.box μ H.q H.hq H.halfWidth_eq X I

/--
The handoff replaces concrete centered product moments by the core
principal-box ones.
-/
theorem preservedCenteredProductMoment_eq_principalBoxData_preservedCenteredProductMoment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → Prim.Vec d)
    (I : Finset (Prim.Idx d)) (i j : Prim.Idx d) :
    H.box.preservedCenteredProductMoment μ X I i j =
      (H.core.principalBoxData H.q H.hq).preservedCenteredProductMoment μ X I i j :=
  PrincipalBoxScaleLaw.preservedCenteredProductMoment_eq_ellipticalCore_principalBoxData_preservedCenteredProductMoment_ofHalfWidthEq
    H.core H.box μ H.q H.hq H.halfWidth_eq X I i j

end PrincipalBoxHandoff

end Prim.Proofs
