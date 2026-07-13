import Prim.Elliptical.Models.SignedExchangeableCoordinates.Law
import Mathlib.Probability.Independence.Basic

/-!
Construct the signed-exchangeable law model from i.i.d. symmetric coordinates
on an arbitrary probability space.
-/

namespace Prim.Elliptical.SignedExchangeableCoordinates.LawModel

open MeasureTheory ProbabilityTheory

noncomputable section

variable {d : Nat} {Omega : Type*} [MeasurableSpace Omega]
    {mu : Measure Omega} {Z : Omega -> Prim.Vec d}

/-- Independent coordinates with one common marginal have the corresponding product joint law. -/
theorem jointLaw_eq_pi_of_iid [IsProbabilityMeasure mu]
    (hZ : Measurable Z) (reference : Prim.Idx d)
    (hindep : iIndepFun (fun i omega => Z omega i) mu)
    (hident : forall i, IdentDistrib (fun omega => Z omega i)
      (fun omega => Z omega reference) mu mu) :
    Measure.map Z mu =
      Measure.pi (fun _ : Prim.Idx d =>
        Measure.map (fun omega => Z omega reference) mu) := by
  have hcoordinate : forall i : Prim.Idx d,
      AEMeasurable (fun omega => Z omega i) mu := by
    intro i
    exact ((measurable_pi_apply i).comp hZ).aemeasurable
  calc
    Measure.map Z mu =
        Measure.pi (fun i : Prim.Idx d =>
          Measure.map (fun omega => Z omega i) mu) :=
      (iIndepFun_iff_map_fun_eq_pi_map hcoordinate).mp hindep
    _ = Measure.pi (fun _ : Prim.Idx d =>
          Measure.map (fun omega => Z omega reference) mu) := by
      congr 1
      funext i
      exact (hident i).map_eq

/-- The common product law is invariant under every coordinate relabeling. -/
theorem referenceTransposition_identDistrib_of_iid [IsProbabilityMeasure mu]
    (hZ : Measurable Z) (reference i : Prim.Idx d)
    (hindep : iIndepFun (fun j omega => Z omega j) mu)
    (hident : forall j, IdentDistrib (fun omega => Z omega j)
      (fun omega => Z omega reference) mu mu) :
    IdentDistrib Z
      (coordinatePermutationEquiv (Equiv.swap i reference) ∘ Z) mu mu := by
  let nu : Measure Real := Measure.map (fun omega => Z omega reference) mu
  have hjoint : Measure.map Z mu = Measure.pi (fun _ : Prim.Idx d => nu) :=
    jointLaw_eq_pi_of_iid hZ reference hindep hident
  let tau := coordinatePermutationEquiv (Equiv.swap i reference)
  have htau : MeasurePreserving tau
      (Measure.pi (fun _ : Prim.Idx d => nu))
      (Measure.pi (fun _ : Prim.Idx d => nu)) := by
    simpa [tau, coordinatePermutationEquiv] using
      (measurePreserving_piCongrLeft
        (fun _ : Prim.Idx d => nu) (Equiv.swap i reference).symm)
  refine
    { aemeasurable_fst := hZ.aemeasurable
      aemeasurable_snd := tau.measurable.comp_aemeasurable hZ.aemeasurable
      map_eq := ?_ }
  rw [← Measure.map_map tau.measurable hZ, hjoint]
  exact htau.map_eq.symm

/-- Symmetry of the common marginal makes its negation measure-preserving. -/
theorem measurePreserving_neg_referenceMarginal [IsProbabilityMeasure mu]
    (hZ : Measurable Z) (reference : Prim.Idx d)
    (hsymmetric : IdentDistrib (fun omega => Z omega reference)
      (fun omega => -Z omega reference) mu mu) :
    MeasurePreserving (fun x : Real => -x)
      (Measure.map (fun omega => Z omega reference) mu)
      (Measure.map (fun omega => Z omega reference) mu) := by
  refine ⟨measurable_neg, ?_⟩
  calc
    Measure.map (fun x : Real => -x)
        (Measure.map (fun omega => Z omega reference) mu) =
        Measure.map ((fun x : Real => -x) ∘
          (fun omega => Z omega reference)) mu :=
      Measure.map_map measurable_neg ((measurable_pi_apply reference).comp hZ)
    _ = Measure.map (fun omega => -Z omega reference) mu := by rfl
    _ = Measure.map (fun omega => Z omega reference) mu :=
      hsymmetric.map_eq.symm

/-- The i.i.d. product law is invariant under the reference-coordinate sign flip. -/
theorem referenceSignFlip_identDistrib_of_iid [IsProbabilityMeasure mu]
    (hZ : Measurable Z) (reference : Prim.Idx d)
    (hindep : iIndepFun (fun j omega => Z omega j) mu)
    (hident : forall j, IdentDistrib (fun omega => Z omega j)
      (fun omega => Z omega reference) mu mu)
    (hsymmetric : IdentDistrib (fun omega => Z omega reference)
      (fun omega => -Z omega reference) mu mu) :
    IdentDistrib Z (coordinateSignFlipEquiv reference ∘ Z) mu mu := by
  let nu : Measure Real := Measure.map (fun omega => Z omega reference) mu
  have hjoint : Measure.map Z mu = Measure.pi (fun _ : Prim.Idx d => nu) :=
    jointLaw_eq_pi_of_iid hZ reference hindep hident
  have hneg : MeasurePreserving (fun x : Real => -x) nu nu := by
    exact measurePreserving_neg_referenceMarginal hZ reference hsymmetric
  have hcoordinate : forall j : Prim.Idx d,
      MeasurePreserving (fun x : Real => if j = reference then -x else x) nu nu := by
    intro j
    by_cases hj : j = reference
    · simpa [hj] using hneg
    · simpa [hj] using
        ({ measurable := measurable_id
           map_eq := Measure.map_id } : MeasurePreserving id nu nu)
  have hflip : MeasurePreserving (coordinateSignFlipEquiv reference)
      (Measure.pi (fun _ : Prim.Idx d => nu))
      (Measure.pi (fun _ : Prim.Idx d => nu)) := by
    have hpi := measurePreserving_pi
      (fun _ : Prim.Idx d => nu) (fun _ : Prim.Idx d => nu) hcoordinate
    simpa [coordinateSignFlipEquiv, coordinateSignFlip] using hpi
  refine
    { aemeasurable_fst := hZ.aemeasurable
      aemeasurable_snd :=
        (coordinateSignFlipEquiv reference).measurable.comp_aemeasurable hZ.aemeasurable
      map_eq := ?_ }
  rw [← Measure.map_map (coordinateSignFlipEquiv reference).measurable hZ, hjoint]
  exact hflip.map_eq.symm

/--
Direct constructor from measurable i.i.d. symmetric coordinates. Independence
and equality of the marginal laws are used only to derive the two law-level
symmetry fields required by `LawModel`.
-/
def ofIIDSymmetric [IsProbabilityMeasure mu]
    (hZ : Measurable Z) (reference : Prim.Idx d)
    (hindep : iIndepFun (fun i omega => Z omega i) mu)
    (hident : forall i, IdentDistrib (fun omega => Z omega i)
      (fun omega => Z omega reference) mu mu)
    (hsymmetric : IdentDistrib (fun omega => Z omega reference)
      (fun omega => -Z omega reference) mu mu)
    (hintegrable : Integrable
      (fun omega => (Z omega reference) ^ (2 : Nat)) mu)
    (hpositive : 0 < ∫ omega, (Z omega reference) ^ (2 : Nat) ∂mu)
    (profile : PrincipalProfile d)
    (heigenvalue_pos : forall i, 0 < profile.eigenvalue i) :
    LawModel mu Z where
  probability := inferInstance
  measurable_Z := hZ
  reference := reference
  integrable_reference_sq := hintegrable
  referenceSecondMoment_pos := hpositive
  profile := profile
  eigenvalue_pos := heigenvalue_pos
  referenceTransposition_identDistrib := by
    intro i _hi
    exact referenceTransposition_identDistrib_of_iid
      hZ reference i hindep hident
  referenceSignFlip_identDistrib :=
    referenceSignFlip_identDistrib_of_iid
      hZ reference hindep hident hsymmetric

end

end Prim.Elliptical.SignedExchangeableCoordinates.LawModel

namespace Prim.Elliptical.SignedExchangeableCoordinates

open MeasureTheory ProbabilityTheory

noncomputable section

variable {d : Nat}

/--
Ambient vector written directly from i.i.d. coordinates, their common second
moment, an ordered positive spectrum, a location, and an orthogonal basis.
No bundled law model occurs in this publication-facing formula.
-/
noncomputable def iidSymmetricAmbientVectorAt
    {Omega : Type*} [MeasurableSpace Omega]
    (mu : Measure Omega) (Z : Omega -> Prim.Vec d)
    (reference : Prim.Idx d) (profile : PrincipalProfile d)
    (location : Prim.Vec d) (Q : Prim.Mat d) :
    Omega -> Prim.Vec d :=
  fun omega => location + Matrix.mulVec Q
    (fun i => Real.sqrt (profile.eigenvalue i) *
      (Z omega i /
        Real.sqrt (∫ omega, (Z omega reference) ^ (2 : Nat) ∂mu)))

/-- The direct i.i.d. formula is definitionally the ambient law-model realization. -/
@[simp] theorem lawAmbientVectorAt_ofIIDSymmetric
    {Omega : Type*} [MeasurableSpace Omega] {mu : Measure Omega}
    {Z : Omega -> Prim.Vec d} [IsProbabilityMeasure mu]
    (hZ : Measurable Z) (reference : Prim.Idx d)
    (hindep : iIndepFun (fun i omega => Z omega i) mu)
    (hident : forall i, IdentDistrib (fun omega => Z omega i)
      (fun omega => Z omega reference) mu mu)
    (hsymmetric : IdentDistrib (fun omega => Z omega reference)
      (fun omega => -Z omega reference) mu mu)
    (hintegrable : Integrable
      (fun omega => (Z omega reference) ^ (2 : Nat)) mu)
    (hpositive : 0 < ∫ omega, (Z omega reference) ^ (2 : Nat) ∂mu)
    (profile : PrincipalProfile d)
    (heigenvalue_pos : forall i, 0 < profile.eigenvalue i)
    (location : Prim.Vec d) (Q : Prim.Mat d) :
    lawAmbientVectorAt location
        (LawModel.ofIIDSymmetric hZ reference hindep hident hsymmetric
          hintegrable hpositive profile heigenvalue_pos) Q =
      iidSymmetricAmbientVectorAt mu Z reference profile location Q := by
  rfl

namespace Representation

variable {Omega OmegaX : Type*}
    [MeasurableSpace Omega] [MeasurableSpace OmegaX]
    {mu : Measure Omega} {muX : Measure OmegaX}
    {Z : Omega -> Prim.Vec d} {X : OmegaX -> Prim.Vec d}

/--
Construct the action-based theorem representation directly from primitive
i.i.d. symmetric-coordinate assumptions and the explicit ambient law.
-/
noncomputable def ofIIDSymmetric
    [IsProbabilityMeasure mu] [IsProbabilityMeasure muX]
    (hZ : Measurable Z) (reference : Prim.Idx d)
    (hindep : iIndepFun (fun i omega => Z omega i) mu)
    (hident : forall i, IdentDistrib (fun omega => Z omega i)
      (fun omega => Z omega reference) mu mu)
    (hsymmetric : IdentDistrib (fun omega => Z omega reference)
      (fun omega => -Z omega reference) mu mu)
    (hintegrable : Integrable
      (fun omega => (Z omega reference) ^ (2 : Nat)) mu)
    (hpositive : 0 < ∫ omega, (Z omega reference) ^ (2 : Nat) ∂mu)
    (profile : PrincipalProfile d)
    (heigenvalue_pos : forall i, 0 < profile.eigenvalue i)
    (location : Prim.Vec d) (Q : Prim.Mat d)
    (hQ : Q ∈ Matrix.orthogonalGroup (Prim.Idx d) Real)
    (hX : IdentDistrib X
      (iidSymmetricAmbientVectorAt mu Z reference profile location Q) muX mu) :
    Representation muX X :=
  let L := LawModel.ofIIDSymmetric hZ reference hindep hident hsymmetric
    hintegrable hpositive profile heigenvalue_pos
  Representation.ofLawModel L location Q hQ (by simpa using hX)

/--
Publication-facing i.i.d. theorem. Primitive independent, identically
distributed, symmetric coordinate assumptions directly imply the joint
fixed-cardinality PCA-coordinate certificate for trace, equal-probability
coverage and volume, and covariance Frobenius norm.
-/
theorem iidSymmetricActualPcaSelectionOptimality [NeZero d]
    [IsProbabilityMeasure mu] [IsProbabilityMeasure muX]
    (hZ : Measurable Z) (reference : Prim.Idx d)
    (hindep : iIndepFun (fun i omega => Z omega i) mu)
    (hident : forall i, IdentDistrib (fun omega => Z omega i)
      (fun omega => Z omega reference) mu mu)
    (hsymmetric : IdentDistrib (fun omega => Z omega reference)
      (fun omega => -Z omega reference) mu mu)
    (hintegrable : Integrable
      (fun omega => (Z omega reference) ^ (2 : Nat)) mu)
    (hpositive : 0 < ∫ omega, (Z omega reference) ^ (2 : Nat) ∂mu)
    (profile : PrincipalProfile d)
    (heigenvalue_pos : forall i, 0 < profile.eigenvalue i)
    (location : Prim.Vec d) (Q : Prim.Mat d)
    (hQ : Q ∈ Matrix.orthogonalGroup (Prim.Idx d) Real)
    (hX : IdentDistrib X
      (iidSymmetricAmbientVectorAt mu Z reference profile location Q) muX mu)
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2)
    (k : Nat) (hk_pos : 0 < k) (hk_le : k <= d) :
    let E := ofIIDSymmetric hZ reference hindep hident hsymmetric
      hintegrable hpositive profile heigenvalue_pos location Q hQ hX
    ActualPcaJointSelectionOptimality E alpha hpos hhalf k := by
  exact actualPcaJointSelectionOptimality
    (ofIIDSymmetric hZ reference hindep hident hsymmetric
      hintegrable hpositive profile heigenvalue_pos location Q hQ hX)
    alpha hpos hhalf k hk_pos hk_le

end Representation

end

end Prim.Elliptical.SignedExchangeableCoordinates
