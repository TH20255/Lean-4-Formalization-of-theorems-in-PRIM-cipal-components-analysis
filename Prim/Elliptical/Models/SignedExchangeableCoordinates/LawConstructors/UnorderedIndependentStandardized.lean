import Prim.Elliptical.Models.SignedExchangeableCoordinates.LawConstructors.IndependentStandardized
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
Remove the coordinate-ordering premise from the independent standardized
constructor. Raw second moments are sorted internally, while the coordinates
and columns of the orthogonal basis are transported by the same permutation.
-/

namespace Prim.Elliptical.SignedExchangeableCoordinates

open MeasureTheory ProbabilityTheory

noncomputable section

variable {d : Nat} {Omega : Type*} [MeasurableSpace Omega]
    {mu : Measure Omega} {W : Omega -> Prim.Vec d}

/-- Canonical coordinate used by the publication-facing independent model. -/
def canonicalCoordinate (d : Nat) [NeZero d] : Prim.Idx d := 0

/-- Relabel a random coordinate vector by a permutation. -/
def reorderCoordinates (sigma : Equiv.Perm (Prim.Idx d))
    (W : Omega -> Prim.Vec d) : Omega -> Prim.Vec d :=
  fun omega i => W omega (sigma i)

/-- Relabel the columns of a basis matrix by the same permutation. -/
def reorderBasisColumns (Q : Prim.Mat d)
    (sigma : Equiv.Perm (Prim.Idx d)) : Prim.Mat d :=
  Q.submatrix id sigma

/-- Permutation that lists coordinate second moments in decreasing order. -/
noncomputable def secondMomentDescendingPermutation
    (mu : Measure Omega) (W : Omega -> Prim.Vec d) :
    Equiv.Perm (Prim.Idx d) :=
  Tuple.sort (coordinateSecondMoment mu W) *
    (Fin.revPerm : Equiv.Perm (Prim.Idx d))

/-- Raw coordinates relabeled into decreasing second-moment order. -/
noncomputable def secondMomentSortedCoordinates
    (mu : Measure Omega) (W : Omega -> Prim.Vec d) :
    Omega -> Prim.Vec d :=
  reorderCoordinates (secondMomentDescendingPermutation mu W) W

/-- Basis columns relabeled to match `secondMomentSortedCoordinates`. -/
noncomputable def secondMomentSortedBasis
    (mu : Measure Omega) (W : Omega -> Prim.Vec d) (Q : Prim.Mat d) :
    Prim.Mat d :=
  reorderBasisColumns Q (secondMomentDescendingPermutation mu W)

omit [MeasurableSpace Omega] in
@[simp] theorem reorderCoordinates_apply
    (sigma : Equiv.Perm (Prim.Idx d)) (omega : Omega) (i : Prim.Idx d) :
    reorderCoordinates sigma W omega i = W omega (sigma i) :=
  rfl

@[simp] theorem reorderBasisColumns_apply
    (Q : Prim.Mat d) (sigma : Equiv.Perm (Prim.Idx d))
    (i j : Prim.Idx d) :
    reorderBasisColumns Q sigma i j = Q i (sigma j) :=
  rfl

@[simp] theorem coordinateSecondMoment_reorderCoordinates
    (sigma : Equiv.Perm (Prim.Idx d)) (i : Prim.Idx d) :
    coordinateSecondMoment mu (reorderCoordinates sigma W) i =
      coordinateSecondMoment mu W (sigma i) :=
  rfl

@[simp] theorem varianceStandardizedCoordinates_reorderCoordinates
    (sigma : Equiv.Perm (Prim.Idx d)) (omega : Omega) (i : Prim.Idx d) :
    varianceStandardizedCoordinates mu (reorderCoordinates sigma W) omega i =
      varianceStandardizedCoordinates mu W omega (sigma i) :=
  rfl

theorem secondMomentDescendingPermutation_antitone :
    Antitone (coordinateSecondMoment mu W ∘
      secondMomentDescendingPermutation mu W) := by
  rw [secondMomentDescendingPermutation, Equiv.Perm.coe_mul,
    ← Function.comp_assoc]
  exact (Tuple.monotone_sort (coordinateSecondMoment mu W)).comp_antitone
    fun _ _ h => Fin.rev_le_rev.mpr h

theorem coordinateSecondMoment_secondMomentSortedCoordinates_antitone :
    Antitone
      (coordinateSecondMoment mu (secondMomentSortedCoordinates mu W)) := by
  simpa [secondMomentSortedCoordinates, Function.comp_def] using
    (secondMomentDescendingPermutation_antitone (mu := mu) (W := W))

theorem measurable_reorderCoordinates (hW : Measurable W)
    (sigma : Equiv.Perm (Prim.Idx d)) :
    Measurable (reorderCoordinates sigma W) := by
  apply measurable_pi_lambda
  intro i
  exact (measurable_pi_apply (sigma i)).comp hW

theorem iIndepFun_reorderCoordinates
    (hindep : iIndepFun (fun i omega => W omega i) mu)
    (sigma : Equiv.Perm (Prim.Idx d)) :
    iIndepFun (fun i omega => reorderCoordinates sigma W omega i) mu := by
  exact hindep.precomp sigma.injective

theorem standardizedIdentDistrib_reorderCoordinates
    (reference : Prim.Idx d)
    (hstandardized_ident : forall i,
      IdentDistrib
        (fun omega => varianceStandardizedCoordinates mu W omega i)
        (fun omega => varianceStandardizedCoordinates mu W omega reference)
        mu mu)
    (sigma : Equiv.Perm (Prim.Idx d)) (i : Prim.Idx d) :
    IdentDistrib
      (fun omega => varianceStandardizedCoordinates mu
        (reorderCoordinates sigma W) omega i)
      (fun omega => varianceStandardizedCoordinates mu
        (reorderCoordinates sigma W) omega (sigma.symm reference))
      mu mu := by
  simpa using hstandardized_ident (sigma i)

theorem symmetricReference_reorderCoordinates
    (reference : Prim.Idx d)
    (hsymmetric : IdentDistrib (fun omega => W omega reference)
      (fun omega => -W omega reference) mu mu)
    (sigma : Equiv.Perm (Prim.Idx d)) :
    IdentDistrib
      (fun omega => reorderCoordinates sigma W omega (sigma.symm reference))
      (fun omega => -reorderCoordinates sigma W omega (sigma.symm reference))
      mu mu := by
  simpa using hsymmetric

theorem integrable_sq_reorderCoordinates
    (hintegrable : forall i,
      Integrable (fun omega => (W omega i) ^ (2 : Nat)) mu)
    (sigma : Equiv.Perm (Prim.Idx d)) (i : Prim.Idx d) :
    Integrable
      (fun omega => (reorderCoordinates sigma W omega i) ^ (2 : Nat)) mu :=
  hintegrable (sigma i)

theorem secondMoment_reorderCoordinates_pos
    (hpositive : forall i, 0 < coordinateSecondMoment mu W i)
    (sigma : Equiv.Perm (Prim.Idx d)) (i : Prim.Idx d) :
    0 < coordinateSecondMoment mu (reorderCoordinates sigma W) i := by
  simpa using hpositive (sigma i)

omit [MeasurableSpace Omega] in
theorem reorderBasisColumns_mulVec_reorderCoordinates
    (Q : Prim.Mat d) (sigma : Equiv.Perm (Prim.Idx d))
    (omega : Omega) :
    Matrix.mulVec (reorderBasisColumns Q sigma)
        (reorderCoordinates sigma W omega) =
      Matrix.mulVec Q (W omega) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, reorderBasisColumns_apply,
    reorderCoordinates_apply]
  exact Equiv.sum_comp sigma (fun j => Q i j * W omega j)

theorem reorderBasisColumns_mem_orthogonalGroup
    (Q : Prim.Mat d) (sigma : Equiv.Perm (Prim.Idx d))
    (hQ : Q ∈ Matrix.orthogonalGroup (Prim.Idx d) Real) :
    reorderBasisColumns Q sigma ∈
      Matrix.orthogonalGroup (Prim.Idx d) Real := by
  have hP : (sigma⁻¹).permMatrix Real ∈
      Matrix.orthogonalGroup (Prim.Idx d) Real := by
    rw [Matrix.mem_orthogonalGroup_iff]
    rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul]
    simp
  have hmul := mul_mem hQ hP
  simpa [reorderBasisColumns, PEquiv.mul_toMatrix_toPEquiv] using hmul

namespace LawModel

/--
Construct the law model from unordered independent coordinates. The raw
second moments are sorted internally and become the principal spectrum.
-/
noncomputable def ofIndependentStandardizedAtReference [IsProbabilityMeasure mu]
    (hW : Measurable W) (reference : Prim.Idx d)
    (hindep : iIndepFun (fun i omega => W omega i) mu)
    (hstandardized_ident : forall i,
      IdentDistrib
        (fun omega => varianceStandardizedCoordinates mu W omega i)
        (fun omega => varianceStandardizedCoordinates mu W omega reference)
        mu mu)
    (hsymmetric : IdentDistrib (fun omega => W omega reference)
      (fun omega => -W omega reference) mu mu)
    (hintegrable : forall i,
      Integrable (fun omega => (W omega i) ^ (2 : Nat)) mu)
    (hpositive : forall i, 0 < coordinateSecondMoment mu W i) :
    LawModel mu
      (varianceStandardizedCoordinates mu
        (secondMomentSortedCoordinates mu W)) :=
  let sigma := secondMomentDescendingPermutation mu W
  ofIndependentStandardizedOfAntitone
    (measurable_reorderCoordinates hW sigma)
    (sigma.symm reference)
    (iIndepFun_reorderCoordinates hindep sigma)
    (fun i => standardizedIdentDistrib_reorderCoordinates
      reference hstandardized_ident sigma i)
    (symmetricReference_reorderCoordinates reference hsymmetric sigma)
    (fun i => integrable_sq_reorderCoordinates hintegrable sigma i)
    (fun i => secondMoment_reorderCoordinates_pos hpositive sigma i)
    coordinateSecondMoment_secondMomentSortedCoordinates_antitone

/-- The internally sorted law model recovers the sorted raw coordinates. -/
theorem ofIndependentStandardizedAtReference_Y [IsProbabilityMeasure mu]
    (hW : Measurable W) (reference : Prim.Idx d)
    (hindep : iIndepFun (fun i omega => W omega i) mu)
    (hstandardized_ident : forall i,
      IdentDistrib
        (fun omega => varianceStandardizedCoordinates mu W omega i)
        (fun omega => varianceStandardizedCoordinates mu W omega reference)
        mu mu)
    (hsymmetric : IdentDistrib (fun omega => W omega reference)
      (fun omega => -W omega reference) mu mu)
    (hintegrable : forall i,
      Integrable (fun omega => (W omega i) ^ (2 : Nat)) mu)
    (hpositive : forall i, 0 < coordinateSecondMoment mu W i) :
    (ofIndependentStandardizedAtReference hW reference hindep hstandardized_ident
      hsymmetric hintegrable hpositive).Y =
      secondMomentSortedCoordinates mu W := by
  exact ofIndependentStandardizedOfAntitone_Y
    (measurable_reorderCoordinates hW _)
    ((secondMomentDescendingPermutation mu W).symm reference)
    (iIndepFun_reorderCoordinates hindep _)
    (fun i => standardizedIdentDistrib_reorderCoordinates
      reference hstandardized_ident _ i)
    (symmetricReference_reorderCoordinates reference hsymmetric _)
    (fun i => integrable_sq_reorderCoordinates hintegrable _ i)
    (fun i => secondMoment_reorderCoordinates_pos hpositive _ i)
    coordinateSecondMoment_secondMomentSortedCoordinates_antitone

/--
Canonical unordered law model. Coordinate `0` is selected internally as the
reference for the common standardized law.
-/
noncomputable def ofIndependentStandardized [NeZero d]
    [IsProbabilityMeasure mu]
    (hW : Measurable W)
    (hindep : iIndepFun (fun i omega => W omega i) mu)
    (hstandardized_ident : forall i,
      IdentDistrib
        (fun omega => varianceStandardizedCoordinates mu W omega i)
        (fun omega => varianceStandardizedCoordinates mu W omega
          (canonicalCoordinate d))
        mu mu)
    (hsymmetric : IdentDistrib
      (fun omega => W omega (canonicalCoordinate d))
      (fun omega => -W omega (canonicalCoordinate d)) mu mu)
    (hintegrable : forall i,
      Integrable (fun omega => (W omega i) ^ (2 : Nat)) mu)
    (hpositive : forall i, 0 < coordinateSecondMoment mu W i) :
    LawModel mu
      (varianceStandardizedCoordinates mu
        (secondMomentSortedCoordinates mu W)) :=
  ofIndependentStandardizedAtReference hW (canonicalCoordinate d) hindep
    hstandardized_ident hsymmetric hintegrable hpositive

/-- The canonical law model recovers the internally sorted raw coordinates. -/
theorem ofIndependentStandardized_Y [NeZero d] [IsProbabilityMeasure mu]
    (hW : Measurable W)
    (hindep : iIndepFun (fun i omega => W omega i) mu)
    (hstandardized_ident : forall i,
      IdentDistrib
        (fun omega => varianceStandardizedCoordinates mu W omega i)
        (fun omega => varianceStandardizedCoordinates mu W omega
          (canonicalCoordinate d))
        mu mu)
    (hsymmetric : IdentDistrib
      (fun omega => W omega (canonicalCoordinate d))
      (fun omega => -W omega (canonicalCoordinate d)) mu mu)
    (hintegrable : forall i,
      Integrable (fun omega => (W omega i) ^ (2 : Nat)) mu)
    (hpositive : forall i, 0 < coordinateSecondMoment mu W i) :
    (ofIndependentStandardized hW hindep hstandardized_ident
      hsymmetric hintegrable hpositive).Y =
      secondMomentSortedCoordinates mu W :=
  ofIndependentStandardizedAtReference_Y hW (canonicalCoordinate d) hindep
    hstandardized_ident hsymmetric hintegrable hpositive

end LawModel

/-- The sorted law and transported basis still realize exactly `location + Q W`. -/
theorem lawAmbientVectorAt_ofIndependentStandardizedAtReference
    [IsProbabilityMeasure mu]
    (hW : Measurable W) (reference : Prim.Idx d)
    (hindep : iIndepFun (fun i omega => W omega i) mu)
    (hstandardized_ident : forall i,
      IdentDistrib
        (fun omega => varianceStandardizedCoordinates mu W omega i)
        (fun omega => varianceStandardizedCoordinates mu W omega reference)
        mu mu)
    (hsymmetric : IdentDistrib (fun omega => W omega reference)
      (fun omega => -W omega reference) mu mu)
    (hintegrable : forall i,
      Integrable (fun omega => (W omega i) ^ (2 : Nat)) mu)
    (hpositive : forall i, 0 < coordinateSecondMoment mu W i)
    (location : Prim.Vec d) (Q : Prim.Mat d) :
    lawAmbientVectorAt location
        (LawModel.ofIndependentStandardizedAtReference hW reference hindep
          hstandardized_ident hsymmetric hintegrable hpositive)
        (secondMomentSortedBasis mu W Q) =
      independentStandardizedAmbientVectorAt W location Q := by
  funext omega
  simp only [lawAmbientVectorAt, independentStandardizedAmbientVectorAt]
  rw [LawModel.ofIndependentStandardizedAtReference_Y hW reference hindep
    hstandardized_ident hsymmetric hintegrable hpositive]
  exact congrArg (fun x => location + x)
    (reorderBasisColumns_mulVec_reorderCoordinates Q _ omega)

/-- The canonical sorted law and transported basis realize `location + Q W`. -/
theorem lawAmbientVectorAt_ofIndependentStandardized [NeZero d]
    [IsProbabilityMeasure mu]
    (hW : Measurable W)
    (hindep : iIndepFun (fun i omega => W omega i) mu)
    (hstandardized_ident : forall i,
      IdentDistrib
        (fun omega => varianceStandardizedCoordinates mu W omega i)
        (fun omega => varianceStandardizedCoordinates mu W omega
          (canonicalCoordinate d))
        mu mu)
    (hsymmetric : IdentDistrib
      (fun omega => W omega (canonicalCoordinate d))
      (fun omega => -W omega (canonicalCoordinate d)) mu mu)
    (hintegrable : forall i,
      Integrable (fun omega => (W omega i) ^ (2 : Nat)) mu)
    (hpositive : forall i, 0 < coordinateSecondMoment mu W i)
    (location : Prim.Vec d) (Q : Prim.Mat d) :
    lawAmbientVectorAt location
        (LawModel.ofIndependentStandardized hW hindep
          hstandardized_ident hsymmetric hintegrable hpositive)
        (secondMomentSortedBasis mu W Q) =
      independentStandardizedAmbientVectorAt W location Q :=
  lawAmbientVectorAt_ofIndependentStandardizedAtReference hW
    (canonicalCoordinate d) hindep hstandardized_ident hsymmetric
    hintegrable hpositive location Q

namespace Representation

variable {OmegaX : Type*} [MeasurableSpace OmegaX]
    {muX : Measure OmegaX} {X : OmegaX -> Prim.Vec d}

/-- Build the theorem representation from unordered raw independent coordinates. -/
noncomputable def ofIndependentStandardizedAtReference
    [IsProbabilityMeasure mu] [IsProbabilityMeasure muX]
    (hW : Measurable W) (reference : Prim.Idx d)
    (hindep : iIndepFun (fun i omega => W omega i) mu)
    (hstandardized_ident : forall i,
      IdentDistrib
        (fun omega => varianceStandardizedCoordinates mu W omega i)
        (fun omega => varianceStandardizedCoordinates mu W omega reference)
        mu mu)
    (hsymmetric : IdentDistrib (fun omega => W omega reference)
      (fun omega => -W omega reference) mu mu)
    (hintegrable : forall i,
      Integrable (fun omega => (W omega i) ^ (2 : Nat)) mu)
    (hpositive : forall i, 0 < coordinateSecondMoment mu W i)
    (location : Prim.Vec d) (Q : Prim.Mat d)
    (hQ : Q ∈ Matrix.orthogonalGroup (Prim.Idx d) Real)
    (hX : IdentDistrib X
      (independentStandardizedAmbientVectorAt W location Q) muX mu) :
    Representation muX X :=
  let L := LawModel.ofIndependentStandardizedAtReference hW reference hindep
    hstandardized_ident hsymmetric hintegrable hpositive
  Representation.ofLawModel L location (secondMomentSortedBasis mu W Q)
    (reorderBasisColumns_mem_orthogonalGroup Q _ hQ) (by
      rw [lawAmbientVectorAt_ofIndependentStandardizedAtReference hW reference hindep
        hstandardized_ident hsymmetric hintegrable hpositive]
      exact hX)

/--
Build the theorem representation using coordinate `0` as the internal
reference for the common standardized law.
-/
noncomputable def ofIndependentStandardized [NeZero d]
    [IsProbabilityMeasure mu] [IsProbabilityMeasure muX]
    (hW : Measurable W)
    (hindep : iIndepFun (fun i omega => W omega i) mu)
    (hstandardized_ident : forall i,
      IdentDistrib
        (fun omega => varianceStandardizedCoordinates mu W omega i)
        (fun omega => varianceStandardizedCoordinates mu W omega
          (canonicalCoordinate d))
        mu mu)
    (hsymmetric : IdentDistrib
      (fun omega => W omega (canonicalCoordinate d))
      (fun omega => -W omega (canonicalCoordinate d)) mu mu)
    (hintegrable : forall i,
      Integrable (fun omega => (W omega i) ^ (2 : Nat)) mu)
    (hpositive : forall i, 0 < coordinateSecondMoment mu W i)
    (location : Prim.Vec d) (Q : Prim.Mat d)
    (hQ : Q ∈ Matrix.orthogonalGroup (Prim.Idx d) Real)
    (hX : IdentDistrib X
      (independentStandardizedAmbientVectorAt W location Q) muX mu) :
    Representation muX X :=
  ofIndependentStandardizedAtReference hW (canonicalCoordinate d) hindep
    hstandardized_ident hsymmetric hintegrable hpositive location Q hQ hX

/-- Compatibility theorem with an explicit reference coordinate. -/
theorem independentStandardizedActualPcaSelectionOptimalityAtReference [NeZero d]
    [IsProbabilityMeasure mu] [IsProbabilityMeasure muX]
    (hW : Measurable W) (reference : Prim.Idx d)
    (hindep : iIndepFun (fun i omega => W omega i) mu)
    (hstandardized_ident : forall i,
      IdentDistrib
        (fun omega => varianceStandardizedCoordinates mu W omega i)
        (fun omega => varianceStandardizedCoordinates mu W omega reference)
        mu mu)
    (hsymmetric : IdentDistrib (fun omega => W omega reference)
      (fun omega => -W omega reference) mu mu)
    (hintegrable : forall i,
      Integrable (fun omega => (W omega i) ^ (2 : Nat)) mu)
    (hpositive : forall i, 0 < coordinateSecondMoment mu W i)
    (location : Prim.Vec d) (Q : Prim.Mat d)
    (hQ : Q ∈ Matrix.orthogonalGroup (Prim.Idx d) Real)
    (hX : IdentDistrib X
      (independentStandardizedAmbientVectorAt W location Q) muX mu)
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2)
    (k : Nat) (hk_pos : 0 < k) (hk_le : k <= d) :
    let E := ofIndependentStandardizedAtReference hW reference hindep
      hstandardized_ident hsymmetric hintegrable hpositive
      location Q hQ hX
    ActualPcaJointSelectionOptimality E alpha hpos hhalf k := by
  exact actualPcaJointSelectionOptimality
    (ofIndependentStandardizedAtReference hW reference hindep hstandardized_ident
      hsymmetric hintegrable hpositive location Q hQ hX)
    alpha hpos hhalf k hk_pos hk_le

/--
Publication-facing independent-coordinate theorem. Coordinate ordering and the
reference coordinate are both selected internally.
-/
theorem independentStandardizedActualPcaSelectionOptimality [NeZero d]
    [IsProbabilityMeasure mu] [IsProbabilityMeasure muX]
    (hW : Measurable W)
    (hindep : iIndepFun (fun i omega => W omega i) mu)
    (hstandardized_ident : forall i,
      IdentDistrib
        (fun omega => varianceStandardizedCoordinates mu W omega i)
        (fun omega => varianceStandardizedCoordinates mu W omega
          (canonicalCoordinate d))
        mu mu)
    (hsymmetric : IdentDistrib
      (fun omega => W omega (canonicalCoordinate d))
      (fun omega => -W omega (canonicalCoordinate d)) mu mu)
    (hintegrable : forall i,
      Integrable (fun omega => (W omega i) ^ (2 : Nat)) mu)
    (hpositive : forall i, 0 < coordinateSecondMoment mu W i)
    (location : Prim.Vec d) (Q : Prim.Mat d)
    (hQ : Q ∈ Matrix.orthogonalGroup (Prim.Idx d) Real)
    (hX : IdentDistrib X
      (independentStandardizedAmbientVectorAt W location Q) muX mu)
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2)
    (k : Nat) (hk_pos : 0 < k) (hk_le : k <= d) :
    let E := ofIndependentStandardized hW hindep hstandardized_ident
      hsymmetric hintegrable hpositive location Q hQ hX
    ActualPcaJointSelectionOptimality E alpha hpos hhalf k := by
  exact actualPcaJointSelectionOptimality
    (ofIndependentStandardized hW hindep hstandardized_ident
      hsymmetric hintegrable hpositive location Q hQ hX)
    alpha hpos hhalf k hk_pos hk_le

end Representation

end

end Prim.Elliptical.SignedExchangeableCoordinates
