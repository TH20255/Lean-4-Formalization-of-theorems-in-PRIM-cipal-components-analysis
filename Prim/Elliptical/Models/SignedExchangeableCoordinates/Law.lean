import Prim.Elliptical.Models.SignedExchangeableCoordinates.Frobenius

/-!
Law-level signed exchangeability and its canonical sample-space realization.

The user-facing assumptions are distributional invariance of `Z` under every
transposition with one reference coordinate and one reference-coordinate sign
flip. These reference transpositions generate all finite coordinate
permutations. Pushing the law of `Z` to `Prim.Vec d` then turns the derived
signed-permutation invariance into the explicit measure-preserving actions
required by `SignedExchangeableCoordinates.Model`.
-/

namespace Prim.Elliptical.SignedExchangeableCoordinates

open MeasureTheory ProbabilityTheory

noncomputable section

variable {d : Nat}

/-- Relabel coordinates by `sigma`. -/
def coordinatePermutationEquiv (sigma : Equiv.Perm (Prim.Idx d)) :
    MeasurableEquiv (Prim.Vec d) (Prim.Vec d) :=
  MeasurableEquiv.piCongrLeft (fun _ : Prim.Idx d => Real) sigma.symm

@[simp] theorem coordinatePermutationEquiv_apply
    (sigma : Equiv.Perm (Prim.Idx d)) (z : Prim.Vec d) (j : Prim.Idx d) :
    coordinatePermutationEquiv sigma z j = z (sigma j) := by
  simpa [coordinatePermutationEquiv] using
    MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : Prim.Idx d => Real) sigma.symm z (sigma j)

/-- Flip exactly coordinate `i`. -/
def coordinateSignFlip (i : Prim.Idx d) (z : Prim.Vec d) : Prim.Vec d :=
  fun j => if j = i then -z j else z j

theorem measurable_coordinateSignFlip (i : Prim.Idx d) :
    Measurable (coordinateSignFlip i) := by
  apply measurable_pi_lambda
  intro j
  by_cases hji : j = i
  · subst j
    simpa [coordinateSignFlip] using
      (measurable_pi_apply i : Measurable (fun z : Prim.Vec d => z i)).neg
  · simpa [coordinateSignFlip, hji] using
      (measurable_pi_apply j : Measurable (fun z : Prim.Vec d => z j))

/-- A coordinate sign flip is a measurable involution. -/
def coordinateSignFlipEquiv (i : Prim.Idx d) :
    MeasurableEquiv (Prim.Vec d) (Prim.Vec d) where
  toFun := coordinateSignFlip i
  invFun := coordinateSignFlip i
  left_inv := by
    intro z
    ext j
    by_cases hji : j = i <;> simp [coordinateSignFlip, hji]
  right_inv := by
    intro z
    ext j
    by_cases hji : j = i <;> simp [coordinateSignFlip, hji]
  measurable_toFun := measurable_coordinateSignFlip i
  measurable_invFun := measurable_coordinateSignFlip i

@[simp] theorem coordinateSignFlipEquiv_apply_same
    (i : Prim.Idx d) (z : Prim.Vec d) :
    coordinateSignFlipEquiv i z i = -z i := by
  simp [coordinateSignFlipEquiv, coordinateSignFlip]

@[simp] theorem coordinateSignFlipEquiv_apply_of_ne
    {i j : Prim.Idx d} (hji : j ≠ i) (z : Prim.Vec d) :
    coordinateSignFlipEquiv i z j = z j := by
  simp [coordinateSignFlipEquiv, coordinateSignFlip, hji]

/-- Flipping coordinate `i` is conjugate to flipping `r` by the swap of `i` and `r`. -/
theorem coordinateSignFlipEquiv_eq_swap_conjugate
    (i r : Prim.Idx d) :
    (fun z => coordinatePermutationEquiv (Equiv.swap i r)
      (coordinateSignFlipEquiv r
        (coordinatePermutationEquiv (Equiv.swap i r) z))) =
      coordinateSignFlipEquiv i := by
  funext z j
  simp only [coordinatePermutationEquiv_apply]
  by_cases hji : j = i
  · subst j
    rw [Equiv.swap_apply_left, coordinateSignFlipEquiv_apply_same,
      coordinatePermutationEquiv_apply, Equiv.swap_apply_right,
      coordinateSignFlipEquiv_apply_same]
  · by_cases hjr : j = r
    · subst j
      rw [Equiv.swap_apply_right,
        coordinateSignFlipEquiv_apply_of_ne (Ne.symm hji),
        coordinatePermutationEquiv_apply, Equiv.swap_apply_left,
        coordinateSignFlipEquiv_apply_of_ne hji]
    · have hswap : Equiv.swap i r j = j :=
        Equiv.swap_apply_of_ne_of_ne hji hjr
      rw [hswap, coordinateSignFlipEquiv_apply_of_ne hjr,
        coordinatePermutationEquiv_apply, hswap,
        coordinateSignFlipEquiv_apply_of_ne hji]

/--
A random coordinate vector whose law is invariant under signed permutations,
with one finite positive reference-coordinate second moment and an ordered
positive spectrum. No action on the original sample space is supplied.
-/
structure LawModel
    {Omega : Type*} [MeasurableSpace Omega]
    (mu : Measure Omega) (Z : Omega -> Prim.Vec d) where
  probability : IsProbabilityMeasure mu
  measurable_Z : Measurable Z
  reference : Prim.Idx d
  integrable_reference_sq :
    Integrable (fun omega => (Z omega reference) ^ (2 : Nat)) mu
  referenceSecondMoment_pos :
    0 < ∫ omega, (Z omega reference) ^ (2 : Nat) ∂mu
  profile : PrincipalProfile d
  eigenvalue_pos : forall i, 0 < profile.eigenvalue i
  referenceTransposition_identDistrib : forall i, i ≠ reference ->
    IdentDistrib Z
      (coordinatePermutationEquiv (Equiv.swap i reference) ∘ Z) mu mu
  referenceSignFlip_identDistrib :
    IdentDistrib Z (coordinateSignFlipEquiv reference ∘ Z) mu mu

attribute [instance] LawModel.probability

namespace LawModel

variable {Omega : Type*} [MeasurableSpace Omega]
    {mu : Measure Omega} {Z : Omega -> Prim.Vec d}
    (L : LawModel mu Z)

/-- The common second moment is defined by the chosen reference coordinate. -/
noncomputable def commonSecondMoment : Real :=
  ∫ omega, (Z omega L.reference) ^ (2 : Nat) ∂mu

theorem commonSecondMoment_pos : 0 < L.commonSecondMoment :=
  L.referenceSecondMoment_pos

/-- Law invariance under coordinate permutations is closed under multiplication. -/
theorem permutation_identDistrib_mul
    {sigma tau : Equiv.Perm (Prim.Idx d)}
    (hsigma : IdentDistrib Z (coordinatePermutationEquiv sigma ∘ Z) mu mu)
    (htau : IdentDistrib Z (coordinatePermutationEquiv tau ∘ Z) mu mu) :
    IdentDistrib Z (coordinatePermutationEquiv (sigma * tau) ∘ Z) mu mu := by
  have hcomp := htau.trans
    (hsigma.comp (coordinatePermutationEquiv tau).measurable)
  convert hcomp using 1
  funext omega j
  simp only [Function.comp_apply, coordinatePermutationEquiv_apply,
    Equiv.Perm.mul_apply]

/-- Reference-coordinate transpositions generate invariance under every swap. -/
theorem swap_identDistrib (L : LawModel mu Z) (i j : Prim.Idx d) :
    IdentDistrib Z
      (coordinatePermutationEquiv (Equiv.swap i j) ∘ Z) mu mu := by
  by_cases hij : i = j
  · subst j
    simpa using IdentDistrib.refl L.measurable_Z.aemeasurable
  by_cases hir : i = L.reference
  · subst i
    simpa only [Equiv.swap_comm L.reference j] using
      L.referenceTransposition_identDistrib j (Ne.symm hij)
  by_cases hjr : j = L.reference
  · subst j
    exact L.referenceTransposition_identDistrib i hir
  · have hi := L.referenceTransposition_identDistrib i hir
    have hj := L.referenceTransposition_identDistrib j hjr
    have hproduct := permutation_identDistrib_mul
      (permutation_identDistrib_mul hi hj) hi
    have hswap :
        Equiv.swap i L.reference * Equiv.swap j L.reference *
            Equiv.swap i L.reference = Equiv.swap i j := by
      have h := Equiv.swap_mul_swap_mul_swap
        (x := j) (y := L.reference) (z := i) hjr (Ne.symm hij)
      rwa [Equiv.swap_comm L.reference i] at h
    simpa only [hswap] using hproduct

/-- Full permutation-law invariance follows from the reference transpositions. -/
theorem permutation_identDistrib (L : LawModel mu Z)
    (sigma : Equiv.Perm (Prim.Idx d)) :
    IdentDistrib Z (coordinatePermutationEquiv sigma ∘ Z) mu mu := by
  induction sigma using Equiv.Perm.swap_induction_on with
  | one =>
      simpa using IdentDistrib.refl L.measurable_Z.aemeasurable
  | swap_mul sigma i j _hij hsigma =>
      exact permutation_identDistrib_mul (L.swap_identDistrib i j) hsigma

/-- Every coordinate has the same law as the reference coordinate. -/
theorem coordinate_identDistrib_reference (i : Prim.Idx d) :
    IdentDistrib (fun omega => Z omega i)
      (fun omega => Z omega L.reference) mu mu := by
  let sigma : Equiv.Perm (Prim.Idx d) := Equiv.swap i L.reference
  have h := (L.permutation_identDistrib sigma).comp (measurable_pi_apply i)
  simpa [sigma, Function.comp_def, Equiv.swap_apply_left] using h

/-- Coordinate squares are identically distributed with the reference square. -/
theorem coordinateSq_identDistrib_reference (i : Prim.Idx d) :
    IdentDistrib (fun omega => (Z omega i) ^ (2 : Nat))
      (fun omega => (Z omega L.reference) ^ (2 : Nat)) mu mu := by
  have h := (L.coordinate_identDistrib_reference i).comp
    (measurable_id.pow_const (2 : Nat))
  simpa [Function.comp_def] using h

/-- Permutation invariance propagates reference-square integrability to every coordinate. -/
theorem integrable_Z_sq (hL : LawModel mu Z) (i : Prim.Idx d) :
    Integrable (fun omega => (Z omega i) ^ (2 : Nat)) mu :=
  (coordinateSq_identDistrib_reference hL i).integrable_iff.mpr
    hL.integrable_reference_sq

/-- Every coordinate second moment equals the reference second moment. -/
theorem integral_Z_sq_eq (i : Prim.Idx d) :
    (∫ omega, (Z omega i) ^ (2 : Nat) ∂mu) = L.commonSecondMoment :=
  (coordinateSq_identDistrib_reference L i).integral_eq

/-- The canonical sample measure is the law of `Z` on coordinate space. -/
def canonicalMeasure (_L : LawModel mu Z) : Measure (Prim.Vec d) :=
  Measure.map Z mu

/-- Coordinate permutation preserves the canonical law. -/
theorem measurePreserving_coordinatePermutationEquiv
    (sigma : Equiv.Perm (Prim.Idx d)) :
    MeasurePreserving (coordinatePermutationEquiv sigma)
      (canonicalMeasure L) (canonicalMeasure L) := by
  refine ⟨(coordinatePermutationEquiv sigma).measurable, ?_⟩
  rw [canonicalMeasure, Measure.map_map
    (coordinatePermutationEquiv sigma).measurable L.measurable_Z]
  exact (L.permutation_identDistrib sigma).map_eq.symm

/-- The supplied reference-coordinate sign flip preserves the canonical law. -/
theorem measurePreserving_referenceCoordinateSignFlipEquiv :
    MeasurePreserving (coordinateSignFlipEquiv L.reference)
      (canonicalMeasure L) (canonicalMeasure L) := by
  refine ⟨(coordinateSignFlipEquiv L.reference).measurable, ?_⟩
  rw [canonicalMeasure, Measure.map_map
    (coordinateSignFlipEquiv L.reference).measurable L.measurable_Z]
  exact L.referenceSignFlip_identDistrib.map_eq.symm

/-- Permutation conjugation propagates sign-flip invariance to every coordinate. -/
theorem measurePreserving_coordinateSignFlipEquiv (i : Prim.Idx d) :
    MeasurePreserving (coordinateSignFlipEquiv i)
      (canonicalMeasure L) (canonicalMeasure L) := by
  let sigma : Equiv.Perm (Prim.Idx d) := Equiv.swap i L.reference
  have hperm := L.measurePreserving_coordinatePermutationEquiv sigma
  have href := L.measurePreserving_referenceCoordinateSignFlipEquiv
  have hconjugate : MeasurePreserving
      (fun z => coordinatePermutationEquiv sigma
        (coordinateSignFlipEquiv L.reference
          (coordinatePermutationEquiv sigma z)))
      (canonicalMeasure L) (canonicalMeasure L) := by
    exact hperm.comp (href.comp hperm)
  rw [show (fun z => coordinatePermutationEquiv sigma
      (coordinateSignFlipEquiv L.reference
        (coordinatePermutationEquiv sigma z))) = coordinateSignFlipEquiv i by
    exact coordinateSignFlipEquiv_eq_swap_conjugate i L.reference] at hconjugate
  exact hconjugate

/-- Every one-coordinate sign-flip law follows from the reference law and permutations. -/
theorem signFlip_identDistrib (hL : LawModel mu Z) (i : Prim.Idx d) :
    IdentDistrib Z (coordinateSignFlipEquiv i ∘ Z) mu mu := by
  refine
    { aemeasurable_fst := hL.measurable_Z.aemeasurable
      aemeasurable_snd :=
        ((coordinateSignFlipEquiv i).measurable.comp hL.measurable_Z).aemeasurable
      map_eq := ?_ }
  rw [← Measure.map_map (coordinateSignFlipEquiv i).measurable hL.measurable_Z]
  exact (hL.measurePreserving_coordinateSignFlipEquiv i).map_eq.symm

/-- The canonical realization required by the action-based theorem engine. -/
noncomputable def toModel : Model d := by
  letI : IsProbabilityMeasure mu := L.probability
  exact
    { Ω := Prim.Vec d
      instMeasurableSpace := inferInstance
      μ := canonicalMeasure L
      probability := Measure.isProbabilityMeasure_map L.measurable_Z.aemeasurable
      Z := id
      measurable_Z := measurable_id
      commonSecondMoment := L.commonSecondMoment
      commonSecondMoment_pos := L.commonSecondMoment_pos
      integrable_Z_sq := by
        intro i
        change Integrable (fun z : Prim.Vec d => z i ^ (2 : Nat))
          (canonicalMeasure L)
        have hsquare : Measurable (fun z : Prim.Vec d => z i ^ (2 : Nat)) :=
          (measurable_pi_apply i).pow_const _
        rw [canonicalMeasure, integrable_map_measure
          hsquare.aestronglyMeasurable L.measurable_Z.aemeasurable]
        simpa [Function.comp_def] using integrable_Z_sq L i
      integral_Z_sq_eq := by
        intro i
        change (∫ z : Prim.Vec d, z i ^ (2 : Nat) ∂canonicalMeasure L) =
          L.commonSecondMoment
        have hsquare : Measurable (fun z : Prim.Vec d => z i ^ (2 : Nat)) :=
          (measurable_pi_apply i).pow_const _
        rw [canonicalMeasure, integral_map L.measurable_Z.aemeasurable
          hsquare.aestronglyMeasurable]
        simpa [Function.comp_def] using integral_Z_sq_eq L i
      profile := L.profile
      eigenvalue_pos := L.eigenvalue_pos
      permutationEquiv := coordinatePermutationEquiv
      permutation_measurePreserving :=
        measurePreserving_coordinatePermutationEquiv L
      permutation_Z := by
        intro sigma z i
        exact coordinatePermutationEquiv_apply sigma z i
      signFlipEquiv := coordinateSignFlipEquiv
      signFlip_measurePreserving := measurePreserving_coordinateSignFlipEquiv L
      signFlip_Z_same := by
        intro i z
        exact coordinateSignFlipEquiv_apply_same i z
      signFlip_Z_of_ne := by
        intro i j hji z
        exact coordinateSignFlipEquiv_apply_of_ne hji z }

@[simp] theorem toModel_mu :
    L.toModel.μ = canonicalMeasure L := rfl

@[simp] theorem toModel_profile : L.toModel.profile = L.profile := rfl

/-- Standardized coordinates on the original sample space. -/
noncomputable def standardizedZ (omega : Omega) : Prim.Vec d :=
  fun i => Z omega i / Real.sqrt L.commonSecondMoment

theorem measurable_standardizedZ : Measurable L.standardizedZ := by
  apply measurable_pi_lambda
  intro i
  exact ((measurable_pi_apply i).comp L.measurable_Z).div_const _

/-- Principal coordinates generated from the original law-level vector. -/
noncomputable def Y (omega : Omega) : Prim.Vec d :=
  fun i => Real.sqrt (L.profile.eigenvalue i) * L.standardizedZ omega i

theorem measurable_Y : Measurable L.Y := by
  apply measurable_pi_lambda
  intro i
  exact measurable_const.mul ((measurable_pi_apply i).comp L.measurable_standardizedZ)

/-- The original and canonical principal-coordinate realizations have the same law. -/
theorem Y_identDistrib_toModel_Y :
    IdentDistrib L.Y L.toModel.Y mu (canonicalMeasure L) := by
  refine
    { aemeasurable_fst := L.measurable_Y.aemeasurable
      aemeasurable_snd := L.toModel.measurable_Y.aemeasurable
      map_eq := ?_ }
  have hfun : L.Y = L.toModel.Y ∘ Z := by
    funext omega i
    rfl
  rw [canonicalMeasure, hfun,
    ← Measure.map_map L.toModel.measurable_Y L.measurable_Z]
  rfl

end LawModel

/-- Ambient realization directly on the original law-level sample space. -/
noncomputable def lawAmbientVectorAt
    {Omega : Type*} [MeasurableSpace Omega] {mu : Measure Omega}
    {Z : Omega -> Prim.Vec d}
    (location : Prim.Vec d) (L : LawModel mu Z) (Q : Prim.Mat d) :
    Omega -> Prim.Vec d :=
  fun omega => location + Matrix.mulVec Q (L.Y omega)

namespace Representation

/--
Joint fixed-cardinality PCA-coordinate decision certificate. It packages trace,
equal-probability coverage and volume, and Frobenius-norm optimality without
asserting uniqueness when eigenvalues are tied.
-/
structure ActualPcaJointSelectionOptimality [NeZero d]
    {Omega : Type*} [MeasurableSpace Omega]
    {mu : Measure Omega} {X : Omega -> Prim.Vec d}
    (E : Representation mu X)
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2)
    (k : Nat) : Prop where
  leading_feasible :
    E.toCovariancePrincipalBasisData.leadingSet k ∈ coordinateSelections d k
  trailing_feasible :
    E.toCovariancePrincipalBasisData.trailingSet k ∈ coordinateSelections d k
  trace_leading_isMinOn :
    IsMinOn (E.actualPcaTrace alpha) (coordinateSelections d k)
      (E.toCovariancePrincipalBasisData.leadingSet k)
  trace_trailing_isMaxOn :
    IsMaxOn (E.actualPcaTrace alpha) (coordinateSelections d k)
      (E.toCovariancePrincipalBasisData.trailingSet k)
  coverage_lowerBound : forall I, I ∈ coordinateSelections d k ->
    1 - (k : ENNReal) * (2 * ENNReal.ofReal alpha) <=
      E.actualPcaBoxProbability alpha I
  equal_probability : forall I, I ∈ coordinateSelections d k ->
    forall J, J ∈ coordinateSelections d k ->
      E.actualPcaBoxProbability alpha I = E.actualPcaBoxProbability alpha J
  volume_trailing_isMinOn :
    IsMinOn (E.actualPcaBoxVolume alpha hpos hhalf) (coordinateSelections d k)
      (E.toCovariancePrincipalBasisData.trailingSet k)
  volume_leading_isMaxOn :
    IsMaxOn (E.actualPcaBoxVolume alpha hpos hhalf) (coordinateSelections d k)
      (E.toCovariancePrincipalBasisData.leadingSet k)
  frobenius_leading_isMinOn :
    IsMinOn (E.actualPcaFrobeniusNorm alpha) (coordinateSelections d k)
      (E.toCovariancePrincipalBasisData.leadingSet k)
  frobenius_trailing_isMaxOn :
    IsMaxOn (E.actualPcaFrobeniusNorm alpha) (coordinateSelections d k)
      (E.toCovariancePrincipalBasisData.trailingSet k)

variable {Omega OmegaX : Type*}
    [MeasurableSpace Omega] [MeasurableSpace OmegaX]
    {mu : Measure Omega} {muX : Measure OmegaX}
    {Z : Omega -> Prim.Vec d} {X : OmegaX -> Prim.Vec d}

/-- Bundle the three existing actual-law optimizer theorems into one certificate. -/
theorem actualPcaJointSelectionOptimality [NeZero d]
    (E : Representation muX X)
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2)
    (k : Nat) (hk_pos : 0 < k) (hk_le : k <= d) :
    ActualPcaJointSelectionOptimality E alpha hpos hhalf k := by
  rcases E.actualPcaTraceSelectionOptimality
      alpha hpos hhalf k hk_pos hk_le with
    ⟨hleading, htrailing, htrace_min, htrace_max⟩
  rcases E.actualPcaEqualProbabilityMinimumVolumeWithCoverage
      alpha hpos hhalf k hk_le with
    ⟨_htrailing, _hleading, hcoverage, hequal, hvolume_min, hvolume_max⟩
  rcases E.actualPcaFrobeniusNormSelectionOptimality
      alpha hpos hhalf k hk_pos hk_le with
    ⟨_hleading, _htrailing, hfrobenius_min, hfrobenius_max⟩
  exact
    { leading_feasible := hleading
      trailing_feasible := htrailing
      trace_leading_isMinOn := htrace_min
      trace_trailing_isMaxOn := htrace_max
      coverage_lowerBound := hcoverage
      equal_probability := hequal
      volume_trailing_isMinOn := hvolume_min
      volume_leading_isMaxOn := hvolume_max
      frobenius_leading_isMinOn := hfrobenius_min
      frobenius_trailing_isMaxOn := hfrobenius_max }

/--
Construct the existing action-based representation from law-level signed
exchangeability and the natural distributional statement `X =d m + Q Y`.
-/
noncomputable def ofLawModel
    (L : LawModel mu Z)
    (location : Prim.Vec d) (Q : Prim.Mat d)
    (hQ : Q ∈ Matrix.orthogonalGroup (Prim.Idx d) Real)
    (hX : IdentDistrib X (lawAmbientVectorAt location L Q) muX mu)
    (hmuX : IsProbabilityMeasure muX := by infer_instance) :
    Representation muX X where
  probability := hmuX
  location := location
  model := L.toModel
  basisMatrix := Q
  basisMatrix_orthogonal := hQ
  identDistrib_ambient := by
    have haffine :
        Measurable (fun y : Prim.Vec d => location + Matrix.mulVec Q y) := by
      apply measurable_pi_lambda
      intro i
      change Measurable (fun y : Prim.Vec d =>
        location i + ∑ j, Q i j * y j)
      exact measurable_const.add (Finset.measurable_sum _ fun j _ =>
        measurable_const.mul (measurable_pi_apply j))
    have hmap := L.Y_identDistrib_toModel_Y.comp haffine
    exact hX.trans (by
      simpa [lawAmbientVectorAt, ambientVectorAt, Function.comp_def] using hmap)

/--
Publication-facing law-level theorem. From signed-exchangeability in law and
`X =d location + Q Y`, it directly returns the joint PCA-coordinate decision
certificate; callers do not first construct an action-based representation.
-/
theorem lawLevelActualPcaSelectionOptimality [NeZero d]
    [IsProbabilityMeasure muX]
    (L : LawModel mu Z)
    (location : Prim.Vec d) (Q : Prim.Mat d)
    (hQ : Q ∈ Matrix.orthogonalGroup (Prim.Idx d) Real)
    (hX : IdentDistrib X (lawAmbientVectorAt location L Q) muX mu)
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2)
    (k : Nat) (hk_pos : 0 < k) (hk_le : k <= d) :
    let E := ofLawModel L location Q hQ hX
    ActualPcaJointSelectionOptimality E alpha hpos hhalf k := by
  exact (ofLawModel L location Q hQ hX).actualPcaJointSelectionOptimality
    alpha hpos hhalf k hk_pos hk_le

end Representation

end


end Prim.Elliptical.SignedExchangeableCoordinates
