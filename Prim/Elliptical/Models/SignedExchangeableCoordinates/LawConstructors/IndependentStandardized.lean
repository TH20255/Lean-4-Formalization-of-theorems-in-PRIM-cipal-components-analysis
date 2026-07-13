import Prim.Elliptical.Models.SignedExchangeableCoordinates.LawConstructors.IIDSymmetric

/-!
Independent symmetric coordinates with a common law after variance
standardization. Their raw coordinate scales become the PCA spectrum.
-/

namespace Prim.Elliptical.SignedExchangeableCoordinates

open MeasureTheory ProbabilityTheory

noncomputable section

variable {d : Nat} {Omega : Type*} [MeasurableSpace Omega]
    {mu : Measure Omega} {W : Omega -> Prim.Vec d}

/-- Raw second moment of coordinate `i`. -/
noncomputable def coordinateSecondMoment
    (mu : Measure Omega) (W : Omega -> Prim.Vec d) (i : Prim.Idx d) : Real :=
  ∫ omega, (W omega i) ^ (2 : Nat) ∂mu

/-- Divide each raw coordinate by its own positive standard deviation. -/
noncomputable def varianceStandardizedCoordinates
    (mu : Measure Omega) (W : Omega -> Prim.Vec d) :
    Omega -> Prim.Vec d :=
  fun omega i => W omega i / Real.sqrt (coordinateSecondMoment mu W i)

/-- The ordered raw coordinate second moments form the absorbed PCA spectrum. -/
def secondMomentProfile
    (hpositive : forall i, 0 < coordinateSecondMoment mu W i)
    (hantitone : Antitone (coordinateSecondMoment mu W)) :
    PrincipalProfile d where
  eigenvalue := coordinateSecondMoment mu W
  lambda_nonneg := fun i => (hpositive i).le
  lambda_antitone := hantitone

theorem measurable_varianceStandardizedCoordinates
    (hW : Measurable W) :
    Measurable (varianceStandardizedCoordinates mu W) := by
  apply measurable_pi_lambda
  intro i
  exact ((measurable_pi_apply i).comp hW).div_const _

theorem iIndepFun_varianceStandardizedCoordinates
    (hindep : iIndepFun (fun i omega => W omega i) mu) :
    iIndepFun
      (fun i omega => varianceStandardizedCoordinates mu W omega i) mu := by
  have h := hindep.comp
    (fun i x => x / Real.sqrt (coordinateSecondMoment mu W i))
    (fun i => measurable_id.div_const _)
  simpa [varianceStandardizedCoordinates, Function.comp_def] using h

theorem varianceStandardized_reference_symmetric
    (reference : Prim.Idx d)
    (hsymmetric : IdentDistrib (fun omega => W omega reference)
      (fun omega => -W omega reference) mu mu) :
    IdentDistrib
      (fun omega => varianceStandardizedCoordinates mu W omega reference)
      (fun omega => -varianceStandardizedCoordinates mu W omega reference)
      mu mu := by
  convert hsymmetric.div_const
      (Real.sqrt (coordinateSecondMoment mu W reference)) using 1
  funext omega
  simp [varianceStandardizedCoordinates]
  ring

theorem integrable_varianceStandardized_sq
    (hintegrable : forall i,
      Integrable (fun omega => (W omega i) ^ (2 : Nat)) mu)
    (i : Prim.Idx d) :
    Integrable (fun omega =>
      (varianceStandardizedCoordinates mu W omega i) ^ (2 : Nat)) mu := by
  simpa [varianceStandardizedCoordinates, div_pow] using
    (hintegrable i).div_const
      ((Real.sqrt (coordinateSecondMoment mu W i)) ^ (2 : Nat))

theorem integral_varianceStandardized_sq_eq_one
    (hpositive : forall i, 0 < coordinateSecondMoment mu W i)
    (i : Prim.Idx d) :
    (∫ omega,
      (varianceStandardizedCoordinates mu W omega i) ^ (2 : Nat) ∂mu) = 1 := by
  calc
    (∫ omega,
        (varianceStandardizedCoordinates mu W omega i) ^ (2 : Nat) ∂mu) =
        (∫ omega, (W omega i) ^ (2 : Nat) /
          (Real.sqrt (coordinateSecondMoment mu W i)) ^ (2 : Nat) ∂mu) := by
      congr 1
      funext omega
      simp [varianceStandardizedCoordinates, div_pow]
    _ = coordinateSecondMoment mu W i /
        (Real.sqrt (coordinateSecondMoment mu W i)) ^ (2 : Nat) := by
      rw [integral_div]
      rfl
    _ = coordinateSecondMoment mu W i / coordinateSecondMoment mu W i := by
      rw [Real.sq_sqrt (hpositive i).le]
    _ = 1 := div_self (ne_of_gt (hpositive i))

/-- One symmetric reference law and a common standardized law make every raw coordinate symmetric. -/
theorem coordinate_symmetric_of_standardized_ident
    (reference : Prim.Idx d)
    (hstandardized_ident : forall i,
      IdentDistrib
        (fun omega => varianceStandardizedCoordinates mu W omega i)
        (fun omega => varianceStandardizedCoordinates mu W omega reference)
        mu mu)
    (hsymmetric : IdentDistrib (fun omega => W omega reference)
      (fun omega => -W omega reference) mu mu)
    (hpositive : forall i, 0 < coordinateSecondMoment mu W i)
    (i : Prim.Idx d) :
    IdentDistrib (fun omega => W omega i) (fun omega => -W omega i) mu mu := by
  have href := varianceStandardized_reference_symmetric reference hsymmetric
  have hi := hstandardized_ident i
  have hineg := hi.comp measurable_neg
  have hstandardized : IdentDistrib
      (fun omega => varianceStandardizedCoordinates mu W omega i)
      (fun omega => -varianceStandardizedCoordinates mu W omega i) mu mu :=
    hi.trans (href.trans hineg.symm)
  have hscaled := hstandardized.const_mul
    (Real.sqrt (coordinateSecondMoment mu W i))
  convert hscaled using 1
  · funext omega
    simp only [varianceStandardizedCoordinates]
    rw [← mul_div_assoc,
      mul_div_cancel_left₀ _ (Real.sqrt_pos.2 (hpositive i)).ne']
  · funext omega
    simp only [varianceStandardizedCoordinates, mul_neg]
    rw [← mul_div_assoc,
      mul_div_cancel_left₀ _ (Real.sqrt_pos.2 (hpositive i)).ne']

namespace LawModel

/--
Construct a signed-exchangeable standardized law from independent raw
coordinates whose variance-standardized marginals share one symmetric law.
The ordered raw second moments are used as the principal spectrum.
-/
def ofIndependentStandardizedOfAntitone [IsProbabilityMeasure mu]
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
    (hantitone : Antitone (coordinateSecondMoment mu W)) :
    LawModel mu (varianceStandardizedCoordinates mu W) :=
  ofIIDSymmetric
    (measurable_varianceStandardizedCoordinates hW) reference
    (iIndepFun_varianceStandardizedCoordinates hindep)
    hstandardized_ident
    (varianceStandardized_reference_symmetric reference hsymmetric)
    (integrable_varianceStandardized_sq hintegrable reference)
    (by
      rw [integral_varianceStandardized_sq_eq_one hpositive reference]
      norm_num)
    (secondMomentProfile hpositive hantitone)
    hpositive

/-- Absorbing the raw coordinate moments into the profile recovers the raw coordinates. -/
theorem ofIndependentStandardizedOfAntitone_Y [IsProbabilityMeasure mu]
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
    (hantitone : Antitone (coordinateSecondMoment mu W)) :
    (ofIndependentStandardizedOfAntitone hW reference hindep hstandardized_ident
      hsymmetric hintegrable hpositive hantitone).Y = W := by
  funext omega i
  change Real.sqrt (coordinateSecondMoment mu W i) *
      ((W omega i / Real.sqrt (coordinateSecondMoment mu W i)) /
        Real.sqrt
          (∫ omega,
            (varianceStandardizedCoordinates mu W omega reference) ^
              (2 : Nat) ∂mu)) = W omega i
  rw [integral_varianceStandardized_sq_eq_one hpositive reference]
  simp only [Real.sqrt_one, div_one]
  rw [← mul_div_assoc]
  exact mul_div_cancel_left₀ _ (Real.sqrt_pos.2 (hpositive i)).ne'

end LawModel

/-- The primitive ambient realization after raw coordinate scales become the spectrum. -/
noncomputable def independentStandardizedAmbientVectorAt
    (W : Omega -> Prim.Vec d) (location : Prim.Vec d) (Q : Prim.Mat d) :
    Omega -> Prim.Vec d :=
  fun omega => location + Matrix.mulVec Q (W omega)

/-- The constructed law model realizes exactly `location + Q W`. -/
theorem lawAmbientVectorAt_ofIndependentStandardizedOfAntitone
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
    (hantitone : Antitone (coordinateSecondMoment mu W))
    (location : Prim.Vec d) (Q : Prim.Mat d) :
    lawAmbientVectorAt location
        (LawModel.ofIndependentStandardizedOfAntitone hW reference hindep
          hstandardized_ident hsymmetric hintegrable hpositive hantitone) Q =
      independentStandardizedAmbientVectorAt W location Q := by
  funext omega
  simp only [lawAmbientVectorAt, independentStandardizedAmbientVectorAt]
  rw [LawModel.ofIndependentStandardizedOfAntitone_Y hW reference hindep
    hstandardized_ident hsymmetric hintegrable hpositive hantitone]

namespace Representation

variable {OmegaX : Type*} [MeasurableSpace OmegaX]
    {muX : Measure OmegaX} {X : OmegaX -> Prim.Vec d}

/-- Build the theorem representation directly from raw independent coordinates. -/
noncomputable def ofIndependentStandardizedOfAntitone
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
    (hantitone : Antitone (coordinateSecondMoment mu W))
    (location : Prim.Vec d) (Q : Prim.Mat d)
    (hQ : Q ∈ Matrix.orthogonalGroup (Prim.Idx d) Real)
    (hX : IdentDistrib X
      (independentStandardizedAmbientVectorAt W location Q) muX mu) :
    Representation muX X :=
  let L := LawModel.ofIndependentStandardizedOfAntitone hW reference hindep
    hstandardized_ident hsymmetric hintegrable hpositive hantitone
  Representation.ofLawModel L location Q hQ (by
    rw [lawAmbientVectorAt_ofIndependentStandardizedOfAntitone hW reference hindep
      hstandardized_ident hsymmetric hintegrable hpositive hantitone]
    exact hX)

/--
Publication-facing theorem for independent symmetric coordinates with one
common variance-standardized law. Their raw second moments are the ordered PCA
spectrum, and `X =d location + Q W` directly yields the joint coordinate
selection certificate.
-/
theorem independentStandardizedActualPcaSelectionOptimalityOfAntitone [NeZero d]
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
    (hantitone : Antitone (coordinateSecondMoment mu W))
    (location : Prim.Vec d) (Q : Prim.Mat d)
    (hQ : Q ∈ Matrix.orthogonalGroup (Prim.Idx d) Real)
    (hX : IdentDistrib X
      (independentStandardizedAmbientVectorAt W location Q) muX mu)
    (alpha : Real) (hpos : 0 < alpha) (hhalf : alpha <= 1 / 2)
    (k : Nat) (hk_pos : 0 < k) (hk_le : k <= d) :
    let E := ofIndependentStandardizedOfAntitone hW reference hindep
      hstandardized_ident hsymmetric hintegrable hpositive hantitone
      location Q hQ hX
    ActualPcaJointSelectionOptimality E alpha hpos hhalf k := by
  exact actualPcaJointSelectionOptimality
    (ofIndependentStandardizedOfAntitone hW reference hindep hstandardized_ident
      hsymmetric hintegrable hpositive hantitone location Q hQ hX)
    alpha hpos hhalf k hk_pos hk_le

end Representation

end


end Prim.Elliptical.SignedExchangeableCoordinates
