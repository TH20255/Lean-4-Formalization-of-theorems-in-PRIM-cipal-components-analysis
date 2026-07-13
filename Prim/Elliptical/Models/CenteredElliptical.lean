import Prim.Elliptical.Models.PCAEllipticalPeeling
import Prim.Elliptical.Models.IndependentRadialAngular.Moments

/-!
Centered elliptical laws and their covariance/PCA bridge.

The representation stores a scatter eigenbasis and an identical-distribution
witness for the ambient random vector.  Its covariance is then derived, not
assumed: the scatter profile is multiplied by the common radial scale
`E[R²] / d`, while the represented orthogonal basis remains a valid PCA basis.
-/

namespace Prim.Elliptical.CenteredElliptical

open MeasureTheory ProbabilityTheory
open Prim.Elliptical.IndependentRadialAngularModel

noncomputable section

variable {d : Nat} [NeZero d]

omit [NeZero d] in
/-- Apply a fixed matrix to a finite real vector as a measurable map. -/
theorem measurable_mulVec (Q : Prim.Mat d) :
    Measurable (fun x : Prim.Vec d => Matrix.mulVec Q x) := by
  apply measurable_pi_lambda
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ =>
    measurable_const.mul (measurable_pi_apply j)

/-- Ambient realization obtained by rotating a principal-coordinate paper model. -/
noncomputable def ambientVector
    (M : PCAEllipticalPeelingModel.CenteredModel d) (Q : Prim.Mat d) :
    M.toPositiveModel.Sample → Prim.Vec d :=
  fun ω => Matrix.mulVec Q (M.toPositiveModel.Y ω)

/--
A centered full-rank finite-second-moment elliptical representation.

`scatterModel.profile` is the ordered positive scatter spectrum.  The extra
positivity of the radial second moment excludes the degenerate distribution at
the center, so the resulting covariance is full rank.
-/
structure Representation
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → Prim.Vec d) where
  probability : IsProbabilityMeasure μ
  scatterModel : PCAEllipticalPeelingModel.CenteredModel d
  basisMatrix : Prim.Mat d
  basisMatrix_orthogonal :
    basisMatrix ∈ Matrix.orthogonalGroup (Prim.Idx d) ℝ
  radialSecondMoment_pos :
    0 < scatterModel.toPositiveModel.radialSecondMoment
  identDistrib_ambient :
    IdentDistrib X (ambientVector scatterModel basisMatrix) μ
      scatterModel.toPositiveModel.measure

namespace Representation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Prim.Vec d}
    (E : Representation μ X)

/-- The principal product model used inside the ambient representation. -/
abbrev scatterPositiveModel := E.scatterModel.toPositiveModel

/-- Common multiplier taking scatter eigenvalues to covariance eigenvalues. -/
noncomputable def covarianceScale : ℝ := E.scatterPositiveModel.covarianceScale

theorem covarianceScale_pos : 0 < E.covarianceScale := by
  rw [covarianceScale, PositiveModel.covarianceScale]
  exact div_pos E.radialSecondMoment_pos (by exact_mod_cast (NeZero.pos d))

theorem covarianceScale_nonneg : 0 ≤ E.covarianceScale := E.covarianceScale_pos.le

/-- Ordered covariance spectrum obtained by scaling the scatter spectrum. -/
noncomputable def covarianceProfile : PrincipalProfile d where
  eigenvalue := fun i => E.covarianceScale * E.scatterModel.profile.eigenvalue i
  lambda_nonneg := fun i => mul_nonneg E.covarianceScale_nonneg
    (E.scatterModel.profile.lambda_nonneg i)
  lambda_antitone := fun ⦃_ _⦄ hij =>
    mul_le_mul_of_nonneg_left (E.scatterModel.profile.lambda_antitone hij)
      E.covarianceScale_nonneg

theorem covarianceProfile_eigenvalue_pos (i : Prim.Idx d) :
    0 < E.covarianceProfile.eigenvalue i :=
  mul_pos E.covarianceScale_pos (E.scatterModel.eigenvalue_pos i)

/-- The ambient realization has covariance `Q diag(c s) Qᵀ`. -/
theorem covarianceMatrix_ambient :
    Prim.Probability.covarianceMatrix d E.scatterPositiveModel.measure
        (ambientVector E.scatterModel E.basisMatrix) =
      E.basisMatrix * Matrix.diagonal E.covarianceProfile.eigenvalue *
        E.basisMatrix.transpose := by
  letI : IsProbabilityMeasure E.scatterPositiveModel.radial.μ :=
    E.scatterPositiveModel.radial.probability
  letI : IsProbabilityMeasure E.scatterPositiveModel.angular.μ :=
    E.scatterPositiveModel.angular.probability
  letI : IsProbabilityMeasure E.scatterPositiveModel.measure := by
    change IsProbabilityMeasure
      (E.scatterPositiveModel.radial.μ.prod E.scatterPositiveModel.angular.μ)
    infer_instance
  have htransform := Prim.Probability.covarianceMatrix_basisCoordinates
    E.basisMatrix.transpose E.scatterPositiveModel.Y E.scatterPositiveModel.measure
      E.scatterPositiveModel.memLp_Y
  simpa only [ambientVector, Prim.Probability.basisCoordinates, Matrix.transpose_transpose,
    E.scatterPositiveModel.covarianceMatrix_Y, covarianceProfile, covarianceScale] using htransform

/-- The original random vector has the covariance derived from its elliptical representation. -/
theorem covarianceMatrix_eq_conjugate :
    Prim.Probability.covarianceMatrix d μ X =
      E.basisMatrix * Matrix.diagonal E.covarianceProfile.eigenvalue *
        E.basisMatrix.transpose := by
  calc
    Prim.Probability.covarianceMatrix d μ X =
        Prim.Probability.covarianceMatrix d E.scatterPositiveModel.measure
          (ambientVector E.scatterModel E.basisMatrix) :=
      Prim.Probability.covarianceMatrix_eq_of_identDistrib E.identDistrib_ambient
    _ = E.basisMatrix * Matrix.diagonal E.covarianceProfile.eigenvalue *
          E.basisMatrix.transpose := E.covarianceMatrix_ambient

include E in
/-- Centering is a consequence of the symmetric spherical representation. -/
theorem mean_X_eq_zero : Prim.Probability.meanVec d μ X = 0 := by
  letI : IsProbabilityMeasure E.scatterPositiveModel.radial.μ :=
    E.scatterPositiveModel.radial.probability
  letI : IsProbabilityMeasure E.scatterPositiveModel.angular.μ :=
    E.scatterPositiveModel.angular.probability
  letI : IsProbabilityMeasure E.scatterPositiveModel.measure := by
    change IsProbabilityMeasure
      (E.scatterPositiveModel.radial.μ.prod E.scatterPositiveModel.angular.μ)
    infer_instance
  have hmean := Prim.Probability.meanVec_eq_of_identDistrib E.identDistrib_ambient
  funext i
  rw [congrFun hmean i]
  change (∫ ω, ∑ j, E.basisMatrix i j * E.scatterPositiveModel.Y ω j
    ∂E.scatterPositiveModel.measure) = 0
  rw [integral_finset_sum]
  · simp_rw [integral_const_mul]
    have hYmean : ∀ j, (∫ ω, E.scatterPositiveModel.Y ω j
        ∂E.scatterPositiveModel.measure) = 0 := fun j => E.scatterPositiveModel.mean_Y_eq_zero j
    simp [hYmean]
  · intro j _
    exact ((E.scatterPositiveModel.memLp_Y j).const_mul
      (E.basisMatrix i j)).integrable (by norm_num)

/-- The represented scatter basis is genuine principal-basis data for the true covariance. -/
noncomputable def toCovariancePrincipalBasisData :
    Prim.LinearAlgebra.PrincipalBasisData d where
  representedMatrix := Prim.Probability.covarianceMatrix d μ X
  eigenvalue := E.covarianceProfile.eigenvalue
  lambda_nonneg := E.covarianceProfile.lambda_nonneg
  lambda_antitone := E.covarianceProfile.lambda_antitone
  basisMatrix := E.basisMatrix
  basisMatrix_orthogonal := E.basisMatrix_orthogonal
  representedMatrix_eq_conjugate := E.covarianceMatrix_eq_conjugate

@[simp] theorem toCovariancePrincipalBasisData_representedMatrix :
    E.toCovariancePrincipalBasisData.representedMatrix =
      Prim.Probability.covarianceMatrix d μ X := rfl

@[simp] theorem toCovariancePrincipalBasisData_basisMatrix :
    E.toCovariancePrincipalBasisData.basisMatrix = E.basisMatrix := rfl

@[simp] theorem toCovariancePrincipalBasisData_eigenvalue (i : Prim.Idx d) :
    E.toCovariancePrincipalBasisData.eigenvalue i =
      E.covarianceScale * E.scatterModel.profile.eigenvalue i := rfl

include E in
/-- The elliptical representation itself proves coordinatewise finite second moments of `X`. -/
theorem memLp_X (i : Prim.Idx d) : MemLp (fun ω => X ω i) 2 μ := by
  have hambient : MemLp
      (fun ω => ambientVector E.scatterModel E.basisMatrix ω i) 2
      E.scatterPositiveModel.measure := by
    change MemLp
      (fun ω => ∑ j, E.basisMatrix i j * E.scatterPositiveModel.Y ω j) 2
      E.scatterPositiveModel.measure
    exact memLp_finset_sum Finset.univ fun j _ =>
      (E.scatterPositiveModel.memLp_Y j).const_mul (E.basisMatrix i j)
  exact ((E.identDistrib_ambient.comp (measurable_pi_apply i)).symm.memLp_snd hambient)

/-- Divide the representation radius by `sqrt c` so the profile becomes covariance-scaled. -/
noncomputable def normalizedRadialLaw : PCAEllipticalPeelingModel.RadialLaw where
  Omega := E.scatterModel.radial.Omega
  instMeasurableSpace := E.scatterModel.radial.instMeasurableSpace
  mu := E.scatterModel.radial.mu
  probability := E.scatterModel.radial.probability
  R := fun ω => E.scatterModel.radial.R ω / Real.sqrt E.covarianceScale
  measurable_R := E.scatterModel.radial.measurable_R.div_const _
  R_nonneg := E.scatterModel.radial.R_nonneg.mono fun ω hω =>
    div_nonneg hω (Real.sqrt_nonneg _)
  integrable_sq := by
    have hdiv := E.scatterModel.radial.integrable_sq.div_const E.covarianceScale
    apply hdiv.congr
    filter_upwards with ω
    rw [div_pow, Real.sq_sqrt E.covarianceScale_nonneg]

/-- Existing paper model expressed with the true covariance eigenvalue profile. -/
noncomputable def toCenteredModel : PCAEllipticalPeelingModel.CenteredModel d where
  radial := E.normalizedRadialLaw
  profile := E.covarianceProfile
  eigenvalue_pos := E.covarianceProfile_eigenvalue_pos

@[simp] theorem toCenteredModel_profile :
    E.toCenteredModel.profile = E.covarianceProfile := rfl

@[simp] theorem toCenteredModel_eigenvalue (i : Prim.Idx d) :
    E.toCenteredModel.profile.eigenvalue i =
      E.covarianceScale * E.scatterModel.profile.eigenvalue i := rfl

/-- Radius normalization exactly preserves the principal-coordinate realization. -/
theorem toCenteredModel_Y_eq_scatter_Y :
    E.toCenteredModel.toPositiveModel.Y = E.scatterPositiveModel.Y := by
  funext ω i
  change
    (E.scatterModel.radial.R ω.1 / Real.sqrt E.covarianceScale) *
          Real.sqrt
            (E.covarianceScale * E.scatterModel.profile.eigenvalue i) *
        E.scatterPositiveModel.angular.O ω.2 i =
      E.scatterModel.radial.R ω.1 *
          Real.sqrt (E.scatterModel.profile.eigenvalue i) *
        E.scatterPositiveModel.angular.O ω.2 i
  rw [Real.sqrt_mul E.covarianceScale_nonneg]
  field_simp [(Real.sqrt_ne_zero').2 E.covarianceScale_pos]

/-- The covariance-scaled paper model has the same principal-coordinate product measure. -/
theorem toCenteredModel_measure :
    E.toCenteredModel.toPositiveModel.measure = E.scatterPositiveModel.measure := rfl

/-- Applying the represented PCA basis recovers the unnormalized principal law. -/
theorem pcaCoordinates_identDistrib_scatterY :
    IdentDistrib
      (Prim.Probability.pcaCoordinates E.toCovariancePrincipalBasisData X)
      E.scatterPositiveModel.Y μ E.scatterPositiveModel.measure := by
  have hcomp := E.identDistrib_ambient.comp (measurable_mulVec E.basisMatrix.transpose)
  have hQtQ : E.basisMatrix.transpose * E.basisMatrix = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (A := E.basisMatrix)).mp E.basisMatrix_orthogonal
  have hae :
      (fun ω => Matrix.mulVec E.basisMatrix.transpose
        (ambientVector E.scatterModel E.basisMatrix ω)) =ᵐ[E.scatterPositiveModel.measure]
        E.scatterPositiveModel.Y := by
    filter_upwards with ω
    simp only [ambientVector, Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec]
  have hreduce := IdentDistrib.of_ae_eq hcomp.aemeasurable_snd hae
  have hprincipal := hcomp.trans hreduce
  simpa only [Prim.Probability.pcaCoordinates, Prim.Probability.basisCoordinates,
    toCovariancePrincipalBasisData_basisMatrix, Function.comp_apply] using hprincipal

/--
The actual PCA coordinates of the elliptical vector have the current paper-model law,
with covariance eigenvalues and the normalized radius.
-/
theorem pcaCoordinates_identDistrib_centeredModel :
    IdentDistrib
      (Prim.Probability.pcaCoordinates E.toCovariancePrincipalBasisData X)
      E.toCenteredModel.toPositiveModel.Y μ
        E.toCenteredModel.toPositiveModel.measure := by
  rw [E.toCenteredModel_measure]
  have hscatter := E.pcaCoordinates_identDistrib_scatterY
  have hae : E.scatterPositiveModel.Y =ᵐ[E.scatterPositiveModel.measure]
      E.toCenteredModel.toPositiveModel.Y :=
    Filter.Eventually.of_forall fun ω => congrFun E.toCenteredModel_Y_eq_scatter_Y ω |>.symm
  exact hscatter.trans (IdentDistrib.of_ae_eq hscatter.aemeasurable_snd hae)

/-- The represented PCA coordinates genuinely diagonalize the covariance of `X`. -/
theorem covarianceMatrix_pcaCoordinates :
    Prim.Probability.covarianceMatrix d μ
        (Prim.Probability.pcaCoordinates E.toCovariancePrincipalBasisData X) =
      Matrix.diagonal E.covarianceProfile.eigenvalue := by
  letI : IsProbabilityMeasure μ := E.probability
  exact Prim.Probability.covarianceMatrix_pcaCoordinates
    E.toCovariancePrincipalBasisData X μ E.memLp_X rfl

end Representation

end

end Prim.Elliptical.CenteredElliptical
