import Prim.Elliptical.Models.CenteredElliptical
import Prim.Probability.CovarianceMatrix

/-!
Full-rank elliptical laws with an arbitrary location parameter.

The public representation starts from the standard law
`X =d location + Q (R sqrt(s) U)`.  Subtracting `location` constructs the
already checked centered representation, so covariance/PCA results are reused
without adding a new probabilistic assumption.
-/

namespace Prim.Elliptical.LocationElliptical

open MeasureTheory ProbabilityTheory

noncomputable section

variable {d : Nat} [NeZero d]

omit [NeZero d] in
/-- Subtraction of a fixed finite vector is measurable. -/
theorem measurable_sub_const (location : Prim.Vec d) :
    Measurable (fun x : Prim.Vec d => x - location) := by
  apply measurable_pi_lambda
  intro i
  exact (measurable_pi_apply i).sub measurable_const

/-- The ambient radial/spherical realization translated by `location`. -/
noncomputable def ambientVectorAt
    (location : Prim.Vec d)
    (M : PCAEllipticalPeelingModel.CenteredModel d) (Q : Prim.Mat d) :
    M.toPositiveModel.Sample → Prim.Vec d :=
  fun ω => location + CenteredElliptical.ambientVector M Q ω

/--
A full-rank finite-second-moment elliptical representation with location.

The location is not assumed to be the mean separately; that identity follows
from the symmetric radial/spherical law.
-/
structure Representation
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → Prim.Vec d) where
  probability : IsProbabilityMeasure μ
  location : Prim.Vec d
  scatterModel : PCAEllipticalPeelingModel.CenteredModel d
  basisMatrix : Prim.Mat d
  basisMatrix_orthogonal :
    basisMatrix ∈ Matrix.orthogonalGroup (Prim.Idx d) ℝ
  radialSecondMoment_pos :
    0 < scatterModel.toPositiveModel.radialSecondMoment
  identDistrib_ambient :
    IdentDistrib X (ambientVectorAt location scatterModel basisMatrix) μ
      scatterModel.toPositiveModel.measure

namespace Representation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Prim.Vec d}
    (E : Representation μ X)

/-- A centered representation embeds as the zero-location special case. -/
noncomputable def ofCentered
    (E₀ : CenteredElliptical.Representation μ X) : Representation μ X where
  probability := E₀.probability
  location := 0
  scatterModel := E₀.scatterModel
  basisMatrix := E₀.basisMatrix
  basisMatrix_orthogonal := E₀.basisMatrix_orthogonal
  radialSecondMoment_pos := E₀.radialSecondMoment_pos
  identDistrib_ambient := by
    have hzero : ambientVectorAt (0 : Prim.Vec d) E₀.scatterModel E₀.basisMatrix =
        CenteredElliptical.ambientVector E₀.scatterModel E₀.basisMatrix := by
      funext ω i
      simp [ambientVectorAt]
    rw [hzero]
    exact E₀.identDistrib_ambient

/-- The random vector after subtracting the represented location. -/
noncomputable def centeredVector : Ω → Prim.Vec d :=
  fun ω => X ω - E.location

/-- Subtracting the location yields the checked centered elliptical representation. -/
noncomputable def toCenteredRepresentation :
    CenteredElliptical.Representation μ E.centeredVector where
  probability := E.probability
  scatterModel := E.scatterModel
  basisMatrix := E.basisMatrix
  basisMatrix_orthogonal := E.basisMatrix_orthogonal
  radialSecondMoment_pos := E.radialSecondMoment_pos
  identDistrib_ambient := by
    have hcomp := E.identDistrib_ambient.comp (measurable_sub_const E.location)
    have hcentered : IdentDistrib E.centeredVector
        (fun ω => ambientVectorAt E.location E.scatterModel E.basisMatrix ω - E.location)
        μ E.scatterModel.toPositiveModel.measure := by
      simpa only [centeredVector, Function.comp_apply] using hcomp
    have hae :
        (fun ω => ambientVectorAt E.location E.scatterModel E.basisMatrix ω - E.location)
          =ᵐ[E.scatterModel.toPositiveModel.measure]
        CenteredElliptical.ambientVector E.scatterModel E.basisMatrix := by
      filter_upwards with ω
      simp [ambientVectorAt]
    exact hcentered.trans (IdentDistrib.of_ae_eq hcentered.aemeasurable_snd hae)

include E in
/-- The location representation gives coordinatewise finite second moments of `X`. -/
theorem memLp_X (i : Prim.Idx d) : MemLp (fun ω => X ω i) 2 μ := by
  letI : IsProbabilityMeasure μ := E.probability
  have hc := E.toCenteredRepresentation.memLp_X i
  have hsum := hc.add (memLp_const (E.location i))
  convert hsum using 1
  funext ω
  simp [centeredVector]

include E in
/-- Every coordinate of the represented vector is integrable. -/
theorem integrable_X (i : Prim.Idx d) : Integrable (fun ω => X ω i) μ := by
  letI : IsProbabilityMeasure μ := E.probability
  exact (E.memLp_X i).integrable (by norm_num)

/-- The represented location is the actual mean of `X`. -/
theorem mean_X_eq_location :
    Prim.Probability.meanVec d μ X = E.location := by
  letI : IsProbabilityMeasure μ := E.probability
  have hcentered := E.toCenteredRepresentation.mean_X_eq_zero
  change Prim.Probability.meanVec d μ (fun ω => X ω - E.location) = 0 at hcentered
  rw [Prim.Probability.meanVec_sub_const X E.location E.integrable_X] at hcentered
  exact sub_eq_zero.mp hcentered

/-- The covariance of `X` equals that of its centered realization. -/
theorem covarianceMatrix_eq_centered :
    Prim.Probability.covarianceMatrix d μ X =
      Prim.Probability.covarianceMatrix d μ E.centeredVector := by
  letI : IsProbabilityMeasure μ := E.probability
  change Prim.Probability.covarianceMatrix d μ X =
    Prim.Probability.covarianceMatrix d μ (fun ω => X ω - E.location)
  exact (Prim.Probability.covarianceMatrix_sub_const X E.location E.integrable_X).symm

/-- The original vector has the covariance conjugation derived from its representation. -/
theorem covarianceMatrix_eq_conjugate :
    Prim.Probability.covarianceMatrix d μ X =
      E.basisMatrix *
        Matrix.diagonal E.toCenteredRepresentation.covarianceProfile.eigenvalue *
          E.basisMatrix.transpose := by
  rw [E.covarianceMatrix_eq_centered]
  exact E.toCenteredRepresentation.covarianceMatrix_eq_conjugate

/-- Covariance PCA data for the original, uncentered random vector. -/
noncomputable def toCovariancePrincipalBasisData :
    Prim.LinearAlgebra.PrincipalBasisData d where
  representedMatrix := Prim.Probability.covarianceMatrix d μ X
  eigenvalue := E.toCenteredRepresentation.covarianceProfile.eigenvalue
  lambda_nonneg := E.toCenteredRepresentation.covarianceProfile.lambda_nonneg
  lambda_antitone := E.toCenteredRepresentation.covarianceProfile.lambda_antitone
  basisMatrix := E.basisMatrix
  basisMatrix_orthogonal := E.basisMatrix_orthogonal
  representedMatrix_eq_conjugate := E.covarianceMatrix_eq_conjugate

@[simp] theorem toCovariancePrincipalBasisData_basisMatrix :
    E.toCovariancePrincipalBasisData.basisMatrix = E.basisMatrix := rfl

@[simp] theorem toCovariancePrincipalBasisData_eigenvalue (i : Prim.Idx d) :
    E.toCovariancePrincipalBasisData.eigenvalue i =
      E.toCenteredRepresentation.covarianceProfile.eigenvalue i := rfl

end Representation

end


end Prim.Elliptical.LocationElliptical
