import Prim.Elliptical.Models.LocationElliptical
import Prim.Elliptical.Models.IndependentRadialAngular.GaussianSphere.Orthogonal
import Prim.LinearAlgebra.FullRankSVD

/-!
Full-rank elliptical laws presented by a raw shape matrix.

The public assumption is the standard stochastic representation
`X =d m + A (R U)`, with `A` an arbitrary invertible real square matrix and
`U` uniform on the unit sphere.  An internally constructed ordered SVD turns
this into the principal-axis representation consumed by the existing theorem.
-/

namespace Prim.Elliptical.RawMatrixElliptical

open MeasureTheory ProbabilityTheory
open Prim.Elliptical.IndependentRadialAngularModel

noncomputable section

variable {d : Nat} [NeZero d]

/-- Product sample carrying an independent radius and normalized-Gaussian sphere direction. -/
abbrev Sample (radial : PCAEllipticalPeelingModel.RadialLaw) (d : Nat) :=
  radial.Omega × Prim.Vec d

/-- Product probability measure for the independent radius and sphere direction. -/
def sampleMeasure (radial : PCAEllipticalPeelingModel.RadialLaw) (d : Nat) :
    Measure (Sample radial d) :=
  radial.mu.prod (GaussianSphere.measure d)

/-- The independent radial/spherical vector `R U`. -/
def radialAngularVector
    (radial : PCAEllipticalPeelingModel.RadialLaw) (ω : Sample radial d) :
    Prim.Vec d :=
  fun i => radial.R ω.1 * GaussianSphere.angular ω.2 i

/-- Literal raw-matrix elliptical realization `m + A (R U)`. -/
def ambientVectorAt
    (location : Prim.Vec d) (radial : PCAEllipticalPeelingModel.RadialLaw)
    (A : Prim.Mat d) :
    Sample radial d → Prim.Vec d :=
  fun ω => location + Matrix.mulVec A (radialAngularVector radial ω)

/--
A full-rank finite-second-moment raw-matrix elliptical representation.

No principal basis or singular-value factorization is supplied by the caller.
-/
structure Representation
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → Prim.Vec d) where
  probability : IsProbabilityMeasure μ
  location : Prim.Vec d
  radial : PCAEllipticalPeelingModel.RadialLaw
  shapeMatrix : Prim.Mat d
  shapeMatrix_isUnit_det : IsUnit shapeMatrix.det
  radialSecondMoment_pos :
    0 < ∫ ω, (radial.R ω) ^ (2 : Nat) ∂radial.mu
  identDistrib_ambient :
    IdentDistrib X (ambientVectorAt location radial shapeMatrix) μ
      (sampleMeasure radial d)

namespace Representation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Prim.Vec d}
    (E : Representation μ X)

/-- Ordered full-rank SVD constructed solely from the raw shape matrix. -/
noncomputable def svd : Prim.LinearAlgebra.FullRankSVD E.shapeMatrix :=
  Prim.LinearAlgebra.FullRankSVD.ofIsUnitDet E.shapeMatrix E.shapeMatrix_isUnit_det

/-- Principal-axis scatter model induced by the raw shape matrix. -/
noncomputable def scatterModel : PCAEllipticalPeelingModel.CenteredModel d where
  radial := E.radial
  profile :=
    { eigenvalue := E.svd.singularSq
      lambda_nonneg := fun i => (E.svd.singularSq_pos i).le
      lambda_antitone := E.svd.singularSq_antitone }
  eigenvalue_pos := E.svd.singularSq_pos

omit [NeZero d] in
@[simp] theorem scatterModel_radial : E.scatterModel.radial = E.radial := rfl

omit [NeZero d] in
@[simp] theorem scatterModel_eigenvalue (i : Prim.Idx d) :
    E.scatterModel.profile.eigenvalue i = E.svd.singularSq i := rfl

/-- Rotate only the raw Gaussian variable by the right SVD factor. -/
noncomputable def rotateSample (ω : Sample E.radial d) : Sample E.radial d :=
  (ω.1, Matrix.mulVec E.svd.right ω.2)

omit [NeZero d] in
theorem measurable_rotateSample : Measurable E.rotateSample := by
  exact measurable_fst.prodMk
    ((Prim.Elliptical.EllipticalCore.measurable_angularOrthogonal
      ⟨E.svd.right, E.svd.right_orthogonal⟩).comp measurable_snd)

omit [NeZero d] in
/-- The product radial/Gaussian measure is invariant under the right SVD rotation. -/
theorem map_rotateSample :
    Measure.map E.rotateSample (sampleMeasure E.radial d) =
      sampleMeasure E.radial d := by
  letI : IsProbabilityMeasure E.radial.mu := E.radial.probability
  have hprod := Measure.map_prod_map
    (f := id) (g := fun x : Prim.Vec d => Matrix.mulVec E.svd.right x)
    E.radial.mu (GaussianSphere.measure d) measurable_id
      (Prim.Elliptical.EllipticalCore.measurable_angularOrthogonal
        ⟨E.svd.right, E.svd.right_orthogonal⟩)
  calc
    Measure.map E.rotateSample (sampleMeasure E.radial d) =
        Measure.map
          (Prod.map id (fun x : Prim.Vec d => Matrix.mulVec E.svd.right x))
          (E.radial.mu.prod (GaussianSphere.measure d)) := by
      rfl
    _ = (Measure.map id E.radial.mu).prod
          (Measure.map (fun x : Prim.Vec d => Matrix.mulVec E.svd.right x)
            (GaussianSphere.measure d)) := hprod.symm
    _ = E.radial.mu.prod (GaussianSphere.measure d) := by
      rw [Measure.map_id,
        GaussianSphere.map_mulVec_measure E.svd.right E.svd.right_orthogonal]
    _ = sampleMeasure E.radial d := rfl

/-- The raw realization equals the principal-axis realization after rotating the sphere sample. -/
theorem ambientVectorAt_eq_principal_comp_rotateSample :
    ambientVectorAt E.location E.radial E.shapeMatrix =
      LocationElliptical.ambientVectorAt E.location E.scatterModel E.svd.left ∘
        E.rotateSample := by
  funext ω
  have hangular :=
    GaussianSphere.angular_mulVec E.svd.right E.svd.right_orthogonal ω.2
  have hmul := congrArg
    (fun A : Prim.Mat d => Matrix.mulVec A (radialAngularVector E.radial ω))
    E.svd.matrix_eq
  have hinner :
      Matrix.mulVec
          (Matrix.diagonal (fun j => Real.sqrt (E.svd.singularSq j)) * E.svd.right)
          (radialAngularVector E.radial ω) =
        E.scatterModel.toPositiveModel.Y (E.rotateSample ω) := by
    funext i
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    change
      Real.sqrt (E.svd.singularSq i) *
          Matrix.mulVec E.svd.right (radialAngularVector E.radial ω) i =
        E.radial.R ω.1 * Real.sqrt (E.svd.singularSq i) *
          GaussianSphere.angular (Matrix.mulVec E.svd.right ω.2) i
    rw [hangular]
    unfold radialAngularVector Matrix.mulVec dotProduct
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  change
    E.location +
        Matrix.mulVec E.shapeMatrix (radialAngularVector E.radial ω) =
      E.location +
        Matrix.mulVec E.svd.left
          (E.scatterModel.toPositiveModel.Y (E.rotateSample ω))
  calc
    E.location +
        Matrix.mulVec E.shapeMatrix (radialAngularVector E.radial ω) =
      E.location +
        Matrix.mulVec
          ((E.svd.left * Matrix.diagonal
            (fun j => Real.sqrt (E.svd.singularSq j))) * E.svd.right)
          (radialAngularVector E.radial ω) := congrArg (E.location + ·) hmul
    _ = E.location +
        Matrix.mulVec E.svd.left
          (Matrix.mulVec
            (Matrix.diagonal (fun j => Real.sqrt (E.svd.singularSq j)) *
              E.svd.right)
            (radialAngularVector E.radial ω)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    _ = E.location +
        Matrix.mulVec E.svd.left
          (E.scatterModel.toPositiveModel.Y (E.rotateSample ω)) := by rw [hinner]

/--
Canonical principal-axis representation derived from the raw law
`X =d m + A (R U)`.
-/
noncomputable def toLocationRepresentation :
    LocationElliptical.Representation μ X where
  probability := E.probability
  location := E.location
  scatterModel := E.scatterModel
  basisMatrix := E.svd.left
  basisMatrix_orthogonal := E.svd.left_orthogonal
  radialSecondMoment_pos := by
    simpa [IndependentRadialAngularModel.PositiveModel.radialSecondMoment,
      PCAEllipticalPeelingModel.CenteredModel.toPositiveModel,
      PCAEllipticalPeelingModel.RadialLaw.toRadialSource] using
        E.radialSecondMoment_pos
  identDistrib_ambient := by
    have hrotate : IdentDistrib E.rotateSample id
        (sampleMeasure E.radial d) (sampleMeasure E.radial d) :=
      ⟨E.measurable_rotateSample.aemeasurable, measurable_id.aemeasurable,
        by simpa using E.map_rotateSample⟩
    have hcanonical :
        Measurable
          (LocationElliptical.ambientVectorAt E.location E.scatterModel E.svd.left) := by
      exact measurable_const.add
        ((CenteredElliptical.measurable_mulVec E.svd.left).comp
          E.scatterModel.toPositiveModel.core.measurable_Y)
    have hprincipal := hrotate.comp hcanonical
    have hraw := E.identDistrib_ambient
    have heq :
        ambientVectorAt E.location E.radial E.shapeMatrix =ᵐ[sampleMeasure E.radial d]
          (LocationElliptical.ambientVectorAt E.location E.scatterModel E.svd.left ∘
            E.rotateSample) :=
      Filter.Eventually.of_forall fun ω =>
        congrFun E.ambientVectorAt_eq_principal_comp_rotateSample ω
    exact hraw.trans
      ((IdentDistrib.of_ae_eq hraw.aemeasurable_snd heq).trans hprincipal)

end Representation

end

end Prim.Elliptical.RawMatrixElliptical
