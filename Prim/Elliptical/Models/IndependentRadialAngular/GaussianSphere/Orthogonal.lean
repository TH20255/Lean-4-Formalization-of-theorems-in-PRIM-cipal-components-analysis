import Prim.Elliptical.Models.IndependentRadialAngular.GaussianSphere
import Prim.Elliptical.Core.Quantile.AngularActions.UnitSphere.Orthogonal
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
Arbitrary orthogonal invariance of the normalized-Gaussian unit-sphere law.
-/

namespace Prim.Elliptical.IndependentRadialAngularModel.GaussianSphere

open MeasureTheory ProbabilityTheory

noncomputable section

variable {d : Nat}

/-- An orthogonal matrix acting on Euclidean space as a linear isometry. -/
noncomputable def orthogonalLinearIsometry
    (W : Prim.Mat d) (hW : W ∈ Matrix.orthogonalGroup (Prim.Idx d) ℝ) :
    EuclideanSpace ℝ (Prim.Idx d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Prim.Idx d) where
  toLinearMap := Matrix.toEuclideanLin W
  norm_map' x := by
    let O : Prim.LinearAlgebra.DoublyStochasticKernel.OrthogonalMatrixRotation d :=
      ⟨W, hW⟩
    have hsums :=
      Prim.Elliptical.EllipticalCore.angularOrthogonal_sq_sum_eq O (WithLp.ofLp x)
    simpa [EuclideanSpace.norm_eq, Matrix.toLpLin_apply,
      Prim.Elliptical.EllipticalCore.angularOrthogonal, O, Real.norm_eq_abs,
      sq_abs] using congrArg Real.sqrt hsums

/-- The preceding isometry is surjective because its transpose is an inverse. -/
theorem orthogonalLinearIsometry_surjective
    (W : Prim.Mat d) (hW : W ∈ Matrix.orthogonalGroup (Prim.Idx d) ℝ) :
    Function.Surjective (orthogonalLinearIsometry W hW) := by
  intro y
  refine ⟨Matrix.toEuclideanLin W.transpose y, ?_⟩
  ext i
  change Matrix.mulVec W (Matrix.mulVec W.transpose (WithLp.ofLp y)) i =
    WithLp.ofLp y i
  rw [Matrix.mulVec_mulVec]
  rw [(Matrix.mem_orthogonalGroup_iff (A := W)).mp hW]
  simp

/-- Orthogonal matrices as Euclidean linear-isometry equivalences. -/
noncomputable def orthogonalLinearIsometryEquiv
    (W : Prim.Mat d) (hW : W ∈ Matrix.orthogonalGroup (Prim.Idx d) ℝ) :
    EuclideanSpace ℝ (Prim.Idx d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Prim.Idx d) :=
  LinearIsometryEquiv.ofSurjective (orthogonalLinearIsometry W hW)
    (orthogonalLinearIsometry_surjective W hW)

@[simp] theorem orthogonalLinearIsometryEquiv_apply
    (W : Prim.Mat d) (hW : W ∈ Matrix.orthogonalGroup (Prim.Idx d) ℝ)
    (x : EuclideanSpace ℝ (Prim.Idx d)) :
    orthogonalLinearIsometryEquiv W hW x = Matrix.toEuclideanLin W x := rfl

/-- The raw standard-Gaussian product measure is invariant under every orthogonal matrix. -/
theorem map_mulVec_measure
    (W : Prim.Mat d) (hW : W ∈ Matrix.orthogonalGroup (Prim.Idx d) ℝ) :
    Measure.map (fun x : Prim.Vec d => Matrix.mulVec W x) (measure d) = measure d := by
  let E := EuclideanSpace ℝ (Prim.Idx d)
  let L := orthogonalLinearIsometryEquiv W hW
  have hforward :
      Measure.map (WithLp.toLp 2) (measure d) = stdGaussian E := by
    simpa [measure, E] using (map_pi_eq_stdGaussian (ι := Prim.Idx d))
  have hback :
      Measure.map WithLp.ofLp (stdGaussian E) = measure d := by
    rw [← hforward, Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]
  calc
    Measure.map (fun x : Prim.Vec d => Matrix.mulVec W x) (measure d) =
        Measure.map (fun x : Prim.Vec d => Matrix.mulVec W x)
          (Measure.map WithLp.ofLp (stdGaussian E)) := by rw [hback]
    _ = Measure.map
          ((fun x : Prim.Vec d => Matrix.mulVec W x) ∘ WithLp.ofLp)
          (stdGaussian E) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
    _ = Measure.map (WithLp.ofLp ∘ L) (stdGaussian E) := by
      congr 1
    _ = Measure.map WithLp.ofLp (Measure.map L (stdGaussian E)) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
    _ = Measure.map WithLp.ofLp (stdGaussian E) := by
      rw [stdGaussian_map L]
    _ = measure d := hback

/-- Orthogonal matrix actions preserve the Gaussian radius. -/
theorem radius_mulVec
    (W : Prim.Mat d) (hW : W ∈ Matrix.orthogonalGroup (Prim.Idx d) ℝ)
    (x : Prim.Vec d) :
    radius (Matrix.mulVec W x) = radius x := by
  let O : Prim.LinearAlgebra.DoublyStochasticKernel.OrthogonalMatrixRotation d :=
    ⟨W, hW⟩
  unfold radius
  congr 1
  simpa [Prim.Elliptical.EllipticalCore.angularOrthogonal, O] using
    Prim.Elliptical.EllipticalCore.angularOrthogonal_sq_sum_eq O x

/-- Normalization commutes with orthogonal matrix actions. -/
theorem angular_mulVec
    (W : Prim.Mat d) (hW : W ∈ Matrix.orthogonalGroup (Prim.Idx d) ℝ)
    (x : Prim.Vec d) :
    angular (Matrix.mulVec W x) = Matrix.mulVec W (angular x) := by
  ext i
  rw [show angular (Matrix.mulVec W x) i =
      (∑ j, W i j * x j) / radius (Matrix.mulVec W x) by
        rfl]
  rw [radius_mulVec W hW x]
  unfold Matrix.mulVec dotProduct angular
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The normalized-Gaussian spherical direction is orthogonally invariant in law. -/
theorem identDistrib_angular_mulVec
    (W : Prim.Mat d) (hW : W ∈ Matrix.orthogonalGroup (Prim.Idx d) ℝ) :
    IdentDistrib (fun x : Prim.Vec d => Matrix.mulVec W (angular x)) angular
      (measure d) (measure d) := by
  have hraw : IdentDistrib (fun x : Prim.Vec d => Matrix.mulVec W x) id
      (measure d) (measure d) :=
    ⟨(Prim.Elliptical.EllipticalCore.measurable_angularOrthogonal
        ⟨W, hW⟩).aemeasurable,
      measurable_id.aemeasurable,
      by simpa using map_mulVec_measure W hW⟩
  have hnormalized := hraw.comp measurable_angular
  have heq :
      (fun x : Prim.Vec d => Matrix.mulVec W (angular x)) =ᵐ[measure d]
        (angular ∘ fun x : Prim.Vec d => Matrix.mulVec W x) :=
    Filter.Eventually.of_forall fun x => (angular_mulVec W hW x).symm
  exact (IdentDistrib.of_ae_eq
    ((Prim.Elliptical.EllipticalCore.measurable_angularOrthogonal
      ⟨W, hW⟩).comp measurable_angular).aemeasurable heq).trans hnormalized

end

end Prim.Elliptical.IndependentRadialAngularModel.GaussianSphere
