import Prim.Probability.ConditionalMeasure.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
A reusable symmetrization lemma for event-conditioned expectations.

The intended application is an exchangeable pair of nonnegative coordinate
statistics.  If swapping the pair preserves the ambient measure and the sum of
the two swapped event-indicator differences is pointwise nonnegative, then the
first conditioned expectation is at most the second.
-/

open MeasureTheory

namespace Prim.Probability

/--
Compare two conditioned integrals by averaging an event-indicator difference
with its image under a measure-preserving involutive symmetry.

The theorem does not require the map to be stated as an involution: the caller
supplies the exact nonnegative symmetrization needed for the application.
-/
theorem condOn_integral_le_of_measurePreserving_symmetrization
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Set Ω) (hs : MeasurableSet s)
    (τ : MeasurableEquiv Ω Ω) (hτ : MeasurePreserving τ μ μ)
    (f g : Ω → Real) (hf : Integrable f μ) (hg : Integrable g μ)
    (hsymm :
      ∀ᵐ omega ∂ μ,
        0 <=
          s.indicator (fun x => g x - f x) omega +
            s.indicator (fun x => g x - f x) (τ omega)) :
    (∫ omega, f omega ∂ condOn μ s) <=
      ∫ omega, g omega ∂ condOn μ s := by
  let F : Ω → Real := s.indicator (fun x => g x - f x)
  have hF : Integrable F μ := (hg.sub hf).indicator hs
  have hFcomp : Integrable (fun omega => F (τ omega)) μ := by
    simpa [Function.comp_def] using hτ.integrable_comp_of_integrable hF
  have hsum_nonneg :
      0 <= ∫ omega, F omega + F (τ omega) ∂ μ := by
    exact integral_nonneg_of_ae hsymm
  have hcomp :
      (∫ omega, F (τ omega) ∂ μ) = ∫ omega, F omega ∂ μ := by
    simpa [Function.comp_def] using hτ.integral_comp' F
  have hF_nonneg : 0 <= ∫ omega, F omega ∂ μ := by
    rw [integral_add hF hFcomp, hcomp] at hsum_nonneg
    linarith
  have hset :
      (∫ omega in s, f omega ∂ μ) <= ∫ omega in s, g omega ∂ μ := by
    have hdiff : 0 <= ∫ omega in s, g omega - f omega ∂ μ := by
      rw [← integral_indicator hs]
      exact hF_nonneg
    rw [integral_sub hg.restrict hf.restrict] at hdiff
    linarith
  unfold condOn
  simp only [integral_smul_measure, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hset ENNReal.toReal_nonneg

end Prim.Probability
