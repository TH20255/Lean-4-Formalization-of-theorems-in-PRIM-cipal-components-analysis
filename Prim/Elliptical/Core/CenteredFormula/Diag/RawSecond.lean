import Prim.Elliptical.Core.CenteredFormula.Diag.Product

/-!
Raw second-moment identities from the principal stochastic representation.
-/

open scoped BigOperators
open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} (E : EllipticalCore d)

/--
Under any conditioned measure, the raw principal-coordinate second moment is
the corresponding eigenvalue times the radial/angular coordinate square moment.
-/
theorem rawSecondIntegral_eq_eigenvalue_mul_radialAngularSqIntegral
    (s : Set E.Ω) (j : Prim.Idx d) :
    (∫ ω, E.Y ω j * E.Y ω j ∂ Prim.Probability.condOn E.μ s) =
      E.profile.eigenvalue j *
        (∫ ω, (E.R ω) ^ (2 : Nat) * (E.O ω j) ^ (2 : Nat) ∂
          Prim.Probability.condOn E.μ s) := by
  let ν := Prim.Probability.condOn E.μ s
  have hrep : ∀ᵐ ω ∂ ν,
      E.Y ω j = E.R ω * Real.sqrt (E.profile.eigenvalue j) * E.O ω j := by
    exact Prim.Probability.ae_condOn_of_ae E.μ s (E.principal_rep.mono (by
      intro ω hω
      exact hω j))
  calc
    (∫ ω, E.Y ω j * E.Y ω j ∂ Prim.Probability.condOn E.μ s) =
      (∫ ω, E.profile.eigenvalue j *
        ((E.R ω) ^ (2 : Nat) * (E.O ω j) ^ (2 : Nat)) ∂ ν) := by
        apply integral_congr_ae
        filter_upwards [hrep] with ω hω
        rw [hω]
        have hsqrt :
            (Real.sqrt (E.profile.eigenvalue j)) ^ (2 : Nat) =
              E.profile.eigenvalue j := by
          exact Real.sq_sqrt (E.profile.lambda_nonneg j)
        ring_nf
        rw [hsqrt]
        ring
    _ = E.profile.eigenvalue j *
        (∫ ω, (E.R ω) ^ (2 : Nat) * (E.O ω j) ^ (2 : Nat) ∂ ν) := by
        rw [integral_const_mul]
    _ = E.profile.eigenvalue j *
        (∫ ω, (E.R ω) ^ (2 : Nat) * (E.O ω j) ^ (2 : Nat) ∂
          Prim.Probability.condOn E.μ s) := by
        rfl

/--
If a principal-coordinate raw second moment has the form `c * λ_j` and the
coordinate eigenvalue is nonzero, then the corresponding radial/angular square
moment is `c`.
-/
theorem radialAngularSqIntegral_eq_of_rawSecondIntegral_eq_eigenvalue_mul
    (s : Set E.Ω) (j : Prim.Idx d) (c : ℝ)
    (hne : E.profile.eigenvalue j ≠ 0)
    (hsecond :
      (∫ ω, E.Y ω j * E.Y ω j ∂ Prim.Probability.condOn E.μ s) =
        c * E.profile.eigenvalue j) :
    (∫ ω, (E.R ω) ^ (2 : Nat) * (E.O ω j) ^ (2 : Nat) ∂
      Prim.Probability.condOn E.μ s) = c := by
  have hmul :
      E.profile.eigenvalue j *
          (∫ ω, (E.R ω) ^ (2 : Nat) * (E.O ω j) ^ (2 : Nat) ∂
            Prim.Probability.condOn E.μ s) =
        c * E.profile.eigenvalue j := by
    rw [← E.rawSecondIntegral_eq_eigenvalue_mul_radialAngularSqIntegral s j]
    exact hsecond
  exact mul_left_cancel₀ hne (by simpa [mul_comm] using hmul)

end EllipticalCore

end Prim.Elliptical
