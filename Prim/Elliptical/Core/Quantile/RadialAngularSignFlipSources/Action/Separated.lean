import Prim.Elliptical.Core.Quantile.RadialAngularSignFlipSources.Action.Basic
import Prim.Elliptical.Core.Quantile.RadialAngularSignFlipSources.Separated

/-!
Separated-sign-flip projections of radial/angular sign-flip actions.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

namespace RadialAngularSignFlipActionSource

/--
Evaluate the vector-level angular identity at the flipped coordinate to obtain
the separated radial/angular sign-flip family.
-/
noncomputable def toSeparatedSignFlipFamily
    (S : RadialAngularSignFlipActionSource E) :
    RadialAngularSeparatedSignFlipFamily E where
  exists_flip := by
    intro i
    rcases S.exists_action i with ⟨τ, hτ, hR, hOvec⟩
    refine ⟨τ, hτ, hR, ?_⟩
    filter_upwards [hOvec] with omega hOomega
    calc
      E.O (τ omega) i = angularSignFlip (d := d) i (E.O omega) i := by
        rw [hOomega]
      _ = -E.O omega i := by
        simp [angularSignFlip]

/-- A radial/angular sign-flip action gives source-coordinate sign flips. -/
noncomputable def toCoordinateSignFlipFamily
    (S : RadialAngularSignFlipActionSource E) :
    RadialAngularCoordinateSignFlipFamily E :=
  S.toSeparatedSignFlipFamily.toCoordinateSignFlipFamily

/-- A radial/angular sign-flip action gives principal-coordinate sign flips. -/
noncomputable def toPrincipalCoordinateSignFlipFamily
    (S : RadialAngularSignFlipActionSource E) :
    CoordinateSignFlipFamily E :=
  S.toSeparatedSignFlipFamily.toPrincipalCoordinateSignFlipFamily

/--
A vector-level radial/angular sign flip transports the principal-coordinate
vector by the matching coordinate sign flip.
-/
theorem principalVector_signFlip
    (S : RadialAngularSignFlipActionSource E) (i : Fin d) :
    ∃ τ : MeasurableEquiv E.Ω E.Ω,
      MeasurePreserving τ E.μ E.μ ∧
        (fun omega => E.Y (τ omega)) =ᵐ[E.μ]
          (fun omega => angularSignFlip (d := d) i (E.Y omega)) := by
  rcases S.exists_action i with ⟨τ, hτ, hR, hO⟩
  refine ⟨τ, hτ, ?_⟩
  have hrep_tau := hτ.quasiMeasurePreserving.ae E.principal_rep
  filter_upwards [hrep_tau, E.principal_rep, hR, hO] with
    omega hrep_tau_omega hrep_omega hRomega hOomega
  ext k
  calc
    E.Y (τ omega) k =
        E.R (τ omega) * Real.sqrt (E.profile.eigenvalue k) * E.O (τ omega) k := by
      exact hrep_tau_omega k
    _ =
        E.R omega * Real.sqrt (E.profile.eigenvalue k) *
          angularSignFlip (d := d) i (E.O omega) k := by
      rw [hRomega]
      exact congrArg (fun x => E.R omega * Real.sqrt (E.profile.eigenvalue k) * x)
        (congrFun hOomega k)
    _ = angularSignFlip (d := d) i (E.Y omega) k := by
      by_cases hki : k = i
      · simpa [angularSignFlip, hki] using (hrep_omega i).symm
      · simp [angularSignFlip, hki, hrep_omega k]

/--
The same action preserves absolute values of all principal coordinates and
flips the selected principal coordinate.
-/
theorem principalAbsSignFlip
    (S : RadialAngularSignFlipActionSource E) (i : Fin d) :
    ∃ τ : MeasurableEquiv E.Ω E.Ω,
      MeasurePreserving τ E.μ E.μ ∧
        (∀ᵐ omega ∂ E.μ, ∀ k : Fin d,
          |E.Y (τ omega) k| = |E.Y omega k|) ∧
        (fun omega => E.Y (τ omega) i) =ᵐ[E.μ]
          (fun omega => -E.Y omega i) := by
  rcases S.principalVector_signFlip i with ⟨τ, hτ, hY⟩
  refine ⟨τ, hτ, ?_, ?_⟩
  · filter_upwards [hY] with omega hYomega k
    rw [hYomega]
    by_cases hki : k = i
    · simp [angularSignFlip, hki]
    · simp [angularSignFlip, hki]
  · filter_upwards [hY] with omega hYomega
    rw [hYomega]
    simp [angularSignFlip]

/--
The selected-coordinate absolute-value version needed by principal-box mean
sign-symmetry constructors.
-/
theorem principalSelectedAbsMeanSignSymmetry
    (S : RadialAngularSignFlipActionSource E)
    (I : Finset (Prim.Idx d)) (j : Prim.Idx d) :
    ∃ τ : MeasurableEquiv E.Ω E.Ω,
      MeasurePreserving τ E.μ E.μ ∧
        (∀ᵐ omega ∂ E.μ, ∀ k, k ∈ I →
          |E.Y (τ omega) k| = |E.Y omega k|) ∧
        (fun omega => E.Y (τ omega) j) =ᵐ[E.μ]
          (fun omega => -E.Y omega j) := by
  rcases S.principalAbsSignFlip j with ⟨τ, hτ, habs, hneg⟩
  refine ⟨τ, hτ, ?_, hneg⟩
  filter_upwards [habs] with omega habs_omega k _hk
  exact habs_omega k

/--
The selected-coordinate absolute-value version needed by principal-box upper
off-diagonal sign-symmetry constructors.
-/
theorem principalSelectedAbsUpperSignSymmetry
    (S : RadialAngularSignFlipActionSource E)
    (I : Finset (Prim.Idx d)) {j l : Prim.Idx d} (hjl : j < l) :
    ∃ τ : MeasurableEquiv E.Ω E.Ω,
      MeasurePreserving τ E.μ E.μ ∧
        (∀ᵐ omega ∂ E.μ, ∀ k, k ∈ I →
          |E.Y (τ omega) k| = |E.Y omega k|) ∧
        (fun omega => E.Y (τ omega) j) =ᵐ[E.μ]
          (fun omega => -E.Y omega j) ∧
        (fun omega => E.Y (τ omega) l) =ᵐ[E.μ]
          (fun omega => E.Y omega l) := by
  rcases S.principalVector_signFlip j with ⟨τ, hτ, hY⟩
  refine ⟨τ, hτ, ?_, ?_, ?_⟩
  · filter_upwards [hY] with omega hYomega k _hk
    rw [hYomega]
    by_cases hkj : k = j
    · simp [angularSignFlip, hkj]
    · simp [angularSignFlip, hkj]
  · filter_upwards [hY] with omega hYomega
    rw [hYomega]
    simp [angularSignFlip]
  · filter_upwards [hY] with omega hYomega
    rw [hYomega]
    have hlj : l ≠ j := Ne.symm (ne_of_lt hjl)
    simp [angularSignFlip, hlj]

/-- A radial/angular sign-flip action makes each scalar coordinate law symmetric. -/
theorem radialAngularCoordinateLaw_negInvariant
    (S : RadialAngularSignFlipActionSource E) (ref : Fin d) :
    Measure.map Neg.neg (radialAngularCoordinateLaw E ref) =
      radialAngularCoordinateLaw E ref :=
  S.toSeparatedSignFlipFamily.radialAngularCoordinateLaw_negInvariant ref

end RadialAngularSignFlipActionSource

end EllipticalCore

end Prim.Elliptical
