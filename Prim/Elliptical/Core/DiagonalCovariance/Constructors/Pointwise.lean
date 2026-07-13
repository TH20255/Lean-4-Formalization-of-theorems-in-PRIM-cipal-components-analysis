import Prim.Elliptical.Core.DiagonalCovariance.Basic
import Prim.Probability.ConditionalCovariance.CentralBox.UpperConstructors

/-!
Pointwise principal-box diagonal-covariance constructors without sign-symmetry inputs.
-/

open scoped BigOperators
open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} (E : EllipticalCore d)


/--
Build a principal-box diagonal-covariance witness from diagonal covariance
identities and upper-triangular vanishing.
-/
noncomputable def principalBoxDiagonalCovarianceOfDiagAndUpperOffDiag
    (q : ℝ) (hq : 0 ≤ q) (I : Finset (Prim.Idx d))
    (diagVal : Prim.Idx d → ℝ)
    (hdiag : ∀ i, E.preservedCovOn q hq I i i = diagVal i)
    (hupper : ∀ {i j : Prim.Idx d}, i < j → E.preservedCovOn q hq I i j = 0) :
    (E.principalBoxData q hq).DiagonalPreservedCovariance E.μ E.Y I :=
  (E.principalBoxData q hq).diagonalPreservedCovarianceOfDiagAndUpperOffDiag
    E.μ E.Y I diagVal
    (fun i => by simpa [EllipticalCore.preservedCovOn_eq (E := E) q hq I] using hdiag i)
    (fun {i j} hij => by
      simpa [EllipticalCore.preservedCovOn_eq (E := E) q hq I] using hupper (i := i) (j := j) hij)


/--
Build a principal-box diagonal-covariance witness from diagonal centered
integrals and upper-triangular vanishing.
-/
noncomputable def principalBoxDiagonalCovarianceOfCenteredIntegralAndUpperCenteredIntegral
    (q : ℝ) (hq : 0 ≤ q) (I : Finset (Prim.Idx d))
    (diagVal : Prim.Idx d → ℝ)
    (hdiag :
      ∀ i,
        (∫ ω, (E.Y ω i -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) E.Y i) *
            (E.Y ω i -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) E.Y i) ∂
            Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) =
          diagVal i)
    (hupper :
      ∀ {i j : Prim.Idx d}, i < j →
        (∫ ω, (E.Y ω i -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) E.Y i) *
            (E.Y ω j -
              Prim.Probability.meanVec d
                (Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) E.Y j) ∂
            Prim.Probability.condOn E.μ ((E.principalBoxData q hq).event E.Y I)) = 0) :
    (E.principalBoxData q hq).DiagonalPreservedCovariance E.μ E.Y I :=
  (E.principalBoxData q hq).diagonalPreservedCovarianceOfCenteredIntegralAndUpperCenteredIntegral
    E.μ E.Y I diagVal hdiag hupper

/--
Build a principal-box diagonal-covariance witness from diagonal named centered
product moments and upper-triangular vanishing.
-/
noncomputable def principalBoxDiagonalCovarianceOfCenteredProductMomentAndUpperCenteredProductMoment
    (q : ℝ) (hq : 0 ≤ q) (I : Finset (Prim.Idx d))
    (diagVal : Prim.Idx d → ℝ)
    (hdiag :
      ∀ i,
        (E.principalBoxData q hq).preservedCenteredProductMoment E.μ E.Y I i i =
          diagVal i)
    (hupper :
      ∀ {i j : Prim.Idx d}, i < j →
        (E.principalBoxData q hq).preservedCenteredProductMoment E.μ E.Y I i j = 0) :
    (E.principalBoxData q hq).DiagonalPreservedCovariance E.μ E.Y I :=
  (E.principalBoxData q hq).diagonalPreservedCovarianceOfCenteredProductMomentAndUpperCenteredProductMoment
    E.μ E.Y I diagVal hdiag hupper

end EllipticalCore

end Prim.Elliptical
