import Prim.Elliptical.Core.Quantile.SourceConstructors
import Prim.Probability.QuantileBox.Marginal
import Prim.Probability.QuantileBox.Marginal.Scalar

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

namespace PrincipalUpperTailMassSource

variable {d : Nat} {E : EllipticalCore d}

/--
Convert probability-level upper marginal tail data to the principal upper
tail-mass source once the coordinate cutoffs are identified with the principal
half-widths at a common scalar radius.
-/
noncomputable def ofMarginalUpperTailMassSource
    (S : Prim.Probability.MarginalUpperTailMassSource d E.μ E.Y)
    (radius : Real) (hradius : 0 ≤ radius)
    (hcutoff : ∀ i, S.upper i = E.halfWidth radius i) :
    PrincipalUpperTailMassSource E where
  tailAlpha := S.alpha
  radius := radius
  hradius := hradius
  upper_tail_mass := by
    intro i
    simpa [hcutoff i] using S.upper_tail_mass i

@[simp] theorem ofMarginalUpperTailMassSource_tailAlpha
    (S : Prim.Probability.MarginalUpperTailMassSource d E.μ E.Y)
    (radius : Real) (hradius : 0 ≤ radius)
    (hcutoff : ∀ i, S.upper i = E.halfWidth radius i) :
    (ofMarginalUpperTailMassSource S radius hradius hcutoff).tailAlpha =
      S.alpha := rfl

@[simp] theorem ofMarginalUpperTailMassSource_radius
    (S : Prim.Probability.MarginalUpperTailMassSource d E.μ E.Y)
    (radius : Real) (hradius : 0 ≤ radius)
    (hcutoff : ∀ i, S.upper i = E.halfWidth radius i) :
    (ofMarginalUpperTailMassSource S radius hradius hcutoff).radius =
      radius := rfl

/--
Convert a coordinate family of scalar upper-tail cutoff sources to the principal
upper tail-mass source once the scalar cutoffs are identified with the
principal half-widths.
-/
noncomputable def ofCoordinateUpperTailCutoffSource
    (S : Prim.Probability.CoordinateUpperTailCutoffSource d E.μ E.Y)
    (radius : Real) (hradius : 0 ≤ radius)
    (hcutoff : ∀ i, (S.source i).cutoff = E.halfWidth radius i) :
    PrincipalUpperTailMassSource E :=
  ofMarginalUpperTailMassSource S.toMarginalUpperTailMassSource radius hradius
    (fun i => by simpa [Prim.Probability.CoordinateUpperTailCutoffSource.upper] using hcutoff i)

@[simp] theorem ofCoordinateUpperTailCutoffSource_tailAlpha
    (S : Prim.Probability.CoordinateUpperTailCutoffSource d E.μ E.Y)
    (radius : Real) (hradius : 0 ≤ radius)
    (hcutoff : ∀ i, (S.source i).cutoff = E.halfWidth radius i) :
    (ofCoordinateUpperTailCutoffSource S radius hradius hcutoff).tailAlpha =
      S.alpha := rfl

@[simp] theorem ofCoordinateUpperTailCutoffSource_radius
    (S : Prim.Probability.CoordinateUpperTailCutoffSource d E.μ E.Y)
    (radius : Real) (hradius : 0 ≤ radius)
    (hcutoff : ∀ i, (S.source i).cutoff = E.halfWidth radius i) :
    (ofCoordinateUpperTailCutoffSource S radius hradius hcutoff).radius =
      radius := rfl

end PrincipalUpperTailMassSource

namespace PrincipalLowerTailMassSource

variable {d : Nat} {E : EllipticalCore d}

/--
Convert probability-level lower marginal tail data to the principal lower
tail-mass source once the coordinate cutoffs are identified with the negative
principal half-widths at a common scalar radius.
-/
noncomputable def ofMarginalLowerTailMassSource
    (S : Prim.Probability.MarginalLowerTailMassSource d E.μ E.Y)
    (radius : Real) (hradius : 0 ≤ radius)
    (hcutoff : ∀ i, S.lower i = -E.halfWidth radius i) :
    PrincipalLowerTailMassSource E where
  tailAlpha := S.alpha
  radius := radius
  hradius := hradius
  lower_tail_mass := by
    intro i
    simpa [hcutoff i] using S.lower_tail_mass i

@[simp] theorem ofMarginalLowerTailMassSource_tailAlpha
    (S : Prim.Probability.MarginalLowerTailMassSource d E.μ E.Y)
    (radius : Real) (hradius : 0 ≤ radius)
    (hcutoff : ∀ i, S.lower i = -E.halfWidth radius i) :
    (ofMarginalLowerTailMassSource S radius hradius hcutoff).tailAlpha =
      S.alpha := rfl

@[simp] theorem ofMarginalLowerTailMassSource_radius
    (S : Prim.Probability.MarginalLowerTailMassSource d E.μ E.Y)
    (radius : Real) (hradius : 0 ≤ radius)
    (hcutoff : ∀ i, S.lower i = -E.halfWidth radius i) :
    (ofMarginalLowerTailMassSource S radius hradius hcutoff).radius =
      radius := rfl

/--
Convert a coordinate family of scalar lower-tail cutoff sources to the principal
lower tail-mass source once the scalar cutoffs are identified with the negative
principal half-widths.
-/
noncomputable def ofCoordinateLowerTailCutoffSource
    (S : Prim.Probability.CoordinateLowerTailCutoffSource d E.μ E.Y)
    (radius : Real) (hradius : 0 ≤ radius)
    (hcutoff : ∀ i, (S.source i).cutoff = -E.halfWidth radius i) :
    PrincipalLowerTailMassSource E :=
  ofMarginalLowerTailMassSource S.toMarginalLowerTailMassSource radius hradius
    (fun i => by simpa [Prim.Probability.CoordinateLowerTailCutoffSource.lower] using hcutoff i)

@[simp] theorem ofCoordinateLowerTailCutoffSource_tailAlpha
    (S : Prim.Probability.CoordinateLowerTailCutoffSource d E.μ E.Y)
    (radius : Real) (hradius : 0 ≤ radius)
    (hcutoff : ∀ i, (S.source i).cutoff = -E.halfWidth radius i) :
    (ofCoordinateLowerTailCutoffSource S radius hradius hcutoff).tailAlpha =
      S.alpha := rfl

@[simp] theorem ofCoordinateLowerTailCutoffSource_radius
    (S : Prim.Probability.CoordinateLowerTailCutoffSource d E.μ E.Y)
    (radius : Real) (hradius : 0 ≤ radius)
    (hcutoff : ∀ i, (S.source i).cutoff = -E.halfWidth radius i) :
    (ofCoordinateLowerTailCutoffSource S radius hradius hcutoff).radius =
      radius := rfl

end PrincipalLowerTailMassSource

namespace PrincipalCentralQuantileSource

variable {d : Nat} {E : EllipticalCore d}

/--
Build the central quantile source from probability-level upper marginal tail
data, a half-width identification, and coordinate sign-flip symmetry.
-/
noncomputable def ofMarginalUpperTailMassSourceAndCoordinateSignFlipFamily
    (S : Prim.Probability.MarginalUpperTailMassSource d E.μ E.Y)
    (radius : Real) (hradius : 0 ≤ radius)
    (hcutoff : ∀ i, S.upper i = E.halfWidth radius i)
    (H : CoordinateSignFlipFamily E) :
    PrincipalCentralQuantileSource E :=
  (PrincipalUpperTailMassSource.ofMarginalUpperTailMassSource
    S radius hradius hcutoff).toPrincipalCentralQuantileSource H

/--
Build the central quantile source from probability-level lower marginal tail
data, a half-width identification, and coordinate sign-flip symmetry.
-/
noncomputable def ofMarginalLowerTailMassSourceAndCoordinateSignFlipFamily
    (S : Prim.Probability.MarginalLowerTailMassSource d E.μ E.Y)
    (radius : Real) (hradius : 0 ≤ radius)
    (hcutoff : ∀ i, S.lower i = -E.halfWidth radius i)
    (H : CoordinateSignFlipFamily E) :
    PrincipalCentralQuantileSource E :=
  (PrincipalLowerTailMassSource.ofMarginalLowerTailMassSource
    S radius hradius hcutoff).toPrincipalCentralQuantileSource H

@[simp] theorem ofMarginalUpperTailMassSourceAndCoordinateSignFlipFamily_radius
    (S : Prim.Probability.MarginalUpperTailMassSource d E.μ E.Y)
    (radius : Real) (hradius : 0 ≤ radius)
    (hcutoff : ∀ i, S.upper i = E.halfWidth radius i)
    (H : CoordinateSignFlipFamily E) :
    (ofMarginalUpperTailMassSourceAndCoordinateSignFlipFamily
      S radius hradius hcutoff H).radius = radius := rfl

@[simp] theorem ofMarginalLowerTailMassSourceAndCoordinateSignFlipFamily_radius
    (S : Prim.Probability.MarginalLowerTailMassSource d E.μ E.Y)
    (radius : Real) (hradius : 0 ≤ radius)
    (hcutoff : ∀ i, S.lower i = -E.halfWidth radius i)
    (H : CoordinateSignFlipFamily E) :
    (ofMarginalLowerTailMassSourceAndCoordinateSignFlipFamily
      S radius hradius hcutoff H).radius = radius := rfl

/--
Build the central quantile source from coordinate scalar upper-tail cutoff
sources, cutoff matching, and coordinate sign-flip symmetry.
-/
noncomputable def ofCoordinateUpperTailCutoffSourceAndCoordinateSignFlipFamily
    (S : Prim.Probability.CoordinateUpperTailCutoffSource d E.μ E.Y)
    (radius : Real) (hradius : 0 ≤ radius)
    (hcutoff : ∀ i, (S.source i).cutoff = E.halfWidth radius i)
    (H : CoordinateSignFlipFamily E) :
    PrincipalCentralQuantileSource E :=
  (PrincipalUpperTailMassSource.ofCoordinateUpperTailCutoffSource
    S radius hradius hcutoff).toPrincipalCentralQuantileSource H

/--
Build the central quantile source from coordinate scalar lower-tail cutoff
sources, cutoff matching, and coordinate sign-flip symmetry.
-/
noncomputable def ofCoordinateLowerTailCutoffSourceAndCoordinateSignFlipFamily
    (S : Prim.Probability.CoordinateLowerTailCutoffSource d E.μ E.Y)
    (radius : Real) (hradius : 0 ≤ radius)
    (hcutoff : ∀ i, (S.source i).cutoff = -E.halfWidth radius i)
    (H : CoordinateSignFlipFamily E) :
    PrincipalCentralQuantileSource E :=
  (PrincipalLowerTailMassSource.ofCoordinateLowerTailCutoffSource
    S radius hradius hcutoff).toPrincipalCentralQuantileSource H

@[simp] theorem ofCoordinateUpperTailCutoffSourceAndCoordinateSignFlipFamily_radius
    (S : Prim.Probability.CoordinateUpperTailCutoffSource d E.μ E.Y)
    (radius : Real) (hradius : 0 ≤ radius)
    (hcutoff : ∀ i, (S.source i).cutoff = E.halfWidth radius i)
    (H : CoordinateSignFlipFamily E) :
    (ofCoordinateUpperTailCutoffSourceAndCoordinateSignFlipFamily
      S radius hradius hcutoff H).radius = radius := rfl

@[simp] theorem ofCoordinateLowerTailCutoffSourceAndCoordinateSignFlipFamily_radius
    (S : Prim.Probability.CoordinateLowerTailCutoffSource d E.μ E.Y)
    (radius : Real) (hradius : 0 ≤ radius)
    (hcutoff : ∀ i, (S.source i).cutoff = -E.halfWidth radius i)
    (H : CoordinateSignFlipFamily E) :
    (ofCoordinateLowerTailCutoffSourceAndCoordinateSignFlipFamily
      S radius hradius hcutoff H).radius = radius := rfl

end PrincipalCentralQuantileSource

end EllipticalCore

end Prim.Elliptical
