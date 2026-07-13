import Prim.Elliptical.Core.Quantile.AngularActions.Basic

/-!
Basic measure-preserving angular permutation sources.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

structure AngularMarginalPermutationMeasurePreservingSource
    (E : EllipticalCore d) (nu : Measure (Prim.Vec d)) where
  probability : IsProbabilityMeasure E.μ
  angular_law_eq : Measure.map E.O E.μ = nu
  measurePreserving_perm : forall sigma : Equiv.Perm (Fin d),
    MeasurePreserving (angularPerm (d := d) sigma) nu nu

end EllipticalCore

end Prim.Elliptical
