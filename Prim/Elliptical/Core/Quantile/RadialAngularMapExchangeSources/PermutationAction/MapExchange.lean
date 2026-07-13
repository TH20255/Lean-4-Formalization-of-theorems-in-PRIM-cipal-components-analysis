import Prim.Elliptical.Core.Quantile.RadialAngularMapExchangeSources.MapExchange.Permutation
import Prim.Elliptical.Core.Quantile.RadialAngularMapExchangeSources.PermutationAction.Law

/-!
Map-exchange consequences of radial-angular permutation action sources.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

namespace RadialAngularPermutationActionSource

/--
A global permutation action gives the existing per-coordinate permutation
exchange source by using the swap that sends `i` to `ref`.
-/
noncomputable def toPermutationMapExchangeSource
    (S : RadialAngularPermutationActionSource E) (ref : Fin d) :
    RadialAngularPermutationMapExchangeSource E ref where
  probability := S.probability
  exists_exchange := by
    intro i
    let σ : Equiv.Perm (Fin d) := Equiv.swap i ref
    rcases S.exists_action σ with ⟨τ, hτ, hR, hOvec⟩
    refine ⟨τ, σ, hτ, ?_, hR, hOvec⟩
    simp [σ]

/-- Convert a global permutation action into separated radial/angular exchange. -/
noncomputable def toSeparatedMapExchangeSource
    (S : RadialAngularPermutationActionSource E) (ref : Fin d) :
    RadialAngularSeparatedMapExchangeSource E ref :=
  (S.toPermutationMapExchangeSource ref).toSeparatedMapExchangeSource

/-- Convert a global permutation action into coordinate-map exchange. -/
noncomputable def toCoordinateMapExchangeSource
    (S : RadialAngularPermutationActionSource E) (ref : Fin d) :
    RadialAngularCoordinateMapExchangeSource E ref :=
  (S.toPermutationMapExchangeSource ref).toCoordinateMapExchangeSource

/-- Convert a global permutation action into direct law exchange. -/
noncomputable def toCoordinateLawExchangeSource
    (S : RadialAngularPermutationActionSource E) (ref : Fin d) :
    RadialAngularCoordinateLawExchangeSource E ref :=
  (S.toPermutationMapExchangeSource ref).toCoordinateLawExchangeSource

/-- Convert a global permutation action into the common-law source. -/
noncomputable def toRadialAngularReferenceLawSource
    (S : RadialAngularPermutationActionSource E) (ref : Fin d) :
    RadialAngularReferenceLawSource E (radialAngularCoordinateLaw E ref) :=
  (S.toPermutationMapExchangeSource ref).toRadialAngularReferenceLawSource

end RadialAngularPermutationActionSource

end EllipticalCore

end Prim.Elliptical
