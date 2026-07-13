import Prim.Elliptical.Core.Quantile.RadialAngularMapExchangeSources.AngularModel.Basic
import Prim.Elliptical.Core.Quantile.AngularActions.UnitSphere.Permutation

/-!
Unit-sphere constructors for external angular permutation models.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat} {E : EllipticalCore d}

namespace AngularPermutationModelSource

/--
Build the external angular model on the angular unit-sphere subtype from a
measure-preserving law on that subtype.
-/
noncomputable def ofUnitSphereMeasurePreservingLaw
    (nu : Measure (angularUnitSphereSet d))
    (hperm : forall sigma : Equiv.Perm (Fin d),
      MeasurePreserving (angularUnitSpherePermEquiv (d := d) sigma) nu nu) :
    AngularPermutationModelSource d where
  Ω := angularUnitSphereSet d
  instMeasurableSpace := inferInstance
  μ := nu
  O := Subtype.val
  measurable_O := measurable_subtype_coe
  exists_action := by
    intro sigma
    refine ⟨angularUnitSpherePermEquiv (d := d) sigma, hperm sigma, ?_⟩
    filter_upwards with o
    rfl

/--
Build the external angular model on the angular unit-sphere subtype from law
invariance under every coordinate permutation of that subtype.
-/
noncomputable def ofUnitSphereInvariantLaw
    (nu : Measure (angularUnitSphereSet d))
    (hperm : forall sigma : Equiv.Perm (Fin d),
      Measure.map (angularUnitSpherePermEquiv (d := d) sigma) nu = nu) :
    AngularPermutationModelSource d :=
  ofUnitSphereMeasurePreservingLaw (d := d) nu
    (fun sigma =>
      ⟨(angularUnitSpherePermEquiv (d := d) sigma).measurable, hperm sigma⟩)

end AngularPermutationModelSource

end EllipticalCore

end Prim.Elliptical
