import Prim.Elliptical.Core.Base

/-!
Coordinate measurability facts for the stochastic core.

This owner layer exposes the coordinate projections of `Y` and `O` as
measurable real-valued functions.  It is below the CDF quantile source layer so
radial-angular action modules can use coordinate measurability without
importing CDF quantile constructors.
-/

open MeasureTheory

namespace Prim.Elliptical

namespace EllipticalCore

variable {d : Nat}

/-- Coordinate measurability supplied by the core stochastic representation. -/
theorem measurable_Y_coord (E : EllipticalCore d) (i : Fin d) :
    Measurable (fun omega => E.Y omega i) :=
  E.measurable_Y.eval

/-- Coordinate measurability for the angular factor in the stochastic representation. -/
theorem measurable_O_coord (E : EllipticalCore d) (i : Fin d) :
    Measurable (fun omega => E.O omega i) :=
  E.measurable_O.eval

end EllipticalCore

end Prim.Elliptical
