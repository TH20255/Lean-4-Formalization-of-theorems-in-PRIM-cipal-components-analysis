import Prim.Elliptical.StochasticRepresentation.PCACoordinate.Basic

/-!
Publication-facing accepted-assumptions PCA-coordinate endpoint theorem.

Unlike the stronger source-admissible rotation surfaces, this theorem has no
orthogonal-rotation argument.  It quantifies only over fixed-cardinality sets of
coordinates in the principal basis.
-/

namespace Prim.Release.AcceptedAssumptionsV0

noncomputable section

/-- Minimal source for the paper-facing PCA-coordinate endpoint theorem. -/
abbrev PCACoordinateEndpointSource :=
  Prim.Elliptical.StochasticPCACoordinateEndpointSource

/-- Default accepted-assumptions v0 source is now the coordinate-only source. -/
abbrev Source := PCACoordinateEndpointSource

/-- Fixed-cardinality PCA-coordinate endpoint sandwich, with no rotation argument. -/
abbrev pcaCoordinateEndpointConst :=
  @Prim.Elliptical.stochasticPCACoordinateEndpointSource_endpointSandwich

end


end Prim.Release.AcceptedAssumptionsV0
