import Prim.Release.AcceptedAssumptionsV0.PCACoordinate
import Prim.Release.StochasticRepresentation.PCAEllipticalPeeling
import Prim.Release.StochasticRepresentation.CenteredElliptical
import Prim.Release.StochasticRepresentation.LocationElliptical
import Prim.Release.StochasticRepresentation.RawMatrixElliptical
import Prim.Release.StochasticRepresentation.SignedExchangeableCoordinates

/-!
Thin v0 project entry point.

This module is the default lightweight entry for the coordinate-only
accepted-assumptions stochastic-representation theorem. Import
`Prim.Release.AcceptedAssumptionsV0.OffDiag` for the stronger full off-diagonal
source-admissible rotation sibling. The same entry also exposes the instantiated elliptical
PCA-coordinate primary model with arbitrary location, together with its
centered specialization. The raw-matrix entry accepts the standard law
`X =d m + A (R U)` and constructs the principal-axis representation internally.
The signed-exchangeable entry gives a broader non-elliptical trace theorem from
joint coordinate-permutation and sign-flip symmetries, without independence.
-/
