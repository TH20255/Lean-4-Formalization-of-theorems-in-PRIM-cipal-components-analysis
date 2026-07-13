# PCA-Coordinate Endpoint Formalization v0.1.0

This is the slim, self-contained Lean 4 / mathlib release package for
fixed-cardinality endpoint optimization over covariance-PCA coordinate subsets.

The primary theorem starts from the full-rank elliptical law
$X\overset d=m+RAU$, with arbitrary location, invertible square $A$, a
nonnegative square-integrable radius $R$, and an independent uniform spherical
direction $U$. It derives the actual mean and covariance PCA basis before
proving the coordinate-selection theorem.

The package also exposes a broader law-level theorem for signed-exchangeable
standardized coordinates and a direct constructor for independent coordinates
with one common symmetric variance-standardized law.

## Result

Every PCA direction is cut at the same standardized marginal quantile. For a
fixed number $k$ of constrained directions, all resulting acceptance boxes
have one common probability. Among these equal-probability candidates:

- trailing, or pettiest, coordinates minimize selected-coordinate volume;
- leading coordinates minimize preserved covariance trace and Frobenius norm;
- the opposite endpoint sets maximize the corresponding objectives.

For the elliptical route the common probability is at least
$1-k\alpha$. The signed-exchangeable route uses one-sided level $\alpha$ and
has lower bound $1-2k\alpha$. These are induced common probabilities, not a
calibration to an arbitrary externally prescribed exact probability.

Optimization is only over coordinate subsets after PCA. It is not a claim of
global optimality over arbitrary orthogonal rotations.

## Build

```bash
lake exe cache get
lake build +Prim:olean
```

The shortest import is:

```lean
import Prim.V0
```

Stable citations include:

```lean
Prim.Release.StochasticRepresentation.rawMatrixEllipticalPcaSelectionOptimalityConst
Prim.Release.StochasticRepresentation.rawMatrixEllipticalEqualProbabilityMinimumVolumeCoverageConst
Prim.Release.StochasticRepresentation.signedExchangeableLawLevelActualPcaSelectionOptimalityConst
Prim.Release.StochasticRepresentation.independentStandardizedCoordinateActualPcaSelectionOptimalityConst
```

## Reading Path

1. [`docs/proof/PCA_COORDINATE_THEOREM.md`](docs/proof/PCA_COORDINATE_THEOREM.md)
2. [`docs/proof/THEOREM_NOTE.md`](docs/proof/THEOREM_NOTE.md)
3. [`docs/release/RELEASE.md`](docs/release/RELEASE.md)

The Lean tree is exactly the transitive project import closure of `Prim`. It
omits audit, historical, convenience, Chinese, and unrelated development
surfaces.

## License

Released under the MIT license. See [`LICENSE`](LICENSE).
