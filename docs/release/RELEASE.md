# Release Guide

Version: `v0.1.0`.

This disposable directory is the upload artifact. It is intentionally outside
the source repository and should not be committed back into that repository.

## Release Claim

The primary route starts from an actual random vector satisfying the full-rank
elliptical representation $X\overset d=m+RAU$. It derives the actual mean,
constructs an ordered covariance PCA basis, and proves trace, selected-box
volume, and Frobenius-norm endpoints for every $0<k\le d$.

The package also contains the checked signed-exchangeable law-level extension
and the independent common-standardized-shape constructor. No density or
unimodality is required. All optimization is over fixed-cardinality coordinate
subsets after PCA, not over arbitrary orthogonal rotations.

The quantile construction gives equal probability across all fixed-$k$
candidates and an explicit coverage lower bound. Exact calibration to an
arbitrary externally specified joint probability is outside this release.

See the self-contained statement and proof in
[`../proof/PCA_COORDINATE_THEOREM.md`](../proof/PCA_COORDINATE_THEOREM.md).

## Included Surface

| Purpose | Module |
|---|---|
| Default theorem root | `Prim` |
| Primary public entry | `Prim.V0` |
| Accepted-assumptions spine | `Prim.Release.AcceptedAssumptionsV0.PCACoordinate` |
| Elliptical actual-law aliases | `Prim.Release.StochasticRepresentation.RawMatrixElliptical` |
| Signed-coordinate actual-law aliases | `Prim.Release.StochasticRepresentation.SignedExchangeableCoordinates` |

Only the transitive project import closure of `Prim` is included.

## Verification

From this directory, run:

```bash
lake exe cache get
lake build +Prim:olean
```

Before upload, confirm:

1. `VERSION` contains `v0.1.0`.
2. `git` metadata, `.lake`, editor files, logs, and Chinese/internal documents
   are absent.
3. `Prim` builds without `sorry`, `admit`, or custom `axiom` declarations.
4. The README links resolve within this directory.

`lake-manifest.json` pins dependency revisions. Do not run `lake update` as
part of release preparation.
