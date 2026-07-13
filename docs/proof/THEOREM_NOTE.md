# PCA-Coordinate Endpoint Theorem Synopsis

See [`PCA_COORDINATE_THEOREM.md`](PCA_COORDINATE_THEOREM.md) for the complete
definitions, lemmas, and ordinary mathematical proof.

## Result

Suppose

```math
X\overset d=m+RAU,
```

where $A\in\mathbb R^{d\times d}$ is invertible, $U$ is uniform on the unit sphere, and $R\ge0$ is independent of $U$, with
$0<\mathbb E[R^2]<\infty$. The ordered SVD produces a covariance PCA basis
$Q$ and eigenvalues

```math
\lambda_0\ge\cdots\ge\lambda_{d-1}>0.
```

Fix $0<k\le d$, $0<\alpha<1$, and $k\alpha\le1$. The standardized coordinates
$Y_j/\sqrt{\lambda_j}$ have one common marginal law. Every direction is therefore cut at the same central quantile interval $[-q,q]$, which becomes
$[-q\sqrt{\lambda_j},q\sqrt{\lambda_j}]$ on the raw PCA scale. For $|I|=k$, the corresponding acceptance event is

```math
B_I=\{y:\ |y_j|\le q\sqrt{\lambda_j}\text{ for every }j\in I\},
\qquad |I|=k.
```

Let $\Sigma_I=\mathrm{Cov}(Y\mid Y\in B_I)$ and write

```math
T(I)=\mathrm{tr}(\Sigma_I),
\qquad F(I)=\|\Sigma_I\|_F,
\qquad V(I)=(2q)^k\prod_{j\in I}\sqrt{\lambda_j}.
```

If $L_k$ contains the $k$ leading principal indices and $S_k$ the $k$ trailing, or pettiest, indices, then

```math
T(L_k)\le T(I)\le T(S_k),
\qquad F(L_k)\le F(I)\le F(S_k),
\qquad V(S_k)\le V(I)\le V(L_k).
```

All $B_I$ have one common probability $p_k\ge1-k\alpha$, so volume is compared among equal-probability candidates. Here $\alpha$ fixes the marginal quantile level, while coordinate dependence induces the joint probability $p_k$, which need not equal $1-\alpha$. Thus $S_k$ is a minimum-volume action in this equal-probability PCA-coordinate decision class, whereas $L_k$ minimizes preserved covariance trace and Frobenius norm. Repeated eigenvalues may make the optimizer non-unique.

## Scope

Optimization is only over fixed-cardinality coordinate subsets after PCA, not over free orthogonal rotations. For $k>1$, global optimality over arbitrary rotations is false in general. The elliptical theorem requires a strictly positive covariance spectrum but assumes neither a density nor unimodality. A separate signed-exchangeable law-level extension covers independent common-standardized-shape, common-random-scale, and $\ell_p$-radial models without requiring coordinate independence or ellipticity; its coverage is $1-2k\alpha$. See Section 7.1 of the complete theorem for the distinction between dedicated constructors and abstract-law instances.

## Lean Citations

```lean
import Prim.V0
```

- Raw elliptical endpoints: `Prim.Release.StochasticRepresentation.rawMatrixEllipticalPcaSelectionOptimalityConst`
- Raw elliptical common probability and coverage: `Prim.Release.StochasticRepresentation.rawMatrixEllipticalEqualProbabilityMinimumVolumeCoverageConst`
- Signed-exchangeable law: `Prim.Release.StochasticRepresentation.signedExchangeableLawLevelActualPcaSelectionOptimalityConst`
- Independent standardized coordinates: `Prim.Release.StochasticRepresentation.independentStandardizedCoordinateActualPcaSelectionOptimalityConst`
