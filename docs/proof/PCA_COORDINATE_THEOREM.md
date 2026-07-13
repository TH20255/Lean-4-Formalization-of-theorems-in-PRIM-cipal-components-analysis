# Elliptical Endpoint Optimality over PCA Coordinate Subsets

This document gives a self-contained mathematical statement and proof of the Lean-checked results. The decision is made after covariance PCA has been fixed: one selects a prescribed number of principal coordinates. No additional orthogonal rotation belongs to the optimization domain.

## 1. Model and Problem

Write $J_d=\{0,\ldots,d-1\}$. Let $d\ge1$, let $U$ be uniform on the unit sphere $S^{d-1}$, and let $R\ge0$ be independent of $U$, with

```math
0<\mathbb E[R^2]<\infty.
```

Given $m\in\mathbb R^d$ and an invertible matrix $A\in\mathbb R^{d\times d}$, assume

```math
X\overset d=m+RAU.
```

This stochastic representation is the foundational assumption for the full-rank elliptical model considered here. It imposes no density, unimodality, or characteristic-function hypothesis.

Choose an ordered singular value decomposition

```math
A=Q\,\mathrm{diag}(\sqrt{s_0},\ldots,\sqrt{s_{d-1}})V^\mathsf T,
\qquad s_0\ge\cdots\ge s_{d-1}>0,
```

where $Q$ and $V$ are orthogonal, and define

```math
c=\frac{\mathbb E[R^2]}d,
\qquad \lambda_j=cs_j,
\qquad \rho=\frac R{\sqrt c}.
```

Then $c>0$, $\mathbb E[\rho^2]=d$, and
$\lambda_0\ge\cdots\ge\lambda_{d-1}>0$. For $0<k\le d$, write

```math
L_k=\{0,\ldots,k-1\},
\qquad S_k=\{d-k,\ldots,d-1\}.
```

Thus $L_k$ contains the leading principal indices and $S_k$ the trailing, or pettiest, indices.

## 2. PCA Reduction

**Proposition 1 (mean, covariance, and principal-axis law).** Under the preceding assumptions,

```math
\mathbb E[X]=m,
\qquad
\mathrm{Cov}(X)
=Q\,\mathrm{diag}(\lambda_0,\ldots,\lambda_{d-1})Q^\mathsf T.
```

Consequently, $Q$ is a covariance PCA basis ordered by nonincreasing eigenvalue. The PCA coordinates centered at the actual mean,
$Y=Q^\mathsf T(X-m)$, satisfy

```math
Y\overset d=
\bigl(\rho\sqrt{\lambda_0}U_0,\ldots,
      \rho\sqrt{\lambda_{d-1}}U_{d-1}\bigr)^\mathsf T.
```

**Proof.** Orthogonal invariance of the uniform spherical law gives
$V^\mathsf TU\overset d=U$, and the transformed direction remains independent of $R$. Coordinate sign symmetry gives $\mathbb E[U_i]=0$ and
$\mathbb E[U_iU_j]=0$ for $i\ne j$. Permutation symmetry together with
$\sum_iU_i^2=1$ gives $\mathbb E[U_i^2]=1/d$. Hence

```math
\mathrm{Cov}(X)
=\frac{\mathbb E[R^2]}dAA^\mathsf T
=Q\,\mathrm{diag}(\lambda_0,\ldots,\lambda_{d-1})Q^\mathsf T.
```

The finite second moment ensures that the mean exists, and sign symmetry gives
$\mathbb E[X]=m$. The principal-axis law now follows from $Q^\mathsf TQ=I$ and
$\rho\sqrt{\lambda_j}=R\sqrt{s_j}$. $\square$

## 3. Equal-Quantile Central Boxes and the Decision Problem

The statistical objective is to fix the number $k$ of constrained directions and choose which PCA coordinates minimize the $k$-dimensional volume of a central box at equal probability content, while also comparing the conditional covariance preserved after acceptance. Comparability across directions requires one common **standardized quantile**, not one common raw width.

By Proposition 1, the standardized PCA coordinates

```math
\widetilde Y_j=\frac{Y_j}{\sqrt{\lambda_j}}
```

have one common marginal law: $\widetilde Y_j\overset d=W_j$, where
$W=\rho U$. Fix $0<k\le d$ and $0<\alpha<1$, with $k\alpha\le1$, and set the one-sided level to $\beta=\alpha/2$. Define the common canonical upper CDF cutoff by

```math
q=-\inf\{x\in\mathbb R:\ \beta\le\mathbb P(-W_0\le x)\}.
```

This generalized-inverse definition requires neither continuity nor strict monotonicity of the CDF. Since $W_0\overset d=-W_0$ and
$\beta\le1/2$, one has $q\ge0$. Pulling the same standardized interval
$[-q,q]$ back to PCA direction $j$ gives

```math
C_j=[-q\sqrt{\lambda_j},q\sqrt{\lambda_j}].
```

For $I\subseteq J_d$ with $|I|=k$, the selected-coordinate box is
$C_I=\prod_{j\in I}C_j$. It has finite volume in the selected $k$-dimensional coordinate space. Its ambient acceptance event is

```math
B_I=\{y\in\mathbb R^d:\ |y_j|\le q\sqrt{\lambda_j}
      \text{ for every }j\in I\}.
```

Strictly speaking, $B_I$ is unconstrained in the unselected directions and is therefore the cylinder over $C_I$ in $\mathbb R^d$; we retain the customary term PCA box. Its selected-coordinate volume is

```math
V(I)=\mathrm{vol}_k(C_I)
=(2q)^k\prod_{j\in I}\sqrt{\lambda_j}.
```

Here $\mathrm{vol}_k$ denotes $k$-dimensional Lebesgue volume in the selected coordinate space.

Proposition 2 will show that all $B_I$ with $|I|=k$ have one common joint probability $p_k$. Thus the comparison of $V(I)$ is made at equal probability content rather than across boxes with different coverage. The parameter
$\alpha$ specifies the marginal quantile level used in every direction; the dependence structure induces the common joint probability $p_k$, which need not equal $1-\alpha$. The present theorem guarantees only
$p_k\ge1-k\alpha$. Thus "specified probability" here means the fixed $p_k$ induced by the common quantile rule. Starting instead from an arbitrary external target $p$ and requiring the exact equality $\mathbb P(B_I)=p$ would require an additional calibration of the common joint-probability function; that inversion is not part of the present theorem.

Finally, let $\Sigma_I=\mathrm{Cov}(Y\mid Y\in B_I)$ and define

```math
T(I)=\mathrm{tr}(\Sigma_I),
\qquad
F(I)=\|\Sigma_I\|_F.
```

The quantities $T$ and $F$ measure the conditional covariance preserved after accepting the box. On a positive-probability event the conditional law is the normalized restriction; on a zero-probability event the project convention uses the zero measure.

## 4. Probability and Conditional-Moment Structure

**Proposition 2 (common fixed-cardinality structure).** If $0<k<d$, there exist constants $a_k,b_k\ge0$, depending only on $(k,\alpha)$ and the law of $W$, such that $b_k\le a_k$ and, for every $|I|=k$:

1. $\mathbb P(B_I)=p_k$, independently of $I$, and $p_k\ge1-k\alpha$;
2. $\Sigma_I$ is diagonal and

```math
\Sigma_I(j,j)=
\begin{cases}
b_k\lambda_j,&j\in I,\\
a_k\lambda_j,&j\notin I.
\end{cases}
```

**Proof.** Each event $B_I$ is invariant under coordinate sign flips. Flipping coordinate $i$ negates its conditional mean and every off-diagonal centered product involving $i$. Thus all conditional means and off-diagonal covariances vanish.

Permutation invariance of $W$ transports any cardinality-$k$ event to any other, so all such events have the same probability. Each strict one-sided tail beyond the canonical cutoff has probability at most $\alpha/2$; the finite union bound therefore gives

```math
\mathbb P(B_I)\ge1-k\alpha.
```

The same permutation argument shows that every selected coordinate has one common conditional second moment $b_k$, every unselected coordinate has one common conditional second moment $a_k$, and neither value depends on the particular set $I$.

Finally, choose $r\in I$ and $s\notin I$, and set
$I'=(I\setminus\{r\})\cup\{s\}$. Swapping $r$ and $s$ maps $B_I$ to $B_{I'}$ measure-preservingly, and the two events have equal probability. In the comparison of the corresponding unnormalized second moments, the swapped contributions cancel on $B_I\cap B_{I'}$. On $B_I\setminus B_{I'}$, one has
$|W_r|\le q<|W_s|$, so $W_r^2-W_s^2\le0$. If $p_k>0$, division by the common event probability gives $b_k\le a_k$; if $p_k=0$, the zero-measure convention gives $a_k=b_k=0$. Restoring the scales $\sqrt{\lambda_j}$ proves the covariance formula. $\square$

Proposition 2 yields

```math
T(I)=a_k\sum_{j\in J_d}\lambda_j
     +(b_k-a_k)\sum_{j\in I}\lambda_j
```

and

```math
F(I)^2=a_k^2\sum_{j\in J_d}\lambda_j^2
       +(b_k^2-a_k^2)\sum_{j\in I}\lambda_j^2.
```

Both selected-sum coefficients are nonpositive because $0\le b_k\le a_k$.

## 5. Deterministic Selection Lemma

**Lemma 3 (ordered sums and products).** If
$w_0\ge\cdots\ge w_{d-1}\ge0$, then every $I\subseteq J_d$ with $|I|=k$ satisfies

```math
\sum_{j\in S_k}w_j
\le\sum_{j\in I}w_j
\le\sum_{j\in L_k}w_j.
```

If all $w_j>0$, then also

```math
\prod_{j\in S_k}w_j
\le\prod_{j\in I}w_j
\le\prod_{j\in L_k}w_j.
```

**Proof.** If $I\ne L_k$, some $r<k$ is absent from $I$ and some $s\ge k$ belongs to $I$. Replacing $s$ by $r$ cannot decrease the selected sum or product. Repetition proves the upper bounds. The symmetric exchange toward $S_k$ proves the lower bounds. $\square$

## 6. Main Theorem

**Theorem 4 (endpoint optimality over PCA coordinates).** Suppose $X$ has the full-rank elliptical representation of Section 1, and define
$Q$, $\lambda$, $B_I$, $T$, $F$, and $V$ as above. Then every
$I\subseteq J_d$ with $|I|=k$ satisfies

```math
T(L_k)\le T(I)\le T(S_k),
```

```math
F(L_k)\le F(I)\le F(S_k),
```

```math
V(S_k)\le V(I)\le V(L_k).
```

Moreover, all cardinality-$k$ boxes have one common probability
$p_k\ge1-k\alpha$. Therefore, within this equal-probability class of PCA-coordinate decisions:

- $L_k$ minimizes preserved covariance trace and Frobenius norm and maximizes geometric volume;
- $S_k$ maximizes the two covariance objectives and minimizes geometric volume.

The theorem asserts attainment by these endpoint sets, not uniqueness. Repeated eigenvalues may produce additional optimizers.

**Proof.** For $0<k<d$, apply Lemma 3 to $w_j=\lambda_j$ and
$w_j=\lambda_j^2$ in the two affine formulas from Proposition 2. The nonpositive selected-sum coefficients reverse the ordered-sum endpoints for
$T$ and $F^2$; monotonicity of the square root on nonnegative reals gives the claim for $F$. Applying the product part of Lemma 3 to
$w_j=\sqrt{\lambda_j}$ gives the order for $V$. Proposition 2 supplies common probability and coverage. If $k=d$, then
$L_k=S_k=J_d$, and every assertion is an equality. $\square$

In the uncentered PCA coordinates $Q^\mathsf TX$, the same boxes are centered at
$Q^\mathsf Tm$. Translation does not alter the covariance or volume comparisons.

## 7. Extension beyond Elliptical Laws

The spherical representation is stronger than the symmetry needed by the endpoint argument. Lean also checks the following law-level extension.

**Theorem 5 (signed-exchangeable coordinates).** Let
$G=(G_j)_{j\in J_d}$ and fix a reference coordinate $r\in J_d$. Assume that the joint law of $G$ is invariant under every transposition $(i\ r)$ with
$i\ne r$ and under the sign flip of coordinate $r$. Assume further that

```math
0<c=\mathbb E[G_r^2]<\infty.
```

Given an orthogonal matrix $Q$ and
$\lambda_0\ge\cdots\ge\lambda_{d-1}>0$, set

```math
Y_j=\sqrt{\lambda_j}\,G_j/\sqrt c,
\qquad
X\overset d=m+QY.
```

Then $\mathbb E[X]=m$ and

```math
\mathrm{Cov}(X)
=Q\,\mathrm{diag}(\lambda_0,\ldots,\lambda_{d-1})Q^\mathsf T.
```

Thus $Q$ is an actual covariance PCA basis. For $0<\alpha\le1/2$, define central boxes using the canonical cutoff of the common standardized marginal at one-sided level $\alpha$. Then the trace, Frobenius, and volume endpoint inequalities of Theorem 4 still hold. All cardinality-$k$ boxes have one common probability, at least
$1-2k\alpha$.

No coordinate independence, elliptical representation, density, or unimodality is required. If $2k\alpha>1$, the coverage inequality remains valid but gives no nontrivial numerical lower bound.

**Proof.** For $i,j\ne r$,
$(i\ r)(j\ r)(i\ r)=(i\ j)$, so the reference transpositions generate all coordinate transpositions and hence full permutation-law invariance. Conjugating the reference sign flip by these transpositions gives invariance under every one-coordinate sign flip. A transposition also transports $G_i^2$ to $G_r^2$, proving that all coordinates have the same finite positive second moment $c$.

The one-coordinate sign flips also give $\mathbb E[G_i]=0$ and zero off-diagonal second moments. The common second moment therefore yields
$\mathrm{Cov}(Y)=\mathrm{diag}(\lambda)$ and proves the displayed mean and covariance formulas. Push the joint law to the canonical coordinate space. There the transpositions and sign flips are measurable, measure-preserving involutions. The conditional-moment proof of Section 4 therefore applies verbatim, yielding common coefficients
$0\le b_k\le a_k$ and diagonal conditional covariance. The two strict tails of each coordinate have probability at most $\alpha$ each, so the union bound gives $1-2k\alpha$. The deterministic argument of Section 5 proves all three endpoint comparisons. $\square$

**Corollary 6 (independent standardized coordinates).** Let
$W_0,\ldots,W_{d-1}$ be independent, with
$0<v_i=\mathbb E[W_i^2]<\infty$, and suppose that the variables
$W_i/\sqrt{v_i}$ have one common symmetric law. If
$X\overset d=m+QW$ with $Q$ orthogonal, sort the $v_i$ in nonincreasing order while applying the same permutation to the coordinates of $W$ and the columns of $Q$. Theorem 5 then applies with $\lambda_i$ equal to the sorted $v_i$. The synchronized permutation preserves $QW$ and hence the law of $X$.

### 7.1 Representative Models

The table distinguishes direct Lean routes from distribution families that are instances only of the abstract hypotheses.

| Model family | Route into the theorem | Representative examples |
|---|---|---|
| Full-rank elliptical laws | Raw representation of Section 1 | Any positive-definite Gaussian, multivariate Student-$t$ with $\nu>2$, and finite-variance spherical scale mixtures |
| Independent coordinates with common standardized shape | Direct constructor of Corollary 6 | Differently scaled Gaussian, Laplace, logistic, generalized Gaussian, centered uniform, Rademacher, common-degree Student-$t$ with $\nu>2$, and symmetric finite mixtures |
| Dependent signed-exchangeable shapes | Law-level model of Theorem 5 | A common random scale independent of i.i.d. symmetric coordinates, non-elliptical $\ell_p$-radial laws, uniform laws on $\ell_p$ balls or spheres, and exchangeable magnitudes with independent random signs |

The first two rows have generic Lean constructors for raw-elliptical and independent-standardized inputs, respectively; this does not amount to one constructor for every named distribution in the table. Subject to finite positive second moments, the distributions in the third row mathematically satisfy signed exchangeability and enter through the general law-level theorem, again without a dedicated constructor for every named family.

## 8. Scope and Lean Citations

- Optimization is over fixed-cardinality coordinate subsets after PCA, not over all orthogonal rotations. For $k>1$, global optimality over arbitrary rotations is false in general.
- The elliptical theorem assumes that $A$ is square and invertible, equivalently that the covariance spectrum is strictly positive. Semidefinite and rectangular models are outside this theorem.
- The radial law need only be nonnegative, independent of the spherical direction, and have finite positive second moment. No density or unimodality is assumed.
- The signed-exchangeable extension is weaker than an independent-coordinate model and does not require ellipticity.

The shortest public import is:

```lean
import Prim.V0
```

The raw elliptical three-objective endpoint certificate is
`Prim.Release.StochasticRepresentation.rawMatrixEllipticalPcaSelectionOptimalityConst`; its common-probability, coverage, and minimum-volume certificate is
`Prim.Release.StochasticRepresentation.rawMatrixEllipticalEqualProbabilityMinimumVolumeCoverageConst`.
The weaker law-level alias is
`Prim.Release.StochasticRepresentation.signedExchangeableLawLevelActualPcaSelectionOptimalityConst`; the direct independent-coordinate alias is
`Prim.Release.StochasticRepresentation.independentStandardizedCoordinateActualPcaSelectionOptimalityConst`.
