# What a code detects

The same integral has two uses.
In one coordinate frame it is an average of logarithms of matrix ranks.
Across frames the integral can recover the marked subspaces and the local pairings of an adelic model.

## A cut of a finite code

Fix a number field $F$ with integer ring $O$, a positive integer $d$, and an integral matrix $P$ with column set $J$.
Write $R=O/dO$. The code consists of all $x\in R^J$ with $Px=0$.

Split $J$ into $S$ and its complement.
Make a matrix with one row per assignment $x$ on $S$ and one column per assignment $y$ on the complement.
Its entry is one if $P_S x+P_{S^c}y=0$. All other entries are zero.

Group the rows by $P_Sx$ and the columns by $-P_{S^c}y$.
Each common value gives a nonempty block of ones.
Thus the rank of this matrix over **any** field is

$$
r(S)=|\operatorname{im}P_S\cap\operatorname{im}P_{S^c}|.
$$

The [rank identity](CodeRank.lean) includes composite moduli.
The field for the matrix rank can differ from every residue field of $O$.

## A sweep in one frame

Assume that $P$ maps onto its target over $O$.
For column $j$, take a finite coefficient vector $\xi_j$ and a shift $b_j$.
Use the [joint readings](FrameLaws.md) $X$ of the sites in one frame. Let

$$
s_j=b_j+\langle\xi_j,X\rangle,\qquad S_t=\{j:s_j\ge t\}.
$$

The [frame formula](CodeSweep.lean) gives the arithmetic sweep

$$
S_A(P,d)=\frac1{[F:\mathbb Q]}
  \mathbb E\int_{\mathbb R}\log r(S_t)\,dt .
$$

Natural logarithms are used throughout.
For any realization of the scores, ties affect only finitely many levels.
The formula is valid when the score law has atoms.

For $P=(1,\ldots,1)$, the integrand is nonzero precisely between the least and greatest scores, up to endpoints.
The [parity formula](ParityRange.lean) is $\log d$ times the expected range.
In particular, if one column reads a standardized binary site $X_0$ and the other reads the constant $u$, the result is

$$
(\log d)\,\mathbb E|X_0-u|.
$$

At any one $d>1$, the differences from the left determine the closed tails, including all jumps.
For $h=1/(n+1)$ the quotient $(S_A(u-h)-S_A(u))/h$ tends to $(\log d)(2\Pr[X_0\ge u]-1)$.
These [two-column tests](BinarySweep.lean) are equivalent to all common-frame sweeps for integral surjections.
The [comparison theorem](CodeComparison.md) gives the sharp comparison between any two laws.

## What changes across frames?

Each column can have its own local permutation.
The [definition](CutIntegralRows.lean) now integrates a cut of two products of subspaces.
One product uses the prescribed labels at level $t$.
The other uses their opposites at level $-t$ in their respective frames.
The [local formula](CutBounds.lean) uses the lengths of intersections of their images at the prime powers in $d$.

A joint scalar score for every possible label would be a substantial extra assertion.
The [matrix example](RankSweep.lean) gives a precise obstruction.
For binary $n\times n$ matrices $B,C$, selected pairs of frames give costs proportional to
$\sqrt{\operatorname{rank}(B-C)}$.
Any representation by expected absolute differences with lower factor $a>0$ and upper factor $b$ satisfies

$$
b/a\ \ge\ \sqrt n/4 .
$$

See the [rank bound](RankDistortion.lean) and the [three-row example](TriangleScalar.lean).
This obstruction concerns simultaneous representation of a family.
[Two individual readings](SignedProjections.lean) always have a joint law.

## A small set of complete tests

Fix the field and all labels.
Let $S\subset O$ contain one and generate the additive group of $O$.
Compare two models on the following integral surjections.

* Each row has at most three nonzero entries. Each such entry belongs to $S$.
* Each column has its own frame and arbitrary real coefficients of finite support.
* The only shifts are zero and one.
* For each prime, the moduli reach arbitrarily large depth there.

[Equality on these tests](SparseBinaryGeometry.lean) determines all the [marked rank geometry](RankGeometry.md).
Over $\mathbb Q$, $S=\{1\}$ suffices.
The bound on the row size does not bound the number of auxiliary columns.

Even the following weaker comparison suffices.
For each test and prime $v$, there can be a separate sequence $d_k$ with $\operatorname{ord}_v(d_k)\to\infty$.
It suffices that the difference of the two sweeps be $a\log d_k+o(1)$ for some real $a$ on that sequence.
The conclusion gives exact equality at every modulus.
The [proof with two shifts](TwoShifts.md) explains how the absolute error enters.

Zero shifts alone fail, even if every matrix and every frame is available.
The [counterexample](UnshiftedLimits.lean) uses two variance laws with equal weights on the following lists.

| Variances | Mean variance | Mean square root | Rank at zero for a standardized bit |
|---|---:|---:|---:|
| $3/2,3/2,0$ | $1$ | $\sqrt{2/3}$ | $2/3$ |
| $1/6,1/6,8/3$ | $1$ | $\sqrt{2/3}$ | $1/2$ |

The construction averages the same initial family at different scales.
All unshifted sweeps agree. The ranks at zero rule out a map that preserves the marks.
The example makes no assertion that the mean square root alone determines arbitrary mixed-frame sweeps.

## Related work

[Arithmetic tensor geometry, Appendix A](https://mathcommunity.github.io/oai-math-revised/papers/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=92)
gives the Gaussian formula for code indicators.
The account here uses the natural logarithm and the field-degree factor displayed above.
[Dan Piponi's example](https://blog.sigfpe.com/2026/12/everything-i-know-about-arithmetic.html?m=1)
motivates the distinction between the average over a circle and the Gaussian normalization.
For related linear data over rings, see [Fink and Moci](https://arxiv.org/abs/1209.6571).
For background on obstructions to scalar distances, see [Khot and Naor](https://arxiv.org/abs/math/0510547).
