# Which subspaces are fixed?

Let $W$ denote one coordinate of an adelic model, normalized by $\dim W=1$.
Call a subspace **fixed** if every local permutation fixes it.
There are two distinct questions. Which subspaces are fixed inside a single frame? Which are fixed in the whole model?

## In a coefficient frame

Let $D$ be the smallest closed sublattice that contains all coefficient steps in the original frame.
Write $\rho$ for the [law of the common variance](FrameLaws.md).
[The representation theorem](FrameCenter.lean) identifies $D$ with the measure algebra of all site readings.
The rank metric is probability of symmetric difference.

The fixed part of $D$ consists exactly of the events $Z_S=\{V\in S\}$ for Borel sets $S$.
For instance, one can read $V$ as the limiting sample mean of the squares of standardized binary coordinates.
[Two disjoint infinite lists](TwoLists.lean) of sites of positive constant weight recover this same part by intersection of their generated lattices.
The weights of the two lists can differ.

For each $S$, the events $Z_S,Z_{S^c}$ split every subspace in every finite power.
[Reduction to any prime power](CentralVariance.lean) preserves the complementary pair.
The fixed part of $D$ is trivial precisely for the ordinary Gaussian frame law.

## In the full model

Let $\iota_0,\iota_1$ put the sites at even and odd indices.
The intersection of the two images in each finite power consists of the fixed subspaces.
More precisely, [order interpolation](OrderInterpolation.lean) gives

$$
\iota_0 U\le \iota_1 V
\quad\Longleftrightarrow\quad
U\le Z\le V\quad\text{for some fixed }Z.
$$

A key ingredient is a [least minimizer](RankMinimum.lean) for any continuous submodular function bounded below on a complete metric lattice.
A sum of errors controls successive joins of approximate minimizers.
The limit of the tail joins attains the minimum.
[Separate permutations](CopyMinimum.lean) of the two copies force the least minimizer of an invariant problem to be fixed.

[Every fixed subspace is fixed by all rotations](FullInvariance.lean), in every finite power.
To see the limiting argument, subdivide the angle from a copy to a prescribed rotation.
[Compare two lists](InterlacedRotations.lean) that use consecutive points of this subdivision.
The total squared change is $O(1/n)$ for $n$ equal intervals.
[Continuity at the steps](ThresholdStability.lean) and [density](ActionConvergence.lean) transfer the comparison to arbitrary subspaces.
This proof allows fixed subspaces outside $D$.

## Distance to a frame

For any fixed $X\le W$, there is a unique finite measure $\nu_X\le\rho$.
Replace $\rho$ by $\nu_X$ in the law of the readings of the frame.
The resulting mass of each event $U$ is $\dim(U\cap X)$.
[The thresholds of one standardized bit](BinaryTraces.lean) determine $\nu_X$.

Put $p=d\nu_X/d\rho$.
Among all images of all elements of $D$ under the symmetry monoid, a nearest one is a variance event.
[The exact distance](NearestFrame.lean) is

$$
\int\min(p,1-p)\,d\rho=\tfrac12(1-\|\rho-2\nu_X\|_{\mathrm{TV}}).
$$

The total variation here is the mass of the variation measure.
For a zero distance, $X$ itself belongs to $D$.

## The remaining independence question

For $U\le W^I$ define the conditional rank $w_U$ by

$$
\int_S w_U\,d\rho=\dim(U\cap Z_S^I).
$$

[Existence](ConditionalRank.lean) follows from domination by $|I|\rho$.
For $U\le W^I$ and $V\le W^J$, let $\Phi(U,V)$ be the dimension of the following array space.
Each column belongs to $\iota_0 U$ and each row belongs to $\iota_1 V$.

[The independence theorem](Independence.lean) gives three equivalent conditions.

1. Every fixed subspace of $W$ belongs to $D$.
2. For every finite diagram $X\le W$ of marks and linear operations,
   $\dim(\iota_0 X\cap \iota_1 X)\le\int w_X^2\,d\rho$.
3. For all finite $I,J$ and all $U,V$, $\Phi(U,V)=\int w_U w_V\,d\rho$.

A scalar test controls every array size.
[The rank argument](RankDomination.lean) propagates a bound first to columns and then to rows.
[The conditional version](ConditionalArrays.lean) applies this argument to the difference from the proposed product formula.

If one input is an event in a single moved frame, [the formula always holds](MovedProduct.lean).
Thus a violation needs a finite diagram outside every such frame.
The product identity for cone sums in [the reading theorem](FrameLaws.md) uses inner products.
The independence criterion here concerns ranks of intersections. The identity alone does not settle the criterion.
