# Probability laws of filtrations

An adelic model assigns a filtration $F(x)$ to each partition profile $x$.
A step $F(x)_t$ has normalized dimension between zero and one.
A frame fixes a local permutation and varies the finitely supported real coefficients.
For simultaneous readings in one frame, each step corresponds to a closed upper half-space.

## A single random scale

For every adelic model there is a unique probability measure $\rho$ on $[0,\infty)$ with mean one and the following property.
Choose $V$ with law $\rho$ and independent centered normal variables $Z_{q,i}$ of variance $\log q$, independent also of $V$.
All linear scores in one frame have the joint law obtained from

$$
X_{q,i}=\sqrt V\,Z_{q,i}.
$$

In particular, for the original frame,

$$
\dim F(\xi)_t
=\Pr\!\left[\sum_{q,i}\xi_{q,i}X_{q,i}\ge t\right].
$$

The same $V$ occurs at every site.
[Existence](FrameMeasure.lean) uses the axioms of the adelic model.
[Uniqueness](UniqueVariance.lean) only needs the thresholds of one binary site.
The characteristic function of its standardized reading at $u$ gives the Laplace transform of $\rho$ at $u^2/2$.

Here are the main points in the proof.

1. [A distributive lattice](CoefficientFlat.lean) represents coefficient steps by measurable events.
   The rank of an intersection is the probability of the intersection.
   [Cone addition](FlatAddition.lean) gives ordinary addition of the readings in this representation.
2. [Disjoint copies](FrameLaw.lean) of one score retain its law after addition and division by the square root of their number, for powers of two.
   [A block estimate](DyadicLimit.lean) and [the characteristic function](NormalMixture.lean) give a centered normal mixture.
   This step only requires a Gaussian model. It assumes no independence of copies.
3. [Comparison of alphabets](AlphabetLaw.lean) and [the common scale](CommonScale.lean) identify the same variance law after standardization.
   [Linear projections](MixedScores.lean) then determine all finite joint distributions.

The relation between infinite-dimensional radial laws and normal mixtures is classical.
See [Khoshnevisan's proof of Schoenberg's theorem](https://arxiv.org/abs/math/0504603).
The issue here is how much radial symmetry and agreement across alphabets follow from the model.

## Which laws can arise from local log volumes?

The [public local volume construction](https://github.com/lsernau/abc-lean/blob/main/src/New/Model/Gaussian/LogVolume/Basic.lean)
has a raw scale and a normalization.
For $Z\sim N(0,1)$ put

$$
g(v)=\mathbb E\big[\max(1+\sqrt{12v}\,Z,0)-\max(1+\sqrt{12v}\,Z,-5)\big].
$$

[Before normalization](NativePairs.lean), a law $\lambda$ is possible exactly when it is supported on $[0,1]$ and $\int g\,d\lambda\ge e^{-5}$.
[After normalization](ModelRange.lean), the conditions on $\rho$ are

$$
\mathbb E V=1,\qquad b=\operatorname{ess\,sup}V<\infty,\qquad
\mathbb E\,g(V/b)\ge e^{-5}.
$$

The sufficiency proof constructs a local volume family over each number field.
The characterization applies to this construction. The first section applies to all adelic models.
The [comparison of code costs](CodeComparison.md) depends on the law after normalization.

## Two readings from different frames

Let $C$ contain all profile filtrations and all finite sums with specified parentheses.
This cone need not be treated as a vector space.
For $x,y\in C$ define $J(x,y)=\iota_0 x\mathbin{\dot+}\iota_1 y$ using the two disjoint copies.

[The product identity](ConeProductLaw.lean) is

$$
\langle J(x,y),J(z,w)\rangle=\langle x,z\rangle+\langle y,w\rangle .
$$

The map also preserves componentwise cone addition.
The squared distance in the image is the sum of the two squared distances.
Each rotation with nonnegative coefficients $a^2+b^2=1$ acts on $x$ as $J(ax,bx)$.

The proof first uses [equality for four points of a CAT(0) cone](ConeRectangle.lean).
If the inner product of the two sums equals the sum of all four cross terms, the four terms can change partners.
[Induction on sums](ProfileSums.lean) then proves the rotation identity and the vanishing of the cross terms for the entire cone.

For every $x,y\in C$, there are real readings $X,Y$ such that

$$
\Pr[X\ge s,Y\ge t]=\dim(x_s\cap y_t).
$$

Every real linear combination $aX+bY$ has a centered Gaussian mixture law.
[The proof](SignedProjections.lean) first places [countably many copies](SequenceFlat.lean) in one flat.
[One symmetry](PairedLeaves.lean) then realizes both normalized sums over any set of $2^k$ copies.
[The projection step](PairedDyadic.lean) uses real coefficients after passage to the probability space.
This allows negative coefficients without any assumption on opposite filtrations.

This last statement alone gives a separate mixing law for each direction.
It supplies no simultaneous representation for arbitrary triples of profiles.
The [fixed subspaces](FixedSubspaces.md) give a separate test for conditional independence.
