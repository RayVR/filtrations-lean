# Which degrees remain free?

Fix a local volume family and its marked rank module.
The public construction also chooses a real function $\eta$ on definable subspaces.
[The constraints](AdelicPrices.lean) include bounds for integral presentations and for products of steps.
The [sweep invariant](RankGeometry.md) does not use this choice.

## A finite set of degree values never suffices in one example

[The theorem](NoFinitePrice.lean) constructs a family over every number field with this property.
For any finite list of definable subspaces, two admissible functions give all of the following.

* The box degrees agree on the given list at **every** vector of radii.
* The arithmetic sweeps agree for every test.
* All Lipschitz heights and the full limiting height relation agree.
* Some threshold of one standardized binary site has different box degrees at **every** radius.

The threshold can depend on the finite list.
The theorem concerns the absolute degree of a finite box.
It leaves open whether any admissible choices give different limiting heights.

## Proof

Suppose the raw variance law gives mass $p$ to zero.
The zero component has a [smaller presentation bound](InputDefect.lean).
[The average bound](StepBound.lean) for a product of $k$ steps is $(1-p)k\log 2$.
This leaves room for perturbations of the choice of $\eta$.

Choose finitely many disjoint [central variance events](FixedSubspaces.md) $X_i$.
For nonnegative $u_i$ with $\sum_i u_i\le p\log 2$, use

$$
\eta_u(U)=\eta(U)+\sum_i u_i\dim(U\cap X_i^J),\qquad U\le W^J .
$$

[The new function](PartPrice.lean) satisfies the construction rules.
[Every box degree](PartDegree.lean) decreases by the added term, independently of the radii.
The term is bounded in fixed dimension, so [the limiting heights](PartLimit.lean) agree.

[The example](InfiniteScales.lean) uses mass $2^{-n-1}$ at $1/n$ for $n\ge1$ and mass $1/2$ at zero.
It has [infinitely many positive directions](FreeDirections.lean).
Take more directions than the number of prescribed degrees.
A linear dependence and its positive and negative parts give two weight vectors with the same prescribed values.
[Binary thresholds](BinaryPrices.lean) distinguish the vectors.
[Finite calibration](FiniteCalibration.lean) combines these statements.
