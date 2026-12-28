# Comparing all codes in one frame

Let $A$ and $B$ be adelic models over the same number field.
Write $\rho$ and $\sigma$ for the [variance laws](FrameLaws.md) of their coefficient frames.
Define

$$
M_\rho(t)=\mathbb E_\rho\max(t,\sqrt V),\qquad t\ge0 .
$$

For a real constant $C$, the following three conditions are equivalent.

1. $M_\rho(t)\le C M_\sigma(t)$ for all $t\ge0$.
2. $S_A\le C S_B$ for the [sweeps](CodeGeometry.md) of all integral surjections, at all moduli, in a common frame.
3. The inequality holds for the parity tests below at modulus two in the original frame.

Here both models use the same column labels.
In the second test, a single permutation acts on all columns of each system.
The proof of [optimal comparison](OptimalCodes.lean) permits arbitrary real shifts.
The best constant is the supremum of the ratios in the first condition.

## Why parity suffices

Take $n>0$ binary sites with independent Gaussian readings $Z_i$ of variance $\log 2$.
Put $m=\mathbb E|Z_1|$.
For one parity equation, use two constant scores $\pm mt$ and the $2^n$ signed averages

$$
\frac{\sqrt V}{n}\sum_{i=1}^n\epsilon_i Z_i,\qquad \epsilon_i\in\{-1,1\}.
$$

The [largest average](CubeRange.lean) is $\sqrt V\,L_n$, with $L_n=n^{-1}\sum_i |Z_i|$.
The least is its negative. The sweep is $2\log 2\,\mathbb E\max(mt,\sqrt V L_n)$.
Its [absolute error](CubePrice.lean) from $2m\log 2\,M_\rho(t)$ is at most

$$
2\log 2\,\sqrt{\frac{\log 2-m^2}{n}}.
$$

This proves necessity. The bound is uniform in $t$.
The test uses exponentially many columns.

## Why the scalar comparison suffices

For fixed symbols, the logarithm of the common image size is a symmetric submodular cut function.
Its [support formula](CutSupport.lean) represents the integral over levels as a seminorm $N$.
Fix the shifts $x$ and the Gaussian part $y$ of the scores.
Symmetry of the Gaussian law permits the replacement of $N(x+sy)$ by

$$
\tfrac12\big(N(x+sy)+N(x-sy)\big).
$$

This function is convex and nondecreasing for $s\ge0$.
[The support lines](PositiveLines.lean) have nonnegative intercepts in the representation used here.
[Piecewise linear approximation](MaxPolygon.lean) and [passage to expectations](MaxTransfer.lean)
transfer the inequalities for $\max(t,s)$ to these functions.
[Integration](MaxCode.lean) gives the desired bound for every system.

For related probability theory, see the [max-characteristic function of Falk and Stupfler](https://arxiv.org/abs/1603.02575).
For submodular functions and their convex extensions, see [Bach](https://arxiv.org/abs/1111.6453).

## The ordinary Gaussian reference

Write $B$ for a model with variance one almost surely.
Put $r=\mathbb E_\rho\sqrt V$.
[The bounds with this reference](GaussianCodes.lean) are

$$
r S_B\ \le\ S_A\ \le\ M_\rho(1)S_B
\ \le\ \tfrac12(1+r+\sqrt{2(1-r)})S_B
\ \le\ \tfrac54 S_B .
$$

The first two constants are optimal for the given law.
For the upper constant, $M_\rho(t)$ increases for $t\le1$ and $M_\rho(t)/t$ decreases for $t\ge1$.
For the remaining bounds use $\mathbb E(\sqrt V-1)^2=2(1-r)$ and Cauchy–Schwarz.
These estimates concern a common frame.

For parity on three unshifted scores, let $p$ be the perimeter in the variance norm.
The [normalized value](ParityPerimeter.lean) at modulus two is $rp/2$.
For the [unit equilateral triangle](Equilateral.lean), the deficit from $3/2$ is exactly
$\tfrac34\mathbb E(\sqrt V-1)^2$.
The [mean width over a circle](CircularWidth.lean) is $3/\pi$ for this triangle. The two averages have different normalizations.
