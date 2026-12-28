# What the marked geometry determines

For the structure of the underlying rank module, start with [the reconstruction theorem](RankGeometry.md).
[One frame](FrameLaws.md) admits a probability model with a shared variance.
[Invariant subspaces](FixedSubspaces.md) determine when copies are conditionally independent.
[Code ranks](CodeGeometry.md) give a second description of many measurements.
[Degree choices](DegreeChoices.md) explain why the full rank table can leave some box degrees undetermined.

The remaining sections concern the passage from filtrations to heights and the role of prime contacts.

Two quantities occur in the same construction. A bundle filtration has a parabolic degree.
A weight in its fibre has an arithmetic height.
[Marked norm equalities](#from-equalities-to-geometry) determine the first quantity on the closed marked cone.
[All joint divisor pairings still leave the second quantity arbitrary](#what-all-divisor-pairings-miss).
[Fixed references of height zero](#an-exact-test-for-the-lost-height) recover it on a rational line.

For the separate question of how many fibres suffice, see [recovery from local tests](#what-do-the-local-tests-determine).
On that cone any infinite set suffices.
For each positive degree and squared norm $\log 2$, no finite set suffices.
[The counterexample](#the-counterexample-outside-the-cone) explains why the restriction to the cone matters.

[The contact measurements at the finite places](#contact-at-all-finite-places) give a sharp lower bound on height.
One choice of reference realizes every admissible table.
The same table allows any greater finite height.

[The local pairing also selects a point of height zero](#which-point-of-height-zero-does-a-local-pairing-select).
For centered inputs, this point tends to the nearest point of height zero as depth increases.
[One joint minimum](#how-much-can-several-places-recover) uses many places and gives a lower bound on the number of local representatives.
[A series over the primes](#when-can-the-mean-error-tend-to-zero) tests whether these representatives can have arbitrarily small mean error.

[One fixed residue](#what-happens-on-the-centered-cone) can have the same sum with two centered points of equal norm.
One point has height zero. The other has infinite height.
The common sum has height zero.

## What do the local tests determine?

Fix a number field $F$ and a filtration cone $A$ from the [public construction](https://github.com/lsernau/abc-lean/blob/main/src/New/Lift/FiltrationCone/GenericReduction.lean).
A point $s$ lies in $\mathbf P^1(F)$.
A mark consists of a point and a weight $z\in A$.
For a limit bundle filtration $\Omega$, distinguish two observations.

* Its **fibre** $\Omega_s$ is another weight. It has norm $\|\Omega\|$.
* Its **local degree** $L_s(z,\Omega)$ measures contact with the flag of $z$ at $s$.
  It can detect how rapidly a section leaves the flag.
  The fibre alone gives the upper bound $L_s(z,\Omega)\le\langle\Omega_s,z\rangle$.

For distinct points $\nu_i$ with weights $z_i$, write $U(\nu,z)$ for the Harder–Narasimhan (HN) filtration.
Its [variational inequality](https://github.com/lsernau/abc-lean/blob/main/src/New/ModP/ParabolicBundle/HNFiltration/Basic.lean#L260-L299) gives

$$
\sum_i L_{\nu_i}(z_i,\Omega)
\le \deg\Omega+\langle\Omega,U(\nu,z)\rangle
$$

when $\Omega$ has finite degree.
The brackets denote the pairing on a metric cone. They do not imply vector space addition.
The [degree bound](https://github.com/lsernau/abc-lean/blob/main/src/New/ModP/ParabolicBundle/Degree.lean#L35-L76) in Lean is `DegreeLE`.
The number `degree` defaults to zero when no finite bound exists.

Take the metric closure

$$
C=\overline{\{c\,U(\nu,z)\mid c\ge0,\ \nu\ \text{finite and injective}\}}.
$$

[Finite samples](HNConvex.lean) show that $C$ is a closed subcone.
It contains the [Taylor curves](TaylorClosure.lean) under their full norm and gap hypotheses.
The following results concern this cone.

## From equalities to geometry

Keep only the set of points, the set of weights, one reference weight and the relation

$$
\|U(\nu,z)\|=\|u\|.
$$

Use all finite lists of distinct points, with arbitrary weights. The reference is the binary block of squared norm $\log 2$.
Consider two such models, possibly over different fields.
Suppose a bijection of points and a bijection of weights preserve the reference and every true equality.

[The two bijections determine the geometry](ComparisonGeometry.lean).
A field isomorphism induces the point map up to a projective change of coordinates.
The weight map is a cone isometry. It [extends uniquely](MarkedEqualities.lean) to an isometry between the closed cones $C$.
The extension transports every fibre, local degree and global degree bound.

Three parts of the proof explain which tests carry the information.

* [One and two marks](ChordScale.lean) fix the scale. Chord lengths among unit weights fill an interval.
* [An extra mark](MarkPenalty.lean) detects the fibre through the deficit in squared norm.
  [Its first variation](MarkMarginal.lean) gives the local degree.
* Three distinct points have no projective invariant.
  [Four marks](MarkedCrossRatio.lean) detect the cross-ratio with a uniform gap.
  Fix three weights. For each ordered quadruple, a fourth weight separates its orbit from all others.
  The squared norm drops by at least $(49/2048)\log(3/2)$ outside this orbit.
  All four weights have finite height. [The field law](FieldFromMarks.lean) follows from preservation of ties between quadruples.

## How height can change

The arithmetic height bound uses the scale $H_k=k!$ and the fixed ultrafilter $\mathcal U$ on the stages.
It is a closed condition on a weight.
The following question concerns symmetries of a **single** model.

At stage $k$, choose a positive integer $m_k$.
Write $\beta_m$ for the [sum over primes of a divisor](https://github.com/lsernau/abc-lean/blob/main/src/New/Model/Adelic/LocalPairing.lean#L104-L123).
For bounded representatives define the [normalized pairing](MovingDivisor.lean)

$$
M_m(y,z)=\lim_{\mathcal U}\frac{\beta_{m_k}(y_k,z_k)}{\log m_k}.
$$

At $m_k=1$ use the ordinary inner product.
Here the prime support can change **before** the limit.
The [public divisor pairing](https://github.com/lsernau/abc-lean/blob/main/src/New/WittVanishing/DigitHeight/DivisorPairing.lean#L50-L73) fixes the multiplier and scales the second filtration.

### What all divisor pairings miss

Prescribe any countable set of weights.
[There exists a weight](ShearOrbit.lean) $x$ of height zero with the following property.
For each real $a\ge0$, a bijection $e$ of the weight cone gives $e(x)$ height exactly $a$.
A further bijection takes $x$ outside the closure of all weights of finite height.
Every one of these bijections satisfies

$$
M_m(e y,e z)=M_m(y,z)\qquad\text{for all }y,z\text{ and all }m.
$$

The sequence $m$ can even depend on $e,y,z$.
Each bijection also preserves the following data.

* It fixes the [original weights and the closure of the prescribed set](PrimeWeights.lean) pointwise.
  It fixes the singular component of every weight.
* It preserves the weight metric and all marked norms under simultaneous substitution. The point labels stay fixed.
  Thus the preceding theorem applies to the whole closed marked cone.
* At every fixed finite prime, it fixes the reduction of each weight at each fixed positive depth.
  It preserves the pairing of every pair at that prime, also at any divergent scale.

The distinction between a pair and a fixed reference matters.
On a rational line, translation sends $(p:q)$ to $(p+tq:q)$.
It preserves the determinant of two columns and can change their maximum coordinates.
Here $t=k!a_k$ with $a_k$ a nonnegative integer.
Two changes of scale about [different complements](ShearRows.lean) give this translation.
The challenge is to control every flag in the cone.

The [local cost](ShearIndex.lean) is at most the part of a fixed index beyond depth $\lfloor\log_p k\rfloor$.
The index has a summable bound over the primes.
Thus the [total error](ShearUniform.lean) tends to zero, uniformly in the finite support and the local depths, for bounded flags.
[Truncation](ShearRegular.lean) and the [product decomposition](ShearJoint.lean) extend the result to all weights.
The conclusion concerns the data listed above. It does not include the height predicate or the full action of the coordinate permutations.

### With one endpoint fixed

Now also prescribe countably many sequences $m$ with $\log m_k\to\infty$ along $\mathcal U$.
[There exist two weights](DiffuseOrbit.lean) $x,d$ of height zero with the same range of possible heights for $e(x)$.
These bijections fix $d$ in addition to the prescribed weights and the original weights.
They still preserve the metric, marked norms, singular components, fixed prime pairings and reductions.

Here the guarantee on $M_m$ covers every prescribed sequence and every $m_k=p_k^{b_k}$ with $p_k$ rational prime and $\log m_k\ge c H_k$ for some $c>0$.
The inequality need only hold on a set in $\mathcal U$.
This last class permits prime powers chosen after the bijection.

### An exact test for the lost height

Set $\lambda_m=\lim_{\mathcal U} H_k/(H_k+\log m_k)$.
For **every** reference $d$ of height zero, [every weight](FreeReference.lean) $y$ of height at most $b$ satisfies

$$
(1-\lambda_m)\bigl(M_m(y,d)-\langle y,d\rangle\bigr)\le \lambda_m b
$$

for every positive integer sequence $m$.
If $\lambda_m=0$, then $M_m$ equals the inner product on the closure of the finite-height locus in both arguments.

The [finite pencil bound](https://github.com/lsernau/abc-lean/blob/main/src/New/Lift/FibreHeight/Main.lean#L45-L57) has one constant for all choices of local lattices.
[Change the scale](ScaledHeight.lean) before the limit and allow the set of primes to vary at every stage.
[The resulting inequality](VariablePencil.lean) applies to every finite system with the stated disc hypotheses.
[Two marks](VariableGain.lean) give a bound for cone addition.
Apply it to $t y$ and $d$, divide by $t$, and let $t$ decrease to zero.
This extends the [fixed support argument](https://github.com/lsernau/abc-lean/blob/main/src/New/Zeta/LocalGain.lean#L135-L174).

[On the family with $d$ fixed](DivisorRecovery.lean) the converse holds.
For each image of $x$ a single choice of $m$ suffices for all $b$.
For the image outside the closure, $\lambda_m=0$ and the excess is strictly positive.
This gives a continuous separation from all finite heights.
In particular the bijections that fix $d$ and change the height of $x$ cannot preserve all $M_m$.

### Where the loss occurs

Take distinct definable complements $C_0,D$ of a fixed summand $A_0$.
Multiply $A_0$ by $n$ and fix $D$. Call the image of $C_0$ under this map $Y_n$.
Write $i=\dim(C_0\cap D)$ and $r=\dim C_0-i>0$.
The [uniform estimate](SplitDivisors.lean) for positive integers $m,n$ is

$$
\beta_m(1_{Y_n},1_D)=i\log m+r\log\gcd(m,n)+O(1).
$$

The error depends only on the initial subspaces.
The [public example for rational lines](https://github.com/lsernau/abc-lean/blob/main/src/New/Model/Adelic/LocalPairing.lean) already describes the logarithmic gcd.
Here the estimate works on the full interval between the intersection and the sum of the complements.
[The height calculation](DivisorProfile.lean) gives $ra$ when $\log n_k/H_k\to a$.

The [binary construction](BinaryOpposites.lean) supplies the complements.
A [change of coordinates](CopyWeights.lean) places the prescribed weights in a separate copy.
Apply the change of scale to the regular component and fix the singular component.
For these bijections and $\log m_k\to\infty$, [preservation of $M_m$ on every pair](SymmetryCriterion.lean) is equivalent to

$$
\lim_{\mathcal U}\frac{\log\gcd(m_k,n_k)}{\log m_k}=0.
$$

The displayed estimate proves necessity on one pair.
The converse needs [bounds on arbitrary flags](CommonTotal.lean) and [passage to limits](MovingSymmetry.lean).
Products of [pairwise coprime integers](CoprimeBlocks.lean) let each prime contribute a vanishing share of the height.
[A choice among disjoint products](CoprimeChoices.lean) also makes the fraction tend to zero for every prescribed test.
The choice $m_k=n_k$ retains the full information.

The distinction is between a sum before a limit and the data at each fixed prime after the limit.
For background on heights and limits, see [globally valued fields, Example 11.11](https://arxiv.org/abs/2409.04570).
For the interpretation of gcd as an arithmetic height, see [Silverman](https://arxiv.org/abs/math/0407415).

## Two variable points on the same line

There is a rational projective line inside the interval $[C_0\cap D,C_0+D]$.
Its points are subspaces of the rank module. They serve as **weights**, distinct from the point labels of the marked systems.
Set $I=C_0\cap D$.
For primitive integers $(p,q)$ define

$$
Y(p:q)=\{i_0+p a+q d_0\mid i_0\in I,\ a\in A_0,\ d_0\in D,\ a+d_0\in C_0\}.
$$

The term $i_0$ retains the common intersection at infinity.
[Distinct slopes](PencilDimension.lean) have intersection $I$ and sum $C_0+D$.
For $r>0$ this distinguishes the slopes.

For primitive $(p,q),(u,s)$ and $m>0$, [one uniform bound](PencilFormula.lean) gives

$$
\beta_m(1_{Y(p:q)},1_{Y(u:s)})
=i\log m+r\log\gcd(m,|ps-qu|)+O(1).
$$

Both points and the divisor may vary. The error depends only on the initial three subspaces.
The proof uses [two integral rows](PencilRows.lean) with a common source.
At a divisor of the determinant, [a Bézout identity](PencilContact.lean) gives the lower bound.
For the upper bound, [the index of addition](LocalIntersection.lean) measures the loss of rank.
[Projection onto one coordinate](PencilSum.lean) reduces the variable cost to the index of the determinant on a space of rank $r$.
[The scalar estimate](ScalarSpace.lean) gives the exact coefficient of its logarithm.

For sequences of primitive representatives put $N_k=\max(|p_k|,|q_k|)$.
Let $y$ be the limit of $1_{Y(p_k:q_k)}$ and assume $r>0$.
The [exact height criterion](PencilHeight.lean) is

$$
\operatorname{HeightLE}(y,b)
\quad\Longleftrightarrow\quad
(1-\lambda_N)r\le \lambda_N b .
$$

If $\log N_k/k!\to a$ along $\mathcal U$, this gives height $ra$.
If $\lambda_N=0$, the point lies outside the closure of all finite-height weights.
The two reference points $(1:0)$ and $(0:1)$ suffice for the divisor tests throughout the line.
[The larger coordinate](PencilAnchors.lean) selects a reference point and the single sharp divisor $N$.
This is where the choice of reference enters the result.

## Contact at all finite places

Let $X$ be a filtration cone for a number field $F$. Write $H(y)\le c$ for `HeightLE y c`.
Write $H(y)=\infty$ if no finite $c$ works.
At a finite place $v$, let $\nu_v=\log N(v)/[F:\mathbb Q]$. For real $t\ge0$, the contact is

$$
C_v(y,d;t)=\nu_v\bigl(\beta_v(y,t d)-\langle y,t d\rangle\bigr).
$$

Here $\beta_v$ is the local pairing, and $d$ is a reference of height zero.
The [public divisor test](https://github.com/lsernau/abc-lean/blob/main/src/New/WittVanishing/DigitHeight/DivisorPairing.lean#L50-L81) uses depths from one principal divisor.
The [contact bound](Height.lean) allows independent depths at each finite set of places.

**Which tables can occur?** Use [one fixed reference](PlaceSamples.lean) for all tables.
A weight $y$ with $H(y)\le b$ gives the entries $f_v(n)=C_v(y,d;n)$ if and only if the table meets three conditions.

1. Each row starts at zero.
2. Its increments are nonnegative and nonincreasing.
3. For each finite set $S$ of places and each integer $n\ge0$, $\sum_{v\in S} f_v(n)\le b$.

Necessity holds for each reference of height zero.
The least possible height is $\sup_{S,n}\sum_{v\in S} f_v(n)$.

[One component](PlaceCell.lean) gives a multiple of $\min(t,a)$ at one place. Its value is zero at all other places.
[A small element of a prime power](IdealRepresentative.lean) suffices. The prime ideal can be nonprincipal.
[The decreases in the increments](PrimeMass.lean) specify the coefficients of these components.

[A finite join formula](ProductExact.lean) combines sharp divisor tests on separated subspaces.
The divisors can have common prime factors.

**How much can the height change?** [One family of bijections](ProfileOrbit.lean) works for all admissible tables.
The images of one point of least height attain all larger finite heights.
One further image lies outside the closure of the points of finite height.

The contact curve at each place stays fixed for all real depths.
The bijections preserve the joint divisor tests when the same map acts on the two arguments.
A [second fixed reference](HeightFibre.lean) detects the increase in height in the finite construction.

## Which point of height zero does a local pairing select?

Let $K$ be the closed cone of points of height zero. Let $P$ be nearest projection onto $K$.
Fix a finite place $v$ and a depth $t>0$. For each input $y$, minimize the local defect

$$
D_{v,t}(z,y)=\|z\|^2+\|y\|^2-2\beta_v(z,ty)/t,\qquad z\in K .
$$

[The minimum has a unique solution](ZeroRetraction.lean), denoted by $R_{v,t}y$.
It can differ from $Py$. The order of the arguments of $\beta_v$ matters.

**Construction.** The [product formula](https://github.com/lsernau/abc-lean/blob/main/src/New/Lift/Height/Lipschitz.lean#L476-L482) makes $z\mapsto\beta_v(z,ty)$ superadditive on $K$.
The [gradient theorem for metric cones](https://github.com/lsernau/abc-lean/blob/main/src/Lib/CatZero/Gradient.lean#L126-L139) applies on this subcone.
For $r=R_{v,t}y$ it gives $\beta_v(z,ty)/t\le\langle r,z\rangle$ on $K$, with equality at $r$.
Hence [the defect satisfies](RetractionDistance.lean)

$$
D_{v,t}(z,y)\ge \|y\|^2-\|r\|^2+d(z,r)^2 .
$$

Equality holds at $z=r$.
The minimum is zero exactly when some $x\in K$ has the same local action as $y$ at depth $t$.
This means $\beta_v(u,tx)=\beta_v(u,ty)$ for every $u\in X$.
In this case $r=x$.

Each map fixes $K$ and has Lipschitz constant at most one.
The latter fact follows from the [four-point inequality](https://github.com/lsernau/abc-lean/blob/main/src/New/Foundations/Filtration/BusemannPairing.lean).
Composition therefore gives $R_{v,s}R_{w,t}=R_{w,t}$ at all positive depths, even for different places.

**Change of depth.** For $0<s\le t$, concavity on rays gives

$$
d(R_{v,s}y,R_{v,t}y)^2\le\|R_{v,s}y\|^2-\|R_{v,t}y\|^2.
$$

The right side tends to zero as $s,t$ tend to infinity.
Thus [the limit exists](RetractionLimit.lean) for every input at each fixed place.
If $H(y)\le a$, a [test at the minimizer](RetractionCost.lean) gives

$$
\nu_v t\, d(R_{v,t}y,Py)^4\le 2\|y\|^2 a.
$$

Consequently $R_{v,t}y\to Py$ on the closure of the points of finite height.
The place may vary, provided that $\nu_v t\to\infty$.
This includes every centered input, even of infinite height.
[Outside that closure](RetractionExamples.lean), a local image can stay fixed at a point other than $Py$ for every positive depth.

The use of convex optimization on filtration spaces has a precedent in [Cornut, Section 4.3](https://webusers.imj-prg.fr/~christophe.cornut/papers/HNtens.pdf#page=27).
Here the objective uses one local pairing. Its domain imposes the global height condition.

## How much can several places recover?

Use one joint minimum to combine places. Take a nonempty finite set $S$ and depths $t_v>0$.
Put $w_v=\nu_v t_v$ and $W=\sum_{v\in S} w_v$.
For an input $f_v$ at each place, let $J(f)$ minimize

$$
\sum_{v\in S} w_v D_{v,t_v}(z,f_v)
\qquad (z\in K).
$$

[The minimizer exists](JointRetraction.lean) and is [unique](LocalBarycenter.lean).
For $f_v=y$ at all places, write $J(y)$.
If $H(y)\le a$, [the joint estimate](RetractionCost.lean) gives

$$
W d(J(y),Py)^4\le 2\|y\|^2 a.
$$

To prove it, use $J(y)$ as the same test at all places.
The gradient inequalities bound $W d(J(y),Py)^2$ by $\sum_v C_v(J(y),y;t_v)$.
The product formula bounds this sum by $\|J(y)\|\sqrt{2Wa}$.
The map $y\mapsto J(y)$ fixes zero and does not increase distances.

Thus $J(y)\to Py$ as $W\to\infty$ on the [closure of points of finite height](RetractionLimit.lean).
No individual weight needs to tend to infinity.

**Different representatives.** Suppose each $f_v$ has height zero.
Then $J(f)$ also minimizes $\sum_v w_v d(z,f_v)^2$ over all $z\in X$.
This is the ordinary weighted Fréchet mean.
For the classical variance and contraction bounds, see [Sturm, Proposition 4.4 and Theorem 6.3](https://www.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Karl-Theodor_Sturm/papers/paper41.pdf#page=15).

The [arithmetic estimate](LocalBarycenter.lean) uses the local defect in place of distance. It gives

$$
d(J(f),J(y))\le \frac{1}{W}\sum_{v\in S}w_v\sqrt{D_{v,t_v}(f_v,y)} .
$$

Hence the ordinary means tend to $Py$ if the right side tends to zero and $W\to\infty$.
Here $y$ must belong to the same closure. The estimate does not supply the representatives.

**How many representatives?** Fix $y$ in that closure. Put $\delta=d(y,Py)$.
Choose a list of $k$ points of height zero. Assign one of them to each place as $f_v$.
The list and the assignments can change with the sample.

Suppose $W\to\infty$ and $k/W\to0$.
For each $q\in\{1,2\}$, the [lower bound for the mean error](MeanError.lean) and the [bound for its square](TargetLimit.lean) give

$$
\liminf \frac{1}{W}\sum_{v\in S} w_v D_{v,t_v}(f_v,y)^{q/2}\ \ge\ \delta^q .
$$

One choice $f_v=Py$ attains the limit.
Any sequence of lists that matches or improves on this choice at each stage has the same limit in value.
In particular, for $y\notin K$ the error in the recovery criterion cannot tend to zero with sublinear lists.

[The finite estimate](TargetList.lean) groups the places by their chosen target.
If $H(y)\le a$, the mean squared error is at least

$$
\delta^2-2\|Py\|\sqrt{2ka/W}-2ka/W .
$$

[Continuity in the input](TargetStability.lean) extends the limit to the closure without a uniform norm bound on the list.
For the mean error, add $Py$ to the list. Use the better of the two candidates at each place.
The resulting squared error is at most $\delta$ times the original error there.

For exact agreement of local actions the reverse order of the arguments gives a simpler bound.
Each target can account for at most $2a$ in weighted squared distance from $y$.
Consequently $W\delta^2\le 2ka$.
This is a necessary condition. It gives no construction when $k$ is proportional to $W$.

## When can the mean error tend to zero?

Fix $y$ in the closure of the points of finite height, with $\delta=d(y,Py)>0$.
Allow a separate point of height zero at each place.
A sample has total weight $W$ and mean error

$$
E=\frac1W\sum_{v\in S} w_v\sqrt{D_{v,t_v}(f_v,y)} .
$$

**Depth restriction.** Fix $d>0$ and $0<b<\delta$.
[There is a constant](DepthMass.lean) $C=C(y,b,d)$ such that every sample satisfies

$$
b\sum_{\substack{v\in S\\ t_v\ge d}}w_v\le WE+C.
$$

Indeed, the estimate for a single representative gives a threshold $M$.
At any place with $w_v\ge M$, the local error exceeds $b$.
If $t_v\ge d$ and $w_v<M$, then $\nu_v<M/d$.
[Only finitely many places](https://github.com/lsernau/abc-lean/blob/main/src/Lib/NumberField/Prime/Large.lean#L132-L135) meet this last condition.
Each contributes less than $bM$ to the left side.

If $W\to\infty$ and $E\to0$, the fraction of weight at depths at least $d$ tends to zero for every $d>0$.
If all depths stay above $d$, then $\liminf E\ge\delta$.
The choice $f_v=Py$ attains this limit.

**A series test.** The least local error at positive depth $t$ is
$e_v(t)=\sqrt{\|y\|^2-\|R_{v,t}y\|^2}$.
For $0<b<\delta$, put

$$
G_v(b)=\sup_{t>0}\nu_v t\,(b-e_v(t))_+ .
$$

The single-place threshold bounds each term by $bM$.
[Samples with $W\to\infty$ and $E\to0$ exist](ErrorSeries.lean) if and only if
$\sum_v G_v(b)=\infty$ for every $0<b<\delta$.

* If the series converges for one $b$, then $W(b-E)\le\sum_v G_v(b)$ for every sample.
* If the series diverges, finite sums of the gains can exceed any prescribed bound.
  Choose the depths separately and use $f_v=R_{v,t_v}y$.
  A total gain above $bB$ gives $W>B$ and $E<b$.
  Let $B$ tend to infinity and $b$ tend to zero.

The Lean proof allows depth zero, which contributes zero gain and zero weight.
Such places can be omitted.
The test concerns the error hypothesis of the recovery theorem.
The means can converge to $Py$ without this hypothesis. For example, take $f_v=Py$ everywhere.
The remaining question is whether the series diverges at every such $b$ for any fixed centered $y$ outside $K$.

## What happens on the centered cone?

The [centered cone](https://github.com/lsernau/abc-lean/blob/main/src/New/ModP/CenteredPoint/SelfSimilar.lean#L71-L103) contains the digit points.
[The bijections above fix it pointwise](CenteredRigidity.lean).
Their particular reference gives [zero contact](CenteredReference.lean) there.
The next result uses an ordinary residue as the reference.

**One fixed sum.** Let $v$ lie above $p$. Choose a uniform residue $R$ modulo $p$.
Let $x=\mathcal I(R)$ be its information point.

Write $y\dotplus x$ for twice the geodesic midpoint.
[The residue criterion](ResidueCriterion.lean) gives a centered $u$ of height zero and arbitrarily small norm, orthogonal to $x$.
Choose $u$ before the function $b$.

For each nonnegative function $b$ of real depth, $b(t)=o(t)$ if and only if there is a centered $w$ with

$$
\begin{aligned}
H(w)&=\infty, & \|w\|&=\|u\|, & \langle x,w\rangle&=0,\\
w\dotplus s x&=u\dotplus s x &&\text{for all }s\ge1,\\
C_v(w,x;t)&>b(t) &&\text{for all sufficiently large }t.
\end{aligned}
$$

The contact tends to infinity and its quotient by $t$ tends to zero.
For $u$ the contact is identically zero.
The common sum $u\dotplus x$ has height zero.
The height of the other summand can be zero or infinite.

For example, one $w$ works for $b(t)=\sqrt t$ at all sufficiently large depths.
The point $w$ can depend on $b$.

**One initial segment.** Let $0\le \rho<1$.
[Two geodesics of equal length](InitialSegment.lean) from $x$ agree for the first fraction $\rho$ of their length.
The endpoints have equal norm.
One geodesic has height zero throughout. The other endpoint has infinite height.

The first segment can be chosen before $b$.
The second endpoint can then exceed $b$ at all sufficiently large depths.
The proof scales the endpoints by $1-\rho$.
For $0\le t\le \rho$, the coefficient $t(1-\rho)$ of the endpoint is at most the coefficient $1-t$ of $x$.
The common sum therefore gives equality of the two points at fraction $t$.

**The finite calculation.** Choose a uniform high digit $T$ independent of $R$.
Use the least representatives to form $R+pT$.
For $a>0$ let $y_a$ be its first digit point on $(a,pa]$.
[This window has full norm](DigitResidue.lean) and satisfies

$$
y_a\dotplus x=\mathcal I(T)\dotplus x,\qquad
\langle x,y_a\rangle=0,\qquad
C_v(y_a,x;t)=\nu_v\,t\log p\quad(0\le t\le a).
$$

This is the [sharp upper bound](ResidueCriterion.lean) for weights orthogonal to $x$ with squared norm at most $\log p$.
The public proofs supply [periodicity](https://github.com/lsernau/abc-lean/blob/main/src/New/Zeta/FixedPrime/PairingPeriodic.lean#L222-L229), [acuteness for finite support](https://github.com/lsernau/abc-lean/blob/main/src/New/Lift/FullNorm/Rules.lean#L247-L265) and the [decomposition into high and low digits](https://github.com/lsernau/abc-lean/blob/main/src/New/Zeta/HeightUpperBound/MainTerm.lean#L197-L225).

**Two projections.** Put $m=\mathcal I(T,R)/2$. [The same window](RetractionExamples.lean) gives

$$
R_{v,t}y_a=x\quad(0<t\le a),\qquad Py_a=m,\qquad
d(x,m)^2=\tfrac12\log p.
$$

The local image tends to $m$ as $t\to\infty$.
The variables $R,T$ and the norm $\sqrt{\log p}$ stay fixed as $a$ increases.
Thus convergence fails to be uniform even on this sphere of centered points.
For any bound $H(y_a)\le c$, an opposite of $m$ gives the stronger estimate $\nu_v t\, d(R_{v,t}y_a,m)^2\le 2c$.

**Removal of a summand.** Write $Q_G$ for conditional projection given a variable $G$.
The [public removal theorem](https://github.com/lsernau/abc-lean/blob/main/src/New/Lift/Height/DigitPoints.lean#L37-L71) assumes independence.
Consider its case with no additive noise and no local term.
Let $H_\Lambda$ denote the [Lipschitz envelope](https://github.com/lsernau/abc-lean/blob/main/src/New/Lift/Height/Lipschitz.lean#L94-L102) of the height bounds.
Independence gives $H_\Lambda(y)\le H_\Lambda(y\dotplus x)$ for centered summands on independent variables.

[The direction of the projection matters](DigitEnvelope.lean).
Here $Q_R y_a=0$ and $Q_R(y_a\dotplus x)=x$.
Nevertheless $H_\Lambda(y_a\dotplus x)=0$ for every $\Lambda$, whereas

$$
H_\Lambda(y_a)=\Lambda\sqrt{\frac{\log p}{2}}
\qquad(0\le\Lambda\le\nu_v a\sqrt{2\log p}).
$$

[The lower bound](PeriodEnvelope.lean) uses the difference of the inner products with $y_a$ and $x$.
The point $m$ gives the matching upper bound.
This example excludes a replacement of independence by orthogonality, even with $Q_R y_a=0$.

Conversely, suppose $G$ determines $y$ and $\langle y,x\rangle\ge0$.
[Conditional projection recovers $y$](RetractionSymmetry.lean) from $y\dotplus x$ if and only if $Q_G x=0$.
The [projection formula](https://github.com/lsernau/abc-lean/blob/main/src/New/Model/Gaussian/Model/ConditionalProjection.lean#L186-L190) gives sufficiency.
For $\rho=\|Q_G x\|$, [the loss satisfies](ConditionalCost.lean)

$$
H_\Lambda(y)-H_\Lambda(y\dotplus x)\le
\Lambda\bigl(\rho+\sqrt{2\|y\|\rho}\bigr).
$$

For the window, every variable that determines $y_a$ also determines $x$.
Indeed, the [local map commutes with permutations](RetractionSymmetry.lean), and its output is $x$ at every depth up to $a$.

**The limit.** Choose a [sequence of independent high digits](HighDigits.lean).
Use a fresh high digit for each term of a sum with geometrically decreasing coefficients.
[The splitting identity](OrthogonalDigit.lean) keeps each partial sum orthogonal to $x$.
After addition of $x$, each partial sum agrees with the sum from the [high digits alone](HighSequence.lean) plus $x$.

[Acuteness](DigitSeries.lean) preserves all previous lower bounds.
Choose each window long enough to reach the depth where the next coefficient suffices.
[Passage to the limit](DigitLimit.lean) gives [one weight for the whole tail](FixedResidueGrowth.lean).
The proof of infinite height uses this limit.
The finite calculation determines the envelope only on the stated interval of slopes.

The question of slow convergence has classical precedents.
[Deutsch and Hundal, Theorem 3.3](https://www.sciencedirect.com/science/article/pii/S0021904510000936/pdf#page=8) treat bounded linear operators on Banach spaces.
Here the residue and the common sum remain fixed in a cone where addition can fail to cancel.

**Other quantifiers.** [Finite-height points are dense](CenteredGrowth.lean).
For a fixed centered point and place, [one depth bound](UniformResidues.lean) works for all uniform residues at each tolerance.
[A bound at one height slope](ContactEnvelope.lean) also controls a finite sum of contacts.

Choose a sublinear threshold for each finite place.
A [dense countable intersection of open sets](FixedPairGrowth.lean) consists of pairs that exceed these thresholds at arbitrarily large depths at each place.
The second point is centered and has height zero. It stays fixed across places and depths.
This is a statement about the topology of the product. It gives no probability estimate.

## Which smaller tests suffice?

* [A single point per stage](MovingTests.lean) can recover all distances on any prescribed separable family in $C$.
  [The sampling criterion](SamplingThreshold.lean) concerns one list of allowed points per stage that must work for every pair.
  Its sets must be infinite on a set in $\mathcal U$.
* [Cutoff of the weights](BoundedPart.lean) gives a regular part and an orthogonal [singular part](SingularPart.lean).
  [Marked filtrations](FlagProduct.lean) split, and [degree budgets](DegreeProduct.lean) add.
  The [finite height tests at divergent scales](HeightProjection.lean) detect the regular part.
  [Singular constants](SingularTests.lean) can still have positive norm and degree zero.
* Let $C_h$ be the closure of scaled marked filtrations with finite-height weights.
  [Membership in $C_h$](HeightCriterion.lean) holds exactly when infinitely many fibres lie in the closure of the finite-height weights.
  Then every fibre lies there.
  On $C_h$, [one finite prime](PrimeDistance.lean) suffices for distances with suitable changes of scale and point.
  [Degree bounds](PrimeDegree.lean) also follow with the marked operation available.
  [Outside $C_h$](PrimeBoundary.lean) a fixed prime can miss a difference even at degree zero.

## Reconstruction from local tests

### An intrinsic criterion

For $\Omega$ of finite degree, [membership in the cone](LocalCriterion.lean) is equivalent to a first order condition.
For each $\varepsilon>0$ there is a $\delta>0$ such that, off a finite set of points,

$$
0\le \langle\Omega_s,z\rangle-L_s(z,\Omega)\le\varepsilon\|z\|
\qquad(\|z\|\le\delta).
$$

The radius and the finite set must work for **every** direction.
[One full contact](ContactDifferential.lean) at scale $r>0$ bounds the error by $\|z\|^2/(2r)$ at that point.
Each finite HN filtration has [such a scale](AdelicContact.lean) away from its marks.
Approximation gives the uniform first order estimate.
[The converse with a degree bound](DegreeDual.lean) needs no prior assumption of finite degree.

### How many points suffice?

[Distances of fibres](SparseReconstruction.lean) for two members of $C$ tend to their global distance outside finite sets.
For two finite HN filtrations the [distance deficits](AdelicFibres.lean) are even summable.
Consequently, fibres on any infinite set determine a member of $C$.
For members of finite degree the [local degree functions alone](TestBoundary.lean) also suffice.
The two kinds of observation need not be supplied together.

The threshold is sharp even at any prescribed degree $D>0$ and squared norm $\log 2$.
On a nonempty finite set $S$, [an entire family](FibreAgreement.lean) has the same fibres and the same local degrees for **all** weights.
Two different members have squared distance $2\log 2$ globally and at each point outside $S$.
[All finite parabolic degrees on the sample](FibreDetermination.lean) agree as well.

To construct the family, move one sample point to infinity.
For the remaining points take $B(X)=\prod_s(X-s)$.
The [map](PrescribedPoles.lean) $\phi(X)=X+1/B(X)$ has exactly the prescribed simple poles.
Compose $\phi+b$, for $b\in F$, with [one pencil](PencilTest.lean) of degree $D/|S|$.
Translations fix infinity. The exact pullback formula below preserves all local degrees at the poles.

### Recovery by local optimization

For any $\Omega$ of finite degree, let $P$ be its nearest point in $C$.
Sample $n$ distinct points $s_i$ at scale $t>0$, with mass $M=nt$.
At each point choose a weight $x_i$ within $t^2$ of the supremum of

$$
x\longmapsto 2L_{s_i}(t x,\Omega)-t\|x\|^2.
$$

[Such choices exist](LocalScore.lean).
Let $H=M^{-1}U(s,t x)$.
If $t\to0$ and $M\to\infty$, then [every such mean](ProjectionRecovery.lean) converges to $P$.
No access to $\Omega_s$ is necessary. The samples need not be nested.
The proof gives the finite estimate

$$
\begin{aligned}
&\sum_i\bigl(2L_{s_i}(t x_i,\Omega)-t\|x_i\|^2\bigr)
  +2\deg H+t\sum_i d(x_i,H_{s_i})^2+M d(P,H)^2\\
&\hspace{20mm}\le 2\deg\Omega+M\|P\|^2.
\end{aligned}
$$

The [degree of the mean](MeanDegree.lean) is essential for the next result.
The [least slope](ProjectionBound.lean) in a bound $\sum_i L_{s_i}(z_i,\Omega)\le B+c\sum_i\|z_i\|$ is $\|P\|$.
Here $c\ge0$ and a single $B$ must work on all finite samples from any chosen infinite set.

[The squared norm](ProjectionValue.lean) is the supremum of the eligible levels $b$.
A level $b$ qualifies if some fixed $t>0$ gives a score of at least $tb$ at infinitely many points.

### What is the degree?

Projection [cannot increase the degree](DegreeDual.lean).
On $C$, fix any infinite set of allowed points.
Then $\Omega$ has degree at most $D$ **if and only if**

$$
\sum_i L_{s_i}(z_i,\Omega)\le D+\|\Omega\|\,\|U(s,z)\|
$$

for every finite sample and every choice of weights.
[One common scale](FibreDegree.lean) with $z_i=t\Omega_{s_i}$ suffices, provided the test covers all positive scales.
Thus the norm of the marked filtration gives the exact additive constant.
The sum of the norms of the separate weights would lose this information.

There is also a **fibre-only formula**. Put $x_i=\Omega_{s_i}$ in the definition of $H$ above.
Set

$$
E=\frac M2\bigl(\|\Omega\|^2-\|H\|^2\bigr).
$$

Every nonempty sample satisfies [the lower bound](NormLoss.lean) $\deg H\le E$.
For $\Omega\in C$, [the following condition](FibreDegree.lean) is equivalent to $\Omega$ having degree at most $D$.
For every mass $M>0$, tolerance $\varepsilon>0$ and scale cap $\delta>0$, some sample has
$nt=M$, $0<t\le\delta$ and $E\le D+\varepsilon$.
The forward proof chooses points with uniform first order contact.
For the converse, let the mass grow and the cap tend to zero.
Reconstruction and closedness of the degree bound give the result.

### Pullback

Let $\phi$ be a rational map with exact multiplicity $m$ at $s$ over $\phi(s)$.
The [public inequality](https://github.com/lsernau/abc-lean/blob/main/src/New/ModP/ParabolicBundle/LocalParabolicDegree.lean#L103-L122) accepts a lower bound on the multiplicity.
At the exact order, [equality holds](LocalPullback.lean) for every weight and every limit bundle filtration.

$$
L_s(mz,\phi^*\Omega)=mL_{\phi(s)}(z,\Omega).
$$

For the reverse inequality use $m$ copies of the sections.
In copy $i$, multiply by the local parameter to power $i$, for $0\le i<m$.
[Jet $j$ first occurs at order $mj+i$](RamificationJets.lean) with a nonzero coefficient.
[Induction on this order](RamificationSteps.lean) recovers every input condition.
Hence the [codimension at the target](RamificationCost.lean) is at least $m$ times the original codimension.
The limit of these codimensions gives the missing inequality.

If $\phi$ has finite rational fibres, [pullback embeds $C$ isometrically](BundlePullback.lean).
For finite-degree inputs [projection commutes with pullback](ProjectionPullback.lean).
Moreover [membership in $C$ is equivalent before and after pullback](PullbackReflection.lean).
These statements allow maps that omit infinitely many rational points.

### The counterexample outside the cone

[Two distinct filtrations](TestBoundary.lean) of genuine degree zero have the same constant fibre at every fixed rational point.
They agree on every local and finite parabolic degree.
Their distances to every member of $C$ agree.
Both lie outside $C$.

At stage $k$, a [rational map](ExhaustingPoles.lean) sends the first $k$ points of an enumeration to infinity.
It still separates a moving pair of adjacent points.
[Translation by one](InvisibleTranslation.lean) changes the limit there.
The degrees of the maps grow at most linearly, whereas the normalization uses $k!$.
This gives a real degree bound of zero.

[Their common projection](ZeroDegree.lean) is constant with strictly smaller norm than the shared fibre.
Inside $C$, every filtration of degree zero is constant.

### What this says about the public proofs

[The zeta argument](https://github.com/lsernau/abc-lean/blob/main/src/New/Zeta/CastelnuovoSeveri.lean#L111),
[the short basis theorem](https://github.com/lsernau/abc-lean/blob/main/src/New/Vojta/ShortBasis/Main.lean#L150)
and [the slope-one inequality](https://github.com/lsernau/abc-lean/blob/main/src/New/Vojta/Abc/SlopeOne.lean#L174)
all depend on [interpolation](https://github.com/lsernau/abc-lean/blob/main/src/New/Lift/FullNorm/Interpolation.lean#L117-L153)
and [full norm estimates](https://github.com/lsernau/abc-lean/blob/main/src/New/Lift/FullNorm/Rules.lean#L178-L207).
This is a statement about transitive dependencies in the public Lean proofs.
The [public finite-field reconstruction](https://github.com/lsernau/abc-lean/blob/main/src/New/ModP/ParabolicBundle/HNFiltration/FullContact.lean#L138-L205) treats finite systems away from their marks.

[The marked evaluation theorem](MarkedEvaluation.lean) extends [the unmarked reduction statement](https://github.com/lsernau/abc-lean/blob/main/src/New/Lift/FiltrationCone/GenericReduction.lean#L220-L247).
One reduced diagram works for every subset of a fixed finite configuration, every weight and every target, including an original mark.
The [isometric map](BundleEmbedding.lean) carries entire bundle filtrations into the ultralimit of reduced bundle cones.
The statement uses the prescribed ultrafilter on stages. It gives no such assertion at one fixed prime.
For two independent systems of centered weights, [addition holds](IndependentBundles.lean) globally and at every marked fibre.

These results assume the public filtration cone of a number field.
The construction of its arithmetic inputs remains a separate problem.
There is no construction here of a base space for absolute shtukas.
[Scholze's explanation](https://mathoverflow.net/a/519575) distinguishes that space from the objects it might support.
For earlier metric geometry of HN filtrations, see [Cornut](https://www.numdam.org/item/CML_2018__10_2_3_0/).

### Sparse Taylor data

[Moving families of tests](JointLimit.lean) can have different supports at each stage.
They must eventually avoid each fixed point and satisfy the stated energy estimate.
Under these hypotheses the finite numerical inequalities characterize the unique solution in the ball.

For polynomial Taylor data each interlaced profile $a_i$ may have its own sequence of distinct integral points.
The [rate condition](TaylorRates.lean) asks for a parabolic degree of at least $(n+1)t_i b_i-d_i$ on blocks from $n$ to $2n$.
The constants $d_i$ are fixed. The arbitrarily large eligible $n$ may depend on $i$.

The scale $t_i>0$ must satisfy the small gap condition.
Each profile needs full norm on its own samples.
Their sum also needs full norm along a common reference sequence.

Let $G_{ij}$ be the inner product of the two digit profiles.
When $b_i\le0$ on zero profiles, the [minimum squared norm](TaylorDual.lean) over all finite-degree solutions is

$$
\max_{w\ge0}\bigl(2w^\top b-w^\top G w\bigr).
$$

The quadratic duality is standard. The content here is the reduction from sparse arithmetic data to this matrix.
The optimal weighted profile gives the unique minimizer.
For the [orthogonal example](SparsePencil.lean), omission of $k$ coordinates changes the minimizer by squared distance $k\log 2$.
[Summable errors](TaylorPairing.lean) also connect the block tests with [pointwise tests](PointRates.lean) for the supported profiles.

## Four marked points

Two lifts of $X^5$ agree modulo 25 and differ modulo 125.
[One](FiveLine.lean) retains four high contact orders at every precision.
[The other](FiveTest.lean) lifts the action to the double cover and commutes with a fixed rational map.
[At five and thirteen](GaussianModelPair.lean) both cover maps come from a commuting pair over the Gaussian integers.

Write $p=2s+1$ for an odd prime. Fix $0,1,\infty,u$ on the line, with $u\in\mathbb F_p$ distinct from zero and one.
Set $L_u(X)=X(X-1)(X-u)$ and

$$
h(u)=[X^{p-1}]\,L_u(X)^s.
$$

This is the Hasse coefficient of the Legendre curve.
[Silverman, Theorem V.4.1](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf#page=165) identifies its zeros with supersingular fibres.
The Lean proofs below use the coefficient directly.

Lift $X\mapsto X^p$ and the fourth point. Require order at least $s+1$ at each of the four fixed sections.
For a finite section $a$, this means $(X-a)^{s+1}\mid N-aD$ for the numerator $N$ and denominator $D$.
At infinity the denominator has degree at most $s$ after normalization to degree $p$.

| Base | Result | Lean proof |
|---|---|---|
| $\mathbb F_p[\varepsilon]/(\varepsilon^2)$ | A displacement $u+\varepsilon v$ is possible exactly when $v h(u)=0$. | [DualFixed](DualFixed.lean) |
| $\mathbb Z/p^2$ | A lift exists exactly when $h(u)\ne0$. In that case the fourth section and the affine polynomial are unique. | [PrimeSquare](PrimeSquare.lean) |
| $\mathbb Z/p^3$ | A compatible lift on the affine double cover precludes even order two at zero under the degree bound modulo $p^2$. | [PrimeCube](PrimeCube.lean) |

The affine polynomial in the second row is $G=X^p+pQ$ with $\deg G\le 3s+1$ and $\bar G=X^p$.
Write $\bar Q=A+X^pB$ with $\deg A<p$ and $\deg B\le s$.
For any lifts of the coefficients, the ratio $(X^p+pA)/(1-pB)$ gives $G$ modulo $p^2$.
See [NormalizedPair](NormalizedPair.lean), [NilContact](NilContact.lean) and [MixedContact](MixedContact.lean).

**Why the two tests differ.** Over the dual numbers the contact equations concern the correction $H=A+X^p B$.
The first $s$ orders at $u$ determine $H$ once the other three sections are fixed.
[The last coefficient](TangentTest.lean) gives $v h(u)=0$.
Modulo $p^2$, divide the derivative of $G$ by $p$ before reduction.
[The contacts](DividedShape.lean) force

$$
X^{p-1}+\bar Q'(X)=cL_u(X)^s,\qquad c h(u)=1.
$$

This differential equation also occurs in [Buium, equation (4.6)](https://arxiv.org/pdf/1805.09636#page=15).
His construction permits corrections through degree $2p$ to adjust the three finite roots.
Here the order at infinity excludes the $X^{2p}$ term. The fourth section must vary instead.

**What fails at the next order.** For a lift $z$ of $u$, take the affine curve $y^2=L_z(X)$.
Require $(X,y)\mapsto (G(X),yT(X))$, with $\bar T=L_u^s$.
The condition on the two coordinates is $L_z(G)=L_z T^2$.
[Modulo the square](DoubleCover.lean), this condition is equivalent to the three finite contacts under the stated residue hypotheses.
[The exact order at zero](ExactOrder.lean) forces $T(0)\ne0$ modulo $p^2$.
Order at least two at zero forces $T(0)^2=0$.
[Modulo the cube](Ordinate.lean), that would give $T(0)=0$ modulo $p^2$.

At $p=5$ and $z=-1$, the map is

$$
\frac{X^5-5X^3}{1-5X^2}.
$$

[FiveLine](FiveLine.lean) checks the contacts at every finite level, and the change from 25 to 125.
There is a unique normalized lift of the double cover at five if the action on the line can change.
The following calculation explains why that change is necessary.

### The ordinary double cover

Allow the two coordinates to vary together. Write the action as $(N/D,yT/D^2)$ and put $N=X^p+A$.
The [normalization](CoverLift.lean) requires $\deg A,\deg D<p$, $\deg T\le 2p-2$ and
$(\bar A,\bar D,\bar T,\bar z)=(0,1,L_u^s,u)$.
The equation is

$$
DN(N-D)(N-zD)=L_z T^2.
$$

There is exactly one solution if $h(u)\ne0$ and none otherwise.
This holds [modulo every $p^m$ for $m\ge2$](CoverClassification.lean) and [over the $p$-adic integers](PadicCover.lean).
Necessity follows by reduction modulo $p^2$.
For sufficiency, the [$4p$ coefficient equations](CoverJacobian.lean) have an invertible derivative at ordinary Frobenius.
Each [successive correction](CoverStep.lean) is therefore unique.
For the general theory of canonical lifts, see [Borger and Gurney](https://arxiv.org/pdf/1608.05912#page=1).

The [Wronskian identity](CoverDifferential.lean) and the [first digit of its multiplier](CoverScalar.lean) give

$$
N'D-ND'=cT,\qquad c\equiv p\,h(u)^{-1}\pmod{p^2}.
$$

Use any lift of the inverse in this congruence.
At each finite branch point the slope of $N/D$ equals $c^2$.
At infinity the reciprocal coordinate gives the same slope, the coefficient of $X^{p-1}$ in $D$.
Thus [all four contacts](FourSlopes.lean) have order exactly one from $p^3$ onwards.

### A single test for the differential

Work over a domain of characteristic zero. Let $z$ be a unit.
For a formal series $F$ that fixes zero, put $a=F'(0)$.
[Commutation with one map](LegendreTest.lean) is equivalent to the following differential equation.

$$
F\circ G_z=G_z\circ F
\quad\Longleftrightarrow\quad
L_z(X)(F')^2=aL_z(F),
\qquad G_z(X)=\frac{4zL_z(X)}{(X^2-z)^2}.
$$

The equation forces $F=0$ when $a=0$.
For $a\ne0$ it determines $F$ uniquely.
The [first difference argument](BranchDifference.lean) also applies to the tensor $(dX)^{k+1}/(X^k U(X))$.
Suppose two maps $Xf,Xg$ multiply this tensor by their common slope $a$, and $f-g=X^n H$.
Over any commutative ring the polynomial form of this identity implies

$$
U(0)a^k\big((k+1)n+1\big)H(0)=0.
$$

For $U(0)\ne0$, [the chain rule and uniqueness](BranchCommutation.lean) imply commutation for any two nonzero slopes in characteristic zero.
In a field of characteristic $p=2s+1$, the quadratic case guarantees agreement of the two compositions through degree $s$.
[An example](BranchSharp.lean) attains the bound with $U=1$, $X(1+X^s)^2$ and $bX$ for a generator $b$ of $\mathbb F_p^\times$.
This example uses a different differential from the Legendre one.

For $u=-1$ and $p\equiv1\pmod4$, [the fourth section](HarmonicParameter.lean) stays at $-1$.
The [same test](CommonTest.lean) therefore works at every such prime.
At five write $H=(X^5-5X^3)/(1-5X^2)$ and $G=G_{-1}=4X(1-X^2)/(1+X^2)^2$.
[FiveTest](FiveTest.lean) gives $F\equiv H\bmod 25$ for the normalized cover series $F$.
Yet $[X^3](H\circ G-G\circ H)=-300$, which is nonzero modulo 125.

### Unequal orders at the harmonic point

The [four-point interpolation problem](https://github.com/lsernau/abc-lean/blob/main/src/Lib/Polynomial/ProjectiveLine/FourNodes.lean) also allows unequal orders.
Take $s<k$, with $s$ even and $k$ odd, and prescribe orders $k,k,s+1,s+1$ at $0,\infty,1,z$.
When $p=k+s$ is prime and $z=pi-1$ for an integer $i$, the criterion at every finite level is

$$
\text{a solution with nonzero reduction exists modulo }p^{n+1}
\quad\Longleftrightarrow\quad p^n\mid i.
$$

[PrimeKernel](PrimeKernel.lean) identifies the nonzero residue solution up to scale with Frobenius.
[PrimeOrders](PrimeOrders.lean) allows the coefficients to vary at each level.
For residue characteristic zero, [FiniteLifts](FiniteLifts.lean) gives the corresponding criterion at powers of a maximal ideal.
These tests concern the coefficient equations, including over rings with nilpotents.

[MovingMark](MovingMark.lean) applies the characteristic-zero result to integer germs.
For every prescribed countable family, some moving fourth point satisfies the coefficient tests at all its points and all orders.
Another point detects the failure modulo the square of its ideal.
No rational map over the field of germs has the four required orders for this moving point.
The fixed harmonic point still admits the [public construction](OddPullback.lean).

### Comparison across primes

The [public argument](https://github.com/lsernau/abc-lean/blob/main/src/New/Zeta/HeightUpperBound/Tree/OddPullback.lean#L54-L70) uses one map at a time.
Pairwise commutation would impose an extra condition, as in [Borger's account of Frobenius lifts](https://arxiv.org/pdf/0906.3146#page=2).

**High contacts.** Fix the marks $0,\infty,1,-1$ over a field of characteristic zero.
Take two maps as above with parameters $(s,k)$ and $(t,\ell)$, with $k\ge2$, $t>0$ and $k+s<\ell+t=q$ prime.
Only the larger degree must be prime.
The two compositions [differ outside a finite set](HarmonicCommutation.lean).
If the leading terms at zero are $aX^k$ and $bX^\ell$, the compositions start with coefficients $ab^k$ and $ba^\ell$.
[The contact equations](HarmonicCoefficient.lean) force $a$ to be a $q$-adic unit and $b$ to have valuation one.
The resulting [discrepancy](HarmonicDiscrepancy.lean) already appears modulo $q^2$.

For degrees five and seven, [the two pullbacks](PullbackOrder.lean) of a full one-digit pencil have equal norms.
Their fibres agree at the four marks and at both square roots of $-1$ when present.
At all but finitely many rational points over the number field, the squared distance of the fibres is $2\log r$.
Here $r$ is the residue characteristic of the chosen pencil.
[ProjectiveDistances](ProjectiveDistances.lean) proves the distance formula for the pencil itself.

**The double cover.** For the same marks, take $\beta_5=-1+2i$ and $\beta_{13}=3+2i$.
Set

$$
U_5(t)=t+\beta_5,\qquad
U_{13}(t)=t^3+(5\beta_{13}-26)t^2+(13-2\beta_{13})t+\beta_{13}.
$$

Write $V_p(t)=t^{(p-1)/4}U_p(1/t)$.
Then $F_p=X(U_p(X^2)/V_p(X^2))^2$ gives two [commuting series](GaussianCommutation.lean) over $\mathbb Z[i]$.
The specializations $i\mapsto3\bmod5$ and $i\mapsto5\bmod13$ give $X^5$ and $X^{13}$ respectively.
At the corresponding places, [the full series](GaussianModelPair.lean) realize the unique normalized lifts over $\mathbb Z_5$ and $\mathbb Z_{13}$.
Their linear coefficients are $\beta_5^2=-3-4i$ and $\beta_{13}^2=5+12i$.
Neither can equal a rational number in the corresponding local field.

The form of these maps is classical.
Square the lemniscatic function in [Cox and Hyde, Theorem 2.1](https://arxiv.org/pdf/1208.2653#page=3).
Both parameters satisfy $\beta_p\equiv1\bmod 2(1+i)$, so the unit factor is one.
The Lean proof checks the [polynomial identities](GaussianPairs.lean) directly and uses the differential to prove commutation.
These two examples do not give a family over all primes.

## Filtrations and changes of coordinate

[JointTests](JointTests.lean) gives a numerical existence and uniqueness criterion under the stated sharpness assumptions.
[PolynomialCurve](PolynomialCurve.lean) applies it to tuples of binary forms with supported, interlaced Taylor weights and a joint norm hypothesis.
It determines the degree, the norm, all fibres at integral points and infinity, and the specified local bounds.
[ProjectiveTaylor](ProjectiveTaylor.lean) gives the change of variables for an integral matrix with nonzero determinant.

Fix a finite prime of a number field and a limit bundle filtration $\Omega$ of finite degree.
For $b\ne0$, pull back by $T\mapsto a+bT$, reduce, and take the degree.
This quantity depends only on the closed disc $D(a,|b|)$.
Write it as $d_\Omega(D)$.

* [DiscDegrees](DiscDegrees.lean) proves $\sum_D d_\Omega(D)\le\deg\Omega$ over distinct discs, including nested ones.
  The result allows moving discs, with equality of discs taken along the ultrafilter.
* [ReducedFrame](ReducedFrame.lean) treats inputs that retain their degree in the original chart.
  A matrix $M$ retains the degree when $|\det M|=\max_{ij}|M_{ij}|^2$.
  Otherwise the reduced degree is zero.
* [ProjectiveEscape](ProjectiveEscape.lean) constructs a positive-degree limit with zero reduced degree in every fixed projective frame at every finite prime.
  A moving dilation recovers the full degree at the chosen prime.
  The example uses varying representatives. It makes no such assertion for a fixed tuple of binary forms.

For the preceding examples the choice of measurement matters.
[SameDistances](SameDistances.lean) exhibits two pencils with the same fibre distances but different reduced degrees.
[MarkedSeparation](MarkedSeparation.lean) uses the [public jet-curve conditions](https://github.com/lsernau/abc-lean/blob/main/src/New/Lift/FullNorm/Curve.lean).
A single flag identifies the point $t_i=pi-1$ uniquely among the integral centres of each translated pencil.
At the chosen prime the pencils have the same reduced filtration in the initial coordinate.
Their reduced **degrees** coincide in every common fixed or moving projective frame.
Yet $t_i-t_i^p\equiv pi\pmod{p^2}$.
The conclusion in arbitrary frames concerns degrees alone.

For comparison, [Kiwi, Lemma 3.6](https://arxiv.org/pdf/1211.3397#page=12) describes equivalent moving frames in rational dynamics.
The filtration results use dimensions of spaces of sections and the public theory of limit bundle filtrations.
The double-cover results above are independent of the adelic model.

## Integer germs and relative differentials

[FourMarks](FourMarks.lean) gives a counterexample to a countable test for variation.
[PrimorialJets](PrimorialJets.lean) proves that the full family of tests separates integer germs.
[Variation](Variation.lean) adds a height bound from the public short basis theorem.

## The ring and its points

Fix an ultrafilter $U$ and a scale $L_i$ that tends to infinity along $U$.
Two sequences define the same germ if they agree on a set in $U$.
Let $F$ consist of rational germs of logarithmic height $O(L_i)$.
Let $E$ consist of those of height $o(L_i)$.
Write $A$ for the integer germs in $F$ and $B=A\cap E$.
For nonzero $a\in A$, put

$$
\lambda(a)=\lim_U \frac{\log |a_i|}{L_i}.
$$

For squarefree $r\in A$, let $X_r$ consist of the maximal ideals $M$ of $A$ with $r\in M$ and $M\cap B=0$.
At such a point, $dr$ has nonzero image in $(A/M)\otimes_A\Omega_{A/B}$.
Conversely, any ideal through $r$ with this nonzero image meets $B$ only at zero.
The points depend on the scale and the ultrafilter.

## What a countable family misses

Take $r_i=\prod_{p\le L_i}p$ over the ordinary primes.
Each sequence of individual prime factors has log rate zero.
Their product has positive log rate.
[Collective](Collective.lean) proves that $X_r$ is nonempty.
Each such ideal remains nonprincipal after inversion of the nonzero elements of $B$.

* **One point.** Every maximal ideal $M$ has a local parameter.
  Each $M^n/M^{n+1}$ has dimension one over $A/M$.
  The intersection of all powers is zero exactly when one prime sequence of positive log rate generates $M$.
  See [Jets](Jets.lean), [Fibres](Fibres.lean) and [Separation](Separation.lean).
* **All points.** For $a\ne 0$, membership in every $M^n$ at fixed $n$ over $X_r$ costs at least $n\lambda(r)$.
  The element $r^n$ attains this bound.
  Thus all finite orders over $X_r$ determine $a$.
  See [Joint](Joint.lean).
* **Any countable subfamily.** For each sequence $M_j\in X_r$ and each $\varepsilon>0$, some $z\ne0$ has $0<\lambda(z)\le\varepsilon$.
  It belongs to every $M_j^n$, yet $z\notin N$ at some $N\in X_r$.
  The proof allocates a summable log rate to the pairs $(j,n)$.
  [Diagonal](Diagonal.lean) supplies one common multiple at that rate.

Fix three ordered marks at $0,1,\infty$ on the projective line.
Use $t=2+rz$ as the fourth coordinate.
At every point of $X_r$ the marks remain distinct, and $t$ reduces to $2$.
The [cross-ratio](https://math.stanford.edu/~vakil/files/notices/ams4.pdf#page=8) gives this coordinate once the first three marks are fixed.
At the prescribed $M_j$, both $t-2$ and $dt$ vanish modulo every positive power.
At $N$, the differential $dt=z\,dr$ in the fibre is nonzero.
In particular, $t\notin E$.

The strict lower bound in `variation_cost` holds for any $t\ne2$ with those residues and even one such second-order congruence.
The examples in `four_marks` approach it arbitrarily closely.

$$
\lambda(r)<\lambda(t-2)\le\lambda(r)+\varepsilon .
$$

These results use the integer ring, the conormal sequence in characteristic zero and elementary prime estimates.
They require neither the short basis theorem nor the abc inequality.
The formal statements concern the normalized fourth coordinate and its differentials.
They do not construct a global arithmetic Kodaira–Spencer class.

## Which information needs a differential

The radical already has a description by ordinary ideals.
For nonzero $x\in A$ put $q_i=\operatorname{rad}(|x_i|)$, the product of the distinct primes in $|x_i|$.
[Jacobson](Jacobson.lean) proves

$$
\operatorname{Jac}_A((x))=\bigcap_{M\in\operatorname{Max} A,\;x\in M}M=(q).
$$

An exponent that witnesses $x_i\mid q_i^{k_i}$ may depend on $i$.
The formula concerns the Jacobson radical.
[Radical](Radical.lean) also recovers $\lambda(q)$ as the least log rate of a nonzero integer that vanishes on $X_q$.
[Fibres](Fibres.lean) shows why this test gives the same answer with or without the differential condition.

[Integral](Integral.lean) proves that every nonzero low integer acts invertibly on $\Omega_{A/B}$.
Thus all its fibres at fixed rational primes vanish.
[Denominators](Denominators.lean) proves that a single denominator for the values on $A$ of an $E$-derivation $F\to F$ forces it to vanish.

## What the short basis theorem adds

The next results use the [short basis theorem](https://github.com/lsernau/abc-lean/blob/main/src/New/Vojta/ShortBasis/Main.lean) and its arithmetic inputs.
Each short vector obeys an archimedean bound and a joint condition at every prime.
At each prime the possible simple poles of its logarithmic coordinates lie in one direction.
See [TangentLimit](TangentLimit.lean) for the simultaneous condition.
These results provide no independent proof of the arithmetic inputs.

| Result | Lean source |
|---|---|
| For each finite tuple, short evaluations span all evaluations of derivations over any intermediate field between $\mathbb Q$ and $E$. | [ShortSpan](ShortSpan.lean) |
| A single ultrapower evaluation detects every nonzero relative one-form over $E$. Shortness holds separately for each finite tuple. | [Simultaneous](Simultaneous.lean) |
| The fourth mark admits nonzero short velocities that vanish to every order at the prescribed points. Any nonzero integer covering its selected contacts with zero and one outside $X_r$ has log rate at least $\lambda(t-2)$. | [Variation](Variation.lean) |
| The joint pole condition costs at most one prime factor per logarithmic minor, in every dimension. | [Minors](Minors.lean) and [Plucker](Plucker.lean) |
| Let $v$ be the nonzero sum of a primitive tuple of $d+1$ nonzero terms $w_j$. If $d$ ratios $w_j/v$ are algebraically independent over a field between $\mathbb Q$ and $E$, then $\lambda(\operatorname{rad}(v\prod_j w_j))$ bounds each term's log rate and $\lambda(v)$. | [Sums](Sums.lean) |

[PowerSums](PowerSums.lean) proves an ordinary limit for a nonempty finite family of multiplicatively independent positive integer bases $p_j$.

$$
\lim_{n\to\infty}\frac{\log\operatorname{rad}(1+\sum_j p_j^n)}{n}
=\log\max_j p_j.
$$

[PowerExamples](PowerExamples.lean) gives $\log 3$ for $1+2^n+3^n$.
For $1+2^n+8^n+16^n=(1+2^n)(1+8^n)$ the limit is $\log 8$.
Every prime of the first factor already divides the second.

## Comparisons

* [Knospe and Serpé, §3.2 and Theorem 3.29](https://arxiv.org/abs/1509.06203) treat ideals in nonstandard Dedekind rings.
  The log height restriction on $A$ is essential to the separation criterion here.
* [Rodgers, Proposition 2.5](https://www.everythingequation.com/publications/research-editions/sequence-fields.pdf#page=8) relates denominator ideals of logarithmic differentials to the radical after inversion of low integers.
  This is a related manuscript. Its assertions are not assumptions of the proofs.
* [Vojta, p. 7](https://swc-math.github.io/notes/files/98Vojta.pdf#page=7) predicts the generic exponent for sums with many terms.
  The independence condition above restricts the scope of the result.
* [Scholze's explanation](https://mathoverflow.net/a/519575) distinguishes a prospective arithmetic base with differentials from shtukas over that base.
  The [public prime calculation](https://github.com/lsernau/abc-lean/blob/main/src/New/Zeta/FixedPrime/Main.lean) uses Frobenius at a fixed prime.
  The relative differential fibres here cannot supply that calculation on their own.

## An example with fixed contacts

Start with [the explicit pair](Example.lean) or [the worked example](../output/pdf/fixed-contacts.pdf).
For a reduced fraction $x=N/D$ and a primitive integral column $q=[c:d]$, the order of contact is $v_p(Nd-Dc)$.
At depth $r$ the test returns the minimum of that order and $r$.

### What the example proves

Let $b=n!$, $k=b(1+bm)$ and $T_b(m)=1+k/(1+bk)$.
Use $t_n=T_b(0)$ and $u_n=T_b(2^{n^2})$.
The following declarations are in the `ArithmeticLine` namespace.

| Result | Lean declaration |
|---|---|
| Both real limits equal one. The normalized logarithmic heights tend to zero and $\log 2$. | `pair_real`, `pair_heights` |
| Once $n\ge p\max(1,\lvert d-c\rvert)$, the two determinants have the same divisibility by every power of $p$. | `pair_cutoff` |
| For every $n$, a prime greater than $n$ distinguishes the two points at depth one against $1$. | `separating_prime` |
| The contact orders agree eventually at every depth for each fixed prime and split test column in any adelic model. | `pair_contacts` |
| Sum the full contact orders against $1$ with the prime weights before the limit. The excess divided by $n^2$ tends to $\log 2$. | `pair_ratio`, `pair_total` |
| An abstract derivation over the subfield of small height kills the first germ and sends the second to one. | `pair_derivation` |

The first three rows use ordinary sequences and integer arithmetic or real limits.
The final row uses a nonprincipal ultrafilter and the height scale $n^2$.
These results do not use the abc inequality.

The counterexample concerns eventual equality **separately for each fixed prime and test column**.
It does not establish equality of the two points over a local field.
It imposes no obstruction on a construction that keeps the global sums at each index.

### Other results about contacts

- [FixedLines](FixedLines.lean) constructs a class with identical fixed contacts that generates the whole field of rational germs.
  [Directions](Directions.lean) extracts a transcendence basis over the subfield of small height from that class.
  The class also contains an element of that subfield.
  [Growth](Growth.lean) proves that the basis has at least the cardinality of the continuum.
- [Readout](Readout.lean) recovers rational height from the full contact sums at zero and infinity.
  A third sum at one recovers the sign.
  [Rational](Rational.lean) identifies elements of sublinear height with the common kernel of all relative derivations.
- [First](First.lean) identifies the total at depth one against zero, one and infinity with the logarithmic radical, away from the three points.
  [Tests](Tests.lean) relates bounds for this total to height inequalities.
  [Application](Application.lean) uses the public abc inequality for the conclusion about first contacts and differentials.
  That implication gives no independent proof of abc.
- [Multiplicity](Multiplicity.lean) and [Bridge](Bridge.lean) treat congruence orders and local intersections.
  [Reconstruction](Reconstruction.lean) and [AtScale](AtScale.lean) relate the local pairings to changes of height in a filtration cone.

The field of rational germs, the small height subfield and the adelic model come from
[Luke Sernau's edition of the work of Alpöge and collaborators](https://github.com/lsernau/abc-lean).
The derivations above depend on a choice of basis and values.
The example gives no canonical differential operator or identification of a conjectural geometric object.

## Verification

The root project and this directory use separate Lean toolchains.
The checks here used Lean 4.36.0 and [this version of the external project](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16).
The external project supplies the public definitions and theorems. Its files stay in a separate checkout.
Start in the directory that contains this README.
Set the path in the second command to the local checkout of the external project.
Run the full block with a POSIX shell.

```sh
src="$PWD"
cd /path/to/abc-lean || exit 1
lake build Mathlib Lib.Analysis.Normed.MarkovKakutani \
  Lib.Analysis.RealVariable.FilterMean Lib.CatZero.Flat Lib.CatZero.Gradient \
  Lib.ClassField.RayClass Lib.Convex.Bounded Lib.Field.Transcendence.Derivation \
  Lib.Height.Absolute Lib.NumberField.Approximation.Covering \
  Lib.NumberField.Prime.Large Lib.NumberField.Prime.Weight \
  Lib.Polynomial.ProjectiveLine.FourNodes Lib.Polynomial.ProjectiveLine.RationalMap \
  Lib.Probability.LatticeBox Lib.Valuation.AbsoluteValue.Hyperrat \
  Lib.Valuation.Basic Lib.Valuation.Place.Chevalley Lib.ValuedLattice.Basic \
  Lib.ValuedLattice.Closure Lib.ValuedLattice.RealFiltration.Inner \
  Lib.ValuedLattice.RealFiltration.LimitLattice \
  New.Corollaries.IntegerValues.Frames New.Foundations.Filtration.Events \
  New.Foundations.Filtration.FiltrationPairing New.Foundations.Place.Pairing \
  New.Foundations.Place.Ray New.Foundations.RankModule.Definable \
  New.Foundations.RankModule.Dimension New.Foundations.RankModule.Filtration \
  New.Foundations.Sections.BundleFiltration New.Foundations.Sections.LocalDegree \
  New.Lift.FiltrationCone.CenteredPoints New.Lift.FiltrationCone.Defs \
  New.Lift.FiltrationCone.GenericReduction New.Lift.FullNorm.Curve \
  New.Lift.FullNorm.Interpolation New.Lift.FullNorm.Main New.Lift.FullNorm.Rules \
  New.Lift.Height.Lipschitz New.Lift.Pencil.CheapestLifts New.Lift.Pencil.Reduction \
  New.Lift.Residue.OneDigit New.ModP.Family.Steps \
  New.ModP.ParabolicBundle.HNFiltration.Basic \
  New.ModP.ParabolicBundle.HNFiltration.FullContact \
  New.ModP.ParabolicBundle.LocalParabolicDegree New.ModP.ParabolicBundle.Reduction \
  New.Model.Adelic.Degree.SlopeInequality New.Model.Adelic.Lattices.Defs \
  New.Model.Adelic.LocalPairing New.Model.Adelic.Main \
  New.Model.Gaussian.LogVolume.Realization New.Model.Gaussian.Main \
  New.Model.Gaussian.Model.Rotation New.Model.Gaussian.Model.Steps \
  New.Model.Gaussian.Profile.Basic New.Model.Gaussian.Profile.Copies \
  New.Model.Gaussian.Rank.Tails New.Vojta.Abc.Rational New.Vojta.ShortBasis.Main \
  New.Vojta.TangentVectors.Defs New.WittVanishing.DigitHeight.DivisorPairing \
  New.Zeta.FixedPrime.PairingPeriodic New.Zeta.LocalGain || exit 1
out="$src/../.lake/verification"
mkdir -p "$out" || exit 1
for m in LineDegree Scalar Marked Depth Multiplicity Bridge Contact Rational Growth \
  LocalLimits Readout Reduction FixedLines Directions First Tests Application \
  Height Rate Balance Exchange Reciprocity Reconstruction Scales Domain Spectrum \
  Rescale AtScale Example Division Denominators Integral Squarefree IntegerFactors \
  Conormal Support Radical TangentLimit Minors ShortSpan Plucker Sums PowerSums \
  PowerExamples BalancedFactors Collective Jacobson Jets Fibres Joint Diagonal \
  PrimeFactors Separation PrimorialJets FourMarks Simultaneous Variation \
  Alternation NodalWeights HarmonicLift Ramification HarmonicSolution FiniteLifts \
  CrossRatio OddPullback MovingMark JointTests LonePoint TaylorCurve BundleRay \
  DegreeAllowance TaylorRay TwoCentres OppositeCharts TwoPoles TaylorDegree \
  ProfileGeometry TaylorFamily PolynomialCurve PublicPencil MarkedInterpolation \
  FibreDistance ResidueBudget DiscVariation TaylorSpecialization FibreCollision \
  PairPencil BadPencil ScaledSections ChartPolynomials ChartBlocks BlockDimensions \
  AffineSections DiscCoordinates DiscDeficits CoordinateChange IntegralTransport \
  LimitTransport VaryingCoordinates DiscDegrees DiscIndependence FrameFactors \
  MovingDiscs DilationLimits EscapingScales ScaleResidues CriticalPeriod \
  UniformPencil ScaledTaylor VanishingSections SectionSplit ChartDegrees \
  ReductionSum ScaleCollapse DegreeTest FibreProducts SameDistances InvisibleDegree \
  EscapingDisc ProjectiveEscape FormFrames FractionalContact CommonContacts \
  ProjectiveTaylor FrameCriterion ReducedFrame PolynomialOrbit MarkedFrobenius \
  TranslatedPencil FullFrameTests MarkedSeparation PrimeKernel PrimitiveHarmonic \
  PrimeRigidity PrimeOrders NilContact DividedContact NormalizedIntegral \
  LegendreCoefficient DividedShape MixedContact BranchContact DoubleCover \
  ExactOrder MixedLift DualContact LastContact FourSections TangentTest \
  NormalizedPair DualFixed PrimeSquare Ordinate PrimeCube FiveLine \
  ProjectiveDistances HarmonicCoefficient HarmonicFactors HarmonicDiscrepancy \
  CompositionJet HarmonicCommutation PullbackOrder BranchTensor BranchDifference \
  BranchCommutation BranchSharp CoverEquation CoverWronskian CoefficientLayer \
  VariationBound CoverKernel CoverJacobian CoverCorrection CoverLift AffineCover \
  CoverStep OrdinaryTower CoverClassification CoverRegular CoverDifferential \
  CoverBranch CoverInfinity CoverScalar FourSlopes PadicCoefficients PadicCover \
  BranchExchange PadicDifferential CoverTensor PadicSeries HarmonicParameter \
  TensorCentralizer DegreeFourTest LegendreTest CommonTest FiveCommutator \
  FiveAgreement FiveTest GaussianPairs SquareQuotient GaussianDifferential \
  GaussianResidues GaussianCommutation GaussianCovers GaussianPlaces \
  GaussianModelPair CommonProfiles JointEstimates JointLimit ProfileTests \
  WeakCoordinates SamplePairing TaylorParts PartialTaylor OrthogonalParts \
  SparsePencil TaylorRates ComplementaryWeights TaylorDual LocalPairing \
  TaylorPairing PointRates FibreLimit FibreDistortion TaylorDistance FibreSamples \
  ContactSupport ConeSamples HNReconstruction HNConvex ClosedGraph \
  SparseReconstruction FibreEmbedding ContactExtension MarkDistance UnitDistance \
  SimultaneousReduction ContactUnit AdelicContact ContactDistance HNFibres \
  AdelicFibres HNReduction ReducedSamples ReductionMetric BundleEmbedding \
  BundleEvaluation MarkedEvaluation CenteredFibres IndependentBundles \
  ResponsePairing RamificationColumns RamificationJets RamificationSteps \
  RamificationCost LocalPullback ContactMembership BundlePullback TaylorClosure \
  PencilTest PoleDegree FibreMass SimpleFibre PrescribedPoles FibreAgreement \
  ExhaustingPoles MovingValues InvisibleTranslation FibreDetermination TestBoundary \
  ProjectionBound MeanDegree LocalScore ProjectionSamples ProjectionRecovery \
  ZeroDegree ContactDifferential LocalCriterion ProjectionValue ProjectionPullback \
  PullbackReflection DegreeApproximation DegreeDual NormLoss FibreDegree \
  SimpleInterpolation MovingInterpolation ExcessIntersection StageDistance \
  MovingEvaluation MovingTests DegreeBoundary SamplingThreshold FibreTail \
  FibreSquareLoss FiniteInterpolation UniformRepresentatives InterpolationCriterion \
  SampleRate BoundedSampling SamplingDensity BoundedPart BoundedPairing \
  BoundedLattice LocalProjection BundleProjection HNProjection BoundedShift \
  SingularPart FlagProduct HNProduct PairingProduct DegreeLayers PasteDegree \
  DegreeDivision DegreeProduct LocalProduct ConeProduct HeightProjection \
  RotationLaw AngleBound PositiveSteps RotatedSteps SingularFamily SingularTests \
  IntegralMarks CenteredHeight HeightCone HeightCriterion PrimeRows PrimeBoundary \
  DepthBoundary HeightPencil PrimeError PrimeLimit PrimeDistance MarkedHeight \
  SampleCost GridCost PrimeCost PrimeDegree ThreeMarks FieldCoordinates \
  TripleProfile TripleSeparation MarkPenalty MarkedCrossRatio FieldFromMarks \
  NormTransport UnitChords ChordScale MarkMarginal CofiniteTransport ConeFromNorms \
  DegreeFromNorms LocalFromNorms MarkedEqualities ComparisonGeometry \
  CoordinateDeletion SupportDeletion JointPresentation DeletionDegree \
  ProjectionCost CoordinateDimension HeightVariation BoxDegreeGap HeightGapLimit \
  BinaryOpposites SplitScale SplitAction SplitRelation DivisibleRow SplitPrice \
  SplitRows SplitBoxGap IndependentSplit RelabelHeight CopyLimit CopyWeights \
  SplitFlagPrice SplitHeightLower SplitHeightExact CongruentRates HeightOrbit \
  FixedWeights MarkedHeightOrbit RegularAction ProjectionLoss AdicFlag \
  AdicProjection ReducedLift UnitRow UnitProjection UnitPairing UnitLimit \
  ConjugatePairing StepDistance RayDistance CongruentRows FixedDepth DepthSymmetry \
  PrimeWeights MovingDivisor DivisorCeiling DivisorFlag MovingBound ScaleDefect \
  ScaleIndex ImagePair DivisorLift DivisorContact DivisorOrder DivisorDiamond \
  SplitDivisors DivisorProfile CoprimeChoices BlockScale CoprimeBlocks PrimeOverlap \
  DiffuseStage DiffuseLimit DiffuseRates HeightShare MovingProduct ScalarIndex \
  ScalarRow CommonLoss CommonTotal MovingSymmetry SymmetryCriterion DivisorRecovery \
  DiffuseOrbit PencilRows PencilRanks PencilSpace PencilDimension PencilDefect \
  RowSection LocalIntersection PencilIndex PencilSum PencilContact ScalarSpace \
  PencilDivisor PencilCeiling PencilFormula PencilSize PencilLimits PencilAnchors \
  PencilHeight IndexComposition GraphTail ShearRows ShearGraph ShearIndex GraphLift \
  GraphIndicator ShearPair IndexTails ShearUniform ShearRegular RelativeAction \
  ShearJoint ShearOrbit ScaledHeight VariablePencil VariableGain MovingGain \
  FreeReference SumIndex DivisorUnion DivisorCombine DivisorMany IndicatorHeights \
  ProductShares ProductLower SeparateBounds ProductExact SplitInterval \
  CopyIntervals CopyIntersection PositiveSection CutSequence BandSlice BandSequence \
  ReserveCut IndependentPencils PowerDepth DepthCell DepthSplit PlaceLimit \
  IdealRepresentative PlaceCutoff PlaceCell PlaceSplit NestedIndicators \
  DepthAssembly AtomicDepths DivisorSamples SampleWidths OptimalSamples \
  HarmonicDepths PrimeBudget PrimeMass PrimeRow PrimeReadout SimultaneousSamples \
  PlaceFamily PlaceSamples SupportedContact AdditionalCost HeightFibre \
  ComplementaryHeight CopyCentralizer WeightCopies FixedSection SectionShift \
  OrbitCost OrbitFamily OppositeReferences CenteredRigidity CenteredReference \
  ProfileOrbit PeriodGap FreshVariable ResiduePerturbation ResidueDensity \
  CenteredGrowth ContactEnvelope UniformResidues IndependentCopies \
  CenteredCopyLimit CopyContact NearbyContact FixedPairGrowth DigitResidue \
  HighDigits OrthogonalDigit HighSequence DigitSeries DigitLimit FixedResidueGrowth \
  ResidueCriterion InitialSegment ZeroRetraction RetractionDistance JointRetraction \
  RetractionCost RetractionLimit PeriodEnvelope ConditionalCost DigitEnvelope \
  RetractionSymmetry RetractionExamples TargetDefect LocalBarycenter TargetList \
  TargetStability TargetLimit MeanError DepthMass ErrorSeries LayerHeight \
  BinaryDegree GridRecovery LayerPairing LayerSupport BundleGrid BundleSupport \
  SubbundleMinimum LayerExchange EpigraphMinimum HeightMinimum ArithmeticGradient \
  EnvelopeNorm ClosedExchange IndicatorSum ExchangeCriterion UniformSupport \
  AdelicStage ParabolicStage DegreeSupport ParabolicMinimum AdelicMinimum \
  RankThreshold DegreeQuadrature QuadraticTest DegreePerturbation RankVariation \
  RankRecovery DegreeExchange DegreeWitness DegreeBalance DegreeGradient \
  DegreeBounds DegreeTilt DegreeTransform SectionExchange ParabolicRaw AdelicRaw \
  AdelicTransform AdelicQuadrature AdelicResponse ShortResponse PencilResponse \
  ParabolicTransform ParabolicQuadrature ParabolicResponse PencilNormLoss \
  PencilBound RankGenerated EntropyDegrees LiftScores LiftVariation LiftImage \
  ResidueHeight DigitPressure PencilTransfer PencilChart GeneratedHeight \
  ResidueLimit ResidueSlope PriceSupport FinitePrices AdelicPrices RealizedPrices \
  BoxSums JointBounds LocalPrices DegreeTerms PriceConstraints DegreeTables \
  EnergyCongruence VolumeHeights ShiftTests InvariantTests RelationExtension \
  SlopeMeans SlopeSupport MatrixSlopes VolumeSpectrum FlatCells FlatMeasure \
  FlatEvents FlatCut FlatReading FlatAddition FlatLayer FlatExpect FlatSquare \
  CoefficientFlat SiteRelabel DyadicCopies FrameLaw NormalError NormalScaling \
  NormalAverage NormalBlocks DyadicSums NormalCosts BlockComparison VarianceLimit \
  DyadicLimit NormalMixture ProfileMixture EdgeRows EdgeBounds EdgeSquare EdgeShift \
  EdgeMidpoint EdgeSegment EdgeOverlap LineIntegrals LineDerivative OverlapLines \
  LineShift OverlapIntegral ShearDecay ShearPrimitive ShearMoments LocalMoments \
  ShearDensity ShearUnique NormalOverlap VarianceLine NormalLines PairRank \
  PairLimit ScaledPairs PairVolume NormalStep LayerProbability GaussianRead \
  ExactScale ConvexJoins JoinDoubling JoinSegment RowJoins JoinHull JoinSupport \
  PriceMeasure JoinIncrement JoinComparison JoinPrices SupportSphere \
  HingeProjection PositiveDirections HingeLaw JoinExpectation LinearJoins \
  SiteGaussian GaussianJoins GaussianRows ColumnImage ColumnRules BoxVariation \
  CommonDirection MatrixFrame MatrixSegment FiniteSupports SupportOrder \
  DoubleColumns ColumnExtensions ShiftedMinimum FlagPair SiteBlock WeightedFlags \
  FlagProfile FlagAction FlagMetric FlagBlock FlagEmbedding AngleDoubling \
  NormalPlane NormalHalf AngleSectors FlatDirections DirectionRead RankAngles \
  AngleRecovery ProjectiveContrast FlagAngles ProjectivePencil UniformProfile \
  UniformTriple ObservationFrame BlockPair QuotientFrame UniformTower \
  ResidueLattice QuotientTable IndexPairing GraphSum GraphIndex GraphAngles \
  DominantWeights PowerSumBounds PowerSumRate CosineIndex MarkedLattice \
  IntegralHeight PowerHeights IdealMarks HeightFromAngles ProjectiveScale \
  MetricOrder ThreeAxes AxisOps GraphArithmetic GraphImages FramePull FiniteRings \
  BasisWeights MetricLevels ProbeDepth FrameHeight FrameInvariance AdditiveFrame \
  CommonFrame BasisThreshold BasisSwaps BasisGain LatticeChoices SelectionSupport \
  SelectionLattice SelectionCovers ColumnSeparation ColumnChoices ColumnPreimage \
  ColumnRaise MatrixGain BasisTranslation RaiseAll FrameMatrices GaussianMatrices \
  BasisCuts SignedLevels CutIntegral GaussianCuts RankWindow WindowRay WindowStep \
  WindowBounds BallTails WindowLimit WindowPrice WindowIntegral WindowSecants \
  WindowEnds SignedSweep MixedCoarea OppositeSteps StateIntegral ClosedRanks \
  ModelSweep KernelMean KernelValue KernelStability ReferenceBlocks TwoReferences \
  AreaRanks GeneratedSteps RankExtension AreaEquivalence AreaGeometry LineReversal \
  NormalHinge LineCost FrameAmbiguity AreaDifference LayerCut LayerSlice BoundedArc \
  ReesSlice SliceMeet DepthTerm SlicePair ExtraLayer LayerIncrement DepthLaw \
  LocalWindow FirstLayer CutLength ResidueLift RankGradient DepthSlope DepthMean \
  DepthSecant FiniteConvolution ReesConvolution SingleJump GraphReduction \
  GraphContact RationalOrder IntegralOrder LayerDimension OrderElements \
  ScalarKernel ScalarLayer SharedRow ReesRow IndexTransport PairingTransport \
  DepthEquivalence IsolatePlace BallDeficit ScalarColumns PrimeDeficit TotalContact \
  ContactRecovery TotalEquivalence KernelTail ScaleDepth KernelEstimate \
  PaddedKernel ProjectionTail ImageEstimate EqualImages FiniteContact \
  MarkedProducts GenericModel CostGeometry IndexProduct ScalarCost PushDegree \
  ScaledBoxes GraphDegree GraphLength GraphExpansion CapLimit GraphAsymptote \
  GraphGeometry FiniteLengths DiagonalBoxes BoxBounds UnitTable UnitGeometry \
  DegreeTransport ReductionFormula ReductionOperations ReesTransport DegreeFreedom \
  HeightComparison HeightScaling HeightInvariance LimitGeometry ShiftLimit RankCap \
  CapProximity CapHeight FormulaDistance NumericalGeometry ModularCut ModularMetric \
  CutReferences ArithmeticArea AreaDerivative CutBounds CutIntegralRows \
  CutOpposites IsolatedLength AreaLoss PlaceWindow SweepRanks SweepTransport \
  SweepGeometry ConcaveIndex OppositeResidues OppositeSpan GenericSweep CutLoss \
  SweepSlope GaussianSweep CapProducts SweepDeficit SweepGain CutMatrix CutIndex \
  CutRestriction GainLimit TotalGain GainWindow GainGeometry LocalFactor LocalSplit \
  SplitImage QuotientScalars FiniteSplit ScalarCount LogImage PowerImage MaskImages \
  ClosedEvents SeparateEvents StrictEvents ReductionEvents ReductionFlat \
  EventIndicators CellImage EventImage EventScores FrameProjections GaussianImage \
  CommonImage StateSpace LogStates LocalStates ProductStates PrimeProduct \
  WholeStates CompatibleStates GlobalStates FiniteSweep CodeRank CodeSweep \
  DirectFlags GraphFlags GraphDistance GraphFrames PairReduction PairSweep \
  ShiftEnergy SignSplitting CutEnergy ScalarDistortion RankDistortion \
  DefinableTransport AllowedTransport PresentedDegrees PriceSpace HeightSpace \
  EliminateRows SparseCut InactiveRows RowWidth SparseIndex RowAddition \
  GenerateRows SparseRestriction IntegerAlphabet SparseMaximum SparseGeometry \
  EntropyBlock EntropyGraphs HeightSphere ScaleLength BorderLength BorderRank \
  IdentitySweep BorderSweep BorderGain UniformObstruction SphereObstruction \
  TriangleMatrix TriangleIndex TriangleGain TriangleMaximum SiteInjection \
  ArrayProduct SiteArray ArrayLimit SiteTransversals ExponentialGap PairFactors \
  ScaleEquality LawDistance EqualAlphabet Radial RadialLaw TransportedLaw \
  AlphabetCoupling AlphabetDistance BlockComparisonLaw PowerComparison AlphabetLaw \
  CommonScale StandardScore MixedProjection MixedScores FrameMeasure \
  EmpiricalVariance UniqueVariance EventComplements EventUnions BorelEvents \
  ObservedScale FixedSites FixedEvents VarianceEvents SplitDimensions \
  CentralVariance PureFrame VolumeIntegral AverageVolume AverageConvex AveragePairs \
  AverageGaussian AverageLoss AverageFamily MixturePair MixtureSteps \
  ScaleDistribution NativeRanks GapBounds TwoPointScale EqualMixtures NativeWindow \
  IntervalTail TailSupport NativeSupport HingeSecants NativePairs GapMonotone \
  ScaleCeiling ModelRange ParityStates ParityRange BinaryWidth AbsoluteSlope \
  BinarySweep LocalMixture BoundedCounts LimitCounts StepCounts MixtureImages \
  MeasuredImages WholeImage MixtureCuts MixtureSweep ScaleSweep NormalizedSweeps \
  Superposition ThreeScales ZeroScore UnshiftedLimits RayTransform RayUniqueness \
  QuadrantSlices QuadrantIntegral Intercepts SignedThresholds ThresholdQuadrant \
  TwoShifts BinaryInversion BinaryImages TwoShiftGeometry IsolatedSegments \
  SparseSegments SparseProducts StableIntercept SparseBinaryGains \
  SparseBinaryGeometry MaxLayer PairExpectation MixedHinge AllPairs MeanScale \
  RankSweep NoScalar TriangleGraphs TriangleScalar TriangleWidth ParityPerimeter \
  Equilateral CircularWidth CutGreedy GreedyIntegral SymbolRank SymbolCut \
  CutSupport PairedScale CutSamples ReflectedStates CodeComparison ScaleError \
  PositiveLines MaxPolygon MeshError MaxTransfer MaxCode CubeMean CubeRange \
  CubePrice OptimalCodes GaussianCodes ConstantInputs InputDefect InputAverage \
  StepBound StepPrice StepHeight PartDimension PartPrice PartDegree PartLimit \
  PriceInjective PriceKernel InfiniteScales InfiniteBlocks BlockAverages \
  InvariantMeasures RestrictedFrame InvariantRanks InvariantEvents VisibleLimits \
  GeneratedFrame FrameRepresentation FrameCenter DisjointLists ListLattice TwoLists \
  CopyAction FullCopies CrossSplit AdjoinSubspace FixedGeometry LawAgreement \
  TraceLaw BinaryMeasures TraceSums BinaryTraces HahnMixture TraceDistance \
  RotatedPath RotatedEvents SymmetricTraces NearestFrame CentralAtoms PricedModel \
  FreeDirections BinaryPrices FiniteCalibration NoFinitePrice RankMinimum \
  CopyMinimum OverlapCurve CopyCorrelation SeparatedPairs OrderInterpolation \
  RankDomination ArrayRank ColumnBounds DisjointArrays VarianceMap DominatedMass \
  MassDensity PartMass ConditionalRank RankProduct ProductBound ResidualVariance \
  ResidualDistance ConditionalColumns ConditionalArrays RestrictedMinimum \
  CopyOptimization FrameProduct MovedProduct Independence RemoteSites \
  RemoteProfiles InvariantRotation ThresholdStability RotationEnergy RotationMesh \
  InterlacedRotations ActionConvergence FullInvariance ConeRectangle ProfileSums \
  ConeProductLaw SequenceFlat SequenceIndices BalancedLeaves PairedLeaves \
  RectangleLaw PairedDyadic SignedProjections Checks
do
  LEAN_PATH="$out" lake env lean -DautoImplicit=false -DwarningAsError=true \
    -R "$src" -o "$out/$m.olean" "$src/$m.lean" || exit 1
done
```

[Checks](Checks.lean) reports the axioms of selected results.
The expected axioms form a subset of `propext`, `Classical.choice` and `Quot.sound`.
The double-cover proofs use Mathlib. The filtration and integer-germ modules also import the external research library.
The [typeset source](../manuscripts/fixed-contacts.tex) uses the [residue table](../manuscripts/contact-table.pdf).
Run the following command from the parent of this directory to typeset the example.

```sh
latexmk -pdf -outdir=tmp/pdfs manuscripts/fixed-contacts.tex
```
