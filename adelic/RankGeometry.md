# What the rank measurements determine

Fix a number field $F$ and two models that satisfy the public [adelic axioms](https://github.com/lsernau/abc-lean/blob/main/src/New/Model/Adelic/Defs.lean).
The field and the labels stay fixed in the comparison.
The question is whether the numerical data determine how the labelled subspaces fit together.

**Theorem.** The following data determine each other.

1. The marked rank module with the local pairings on all its finite powers.
2. The total index of each integral matrix on a product of marked subspaces.
3. The decrease of the degree of a unit box on passage to a graph, under the row bound below.
4. The arithmetic sweeps of finite integral systems.
5. The suprema of the gains from multiplication of moduli, for integral surjections.

The equivalence means that two models agree on any one list exactly when they agree on all the lists.
For the first list the correspondence is unique.
The [sweep theorem](CodeGeometry.md) gives a smaller set of tests.
Over $\mathbb Q$, three summands per equation suffice, and all coefficients can be one.

| Comparison | Result in Lean |
|---|---|
| Total indices give a unique map with an inverse | [costs_iff_geometry and EqualCosts.isomorphism](CostGeometry.lean) |
| Degree differences on graphs give the same map | [graphs_iff_geometry and asymptotes_iff_graphs](GraphGeometry.lean) |
| Sweeps agree exactly when graph measurements agree | [sweeps_iff_graphs](SweepGeometry.lean) |
| Supremal gains determine all sweeps | [gains_iff_sweeps](GainGeometry.lean) |
| Systems of width three suffice | [maxima_iff_geometry and incidence_geometry](SparseGeometry.lean) |

The proof compares models that already exist.
It gives no existence criterion for an arbitrary table of real numbers.
The comparison acts on subspaces in every finite power.
It need not come from a map on the individual elements of the ambient modules.

## Marks and rank

In the [Gaussian model](https://github.com/lsernau/abc-lean/blob/main/src/New/Model/Gaussian/Model/Basic.lean), every partition profile $x$ specifies a decreasing filtration.
The mark $(x,t)$ specifies its closed step at the real number $t$.
A finite list $s$ of marks specifies the product $U_s$ of these steps.
The rank of the whole space in one coordinate is one.
The rank metric on subspaces is

$$
d(S,T)=\dim S+\dim T-2\dim(S\cap T).
$$

A map of rank modules preserves this dimension and the operations of integral linear algebra, including images and inverse images.
The comparison in the theorem preserves every mark.
At each finite place it preserves the [local pairing](https://github.com/lsernau/abc-lean/blob/main/src/New/Foundations/Place/Pairing.lean) of every pair of real filtrations.
The order of the two arguments matters.

Write $R_{v,n}U$ for the reduction at the prime $v$ to depth $n>0$.
Set $w_v=\log N(v)/[F:\mathbb Q]$.
For an integral matrix $P$, the local index at depth $n$ is

$$
i_{v,n}(P,U)=n\big(\dim P_F U-\dim P R_{v,n}U\big).
$$

Here $P_F$ acts over $F$.
The second dimension uses the normalized length in the reduction.
The [index formula](GraphContact.lean) identifies this loss with excess contact between $U\oplus 0$ and the kernel of $[P,I]$.
The [single jump formula](SingleJump.lean) explains the factor $n$.
For the indicator filtrations of two subspaces it gives

$$
\beta_v(1_S,n1_T)=n\dim(R_{v,n}S\cap R_{v,n}T).
$$

## How a sum over primes can identify one prime

For a marked product let

$$
C(P,U)=\sum_v w_v\sup_n i_{v,n}(P,U).
$$

[The total is finite](FiniteContact.lean) on definable subspaces.
At first sight the summation loses the identity of each prime.
The crucial operation is the addition of free columns.

Fix $v,n$ and choose $a,b$ that generate the ideal $v^n$, with $\operatorname{ord}_v(a)=n$.
Let $r$ be the number of rows of $P$.
At every other prime one of the two new scalar blocks is a unit.
At $v$ the columns supply exactly the missing adic layer.
[The resulting value](ContactRecovery.lean) is

$$
C([P,aI,bI],U\oplus\top^r\oplus\top^r)
  =w_v n\big(r-\dim P R_{v,n}U\big).
$$

This determines the image rank at each prime and depth.
Passage to large depth gives the rank over $F$.
The rank of $P(U\cap\ker Q)$ then follows by subtraction from the rank of the stacked matrix.

Reduction can enlarge a kernel.
Consequently the extension to projected systems requires an estimate.
[Kernel estimates](KernelEstimate.lean) and [image estimates](ImageEstimate.lean) control the error from a deeper reduction.
[Products of marks](MarkedProducts.lean) then suffice for all definable spaces.
[Density and extension](RankExtension.lean) give the unique comparison on the complete rank module.

For each fixed depth, [indices and local contact](DepthEquivalence.lean) determine each other.
[The pairing approximants](DepthMean.lean) decrease to the pairing in the ordinary sense.
If the right filtration has weights between $a$ and $a+n$, let $b_m$ be the approximant at depth $m$.
[The exact formula](LocalWindow.lean) is

$$
b_m=\beta_v+\frac{n}{m}(b_n-\beta_v),\qquad
\beta_v=(n+1)b_{n+1}-n b_n\qquad(m\ge n).
$$

The left filtration can be unbounded.

## What an absolute degree adds

Write $B(\ell,U)$ for the box degree with logarithmic radii $\ell$.
For a positive integer $d$, define

$$
G_d(P,U)=B(0,U)-B(0,\{(Pu,du):u\in U\}).
$$

Require that the sum of the houses of the entries of each row of $P$ be at most $d$.
The house is the maximum absolute value over the complex embeddings.
For a definable $U$, [the graph formula](FiniteLengths.lean) gives

$$
G_d(P,U)=\sum_{v\mid d}w_v\,e_v\dim P R_{v,e_v}U,
\qquad e_v=\operatorname{ord}_v(d).
$$

Along factorial denominators the [slope and constant term](GraphAsymptote.lean) are explicit.

$$
G_d(P,U)=\log d\cdot\dim P_F U-C(P,U)+o(1).
$$

Agreement up to $o(1)$ for each fixed marked product therefore suffices.
In contrast, equality of graph differences leaves freedom in $B$.
For the general adelic axioms, [an allowed change of the auxiliary function](DegreeFreedom.lean) subtracts $c\dim U$ from each definable box degree, for $c\ge0$.
It changes the degree of the full unit box and preserves every graph difference.
[The limit heights](ShiftLimit.lean) also stay fixed under this change.

For absolute degrees, record one further table with integral $P,Q$.

$$
b(s,Q,P)=B(0,P_F(U_s\cap\ker Q_F)).
$$

[Unit degrees](UnitGeometry.lean) determine the degrees at all real radii.
The proof sandwiches the requested box between [rational diagonal changes](DiagonalBoxes.lean) of the unit box.
[The same comparison](ReesTransport.lean) preserves the adelic degrees and the allowed linear maps in the [slope inequality](https://github.com/lsernau/abc-lean/blob/main/src/New/Model/Adelic/Degree/SlopeInequality.lean).
It preserves the height of each filtration.

## The set of possible heights

The [construction from local volumes](https://github.com/lsernau/abc-lean/blob/main/src/New/Model/Gaussian/Model/OfLogVolume.lean) leads to additional constraints on the auxiliary function.
The change by $c\dim$ above need not satisfy these stronger constraints.
For each family of local volumes consider all choices that satisfy [the construction rules](AdelicPrices.lean).

* [The sets of possible unit tables](PriceSpace.lean) are identical or disjoint. One common table implies a bijection of the choices that preserves every table.
* Equality of the gain data is equivalent to the existence of this bijection.
* [One isometry](HeightSpace.lean) then preserves the Lipschitz heights and the full height relation for every matched choice.
* For two specified choices, [a numerical criterion](NumericalGeometry.lean) tests equality of limit height relations. It compares the cheap subspaces in one output coordinate, in both directions.

[Admissible choices can change absolute degrees](DegreeChoices.md), even with identical limiting heights and any prescribed finite list of calibration subspaces.
These statements leave open whether distinct admissible choices can give distinct limit height relations.
The proofs also leave open whether all admissible means give the same ranks for labels in different frames.

## Relation to the public proofs

The shared input includes ranks on all finite powers, local pairings and height inequalities.
The public [filtration cone](https://github.com/lsernau/abc-lean/blob/main/src/New/Lift/FiltrationCone/Defs.lean) also uses limits of filtrations.
In the local checkout, the proof terms for the following three declarations use the existence of an adelic model.

| Declaration | Role |
|---|---|
| `Abc.abc_inequality_slope_one` | Inequality of slope one |
| `Vojta.relationTangentSpace_le_span_isShort` | Tangent space bound |
| `ExplicitFormula.exists_castelnuovoSeveri` | Existence theorem in the explicit formula argument |

All three proof terms also use the height bound on a Harder–Narasimhan fibre and reduction at a generic prime.
This locates a common input in the public proofs.
It does not identify an unpublished definition or verify a claim about its history.
The reconstruction takes the marks and the number field as given.
It does not construct an absolute shtuka.

For related structures, compare [Sylvester rank functions](https://arxiv.org/abs/1901.07158) and [matroids over rings](https://arxiv.org/abs/1209.6571).
The comparison here includes the subspace assigned to each labelled variable, all linear tests and every finite depth.
