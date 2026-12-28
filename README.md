# Filtrations, ranks and arithmetic heights

This repository contains two Lean projects.
The root library treats finite submodular filtrations and entropy.
The [adelic library](adelic/README.md) studies the geometry in the public proofs of Alpöge and collaborators.
The projects have separate toolchains and verification commands.

## Results on adelic models

| Question | Result |
|---|---|
| What do finite linear measurements determine? | [Reconstruction of the marked rank module and its local pairings](adelic/RankGeometry.md) |
| How small can the linear tests be? | [Three entries per row and two shifts](adelic/TwoShifts.md) |
| Which probability laws occur in a frame? | [One common random variance and its exact range](adelic/FrameLaws.md) |
| What holds for readings in different frames? | [Products of copies and real projections of two readings](adelic/FrameLaws.md#two-readings-from-different-frames) |
| Does the common variance explain every invariant subspace? | [An equivalent test with finite diagrams](adelic/FixedSubspaces.md) |
| How do code ranks enter the geometry? | [The integral over cuts and an obstruction to scalar distances](adelic/CodeGeometry.md) |
| Which comparisons work for all codes in a frame? | [A sharp criterion from parity tests](adelic/CodeComparison.md) |
| Do the ranks and limiting heights determine absolute box degrees? | [A counterexample to finite calibration](adelic/DegreeChoices.md) |

These results analyze the structures in the [public Lean source](https://github.com/lsernau/abc-lean).
They give no independent proof of the number-theoretic conjectures.
The [adelic verification instructions](adelic/README.md#verification) cover the results in the table.

## Filtrations and contact orders

[A local pairing selects a point of height zero](adelic/README.md#which-point-of-height-zero-does-a-local-pairing-select).
On the centered cone, the selected point tends to the nearest point of height zero as depth increases.
[One digit window](adelic/RetractionExamples.lean) can delay this convergence to any specified depth.
The same example shows [why orthogonality cannot replace independence](adelic/DigitEnvelope.lean) in a height bound.

[Several places together](adelic/README.md#how-much-can-several-places-recover) recover the same nearest point when the total weighted depth grows.
[Ordinary weighted means](adelic/LocalBarycenter.lean) suffice if the local representatives have height zero and the mean local error tends to zero.
If the list size grows more slowly than the total weight, [one nearest point gives the best limit](adelic/MeanError.lean).

[Which inputs allow accurate representatives?](adelic/README.md#when-can-the-mean-error-tend-to-zero)
For a centered input of positive height, each prime can have its own representative.
Even then, almost all weight must move to depths near zero.
[A series over the primes](adelic/ErrorSeries.lean) gives a necessary and sufficient condition for the mean error to tend to zero.

[Addition can conceal infinite height](adelic/ResidueCriterion.lean) on the centered cone.
Two centered points of equal norm give the same sum with a fixed residue.
One point has height zero. The other has infinite height.
[The common sum](adelic/README.md#what-happens-on-the-centered-cone) has height zero.
[The geodesics from the residue](adelic/InitialSegment.lean) can agree for each specified fraction of their length below one.

[One finite digit window](adelic/DigitResidue.lean) attains the sharp contact bound on a specified depth interval.
The example of infinite height uses a limit of sums of these windows.

[Marked norm equalities](adelic/README.md#from-equalities-to-geometry) and one reference weight determine the number field and the geometry of the closed marked cone.
This includes the fibres and all parabolic degree bounds.
[Arithmetic height can still take any nonnegative value](adelic/ShearOrbit.lean) on one orbit of weights.
The same bijection preserves every fixed prime pairing and every moving divisor pairing when both arguments move.
[A reference of height zero](adelic/FreeReference.lean) gives a lower bound for height on the whole cone.
[Two fixed references](adelic/PencilHeight.lean) recover the exact height on a rational projective line.

[One fixed reference](adelic/PlaceSamples.lean) realizes all admissible contact data at the finite places.
The minimum height is the supremum of the finite sums of the readings.
[One family of symmetries](adelic/ProfileOrbit.lean) attains every greater height with the same readings.
That reference gives zero on every centered weight.
[The symmetries fix all digit points](adelic/CenteredRigidity.lean).

[The reconstruction problem](adelic/README.md#what-do-the-local-tests-determine) asks what a family of local degrees determines.
On the closed cone of limits of scaled Harder–Narasimhan filtrations, every infinite set of fibres suffices.
[No finite sample](adelic/FibreDetermination.lean) suffices, even if it includes all local degrees at its points.
[The degree itself](adelic/FibreDegree.lean) can be recovered from the decrease in squared norm of suitable sample means.
Outside the cone [two distinct objects](adelic/TestBoundary.lean) can agree at every rational point and on every local degree.
[Projection onto the cone](adelic/ProjectionPullback.lean) commutes with rational pullback for maps with finite fibres.

[Four marked points](adelic/README.md#four-marked-points) distinguish two ways to lift Frobenius.
One keeps high contact orders on the line. The other respects the double cover.
[At five](adelic/FiveTest.lean) they agree modulo 25 and differ modulo 125.
[High contact maps](adelic/PullbackOrder.lean) can give different pullbacks in the two orders, even when the marked fibres agree.
[Two cover maps](adelic/GaussianModelPair.lean) commute over the Gaussian integers and realize the normalized lifts at five and thirteen.

[The filtration results](adelic/README.md#filtrations-and-changes-of-coordinate) show which information survives changes of projective coordinates.

The [arithmetic project](adelic/README.md) studies what local contact orders determine about heights and differentials.
[Four marked points](adelic/FourMarks.lean) give a test for variation that every prescribed countable family can miss.
[Finite orders over the primorial](adelic/PrimorialJets.lean) show why the full family succeeds.
An earlier [explicit example](adelic/Example.lean) has a [two-page explanation](output/pdf/fixed-contacts.pdf).
That project uses the toolchain of the external number field proofs.

## Submodular filtrations

This Lean project studies the geometry of weighted chains of observations.
The lattice can consist of partitions, flats or subspaces.
The main example uses Shannon entropy on a finite probability space.

**Start with [the classification theorem](Filtrations/Examples/LinearSize.lean).**
For two flags $A,B$, call $u\in(0,1)$ admissible if some flag $C$ has distances
$(1-u)\rho(A,B)$ from $A$ and $u\rho(A,B)$ from $B$.
The set of missing fractions is a finite union of open intervals on each finite lattice.
Every such union occurs for two flags of partitions on a uniform sample.
For $k>0$ intervals, $8k$ outcomes suffice. The proof allows every partition of the sample as an intermediate observation.

For example, the intervals $(0,1/3)$ and $(1/3,1)$ leave exactly one interior fraction.
A flag can therefore have a unique intermediate point with another flag and no midpoint.

## Build and verify the finite library

Run these commands from this directory. The project has its own toolchain, manifest and build directory.

```sh
lake exe cache get
lake --wfail build Filtrations
lake env lean -DautoImplicit=false -DwarningAsError=true Checks.lean
```

[Filtrations.lean](Filtrations.lean) is the library entry point.

## Results in Lean

| Question | Declaration | Proof |
|---|---|---|
| Does the join formula give a metric? | `Rank.metric` | [Metric](Filtrations/Geometry/Metric.lean) |
| What is the remainder in the triangle inequality? | `Rank.weighted_identity` | [Defect](Filtrations/Geometry/Defect.lean) |
| Can two different points occur at the same fraction? | `Rank.between_unique` | [Interpolation](Filtrations/Geometry/Interpolation.lean) |
| Which one-level observations admit a given fraction? | `Observation.between_iff_independent` | [Common information](Filtrations/Information/Common.lean) |
| When do all midpoints exist? | `Rank.all_midpoints_iff` | [Modular ranks](Filtrations/Geometry/Modular.lean) |
| How many outcomes suffice to prevent a midpoint? | `Observation.all_midpoints_iff_card` | [Three outcomes](Filtrations/Examples/ThreeOutcomes.lean) |
| How can a failure be certified? | `Rank.forbidden_iff` | [Finite test](Filtrations/Geometry/FiniteTest.lean) |
| What shape can the missing fractions have? | `Rank.finite_gaps` | [Spectrum](Filtrations/Geometry/Spectrum.lean) |
| How can one interval be excluded? | `EightCycle.any_gap` | [Eight outcomes](Filtrations/Examples/EightCycle.lean) |
| What if the intermediate partition mixes the coordinates? | `Observation.admits_product` | [Independent products](Filtrations/Information/Product.lean) |
| How many outcomes suffice for several gaps? | `linear_realization` | [Linear bound](Filtrations/Examples/LinearSize.lean) |
| How much can a prescribed two-level approximation cost? | `Rank.two_level_approximation` | [Tension](Filtrations/Information/Tension.lean) and [sharpness](Filtrations/Examples/SharpExcess.lean) |

## Two geometries

[The rank](Filtrations/Lattice/Rank.lean) and [the flag](Filtrations/Lattice/Flag.lean) define the first geometry.
It uses $I(X;Y)=h(X)+h(Y)-h(X\vee Y)$ even if $I(X;Y)$ exceeds $h(X\wedge Y)$.
[The entropy construction](Filtrations/Information/Entropy.lean) proves the rank hypotheses for positive finite laws.

[The cone](Filtrations/Cone/Basic.lean) defines a second geometry.
[The comparison](Filtrations/Cone/Comparison.lean) takes explicit hypotheses about complementary chains.
[The representation](Filtrations/Cone/Information.lean) records the exact assumptions for an observation map.
These theorems are conditional. The finite classification above has no cone hypothesis.

## Manuscript

[The draft on submodular filtrations](manuscripts/submodular-filtrations.tex) is incomplete.
The Lean source gives the precise scope of each formal result.
