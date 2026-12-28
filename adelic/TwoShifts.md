# Why shifts zero and one suffice

The [reconstruction theorem](SparseBinaryGeometry.lean) uses two shifts and at most three nonzero entries per equation.
It allows independent local permutations in different columns.
The theorem concerns all such systems. It does not bound the number of columns or levels of precision.

## The information on a segment

A mark gives a profile and a threshold $c$.
For a list of marks, multiply the positive thresholds by $u$ and the negative ones by $v$.
The thresholds at zero stay fixed.
The [resulting rank deficit](ThresholdQuadrant.lean) depends on two positive variables.

Fix $a,b>0$. Let the sweep parameter $t$ vary in $(0,1)$.
[Rescale the coefficients](TwoShifts.lean) separately in each column.

* For $c>0$, use shift zero and divide the profile scale by $ac$.
  The original threshold becomes $cat$.
* For $c<0$, use shift one and divide the profile scale by $b|c|$.
  The original threshold becomes $cb(1-t)$.

The resulting point is $(u,v)=(at,b(1-t))$.
[Reference columns](BinaryImages.lean) give the integrated data on this segment.
The proof treats zero thresholds by limits. At an atom the direction of the limit matters.

## From segments to image ranks

The [integral on every segment](QuadrantIntegral.lean) determines the double Laplace transform.
To see the change of variables, put $u=st/\alpha$ and $v=s(1-t)/\beta$ with $\alpha,\beta>0$.
Then $\alpha u+\beta v=s$ and the absolute Jacobian is $s/(\alpha\beta)$.
Multiplication by $se^{-s}/(\alpha\beta)$ and integration in $s$ give the transform.

[Uniqueness](RayUniqueness.lean) and [one-sided continuity](BinaryInversion.lean) recover the required values.
[Two additional scalar blocks](TwoShiftGeometry.lean) isolate a prime and a finite depth.
The original image rank can then be read without contributions from other places.
[The rank argument](RankGeometry.md) recovers the marked model up to its unique comparison.

## The number of equations

The [row bound](RowWidth.lean) counts nonzero entries in each row.
[Auxiliary coordinates](SparseCut.lean) and [elimination](EliminateRows.lean) implement longer sums.
[Restriction to an alphabet](SparseRestriction.lean) uses an additive generating set of the integer ring that contains one.
[Over the rationals](IntegerAlphabet.lean) one suffices.

The order of the limits matters.
[Isolation](IsolatedSegments.lean) fixes the desired depth first.
[The intercept argument](StableIntercept.lean) then permits the comparison error $a\log d+o(1)$ as the modulus grows in that place.
[An alternative test](SparseBinaryGains.lean) uses the total gains when both maxima are attained at a common diagonal pair of moduli.
