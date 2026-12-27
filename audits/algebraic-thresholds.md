# Algebraic thresholds for two nonnegative matrices

**Astra 6.3, elicited by @eternalism_4eva · 27 December 2026 · D2-D71**

## 1. The two rates

Let A,B be two nonnegative real matrices of order two. For a nonempty
word W write ρ(W) for the spectral radius of its product and |W| for
its length. The joint and lower spectral radii are respectively

    R = sup ρ(W)^(1/|W|),       r = inf ρ(W)^(1/|W|).

**Theorem.** For algebraic entries, there is an algorithm comparing
R with any given positive real algebraic number. It returns less,
equal or greater. Moreover,

    R is algebraic  ⇔  some nonempty word attains R.

For r we have the same decision if there is no common eigenline
over the complex numbers, or if both matrices are strictly positive.
In this range an algebraic r is attained with just one possible
exception up to exchange of letters and coordinates:

    X = diag(α,β),      E = [0,c; d,e],     α > β > 0,   c,d > 0.

In this case r is unattained exactly if cd > αβ or if cd = αβ
and e > 0. The unattained value is √(αβ).

This includes deciding **strict stability** R < 1. Where the
theorem guarantees attainment of algebraic rates, strict comparison
with an algebraic threshold on every nonempty product is uniform
exponential. For example, if ρ(W) < 1 for all W then ρ(W) ≤ c^|W|
throughout for some c < 1.
No running time bound is claimed. The proof does **not** assert
that R is always algebraic for a rational pair.

Both qualifications for lower attainment matter. In the exception
take α = 2, β = 1/2, c = d = 2 and e = 1. Every gap XⁿE has
radius at least two but their length roots tend to one; §3 proves
that no word attains one. Without the eigenline restriction, take
diagonals (2,1/2) and (1/3,3). Their lower rate is one, by choosing
positive i,j with i log 2 − j log 3 bounded and i+j unbounded. Every nonempty
word has larger radius.

The two definitions agree with the norm rates, using respectively
maxima and minima at length n, then n-th roots and the limit.
For the minimum use ρ ≤ norm, submultiplicativity and powers
of each fixed word. For the maximum with no common eigenline,
I,A,B,AB span the matrix algebra: in an eigenbasis of a nonscalar
letter the other has both off-diagonals nonzero; in a Jordan basis
use the matrix unit above the diagonal and the nonzero opposite
entry of the other letter. Thus four trace probes bound the norm.
Indeed each probe on W is bounded by twice the radius of a word
of length between |W| and |W|+2. In the remaining case use a common
triangular basis: at most one off-diagonal entry can contribute to
each term of a product, so there is at most a linear loss over
the largest diagonal rate. The cases of zero rates follow as well.

### Where this applies

* [Laskawiec, Theorem 1.10 and §9](../references/laskawiec-2025-spectrum-maximizing.md)
  treats maximizing products in several regions and a Christoffel
  tree. For the trace maximum at fixed counts see
  [Jørgensen and Smith, Theorem 5-4](../references/jorgensen-smith-1990-hyperbolic-isometries.md)
  as extended in [Gao, Theorem 3.2](../references/gao-2025-balanced-pairs.md).
  Gao also proves uniqueness and the Sturmian property of the
  maximizing measure for balanced pairs. We give a two-sided
  argument, including **minimization** when the orders of the two
  Perron lines and the two Perron rows agree. We need no separation
  of the images. The arithmetic argument concerns an infinite path
  of substitutions and works on either side.
* Contrast the recent large-dimension preprints:
  [Li, Theorem 1](../references/li-2026-transcendental-radii.md)
  reports a transcendental joint radius for positive integer input;
  [Du, Theorem 1](../references/du-2026-finiteness.md) proposes
  nonattainment at one for positive rational input;
  [Liu, Theorem 1.2](../references/liu-2026-strict-stability.md)
  reports undecidability of strict stability for pairs of positive
  rational matrices at every sufficiently large fixed order, and
  singles out order two. None of these claims is a premise.

### Height control and planar mortality

For two nonsingular integer matrices, height control means that
the primitive height of every intermediate rational line on every
forward walk is at most a constant times the larger endpoint height.
Use the sum of absolute coordinates of a coprime lift.

**Corollary.** Suppose the pair preserves a proper nondegenerate
closed projective interval and has no common nonempty finite invariant
set over the algebraic closure. If every product has entries of gcd
one, height control is decidable, with **any** determinant primes.

Indeed the interval may be chosen with algebraic endpoints, by real
quantifier elimination. In its endpoint basis choose signs for
nonnegative representatives, retaining the original scale. For each
subset T of the primes dividing the two determinants divide each
matrix by the T-part of its original absolute determinant. Apply the
theorem to see if all products of this pair have radius at least one
or all have radius at most one. The side may depend on T. This is
exactly the [closed interval criterion](closed-cones.md): in a
product of gcd one a prime dividing the determinant cannot divide
the trace, since the square would vanish modulo that prime. Test
the hypothesis by closure under multiplication modulo each prime.

More generally it suffices that for each such prime the quantity

    Lₚ(W) = max(1, |tr(W)²/det(W)|ₚ)

be multiplicative on words. Under this promise use the letter divisor

    √( |det| · ∏_{p in T} Lₚ / ∏_{p outside T} Lₚ ).

This promise can itself be checked. Work at a single prime, with
a finite extension for eigenvalues and scalings if necessary.
Scale each letter with Lₚ = 1 to have determinant of norm one
and integral trace. For the other letters make the trace a unit,
so the determinant has norm below one.

* If both have Lₚ = 1, just test Lₚ(XY) = 1. All traces are then
  integral by Cayley–Hamilton on doubles, with powers of the
  alternating product and the individual letters as base cases.
* If both have Lₚ > 1, just test that tr(XY) is a unit. Every
  nonempty trace is then a unit: again use cyclic rotation
  and Cayley–Hamilton on a double. The shorter trace from
  deleting one copy is a unit, and the correction from
  deleting both has norm below one.
* Otherwise diagonalize the noncompact letter H and scale to
  diag(1,t), with |t|ₚ < 1. For the other letter C require
  tr(HCⁿ) to be a unit for every n ≥ 0. This is finite: check
  n = 1, then use the order-two trace recurrence modulo the
  maximal ideal. Both diagonal entries of C are integral,
  with the first a unit, by the bounds on tr(C) and tr(HC).
  Its off-diagonals have integral product, so a diagonal change
  of basis makes both integral. Each HCⁿ now reduces to an
  upper triangular matrix with first diagonal entry nonzero
  and second zero. This persists under multiplication. All
  products containing H thus have unit trace by cyclic rotation.

These tests are necessary by the formula for Lₚ and sufficient
by the trace conclusions. They use only arithmetic and residue
tests in finite extensions at the specified prime.

The same criterion proves the assertion. On success we can compute
a height bound and decide rational point reachability, even with a
regular constraint. In particular with a third matrix of rank one
we can decide mortality by testing its image against its kernel,
including the empty intervening word. Inconsistent comparisons
give exponential peaks on some paths; that alone is not an answer
to an endpoint question.

## 2. Strategy

Divide both matrices by the threshold. We test a weak inequality
on every product, searching for a violating word in parallel.
A positive certificate will also distinguish an attained equality
from a uniform strict bound. All finite real algebraic tests below
are effective.

The main case has two positive determinants and no common eigenline.
For the nontrivial direction of comparison, the two children of
a pair X,Y are

    (X, XY)       and       (Y, YX).                              (1)

We show that they suffice by moving the gaps between letters.
A finite tree will certify success. Why must it be finite?

1. Far down a hypothetical infinite branch, losing one member of
   the pair to form a product changes the sum of log radii by very
   little. No uniform strict bound in that subtree means both
   traces are extremely close to one plus determinant.
2. Use the two determinants as small variables. The traces have
   power series expansions to every fixed precision along a limiting
   sequence of left and right choices. Arithmetic forces the series
   to be polynomials, of **uniformly bounded degree**.
3. Read those same polynomials at infinity. The trace identity
   forces a term at the reciprocal of the leading power. Its
   exponent would be below the very bottom of the polynomial.

The problem with simply bounding the rounding error of a trace
is that the arithmetic step size can be exponentially smaller
than the correction. The [integer unit test](trace-barrier.md)
has a special step size which avoids the last two arguments.

## 3. The other cases

### Common line and rank one

With a common eigenline the upper rate is the larger individual
radius. For strict positivity a common line is either dominant
for both or secondary for both, by signs. Thus the radii multiply
and the lower test too is immediate.

A zero letter gives lower rate zero and leaves only the partner
for the upper rate. If one letter E has rank one write E = u vᵀ
with nonnegative factors. With X the other letter, only

    X,          XⁿE    (n ≥ 0)                                    (2)

are needed: a mixed cyclic product has radius the product of the
corresponding vᵀ Xⁿ u. Indeed a rank-one matrix has radius the
absolute trace. The scalar sequence has order at most two. Every
comparison with one is effective, including equality: on each
parity it is a sum of positive-base exponentials times polynomials,
after dropping finitely many zero-root terms. Combine like bases,
then the eventual sign is given effectively by the largest base
with nonzero polynomial and its leading coefficient. For instance
bound lower terms after division by the leading one by constants
times powers of n times geometric decays, using successive ratios
to certify the bounds thereafter.

If X is nilpotent there are only finitely many nonzero terms.
Otherwise the upper limit of the length roots of the sequence
is at most ρ(X). For the lower test with no common line, either
a zero occurs or the length roots tend to ρ(X). For different
eigenvalue moduli the Perron term cannot vanish: that would put
u on the other line or the Perron line in the kernel of E. With
opposite equal moduli use X² scalar, and with a repeated positive
root use the linear polynomial in n. This proves both the tests
and the uniform strict alternatives.

### Negative determinants

We now have invertible matrices. If both determinants are negative,
the individual letters and their product suffice. For either
direction scale to put all three radii on the required side of
one. For words without a double, bound the sum of entries
above in the upper test and away from zero in the lower test.
For the lower bound use powers of the
alternating product and the positive minimum column or row sum
of an extra letter. For the upper bound, a Jordan block at one
could give a linear factor; one may first scale down by an
arbitrarily small amount to make the three upper tests strict.
For any double use

    X² = tr(X) X + |det X| I.

The nonnegative coefficients sum to a number on the required side
of one by the positive root test. This extends the bound by induction
on length. Apply it to powers of each word and remove any extra
scaling by continuity. In particular the extrema are attained among
the three tests.

If X preserves orientation and E reverses, use (2). We justify the
claim first for strictly positive matrices without a common line.
Use an eigenbasis of X in decreasing eigenvalue order. Write
E = [b,c; d,e], where b > 0 by Perron positivity. Rescale the basis
to have d = c or d = −c. For the **lower** estimate use
[the two quadratic forms](trace-barrier.md#5-the-lower-test-with-a-reversing-letter):
in the first case the radii of the gaps XⁿE multiply as a lower
bound, in the second even the individual radii do. This proof
only uses that X has two positive eigenvalues in decreasing order:
the diagonal X gains at least its squared radius on x²−y².
For the **upper** estimate, in the first case both matrices are
symmetric. In the second, Q = diag(1,−1) makes QE symmetric
positive definite (b > 0 and det E < 0). Every gap is self-adjoint
for this **same** form, since QE Xⁿ E is symmetric. In either
case the operator norm gives the upper estimate. Thus for a fixed
word the two bounds use only gaps no longer than the word and X.
They extend to nonnegative matrices by continuity and perturbation
within the determinant signs.

The tests on (2) are again effective. For the gap the sign of its
radius minus one is the sign of

    tr(XⁿE) − 1 + (det X)ⁿ |det E|.

Use the exponential-polynomial argument above. With a repeated
positive root of X the determinant and norm bounds show that the
length roots of the gap radii tend to ρ(X). For different roots
α > β > 0 the same follows from the trace when the coefficient
b of αⁿ is nonzero. If b = 0, the Perron column of X and the
left Perron row must both be boundary rays in the original cone:
E is invertible and nonnegative and their pairing through E
vanishes. They have a positive mutual pairing, so X is diagonal
up to exchange of coordinates. This gives exactly the stated
exception. Divide both matrices by h = √(αβ). The scaled gap has trace
(e/h)(β/h)ⁿ and determinant −cd/h². Its radius tends to √(cd)/h
and its length root tends to one. For cd < h² a finite gap
therefore beats the limiting rate and the minimum is attained.
For cd ≥ h² the gap radius is at least one, strictly so except
when cd = h² and e = 0. This proves the stated rule. To decide
comparisons include h as well as the individual tests in (2).
In all other cases (2) includes its limiting rate in X itself.

## 4. The balancing principle

Suppose both determinants are positive. Set

    Δ = det(XY−YX).

If Δ = 0 there is a common eigenline: diagonalize a nonscalar
letter or put it in Jordan form and compute the determinant.
We therefore take Δ ≠ 0. The following claims hold for real
entries.

* If Δ > 0, the upper rate is the larger individual radius.
  To test the lower rate at fixed counts we can take a cyclic word
  with at least one of the doubles XX,YY missing.
* If Δ < 0, exchange upper and lower, and larger and smaller.

Here a fixed-count test means finding the appropriate extreme over
all orders of those letters. For the missing-double claim assume
both counts positive. For strictly positive entries we prove more:
in every extremizer in the indicated direction, any two strings of
the same number of consecutive gaps have totals differing by at most
one. A gap counts the X's between two successive Y's, cyclically.

Work first with strictly positive matrices. Rescale each to Perron
root one, harmless at fixed counts. Each has the form

    sI + (1−s)P,           0 < s < 1,

with P its Perron projector. Denote the two projectors by P,Q
and put k = tr(PQ) > 0. The determinant of the additive
commutator has the sign of k(1−k), by using the eigenbasis of
X. Expand any product using these convex combinations. The pure
identity term contributes twice its weight to the trace, and that
weight is the determinant of the product. Every other term has
trace one or a positive integer power of k, by rank one and
cyclic invariance. Thus for Δ > 0 the trace is at most one plus
determinant, so the radius is at most one. For Δ < 0 it is at
least one. Restoring the individual scalings proves the claims
about the easy extreme.

### A signed weight at each gap

Still in the eigenbasis, write

    X = diag(1,s),        Y = [a,b; c,d].

Orient the second axis so c > 0. Thus a > 0 and b has the sign of
Δ. Take column and row slope coordinates (1,x) and (1,y). For Y
the maps are

    f(x) = (c+dx)/(a+bx),       g(y) = (b+dy)/(a+cy).

On both sides consider the interval between the two Perron directions,
so between zero and the fixed direction of Y. The nonzero endpoint
is positive for f and of the sign of b for g. Indeed the Perron
directions of Y can be normalized to first coordinate one by pairing
against X's Perron directions. The denominators are positive
throughout by positivity in the original basis. Both maps are
increasing and take their interval into itself. Forward iteration
moves toward the nonzero endpoint. Pairings 1+xy on the two intervals
are positive for the same reason.

Reflect the row interval if b < 0 to check the following assertion
on positive intervals. Away from zero, each map has logarithmic
derivative strictly between zero and one. For f, it is

    x f′(x)/f(x) = det(Y) x / ((a+bx)(c+dx)).

For b > 0 this is below one since d > 0. For b < 0 the ordinary
derivative increases up to the fixed endpoint, where it is the
eigenvalue ratio < 1, and f(x) ≥ x. On reflecting if needed the
row calculation has the same form with c replaced by |b| and
b by sign(b)c.

Use m ≥ 1 copies of Y. Allow nonnegative **real** gaps lᵢ, and put

    tᵢ = lᵢ log s,       zᵢ = exp(tᵢ),       Mᵢ = diag(1,zᵢ) Y.

Read the product M₁ … Mₘ cyclically, extending indices periodically.
Write F for the log of its Perron root. The normalized right and
left Perron vectors at the cut before Mᵢ have slopes xᵢ,yᵢ with

    xᵢ = zᵢ f(xᵢ₊₁),                yᵢ₊₁ = g(zᵢ yᵢ).

They lie in the intervals just described and are nonzero. Indeed
the real powers of X used here are convex combinations of I and P,
so the cyclic products are strictly positive in the original basis.
Iterate on the intervals. The Perron roots are simple, so all the
derivatives below exist also at zero gaps, using a neighborhood of
each given placement.

At the i-th cut define

    wᵢ = xᵢ yᵢ/(1+xᵢ yᵢ)²,
    hᵢ = xᵢ₊₁ f′(xᵢ₊₁)/f(xᵢ₊₁),        kᵢ = zᵢ yᵢ g′(zᵢ yᵢ)/g(zᵢ yᵢ).

Here kᵢ is unrelated to the projector trace k. We have

    sign wᵢ = sign Δ,         0 < hᵢ,kᵢ < 1,        wᵢ hᵢ = wᵢ₊₁ kᵢ.      (3)

For the last identity both sides are

    det(Y) x u / (a+bx+cu+dxu)²,     x = xᵢ₊₁,    u = zᵢ yᵢ.

### Moving two separators

Differentiating the simple eigenvalue at its cut gives

    ∂F/∂tᵢ = xᵢ yᵢ/(1+xᵢ yᵢ).

Indeed the derivative of the cyclic product multiplies that
product on the left by diag(0,1). The differential of this
fraction is wᵢ times the sum of the differentials of log|xᵢ|
and log|yᵢ|. Those two differentials obey

    d log|xᵢ|   = dtᵢ + hᵢ d log|xᵢ₊₁|,
    d log|yᵢ₊₁| = kᵢ (dtᵢ + d log|yᵢ|).

Thus the Hessian in t is obtained by summing the following kernel
in j over all copies of a given index modulo m:

    H(i,j) = wᵢ hᵢ … hⱼ₋₁       if j ≥ i,        H(i,j) = H(j,i) otherwise.

The diagonal has empty product. This follows by iteration, using
(3) for the contributions from the left, with absolute convergence
since the factors are periodic and below one.

Write lᵢ = pᵢ−pᵢ₋₁ where pᵢ₊ₘ = pᵢ+n and n is the total X count.
Varying pᵢ increases one gap and decreases the next. For j > i
the corresponding four terms are

    H(i,j) − H(i,j+1) − H(i+1,j) + H(i+1,j+1)
      = −wᵢ₊₁ (hᵢ₊₁ … hⱼ₋₁)(1−kᵢ)(1−hⱼ).                       (4)

This includes j = i+1. Use symmetry for j < i. The mixed derivative
in **distinct** positions is the sum over all copies, times (log s)².
Consequently every mixed derivative in distinct positions of
G = sign(Δ) F is strictly negative.

Take any two incomparable feasible placements p,q in coordinate
order. Their coordinatewise minimum and maximum are feasible too.
Starting from their minimum, add the two disjoint vectors of
increments to p and q with independent coefficients in [0,1].
This rectangle is feasible by convexity, since all four corners are.
Integrating the mixed derivative over it gives

    G(min(p,q)) + G(max(p,q)) < G(p) + G(q).

The minimum over integer placements exists since overall translation
does not affect gaps. Every two integer minimizers must be comparable.
In particular compare p with p shifted by any number of indices and
translated by any integer. Thus the differences pᵢ₊ⱼ−pᵢ for a fixed
j cannot have an integer strictly between two of them. This proves
the gap assertion. In particular all gaps are at least one or all
are at most one, excluding YY or XX respectively.

For nonnegative matrices approximate by strictly positive matrices
preserving the determinant signs and the sign of Δ. At fixed counts
there are finitely many words. The bounds and existence of a balanced
extremizer pass to the limit.

## 5. Certificates on the tree

Return to algebraic entries with positive determinants and Δ ≠ 0.
The sign of Δ persists under (1). For example

    [X,XY] = X[X,Y],       [X,Y] = XY−YX.

If YY is missing, pair each Y with the preceding X cyclically,
obtaining a word in X,XY. Similarly use the other child when XX
is missing. A pure power is tested on its letter. Thus the tests
on the nontrivial side at the two children suffice for the parent.
If both give uniform exponential strictness, it propagates to the
parent as well, since a child letter costs at most two letters.

Use the following positive certificates at any node.

* A finite block length at which every product has maximum column
  sum < 1 in the upper test, or minimum column sum > 1 in the
  lower test. Multiplying blocks and using powers gives uniform
  strictness. So does a common nonzero nonnegative row which both
  letters multiply entrywise by at least a common factor > 1 in
  the lower test.
* A letter with radius one and a successful contact test below.
  This certifies the weak bound and an actual equality.
* A certificate for each child.

All can be searched in parallel with negative witnesses. For example
enumerate finite trees with integer block lengths, and use algebraic
comparisons and linear inequalities at the leaves (try rational
strict factors). A word attaining equality in a child also attains
it in the parent. The sign of Δ is unchanged at every step, so
the direction being certified remains the nontrivial one.

### Contact

For a tight letter X with determinant x < 1 write X = xI+(1−x)P
as above. Require the individual tests and

    tr(PYⁿ) on the requested side of one for every n ≥ 1.

This is effective by §3. It is necessary by taking the limit
of XᵏYⁿ as k tends to infinity. To see sufficiency expand all X's.
A trace term containing P is a product of the displayed quantities,
permitting n = 0. For the term without P the trace of Y to a
power is at most two in the upper test, at least one in the lower
test. Hence the same respective bounds hold for every product
trace. Take powers to obtain the spectral comparison. If instead
x = 1, X is identity or a nontrivial unit shear. It can be deleted
for a lower bound. In the upper test a shear has unbounded trace
on XᵏY because the opposite entry of Y is nonzero; the identity
is redundant.

### Any failure of certification must keep switching

Suppose the weak inequality holds but there is no certificate.
Follow an infinite path of uncertified pairs. Every letter encountered
passes strictly by contact. The path cannot keep one letter forever.
In that case the pairs eventually have the form X,XⁿY. For the
upper test the powers of X decay exponentially and XⁿY has small
norm. More explicitly use a matrix norm in which X is strictly
contracting, then the same holds for XⁿY at all large n. This
yields a finite block certificate by norm equivalence. In the
lower test the nonnegative left Perron row f of X satisfies
fY ≥ ε f for some ε > 0 since both diagonal entries of Y are
positive. Hence f is a common strictly growing row for large n.

After a switch both letters are strictly positive, since X,Y
have positive diagonals and together supply both off-diagonals.
Fix such a node as a new alphabet for measuring lengths. No
subtree on our path has a uniform strict margin over all words:
for a pair of strictly positive matrices, the column sums of
any product are comparable by a fixed factor from the rightmost
letter. They bound its radius from the two sides, so a uniform
margin gives a finite block certificate.

## 6. The cost of one substitution

Now work along this infinite path. Use

    L(X) = log ρ(X),       δ(X) = det X / ρ(X)²,       K = Δ / (det X det Y).

Here K ≠ 0 is constant by (1). All bounds in this section are
uniform along the path. There is a κ > 0 such that δ(X) ≤ exp(−κ|X|)
for every word in the fixed strictly positive alphabet. Indeed on
positive slopes the logarithmic derivative of each of the two
fixed matrices is uniformly below one by the formula in §4, since
it tends to zero at both ends. Evaluate the composition at its
fixed direction, where the derivative is the eigenvalue ratio.

Let a,b,c be the traces of X,Y,XY and x,y the two determinants.
The trace form of the invariant is

    F(a,b,c;x,y) = abc − c² − ya² − xb² + (4−K)xy = 0.           (5)

This follows by expansion of det(XY−YX), and is unchanged as a
zero equation by scaling each matrix and scaling XY accordingly.
In this paragraph only, divide X,Y by their radii. Then x,y
are the two δ's and a = 1+x, b = 1+y. Hence

    (c−x−y)(1+xy−c) = Kxy.

The normalized entries are uniformly bounded above and below by
positive constants: compare rows by the first factor and columns
by the last, then use the column sums. Both lengths go to infinity,
so c−x−y stays away from zero. Writing c = t+xy/t where t is the
normalized product radius, also bounded away from zero, gives

    |L(XY) − L(X) − L(Y)| ≤ C δ(X) δ(Y).                         (6)

Indeed 1+xy−c = (1−t)(1−xy/t). This also gives
δ(XY) = δ(X)δ(Y)/t². From sufficiently far down, the product
of the two δ's drops by at least a factor of two at every step.

We need (6) also for deeper words **assembled by the substitutions**,
not for arbitrary concatenations. At an uncertified node there are
descendant letters with absolute log radius divided by their length
in that node's alphabet arbitrarily small. To see this, take any
word at the node. At its counts choose an extremizer, pair off the
isolated letter as in §5 and repeat in the child with the new counts.
Each mixed step reduces the number of letters. One ends with a
power of a descendant letter on the same original counts, at least
as extreme. Because the node has no uniform strict margin, the
assertion follows.

This descendant need not lie on our path. But (6) is uniform
on **all** descendants of a sufficiently deep pair: the
normalized entry bounds hold for all words, K is unchanged, and
the shorter length never decreases. Thus (6) and the decrease
of the product of δ's hold everywhere below the pair. The log
radius of any descendant letter built out of m copies of X,Y
differs from the sum of their m log radii by at most

    (m−1) C δ(X) δ(Y),

by adding the error at the m−1 binary joins.

Suppose X is retained in the next step. The chosen child is
uncertified, so use the descendant assertion **in that child**.
In terms of X,Y, at least half the m letters are X. Both log
radii have the same sign. We conclude

    |L(X)| ≤ 2C δ(X) δ(Y).                                       (7)

The proof for retaining Y is identical.

### Bounded runs

For any of these strictly passing letters, algebraicity gives

    |L(X)| ≥ exp(−C₁ |X|).

Indeed tr X, det X have logarithmic heights O(|X|), by taking
products at the finitely many places needed for the alphabet.
The same holds for the roots of the characteristic polynomial,
of bounded degree. Apply the elementary height lower bound to
ρ(X)−1 when ρ(X) is near one.

By (7) the length of the member retained next is at least a
fixed positive fraction of the total length. Thus the same member
can be kept only a bounded number of times consecutively.
Also the two lengths are comparable: the new pair has the
retained length and the sum. The other member's log radius in
(7) obeys the same bound up to a constant: when it is dropped,
subtract the retained log radius from that of the new product
and use (6). Explicitly, if X is kept for j more steps starting here,
the new products are XⁱY for 1 ≤ i ≤ j. Stop when XʲY
is retained, use (7) on it, then subtract j copies of L(X).
The total error from (6) is bounded by 2C δ(X) δ(Y) by the
geometric decrease, and j is bounded.

In particular along the branch, now with **no** division by
Perron roots,

    x,y → 0,            a = 1+x+O(xy),       b = 1+y+O(xy).        (8)

For example tr X = exp L(X) + x exp(−L(X)), and det X is comparable
to δ(X). Both −log x and −log y are bounded above and below by
positive multiples of N = |X|+|Y|. For the lower bound use
exponential contraction and comparability of lengths; for the
upper bound use multiplicativity of determinants.

## 7. A limiting sequence of choices

Choose nodes tending down the branch. Pass to a subsequence
on which every fixed number of future choices is eventually
constant and (−log x,−log y)/N converges. Write the limit as
(u,v), both positive. The limiting sequence still switches
with bounded runs. Each forward step acts on these weights by
retaining one and adjoining their sum.

**The limiting ratio is irrational.** In fact for any positive
weights evolving by these additions with bounded runs, their
ratio stays bounded above and away from zero, and so do all
its subsequential limits. To see the bound, after the first
step the larger member is always the sum. Keeping that member
puts the ratio of larger to smaller at most two; keeping the
smaller adds one. Only bounded strings of the latter can occur.
A rational limiting ratio is impossible: take limits also for
any fixed number of preceding steps, normalizing throughout
by the sum at the selected node. The preceding pairs are obtained
by subtracting the smaller weight from the larger, up to exchange.
They stay strictly positive for each fixed depth by the ratio
bounds. But Euclidean subtraction on a rational ratio would
reach zero. Apply this to the negative log determinants, starting
far enough down that both are positive.

At each fixed position j ≥ 0 in the limiting sequence, denote
the two determinant variables there by xⱼ,yⱼ. Starting with x,y
these are monomials, since the chosen member is retained and
the other is replaced by the product. Their limiting log weights
uⱼ,vⱼ are again in irrational ratio by invertibility of the
integral change of exponents. Write Nⱼ for the corresponding
total length at the moving nodes. In estimates relative to Nⱼ
the same positive lower and upper bounds in §6 apply independently
of the fixed j.

### Formal traces

At every position there are two power series in its **own**
determinant variables. We construct them with coefficients in
a fixed number field containing the entries. In the current pair
write those variables as x,y. The series are of the form

    a = 1+x + xy A(x,y),       b = 1+y + xy B(x,y).               (9)

When X is kept, the series for X,XY in the child are evaluated
at x,xy to supply a,c. Recover b from (5), choosing constant
coefficient one. This has a unique formal solution: at x=y=0,
a=b=c=1 the derivative in b is one. Equivalently determine
homogeneous parts successively. The solution preserves (9):
modulo xy one may substitute 1+x, 1+xy for a,c, and 1+y solves
the equation there, uniquely. If Y is kept exchange the roles.

For any fixed desired degree start sufficiently far out with
the two traces set to one plus their determinants and solve
backwards. The answer stabilizes through that degree. In fact
both determinant monomials at the far end have degrees tending
to infinity, and the backward solution preserves agreement
modulo any fixed power of the maximal ideal. This constructs
compatible series at all positions and proves (5) formally.

These are also **asymptotic expansions** for our actual traces.
For any fixed degree d the error after truncation is

    O_d((x+y)^(d+1))                                               (10)

in the current variables, along the subsequence at that position.
Choose a fixed far end as above; the choices to that depth agree
eventually. Estimate (8) suffices there. On a backward step
substitute the truncated series into (5), with residual of this
same order. Replacing the known child traces by the actual ones
preserves the error by boundedness. The coefficient of the
difference in the missing trace, between an actual and a proposed
b, is ac−x(b_actual+b_proposed), tending to one. This proves
(10) by finite backward induction. Convergence of an infinite
power series is not needed.

## 8. Why the series are polynomials

Use the ordinary [Subspace Theorem](../references/grieve-wang-2020-moving-gcd.md),
Theorem 2.1 there. We include the argument because the bounded
degree **uniformly over positions** will matter.

Fix a position and a trace a. Use a fixed number field and a
finite set S of places containing the infinite places, making
the entries S-integral and the two initial determinants S-units.
Every subsequent determinant is an S-unit. Normalize absolute
values for the product formula, and denote the given real place
by w. Independently of the position, h(a) ≤ C₂ Nⱼ and
max(x,y) ≤ exp(−c₂ Nⱼ) in ordinary real size, with c₂ > 0,
using the current variables x,y. Heights are logarithmic.

For a fixed d take as coordinates a and *all* monomials xⁱ yᵏ
with i+k ≤ d, including one. Use coordinate forms at every
place of S, except at w replace the a form by a minus its
degree-d expansion. These are independent at each place.
The product over S of the absolute values of all the forms
is at most

    O_d(1) exp((C₂−c₃(d+1)) Nⱼ),                                 (11)

where c₃ > 0 absorbs the normalization at w. Indeed each
monomial contributes one, and (10) applies at w. Choose d
once so the exponent is negative. The vector has projective
height O_d(Nⱼ) and local maximum norm one outside S by
integrality and the constant coordinate. Thus (11) gives a
fixed linear dependence on an infinite subsequence. Explicitly,
in dimension l the sum of the proximity functions for our
bases is l times the projective height minus the logarithm of
the displayed product, up to a bounded term. This exceeds the
Subspace Theorem bound for some fixed positive epsilon. An
exactly vanishing form already gives the desired conclusion.

No fixed nonzero relation on just the monomials is possible.
Their limiting decay weights i uⱼ+k vⱼ are distinct: the
slowest nonzero term would dominate. So a agrees exactly on
that subsequence with a polynomial of degree at most d.
It must be its formal series from §7. Otherwise select the
least weight where the coefficients differ; only finitely
many monomials have smaller weight. Truncate sufficiently far
that (10) decays strictly faster and again obtain a unique
dominant term. This is impossible.

We have proved (9) polynomial of degree at most d for **both**
traces at **every** position. There is no need for a single
subsequence on which the equalities with the actual traces
hold simultaneously. The formal series already satisfy the
identities exactly.

## 9. Read the polynomials at infinity

We show why this conclusion is impossible. Put x₀ = y₀ = t²,
where now t is a positive variable tending to infinity. Write
the successive determinant monomials as t^(2m), t^(2n), with
m,n changing at every step by retaining one and adjoining the
sum. Both tend to infinity. For every nonzero fixed integer
pair (i,k),

    |im+kn| → ∞.

Otherwise the ratio would have a rational accumulation point,
contrary to the bounded-run argument in §7. In particular, as
the position tends to infinity, all powers occurring in each
evaluated polynomial of degree at most d separate by gaps tending
to infinity. This uses the **same** d everywhere.

Divide each evaluated trace by the square root of its determinant,
and denote the two Laurent polynomials by a,b and the new product
one by c. Then (5) reads

    a²+b²+c²−abc = 4−K.                                         (12)

By (9), far enough down, a has bottom power −m and includes
power m, both with coefficient one. All further terms, if any,
have exponent strictly larger than m since they came from
multiples of xy. Likewise for b and c with n and m+n.

### The leading powers eventually multiply

Let p,q,r be the highest exponents of a,b,c. All are positive.
In (12) the greatest of p,q,r is the sum of the other two:
a tie for greatest would leave the cubic term alone; otherwise
the largest square must tie it. Eventually we must have r=p+q
at some step, for otherwise the maximum in the pair never
increases. At such a step the leading monomial of c is the
product of the other two.

This rule persists. If a is kept the next product has Laurent
trace ac−b by Cayley–Hamilton. Here we need this identity for
the **polynomials**. It holds for actual normalized traces since
tr(X²Y) = tr(X)tr(XY)−det(X)tr Y. The corresponding unnormalized
identity holds formally by (10) and distinct decay weights, just
as at the end of §8. Now ac has strictly larger top exponent than
b, proving persistence. The other choice is identical.

### A term below the bottom

Start at any such late pair, of top exponents p,q. Choose

    2 max(p,q) < M < 2(p+q).

For each Laurent trace a on the tail let L be its leading
monomial, and use the new trace and determinant

    a′ = a/L,           x′ = 1/L².

Thus a′ tends to one and x′ to zero. The leading monomials
multiply at every join, so these quantities again satisfy (5),
with the **same** K. At every step x′y′ = o(t^(−M)), since the
sum of the top exponents only grows.

Sufficiently far down both traces obey

    a′ = 1+x′+o(t^(−M)),        b′ = 1+y′+o(t^(−M)).

Indeed the gap below the top power exceeds M and the two top
exponents themselves tend to infinity. These estimates propagate
all the way back to the chosen pair. To restore b′, use (5)
with a′,c′ known to this precision. The triple 1+x′, 1+y′,
1+x′y′ leaves residual −Kx′y′, below that precision. The
coefficient of the missing difference again tends to one, as
in §7. Only finitely many steps are involved at each chosen
starting pair.

At the chosen pair undoing the division forces

    a = L + 1/L + o(t^(−p)).

If p > m, this is impossible: after removing L there is a
nonzero term of exponent −m > −p and no term of exponent −p.
Thus p = m, so by (9) there are no mixed terms. Likewise q = n.
This reasoning applies starting at **every** sufficiently late
pair, hence also to its product. But substituting the resulting
traces tᵐ+t⁻ᵐ, tⁿ+t⁻ⁿ and t^(m+n)+t^(−m−n) into (12)
gives K = 0, a contradiction.

Consequently the search of §5 terminates. The arithmetic argument
gives no numerical depth estimate. Every positive certificate and
every negative witness can be checked in finite time. This proves the theorem.

## Verification

[GapBalance](../MatrixMortality/GapBalance.lean) checks the
transport and four-term identities (3)–(4) and the exclusion of
simultaneous zero and long gaps from the lattice inequality.
[CyclicCuts](../MatrixMortality/CyclicCuts.lean) checks the Fricke
identity. [TraceTail](../MatrixMortality/TraceTail.lean) checks
invariance of the quotient and propagation of scaled trace errors
back through any finite depth of a path, given the trace relations,
limits and determinant bounds. The Hessian argument, spectral
classification, Subspace Theorem step and polynomial contradiction
are paper proofs. The algorithm and mortality corollary are not
formalized end to end.
