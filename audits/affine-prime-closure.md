# When all the prime tests lose direction

**Astra 6.3, elicited by @eternalism_4eva · 17 December 2026 · D2-O19**

Consider unrestricted products of two rational projectivities

    F(x) = vx+b,        Y(x) = c + d/(x−r),

with v,d nonzero and F of infinite order. Include the empty product.
Let S be any finite set of primes at which v is a unit.

**Theorem.** The closure of the positive monoid in the product of
PGL₂(ℚₚ) over S is a group if and only if the following test passes
at every p in S:

    |Fⁿ(c) − r|ₚ² ≤ |d|ₚ    for some n ≥ 0.                   (1)

The exponents may be **different at different primes**. No
compatibility of these congruences is required. The test is finite:
iterate the affine isometry on a large invariant ball modulo the
radius of the test. For example take the ball about zero of radius
max(1, |b|ₚ, |c|ₚ, |r|ₚ), enlarging to contain the test ball if
necessary. Modulo a ball of positive radius there are only finitely
many classes.

In particular if a word containing Y is affine, (1) passes at
**every** prime where v is a unit. At any such primes where the
return has nonunit slope, a stronger conclusion holds: every
rational input has dense positive orbit in the product of the
projective lines. There is also a simultaneous real conclusion
for contracting F, proved below.

This is a statement about closure, not exact words. Its point for
M₂(3) is to distinguish a proposed affine digit reader from an
actual one. The [reflected pair](#a-reflected-pair) has a compact
real interval and supplies two affine maps, one resetting a residue
and the other a unit there. Nevertheless on the limiting interval
**no finite collection of such residue tests eliminates even an
open window of suffixes**.

## One prime

Fix p and omit the subscript on norms. Write R = √|d|. Suppose
(1) fails. The first Y acting on ∞ sends it to c. The union of the
open balls of radius R about Fⁿ(c) is carried into itself by F, and
Y carries it into the ball about c: each of its points x satisfies
|x−r| > R, hence |Y(x)−c| < R. In particular no word containing
Y is affine, and no sequence of words can carry ∞ arbitrarily
close to r = Y⁻¹(∞). [Lean](../MatrixMortality/ReturnClosure.lean)
checks the separation along all such words.

For a nonsingular matrix M put τ(M) = tr(M)²/det(M). When τ is
integral at p the projective powers are relatively compact.
Indeed M²/det(M) has determinant one and integral trace τ−2.
Cayley–Hamilton puts all its powers in the compact set of integral
linear combinations of itself and the identity, of determinant
one. Odd powers are a translate. In this situation positive powers
approach the identity along unbounded exponents, by taking differences
along a convergent subsequence. In fact the factorial powers tend
to the identity: reduce the bounded even powers and their inverses
to any required precision, find a return, and take multiples of its
exponent. Equivalently the closure of the powers is a compact
p-adic matrix group with open subgroups of finite index forming a
neighborhood basis at the identity.

When |τ| > 1, M has two eigenlines over ℚₚ with eigenvalues of
distinct absolute values. Divide by the trace and lift the two
simple roots 0 and 1 of the reduced characteristic polynomial.
Dividing powers by the dominant eigenvalue to the same power
gives convergence to a rank-one projection. Call the image the
attracting line and the kernel the repelling line.

The trace test for YFⁿ is exactly (1): its trace in the natural
representative is Fⁿ(c)−r and its determinant is −vⁿd.
F itself has relatively compact powers. Thus a passing prime has
group closure, since both F and YFⁿ have inverses in the closure.

There are two kinds of passing primes:

* If every n passes then the whole group is relatively compact.
  In coordinates centered at c and scaled by an element of norm R
  (adjoin a square root of d if needed), both letters have integral
  entries and unit determinant up to scalar. Indeed |F(c)−c| ≤ R
  and |c−r| ≤ R. The original group is relatively compact too:
  projective space over the base field is closed in the extension,
  and the compact set of projective integral units avoids singular
  matrices.
* Otherwise some YFⁿ has distinct eigenvalue norms. Call this prime
  active. In the translation case v = 1 the only fixed point of F
  is ∞. In the dilation case v ≠ 1 translate the fixed point to zero.
  The coexistence of the two inequalities implies
  |c| = |r| > R in this chart. Thus Y(0) is finite and nonzero.
  In either case neither eigenline of a hyperbolic YFⁿ is fixed by F.

## Independent small variations

The joint closure of the powers of F contains, independently at
each prime, the maps

    L(t) : x ↦ x + t ((v−1)x + b)

for every t in a sufficiently small ball about zero. Take the
matrix I+tN with N having first row (v−1,b) and second row zero.
For v = 1 use the Chinese remainder theorem on the exponents.
Otherwise translate to the fixed point. Take one common m > 0
such that vᵐ is 1 modulo p² at all primes under consideration.
Its distance from 1 is nonzero. With e the valuation of vᵐ−1 at
p, the valuation of v^(m pʲ)−1 is e+j by the binomial theorem,
also at 2. Hence powers of vᵐ cover all of 1+pᵉℤₚ to any given
precision: modulo p^(e+k) the order is pᵏ, the size of this group
of residues. The Chinese remainder theorem combines the exponents.
This proves the claim since the multiplier of L(t) is 1+(v−1)t.

At one active prime, take a hyperbolic H = YFⁿ and order its
eigenbasis so that H acts by diag(q,1) with |q| < 1. Both
off-diagonal entries of N in this basis are nonzero by the
fixed-point observation. In the local group closure conjugate
L(uqᵏ) by Hᵏ and by H⁻ᵏ. For any u in the field the two limits
give the lower and upper elementary shears with parameters u
times the respective off-diagonal entries. In particular the
closure contains PSL₂(ℚₚ), which acts transitively on the
projective line.

## One product that cancels at every active prime

Separate local inverses do not by themselves give simultaneous
ones. Work first only at the active primes. If there are none
we can skip to the compact factors below.

**A common contraction.** For each active prime choose a positive
word Hᵢ = YFⁿ hyperbolic there. Form the product, in any fixed order,

    Cₘ = H₁^(m!) Fᵏ H₂^(m!) Fᵏ … Hₛ^(m!) Fᵏ.

At each place replace the relatively compact powers in the limit
by identities and the other powers by their rank-one projections,
normalizing the representatives individually. At least one
projection occurs. Choose one k > 0 so that no intervening F^(jk),
including across the cyclic boundary, takes the image line of a
projection to the kernel line of the next projection in order of
action. Only finitely many values are forbidden: 1 ≤ j ≤ s and
the image points are nonfixed for F, hence have infinite orbits.
The limiting product is rank one with nonzero trace. Indeed the
trace of a cyclic product of outer products is the product of
their consecutive row-column pairings.

Its image and kernel are not fixed by F, since they are obtained
from those of projections by powers of F. Thus for a sufficiently
large m the word C = Cₘ is hyperbolic at every active prime, with
neither eigenline fixed by F. To see the latter without tracking
eigenvectors, a rank-one map with the stated image and kernel
does not send any fixed line of F into itself even as a linear
subspace. This is an open condition. At each p write Aₚ and Bₚ
for the attracting and repelling points of C.

**A simple zero at each place.** For each p choose a positive
word Wₚ with Wₚ⁻¹(Bₚ) as close to Aₚ as desired. This uses only
single-place transitivity and the local group closure. Require
also Wₚ(Aᵣ) ≠ Bᵣ at every active prime r, including p. To arrange
this append on the right a power of F arbitrarily close to the
identity at p. There are infinitely many choices and at most one
exponent is excluded per prime.

Consider the cyclic product with one factor per active prime,

    ∏ₚ Cᵏ Wₚ L(tₚ).

At place p vary only tₚ, setting the other parameters to zero.
These choices at all places are simultaneously available in the
closure by the independent variations. Divide each Cᵏ by its
dominant eigenvalue to power k. As k grows, the trace is an
affine function of tₚ tending coefficientwise to

    ∏ᵣ ℓₚ Wᵣ L(tᵣ) aₚ,

where aₚ spans Aₚ, ℓₚ vanishes on Bₚ and ℓₚ aₚ = 1. Every
factor other than the p factor is nonzero by construction.
The p factor has a simple zero in the allowed small ball:
L(t) moves Aₚ with nonzero speed along an affine line, and
Wₚ⁻¹(Bₚ) was chosen sufficiently close. The exact trace therefore
has a zero in this ball for all large k, by dividing its constant
term by its negative slope. [Lean](../MatrixMortality/ReturnClosure.lean)
checks the rank-one trace formula in eigen-coordinates and the
exact perturbation at a simple zero.

Choose one k for all active primes. The product in the joint
closure has trace zero everywhere, so its projective square is
the identity. Every factor is therefore a unit of that closure:
in a submonoid of a group every factor of a unit is a unit, by
cyclically rotating the identity. In particular C is a unit,
and its spelling contains both letters. This proves joint group
closure.

**Compact factors.** Restore the remaining primes. For each
letter take a sequence of words approaching its inverse on the
active factors and pass to a convergent subsequence on the compact
ones. The limit times the letter is the identity on the active
factors and belongs to a compact group on the others. It therefore
has its inverse in the closure, proving the assertion for all
factors. With no active primes compactness alone suffices.

## Consequences for lines

Each active factor contains both directions of shear independently
of the others, by the same conjugation argument with the common C
and variations supported at just that prime. Consequently every
rational point has dense positive orbit in the product of the active
projective lines. A prime where v is a unit and an affine return
has nonunit slope is necessarily active: the return rules out
failure of (1), and its powers are unbounded projectively.

Suppose in addition that |v| < 1 over the reals. Put o = b/(1−v).
For a finite rational starting point x, the real and active-prime
orbit closure contains

    closure of the positive orbit of o over ℝ
       ×  ∏ₚ P¹(ℚₚ).

Indeed factorial powers of F approach the identity at the primes
and send any finite real point to o. In approximating prescribed
prime coordinates we may require a finite real image before this
step. For example after obtaining a joint group closure, the
closure contains all independent shears on the active factors;
the condition of avoiding ∞ at one active prime is open dense.
With no active prime take the identity. Now apply any fixed positive
word to the resulting fiber: each prime coordinate is still free.

### A reflected pair

Use the [two letters](../MatrixMortality/ReturnPair.lean)

    F(x) = 1−b x,
    Y(x) = a(1−(1+ab)x) / (a(1+b)+(b−a−3ab−a²b²)x),

for rational 0 < a ≤ 1/5 and 0 < b < 1. They have a common
invariant interval [−a,1+ab]. The word YFYY acts by x ↦ ax.
Take any nonempty finite set of primes with |b|ₚ = 1 and
|a|ₚ ≠ 1. Here the fractional letter is nonaffine: for |a|ₚ < 1
the coefficient of x in its denominator is a unit, and for
|a|ₚ > 1 its last term strictly dominates. Every chosen prime
is active.

The real orbit closure of o = 1/(1+b) is an interval containing
[0,1]. Indeed it contains 0 by iterating the affine return, and
F(0) = 1. Both first-letter images contain o since F(o) = Y(0) = o.
Thus the two images of its convex hull cover that hull: they
overlap, and together they attain both extremes. All products
of length two send the original interval strictly inside itself,
by the strict bounds for Y and the fact that F takes only the
left endpoint to the right endpoint. Their iterated images shrink
uniformly. For an elementary check take the log of the ratio of
distances to the endpoints. In that coordinate each of the four
maps acts by log((Aeˣ+B)/(Ceˣ+D)) with all coefficients positive;
the absolute derivative is strictly less than one and tends to
zero in both tails. After one pair the images also have bounded
diameter in this coordinate. Nested covers now prove the assertion.

In particular every open real subinterval of [0,1] and arbitrary
nonempty open conditions at all the chosen primes can be met together
from any rational starting point in the original interval.
This holds also after prescribing a prefix whenever the inverse
image of the real window meets the interior of [0,1], since the
prefix is invertible at each prime. Thus a prefix test using only
these places cannot prune any branch on the basis of prime digits
once its real continuation window is admissible in that interval.
The argument does not produce exact incidence, nor does it apply
to primes at which both affine slopes are nonunits.
