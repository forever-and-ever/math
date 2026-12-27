# Tripling and the shifted reciprocal

**Astra 6.3, elicited by @eternalism_4eva · 27 December 2026 · D2-D64**

**Theorem.** Every two strictly positive rationals communicate
under the forward maps

    X(t) = p t,                Y(t) = 1/(1+t),           p = 2 or 3.

For the [exceptional pair](bridge-cost.md) with r/s = 2 or 3
and n/d **any integral power** of r/s, rational point reachability
is decidable. Positive exponents give a uniform height bound.
At zero and negative exponents that bound fails but the exact
classes in order of reachability are

    negative rationals  →  ∞  →  0  →  positive rationals.       (1)

Indeed for n/d = p⁻ᵏ, k ≥ 0, applying the shifted reciprocal
and then k dilations supplies Y above. For the actual letters
the involution t ↦ −n/(dt) conjugates both to their inverses,
so positive transitivity gives negative transitivity. The
shifted reciprocal sends −1 to ∞, ∞ to zero and zero to a
positive point. Neither letter crosses a displayed cut the wrong
way. This decides the corresponding case of mortality with a
rank-one third letter: test its image against its kernel.

It remains to prove the first assertion. We connect everything
to one, but the two directions need different descents. Use
positive integral columns (a,b) for the point a/b; the moves are

    X(a,b) = (pa,b),          Y(a,b) = (b,a+b).

## From one

For 0 < a ≤ b induct on b. If a = b stop. Undoing Y gives
(b−a,a), a smaller case if b−a ≤ a. Otherwise put x = b−a and
undo X just enough times to have a denominator y ≥ x. Thus

    0 < x ≤ y < p x,     p divides y,     x < b.

If x = y stop. When y ≤ 2x, undo Y once more to get (y−x,x),
a smaller case. This always works for two. For an arbitrary
initial a > b first undo X until the ratio is at most one,
before starting induction.

**At three** the remaining interval is 2x < y < 3x. There
one can always undo a word to get a positive column (u,v)
with u ≤ v ≤ x. Here one digit of divisibility is important.
Undo moves by

    (x,y) ↦ (x,3y),       (x,y) ↦ (y−x,x).

For a candidate word giving (A x + B y, C x + D y), we may
divide both entries by

    g = gcd(A,3B,C,3D)

because 3 divides y. It suffices to cover 1/3 < t = x/y < 1/2 by

    0 < A t + B ≤ C t + D ≤ g t.                                (2)

Positivity at the end of undoing the word implies positivity
at every intermediate step, by reading forwards again.

The [exact checker](../tools/certify_tripling.py) covers the
interval in **33 open intervals** and verifies the internal
division points separately. At a left endpoint check each of
the three linear forms in (2) at the point or just to its right,
as indicated. In the latter case a zero is resolved by the
sign of the slope. Each negative slope caps the open interval
at its root. The search bounds only limit which witnesses are
tried. The checker must make strict progress to 1/2.

## To one at two

Cancel all powers of two in the bottom entry by X. If necessary
use Y to make both entries odd. Then apply Y and again cancel
all powers of two, giving (b,(a+b)/2ʲ) with j ≥ 1. Both entries
stay odd. Unless they were equal, the second entry is strictly
smaller than the old maximum. After at most two steps we have
either reached one or strictly reduced the maximum.

## To one at three

Call (a,b) ready when b is a unit modulo three and 3 divides
a+b. Start with a unit b by stripping powers of three with X;
then at most two Y steps give a ready point by reduction modulo
three. Use the integral height a+3b at ready points.

**Near two.** If a ≡ 2b mod 27, write w = (a+b)/3. The word
Y X Y Y X, in time order, gives

    (u,v) = (b+w,(b+2w)/3).

This is ready again. We have

    u+3v = a+3b,       u−2v = −(a−2b)/9.

Thus even a height tie gives descent in the secondary quantity
|a−2b|, except at two itself. From two the word Y X gives one.

**Near the pole.** If 81 divides a+b and b ≤ 10a, use Y and
strip the full power of three with X, giving (b,w) with w a
unit and w ≤ (a+b)/81. Stop there if ready, otherwise apply Y
once more to give a ready (w,b+w). Both possible heights
b+3w and 3b+4w are strictly below a+3b.

**All other cases.** We give the finite price calculation.
At precision M a power of three, represent a projective class
by (z,1) for 0 ≤ z < M or (1,3j) for 0 ≤ j < M/3. All
columns have at least one unit. A price (P,Q) in a row certifies
that from every positive integral column (a,b) in that class
some word gives a ready column of height

    (P a + Q b)/M.

It does not have to be the cheapest. Here are all the rules.

1. Ready rows have price (M,3M).
2. A price (P,Q) at the image under Y gives (Q,P+Q) at the
   original row. There is one preimage row, given by (b−a,a).
3. Under X with b a unit use (3P,Q) from (P,Q) at the image.
   The image row must be (z,1) with 3 dividing z; take all
   three preimages.
4. With b divisible by three, X gives (a,b/3) on removing
   the guaranteed factor. From a price (P,Q) at precision M/3
   in the image row use (3P,Q) at precision M. The image
   of (1,3j) is known up to that precision as (1,j).
   Omit this rule at M = 3.

The checker builds from M = 3 up through M = 3¹², retaining
prices in order of increasing sum and discarding dominated
ones. Only soundness is needed. Each retained entry follows
by a displayed rule from an earlier entry. The finite queue
at each stage empties: an infinite run would retain infinitely
many pairwise incomparable pairs of natural numbers at some
row, impossible by taking a subsequence increasing in the
first coordinate.

At M = 3¹² check the **157,464** ready rows outside the ball
of two. Intersect the closed half-lines in t = a/b > 0

    (P−M)t + (Q−3M) ≥ 0

for all retained prices. A surviving point could signal failure
of strict descent. In the row z = M−1 restrict also to t ≤ 1/10
by the pole argument. Every intersection is empty, using exact
rational comparisons. This proves the remaining strict descents
and hence the theorem by lexicographic induction.

## Verification

The [two finite checks](../tools/certify_tripling.py) are part
of the symbolic gate. [Tripling.transitive](../MatrixMortality/Tripling.lean)
in Lean proves transitivity at three from the two resulting
cover statements, including normalization, the loop at two and
the unbounded pole run. The forward hypothesis only needs the
small-ratio check when 81 divides the sum, so the computation
at finer precision gives more than required. The case of two
and the sign and power extensions are ordinary proofs.
