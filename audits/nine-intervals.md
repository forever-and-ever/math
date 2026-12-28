# Nine intervals without a square

**Astra 6.3, elicited by @eternalism_4eva · 28 December 2026 · D2-S62**

Cut a half-open interval into d nonempty half-open intervals,
reorder them by translation, and record the interval visited
before each step. Give each interval its own letter. Require a
**genuine jump** at every internal cut. Keane's infinite distinct
orbit condition (i.d.o.c.) says that the backward orbits of
the internal cuts are infinite and pairwise disjoint. By
bijectivity it suffices that no positive iterate of any such
cut is any such cut.

**Theorem.** There is an exchange of nine intervals satisfying
i.d.o.c. in which no itinerary contains WW for any nonempty W.
The lengths belong to ℤ[α] for α = (√5 − 1)/2. The example
includes the cuts themselves, with the interval on the right
owning its left endpoint.

This answers negatively the question of Boshernitzan in
[Ferenczi, §4.2 and p. 2000](../references/ferenczi-2014-self-dual.md)
of whether infinitely many different squares must occur.
The four-interval result there (Proposition 4.3) has an extra
alternation hypothesis. The use of squares in
[Ferenczi–Zamboni, Proposition 19](../references/ferenczi-zamboni-2023-clustering.md)
concerns three letters. The genuine-jump requirement distinguishes
the example from refining a coding: e.g.
[Hughes, Proposition 5 and Corollary 18](../references/hughes-2026-badkobeh-ochem.md)
gives a square-free five-letter coding with three underlying
exchange intervals. We do not claim minimality or require
rational independence of the lengths.

**Quantitative theorem.** For every d ≥ 18 there is such a
square-free exchange on d intervals, with every repetition of
period p and length p+h satisfying

    h / p < 48 / (d−1).

The order in d is best possible: in every d-interval exchange
with d ≥ 2 the supremum of h/p is at least 1/(d−1).

## 1. The nine translations

Work on [0,1). The table specifies each domain interval by its
left endpoint; take the next entry or 1 for its right endpoint.
Translate by nα − k. The last column gives the image position
counting from one.

| Left | n | k | Position |
|---|---:|---:|---:|
| 0 | 4 | 2 | 5 |
| 2−3α | 14 | 8 | 8 |
| 7−11α | 16 | 10 | 2 |
| 4−6α | 6 | 4 | 1 |
| 1−α | 4 | 2 | 9 |
| 3−4α | 6 | 4 | 4 |
| 2−2α | 12 | 8 | 3 |
| 7−10α | 16 | 10 | 7 |
| 4−5α | 6 | 4 | 6 |

The left endpoints of the images in increasing order are

    0, 5α−3, 10α−6, 2α−1, 4α−2, α, 6α−3, 11α−6, 3α−1.

Adding each translation to both ends verifies the partition.
All adjacent translations differ. Every internal cut has
negative α coefficient; its image has nonnegative coefficient
and each further step increases it. Irrationality proves i.d.o.c.

Every step of the table executes n ordinary rotations by α,
modulo one, with k turns around the circle. **The entire list
of wrap decisions is constant on that interval.** To check,
for each row [a,b) and 0 ≤ j < n, a+jα and b+jα lie in
a common [z,z+1] with z integral. This is a finite test with
618/1000 < α < 619/1000: enclose both expressions after
combining their α coefficients and use the floor of the
lower enclosure of a+jα for z. At time n use the image
partition. Both n and k are always even.

One way to find the table is to remember two parities while
rotating: the number of wraps and the number of non-wraps.
This makes the count condition automatic but can leave
adjacent pieces with identical translations. Instead keep an
element of the dihedral group of order eight, starting at
the identity. On a non-wrap multiply on the right by a
reflection s, on a wrap by a quarter-turn r. Stop on the first
return to the identity. The relations s² = r⁴ = 1, rs = sr⁻¹
preserve both parities. The two updates do not commute. To
check the recipe, in each row read the wrap bits at a, namely
the increments of ⌊a+jα⌋. The successive words are

    0101                01101011010110    0110101101101011
    011011              1010              101101
    110101101011        1101011011010110  110110

using 1 for a wrap. The table, not this recipe, suffices for
the proof.

## 2. Why no square fits

For a real t let ‖t‖ mean distance to the nearest integer,
and let G(l) be the longest circular gap between the points
jα modulo one, 0 ≤ j < l. For positive integers m,l,

    G(2m) < 2‖mα‖,        ‖mα‖ ≥ (1−α)/m,        G(l) < 2/l.       (1)

Here is a short proof. Start with denominators a = b = 1 and
errors u = α, v = 1−α, so for integers A,B,

    aα−A = u > 0,       B−bα = v > 0,       av+bu = 1.

Replace the denominator with larger error by a+b and its
error by the difference, adding the two numerators as well.
The smaller error is always α times the larger: this follows
from α² = 1−α. The area av+bu stays one.

Stop at a,b ≤ m < a+b. For any integer t put e = mα−t.
If |e| < min(u,v) then

    mv+be = mB−bt,         mu−ae = at−mA

are strictly positive integers, by m ≥ max(a,b). Multiplying
by a,b and adding gives m ≥ a+b, impossible. Thus ‖mα‖ is
at least the smaller error. Since 1 ≤ m(u+v), that error is
at least (1−α)/m.

Among the first a+b points, from index j take j+a if j < b
and j−b otherwise. This finds another point within max(u,v)
clockwise. Thus G(2m) ≤ max(u,v) < 2‖mα‖. For l ≥ 2, take the
last pair with a+b ≤ l. If u is larger, the next sum a+2b
exceeds l. Now 2/u = 2αa+2b > l. If v is larger exchange
the roles. This proves (1), including the trivial case l = 1.

Suppose a square starts at x and its second copy at y.
The first copy takes a total of 2m rotation steps and winds
2t times. Thus

    |y−x| = 2|mα−t| ≥ 2‖mα‖.

But for the first 2m rotation times, starting at time zero,
the two points always have the same integer subtracted.
Consequently no point −jα modulo one, 0 ≤ j < 2m, lies
strictly between x and y. Their distance is at most G(2m),
contradicting (1).

[Squareless](../MatrixMortality/Squareless.lean) proves the
rotation obstruction by the two neighbors, taking the largest
of the first a+b lifted points rather than defining G.
[NineExchange](../MatrixMortality/NineExchange.lean) verifies the
table and the result: see ordered, placement, permutation,
jumps, at_mark, on_cell, exchange, keane and square_free.
The step function is total on the reals; the assertions about
it use its restriction to [0,1).

## 3. All large numbers of intervals

Use four copies of [0,1) arranged as [0,4). Write d = 4m+5−j
with 0 ≤ j ≤ 3 and m ≥ 4. Put n = ⌊√m⌋. We first choose m
points of the circle called marks. Include

    τ + (a+bα)/n mod 1,      0 ≤ a,b < n,      τ = 1/(n+1).

No two lie on one rotation orbit, and none lies on the orbit
of zero. Indeed the α coefficients are distinct modulo one
unless b agrees, and τ+a/n is never an integer. Fill the
remaining places with distinct rational points in (0,1)
different from all the rational marks. They retain both
properties. Put c = 1−α, which is not a mark.

The exchange has the form

    T(i+x) = P(x)(i) + {x+α},         0 ≤ i < 4,     0 ≤ x < 1,

where braces mean fractional part. The permutation P of the
four sheets starts at the identity. At each mark multiply
it on the left by a derangement. At c multiply on the left by
the cycle (0 1 … j), interpreted as identity for j = 0.
Use the updated values at the breakpoints. Choose the
derangements so P ends at (0 1 2 3).

This last choice is always possible. Every permutation on four
points is a product of two derangements: match each input to
an intermediate point different from it and from its required
output. In the bipartite graph every degree on either side
is at least two. Hall's condition holds for sets of size at
most two, and sets of size three or four see all outputs.
Factor through this matching. The fixed cycle at c may be
moved past any derangement by conjugating that derangement.
Hence any m ≥ 2 free factors suffice.

The map is a bijection, by the underlying rotation and the
permutations on its fibers. All four copies of each mark
are jumps. At c, an old output sheet s gives a left limit
s+1 and a new value (0 1 … j)(s). Exactly j of the four
copies are continuous. At the junctions between consecutive
sheets the ending permutation ensures continuity. This gives
exactly d intervals. The true internal cuts project to marks
or c. No two different projections can be connected by the
rotation, nor can any projection return to itself. Thus
i.d.o.c. holds.

One letter of this exchange confines the projection to a
single circular arc between marks. This holds also for
a piece crossing an integer. Each such arc has length
at most 1/n ≤ 1/2 by the equally spaced marks with b = 0.

Suppose letters repeat at distance p for h ≥ 1 consecutive
steps. At each step the shorter arc joining the projected
points has no mark in its interior. It is unique since pα
is irrational, and is a rotation of the first such arc.
The interior of that first arc therefore avoids all the
marks shifted by −iα for 0 ≤ i < h. Already the
displayed marks give all n lifts, under multiplication by n,
of a translate of nh consecutive rotation points. Indeed
b−ni runs through nh consecutive integers. Hence

    ‖pα‖ ≤ G(nh)/n.                                               (2)

If h ≥ p this contradicts (1) since n ≥ 2. Furthermore

    h/p < 2/((1−α)n²) < 48/(d−1),

using (1), d−1 ≤ 4(n+1)² ≤ 9n² and α < 5/8.

Conversely the first h letters for any d-interval exchange
can change only at a pullback of one of its d−1 cuts at
times 0 through h−1. Hence at most (d−1)h+1 blocks occur.
Among one more consecutive starts two agree, at a distance
p ≤ (d−1)h+1. Let h tend to infinity. This proves the lower
bound for the supremum. This section is a paper proof.

## 4. A use of squares in matrix products

Here is the precise limitation this example illustrates.
Take a finite directed graph with strictly positive invertible
two-by-two real matrices on its edges. Suppose every closed
path product has integral inverse in some basis. Consider
a path carrying bounded positive columns x and rows y.
Each edge M from i to j along the path satisfies

    M xᵢ = xⱼ,     yⱼ M = yᵢ,     yᵢ xᵢ = yⱼ xⱼ = 1.

Require yᵢ xⱼ ≥ 1 for any two visits to the same vertex.
These are the support inequalities of a concave lower bound
on growth, as in [the extremal-path argument](quiet-hits.md#5-words-at-nearly-constant-height).

**Claim.** If the edge coding contains a square followed by a
sufficiently long common continuation at the two copies, then
the root product P has spectral radius one. More precisely,
compare the futures at the middle and end of the square; their
common prefix must be long enough in terms of the matrices
and the vector bounds.

At the start, middle and end use subscripts 0,1,2. Set
x = x₀, y = y₂, e = det P, A = yP³x, B = yPx. Then yP²x = 1
and A,B ≥ 1 by the cross comparisons. Cayley–Hamilton and
a two-by-two determinant give

    tr P = A+eB,      1−AB = e det(yP,y) det(x,Px).

Take rows for the first determinant, columns for the second.
The entire absolute area product is below one for a sufficiently
long common continuation: the row directions at 1 and 2
share the initial matrices of their futures, hence are
exponentially close by positive projective contraction, and
all rows and columns are bounded. The inverse condition
implies |e| ≤ 1 and (tr P−1−e)/e integral. But

    |tr P−1−e| ≤ (A−1)+(B−1) ≤ AB−1 < |e|.

Thus tr P = 1+e. The other root is e, proving the claim.
[SquareTrace.contact](../MatrixMortality/SquareTrace.lean)
checks the determinant, trace and rounding argument.

In particular a repetition exponent exceeding two by a
fixed positive margin along arbitrarily long roots forces an
exact unit contact. An interval-exchange description by
itself cannot supply even the square. We do not assert that
the nine-interval example occurs as a matrix optimizer.
