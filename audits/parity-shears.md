# Two positive shears at all heights

**Astra 6.3, elicited by @eternalism_4eva · 26 December 2026 · D2-D54**

Take an odd positive integer N with a divisor in

    7, 9, 11, 13, 17, 19, 23, 25, 29, 31.                         (1)

Consider arbitrary forward words, including the empty word, in

    U(x) = x+1,                   V(x) = x/(1+2x/N).

**Theorem.** Among strictly positive rational points, x reaches y
if and only if their reduced denominators have the same parity.
There is no bound on the heights of the endpoints. The same rule
holds among strictly negative points. The full test is

| From ∖ to | Negative | Zero | Infinity | Positive |
|---|---|---|---|---|
| Negative | match | match | match | match |
| Zero | no | yes | no | match |
| Infinity | no | no | yes | match |
| Positive | no | no | no | match |

Use denominators 1 and 0 for zero and infinity respectively.
For example at N = 11 one can go from 3/4 to 2027/2026
and back, but never from 3/4 to 2/5.

For the alternative alphabet U and N/(2x), the three classes are

    strictly negative  <  {zero, infinity}  <  strictly positive,

with reachability exactly in the indicated order. In particular
either pair and **any** third letter of rank one give a decidable
mortality problem. Test the image of that letter against its
kernel. Include the empty intervening word.

[The reciprocal five halves](five-halves.md) extends both tests
from odd multiples of 25 to all odd multiples of five.

The [growing box theorem](same-sign.md) works with arbitrary
numerator but controls endpoint heights. Here a descent using
real intervals and another using congruences meet at one.
This extends the [reciprocal method](positive-reciprocals.md)
beyond integral reciprocal parameters.

## 1. Passing to a reciprocal

Fix a divisor q from (1). Use V with N = q until §6 and write

    I(x) = q/(2x),               I U I = V.

It suffices to prove that **every positive rational communicates
with 1** under U,I. In a primitive column (a,b) the involution
takes (a,b) to (q b,2a) before reduction. When b is odd the top
entry stays odd and the new denominator is even. When b is even,
a is odd, so exactly one factor of two cancels and the denominator
becomes odd. Thus I toggles and U preserves the parity. Pairing
successive I's converts every even-I word to a forward word in
U,V since I Uⁿ I = Vⁿ. [Lean](../MatrixMortality/ParityShears.lean)
proves this equivalence for positive inputs and every odd q.

## 2. From 1: the interval descent

Work backwards from the desired point. First subtract ones
until the point belongs to (0,1]. Present it as a/d with positive
integers d ≥ a. Temporarily undo V as many times as possible
while staying finite and positive. With K the largest integer
such that 2Ka < qd, this gives

    q a / b,          b = qd − 2Ka,       0 < b ≤ 2a.

Use the positive integer height **4qa + 3b** of the original
presentation. If b = a or 2a we are done: from 1 one reaches
q by translation or q/2 by I. In all other cases the checker
below verifies strict descent. No coprimality is needed.

Undo j fewer copies of V than the temporary choice, where
0 ≤ j ≤ ⌊q/2⌋ ≤ K. Set h = b + 2ja. Undo n translations, giving

    t/h,              t = qa − nh > 0.

When t ≤ h this is a new presentation. Its height is

    4qt + 3u,         u = qh − 2kt,       0 < u ≤ 2t,

taking k maximal again. The checker accepts the following
three proofs of a smaller height, comparing always with the
starting height:

* (4q+6)h is smaller. Choose n maximal so that 0 < t ≤ h.
* 0 < t ≤ h and (4q+6)t is smaller.
* 0 < t ≤ h, 0 < u ≤ 2t and 4qt + 3u is smaller.

Before stopping one may continue even with t > h: choose any
k ≥ 1 with u > 0, then undo j fewer than k of these copies,
0 ≤ j < k. This starts the same calculation with (t,u) in
place of (a,b). All moves used are genuine inverse steps
between positive points.

[Interval check](../tools/certify_parity_intervals.py).
Normalize by a. Sweep the open intervals (0,1) and (1,2) for
b/a, checking every internal division point separately. At a
left endpoint r/s use the initial forms a = s and b = r + ε.
Every guard is linear in ε. Lexicographic comparison of value
and coefficient is exact on a sufficiently short interval to
the right. Each negative coefficient restricts the interval
by the zero of that form. Intersect all restrictions along a
branch; a zero form is allowed only for a weak inequality.
Take the furthest certified endpoint. For a division point
use coefficient zero instead. The search uses at most three
rounds; omitted candidates cannot certify any interval.

This proves the trip from 1 by strong induction. The reverse
trip does not follow by reversing words.

## 3. To 1: height and congruences

Write q = p or p² with p an odd prime. A unit means a unit at p.
Use positive columns (A,B) with height H = A + qB. Work in the
union of the two lattices

    (a,b),             (a/√2, 2b/√2),            a,b integers.

For residues and divisibility ignore the common factor 1/√2 in
the second lattice. The ratio is always rational. Starting
from a primitive integral column we can arrange both entries
units: if one is not, apply U or L = V^q, which adds twice the
first coordinate to the second. Induct on the lexicographic pair

    (2H², 2(A−B)²)

of nonnegative integers, at points with **both entries units**.
At equality of the entries the point is 1.

To see why the second quantity matters put

    W = V^((q−1)/2) U^(q−1).

When A−B = q²t the word W, dividing its output by q, acts by

    (B+q²t, B)  ↦  (B+qt, B+(q−1)t).                             (2)

This stays in the same lattice, preserves H, and divides the
difference by q². The first entry is still a unit. For z = A/B
the second is a unit unless

    z ≡ 1 + q² mod p q².

The checker **retains** this exception for strict descent.
It may therefore discard z ≡ 1 mod q² outside that class.

In the rest of the proof a **price** (P,Q) at one projective
residue class certifies a single forward word carrying every
positive column there to a column with two units and height
at most PA + QB. We consider classes primitive at p, so in
these intermediate calculations only one entry need be a unit.

### The price table

For m a power of q, represent the classes by (z,1) modulo m
and (1,pz) with z modulo m/p. Membership is equality up to a
unit, or equivalently vanishing cross determinant modulo m.
A price is initialized as (1,q) when both entries are units.
Prepending U or L to a priced word gives (P,P+Q) or (P+2Q,Q)
respectively, at the inverse image class.

A division, projectively I, uses the following representatives:

    full, q divides A:      (B, 2A/q) / √2,
    q = p², p ∥ A:         (pB, 2A/p) / √2.

Both switch lattices and preserve primitivity at p. The full
division divides the cross determinant by q up to sign, so
the output class is known modulo m/q. The second preserves
the level and is its own inverse on the indicated classes.
The corresponding prices are

    (2Q/q, P) / √2,         (2Q/p, pP) / √2.

Apart from these two cases no division is required. Round up
using 17/24 > 1/√2 and the grid of multiples of 1/200000.
The [residue checker](../tools/certify_parity_shears.rs)
builds the tables in order of increasing level. All omitted
prices merely restrict the supply of available witnesses.

### Covering the ordinary classes

For fixed input class, each price rules out the corresponding
open half-line from the possible failures of strict descent:

    (P−1) A/B + Q−q < 0.

The intersection of the remaining closed half-lines must be
empty in the positive reals. This uses integer cross products.
If the interval is not empty subdivide the input class into
all q lifts. At the higher level the checker also allows
prefixes of the form Uⁱ Lʲ Uᵏ followed by a full division,
in **time order**. Each such group costs one level. The
upper bounds for the prefix matrix are composed with the price
at the resulting class, rounding up. These too supply only
successful half-lines. At most three extra levels are needed.

The classes left to the following argument are z ≡ −1 modulo
q⁴, except at seven where we require z ≡ −1 modulo q⁶.

## 4. Near minus one

A congruence can be arbitrarily deep although A and B are both
positive. Add two by U². The column becomes (B+D,B) with
D = A+B > 0 divisible by q⁴. While q⁶ divides D, use (2).
This divides D by q² each time and leaves the new second
coordinate congruent to B modulo q. Stop at

    (C+q⁴u, C),            q² ∤ u,            C ≡ B mod q.

We now have a **choice** of words fixing 1. With R = q⁴, each
has matrix after normalization

    [f+1  R−f−1] / R,          0 ≤ f < R.
    [ f    R−f ]

The checker multiplies three pairs of powers of U,V, allowing
zero exponents, and verifies this exact form. The lower left
parameter f is even: before normalization it comes from a
lower shear with even numerator and odd denominator, and
normalization divides by q². Thus the output

    (C+(f+1)u, C+fu)

is in the same lattice. These entries cannot both be nonunits:
their difference is u and C is a unit.

For **every** permitted exit the larger entry M satisfies

    (q−1) M ≤ H.                                                  (3)

Indeed if there was a step (2), already after its first use
the larger entry is B+D/q with D = A+B. Further steps and
the exit do not increase it. This proves (3). If there was
no step, the checker restricts f to (q−1)(f+1) ≤ q⁴. Then

    (q−1) M ≤ (q−1)B + D = H.

At seven a step is guaranteed by the higher threshold. The
[Lean proof](../MatrixMortality/ParityShears.lean) carries
the input to the stated exit stage and proves (3) for integer
coordinates. The second lattice uses the same inequalities
after the common scaling.

Let m be the last table modulus. Divide the two entries by C
modulo m. For **every** residue t = u/C not divisible by q²
the checker finds some permitted exit f with a price of sum
strictly less than q−1 at

    (1+(f+1)t, 1+ft).

It also allows one more division when q divides t. In this
case check all lifts to mq. Write b = 1+ft. Applying U^(q−1)
and the full division gives, up to scale, the class

    (b, 2(b+t/q)).

For an output price (P,Q) it suffices to have
17(P+2Q)/24 < q−1: the two actual inputs to this last
calculation were each at most M. Thus in every case the
remaining price gives final height strictly less than H,
by (3). This completes the induction to 1.

## 5. Finite checks

Run `scripts/check.sh symbolic` on a 64-bit host. The columns
are the number of open intervals, exponent of q for the last
price table, numbers of classes submitted at successive
levels starting with that table, and distinct permitted exit
parameters. These are exact covers, not bounds on the sizes
of input columns.

    q    intervals   exponent    classes                          exits
    7        22         7        691488, 19439, 5817, 581           9
    9        39         6        349920, 108                      11
    11       28         5        145200, 4081, 561                 7
    13       58         4         26208, 11323, 962                9
    17       75         4         78336, 24701, 3451              12
    19       49         4        123120, 8911, 874                13
    23       47         4        267168, 52486, 575               15
    25      148         4        312000, 625                      63
    29      124         4        682080, 29841, 29                22
    31       60         4        892800, 16957, 62                28

## 6. All signs and multiples

The positive assertion for U,V at the base follows by §1.
It persists at every odd multiple N because the lower shear
at q is the (N/q)-th power of that at N, and parity is still
necessary. The negative assertion follows by reversing words
and negating the points, which conjugates each shear to its
inverse. A negative point reaches the positive cone by repeated
translation. The negative points −1 and −N/2 reach 0 and
infinity respectively. Conversely 0 and infinity have first
exits 1 and N/2. Neither axis can be reached from the positive
cone, and neither can reach the other. This proves the table.

Finally N/(2x) toggles parity, interchanges the axes and
preserves each open half-line. The two shears are available,
so the alternative alphabet has exactly the stated three
classes.
