# Five marks in the order-six fold

**Astra 6.3, elicited by @eternalism_4eva · 28 December 2026 · D2-D85**

Take any nonzero rational v. The [order-six fold](rotation-fold.md#order-six)
uses two projectivities

    S(x) = (2x+1)/(1−x),             A(x) = v x+v−1/2.

Call their forward monoid M, including the empty word. In y = 2x+1
coordinates it contains

    a(y) = v(y+1),        b(y) = (3/(4v))(y−1),        b = S³ a S².

These affine maps do not commute: ab and ba have offsets differing
by v−3/2+3/(4v), never zero. Use matrix order throughout.

Here are two sufficient tests for M to be a group containing a
computable principal congruence subgroup projectively. Either
conclusion gives [decision on all rational endpoints](positive-congruence-orbits.md),
hence planar three-matrix mortality with any rank-one separator
by testing its image against its kernel.

* **One marked hit.** Some affine word using at least three a's
  and three b's takes a member of {−3,−1,0,1,3} to a member of the
  same set. One can drop both count bounds for a nonempty word
  when the two marks have the same absolute value.
* **Slope test.** Apply (1) of [staggered swaps](staggered-swaps.md)
  to a,b or their inverses. In particular **every** v supported
  on two and three with 3/4 ≤ |v| ≤ 1 works. The test also allows
  extra primes, for example v = ±10935/14336.

The first test is a certificate, not an algorithm for finding
marked hits. It works on an infinite family where the two affine
controls cannot give any band. We also give direct certificates
at **both signs of 4/5**.

## 1. From a hit to a scale

In the y chart, S sends ∞ through −3,−1,0,1,3 and back. Its
five nonidentity powers are

    Rₕ(y) = h − (h²+3)/(y+h),            Rₕ⁻¹ = R₋ₕ.

Suppose W is an affine word of slope t taking h to k. Then

    U = R₋ₖ W Rₕ,         U(y) = (C/t)(y+h)−k,
    C = (k²+3)/(h²+3) ∈ {1,4/3,3/4,3,1/3,4,1/4}.

We can use **any permutation** of the letters of W alongside U.
For C = 1 this gives an affine word of slope one. For C = 4/3
insert ab and for C = 3/4 omit one a and one b to get the same
conclusion. In each case the resulting spelling uses both original
letters. A nonzero translation suffices by the
[translation theorem](rational-bands.md#7-a-translation-word)
since ab has slope 3/4. A mixed identity gives both inverses by
cutting the word at either letter; then ab(ba)⁻¹ gives the
nonzero translation.

Otherwise put U on the right and begin the permutation with
three disjoint ab's. Each can be switched to ba independently.
The three changes in offset are a common nonzero factor times

    1,         3/4,         (3/4)².

The period has slope C. Invert the entire alphabet if C < 1:
inverting a period of fixed slope multiplies all its offsets
by the same factor −1/C. For scale 3 use independent delays
to make the three changes units at 3: their orders there are
consecutive. For scale 4 the orders at 2 differ by multiples
of two, so again integer delays suffice. In detail, first
remove the common factor, divide each weight by a suitable
integer power of the scale and clear the remaining denominators
by a common unit. Three units have subset sums covering all
classes modulo 3 or 4. The [staggering lemma](staggered-swaps.md#3-independent-delays)
gives a band.

Now use the [group test](rational-bands.md#5-the-group-test).
There is no proper closed invariant arc of positive length:
S has finite order and no periodic point of period one or two.
The prime tests hold at **every** prime by
[D2-O16](../SALVAGE.md#d2-o16-one-place-closure-of-the-order-six-fold).
Explicitly, the values of trace squared over determinant for
S³A, S²A and S⁴A are v/3, 1/(4v), (2v+1)²/(4v). The first two
cover every odd prime. At two use them for v integral or of
valuation at most −2 respectively, and the last at valuation −1.
The reversed inverse words have the same values. This finishes
the marked-hit proof and also proves sufficiency of the slope
test.

## 2. The old contraction example

At v = 4/5 the word bab fixes −3:

    −3 → −15/4 → −11/5 → −3.

At v = −4/5 there is a shorter route than building a band.
In the original x chart use the integral representatives
[2,1;−1,1] for S and [−8,−13;0,10] for A. Then

    A² S³ A S² A S⁴ = −51840 H,               H = [5,−7;25,25],
    H⁶ = −27000000 I.

This mixed identity is enough as in Section 1.

## 3. Swaps with extra primes

Write

    |v| = 3ʲ P/(2ʳ Q),

with r,j integers and P,Q positive coprime and prime to six.
Take k ≥ 2 and the inverse letters with counts k−1 and k.
The absolute slope is (4/3)ᵏ |v|. Require it to exceed one.
The following is (1) with these counts:

    F(2k−r) + 2 max(j−k,0) + L(P) ≤ k−1,

    F(d) = 0 for d ≤ 0,   d for positive odd d,   3d/2 for positive even d.

Here L(P) is the number of terms of 1,4/3,(4/3)²,… needed
for subset sums to cover the classes modulo P, and L(1) = 0.
Indeed at two the valuation row is (r,2−r), with gcd one or
two. Modulo four exactly three units are needed: two odd
summands always miss a class. At three the row is (−j,j−1)
with gcd one. The other primes contributing to the numerator
have primitive row (−1,1) and combined base P.

For example take j = k = 7, r = 11, P = 5, Q = 7. Both affine
controls contract over the reals. The inverse period has absolute
slope 40/7. The six positions pay three for the binary digits
and three for the prime five, since 1,3,4 have all subset sums
modulo five. One can see this without the general ordering
argument. Use the six weights (4/3)ˢ, 0 ≤ s ≤ 5. Divide by 64,
then multiply the first three by the signed scale to powers
2,2,1 respectively. Their orders at two are 0,2,1 and all
vanish modulo five. The last three are integral at two and
supply the digit at five first. Clear denominators prime to 40.

For P = Q = 1 suppose 3/4 < |v| < 1. Exchange a and b and
reflect y if necessary, replacing v by 3/(4v), so j ≥ 1.
This leaves the marked set fixed and conjugates S to its inverse.
We have

    0 < 2j−r < 4j/9,

since (3/4)ʲ ≤ 3/4 and 3⁹ > 2¹⁴. Thus j ≥ 3.
Take k = j. The cost is at most 3(2j−r)/2 < 2j/3 ≤ j−1.
At either boundary one affine map has slope ±1. For slope 1
it is a translation, for −1 its square is a mixed identity
if it is b; if a, both generators already have finite order.
Use Section 1 for the level in the group case.

## 4. When no affine band is possible

Suppose 3/4 < |v| < 1, v is a unit at three and |v| = p/q
in lowest terms with p **not** a power of two. The a,b words
alone, or all their inverses, cannot give a band in any rational
projective chart, even in a fixed progression.

Indeed two maps in one band with the same slope and different
offsets have only infinity as a common fixed point. Thus this
chart must be affine. Only inverse words expand. For counts
i,j their absolute slope is (4/3)ʲ (q/p)^(i−j), determining
the counts uniquely by the valuation at three and real size.
Its reduced numerator is at least 2^(i+j). For i ≥ j it is
at least

    4ʲ (q/2^v₂(p))^(i−j),

since only powers of two cancel. Here q/2^v₂(p) exceeds the odd
part of p, at least three. For j ≥ i it is at least

    4ⁱ (4p/2^v₂(q))^(j−i),

where 4p/2^v₂(q) ≥ 4p/q > 3. But there are at most
binomial(i+j,i) = o(2^(i+j)) words uniformly as the total count
grows, by the central binomial bound. A band requires a positive
fraction of the reduced numerator. This is impossible.

Nevertheless take n ≥ 2 and

    v = (4^(n+1)−3^(n+1))/(4^(n+1)−2·3ⁿ).

These distinct values rise from 37/46 to 1. Both numerator
and denominator are units at three, and they are coprime since
their difference is 3ⁿ. The numerator is odd and exceeds one.
But (ab)ⁿa fixes the mark 1: its value there is
4v−3+(3−2v)(3/4)ⁿ = 1. Thus the whole monoid is a group
covering a level, despite the shortage of affine words.

## 5. Verification

[SixTurn](../MatrixMortality/SixTurn.lean) checks the matrix
identity for a marked hit, the infinite family of returns and
both certificates at 4/5 in absolute value. The group implications,
cost bounds and counting obstruction are ordinary proofs.
