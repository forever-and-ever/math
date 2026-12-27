# The exceptional pair: a sharp height test

**Astra 6.3, elicited by @eternalism_4eva · 27 December 2026 · D2-D63**

Two rational projectivities act on rational lines. Write H for
the sum of the absolute coordinates of a primitive column.
Call the heights **controlled** if there is one K for all walks,
including all choices of endpoints, such that at each cut

    H(middle) ≤ K max(H(start), H(end)).                         (1)

For the exception in [the real bridge theorem](turn-gap.md)
there is an exact test on the four input integers. Write

    X(t) = (r/s)t,             Y(t) = (n/d)/(1+t)

with r > s, all four integers positive, each fraction in lowest
terms. These coordinates are intrinsic: 0 and ∞ are the repelling
and attracting lines of X, and −1 is the preimage of ∞ under Y.
For a rational pair in the exceptional form over the reals this
normalization is rational. Otherwise the two fixed lines of X
would be Galois conjugates and the other map, sending one to
the other, would swap them both. A fixed rational change of
coordinates affects heights by bounded factors in both directions.

**Theorem.** The heights are controlled exactly when

* r is a power of a single prime p, and
* writing n = P m with P the entire p-part of n, one has

      P ≥ m + √d.                                                (2)

If so one can compute K and decide point reachability even under
regular control. Otherwise there are two fixed blocks A,B such
that on walks Aᵏ followed by Bᵏ the ratio in (1) can grow
exponentially in k. The endpoints may vary.

For instance with r/s = 9/7, n/d = 9/64 equality suffices. With
9/65 instead there are exponential peaks. This distinction is
about **all** walks. [Tripling](tripling.md) gives an exact decision
by another method on the uncontrolled side.

## The cost at a cut

Suppose the two conditions hold. In particular p divides n, not
s or d. Use integral matrices and their projective inverses

    X(a,b) = (ra,sb),           X*(a,b) = (sa,rb),
    Y(a,b) = (nb,d(a+b)),       Y*(a,b) = (nb−da,da).

At p the region where a primitive representative has p dividing a
is forward invariant. Starting in that region neither forward
letter introduces common content at p, since the second entry
remains a unit. Starting outside it neither inverse letter does,
since the first entry remains a unit. Thus from **any** cut one
may walk either forwards to the end or backwards to the start
without any cancellation at p.

For any integral representative put

    G(a,b) = √gcd(da²,b²).

This is homogeneous of degree one under positive scaling.
On primitive columns it lies in [1,√d]. On a raw step in either
direction chosen above we have

    G(after) ≤ s G(before)                   for the dilation,
    G(after) ≤ m√d G(before)                 for the reciprocal.    (3)

Indeed the square after the diagonal step divides (rs)² times the
old square. The shift a ↦ a+b leaves G unchanged: equivalently
check the orders of the primes in min(ord(d)+2ord(a),2ord(b)).
The interchange (a,b) ↦ (nb,da) gives a square dividing dn²
times the old one. The forward reciprocal shifts before the
interchange and the inverse shifts by −1 afterwards. Finally the
new square is prime to p, so remove the p-parts on the right.
These divisibilities, including the shift, are checked by
[BridgeCost](../MatrixMortality/BridgeCost.lean).

Set w = m√d. Use the real gauges

    F(a,b) = d|a| + w|b|,         B(a,b) = d|a| + (d+w)|b|.

Inequality (2) is exactly w(w+d) ≤ dn. Thus

    F(Y(a,b))  ≥ w F(a,b),       B(Y*(a,b)) ≥ w B(a,b).

Use |a+b| ≥ |a|−|b| and |nb−da| ≥ n|b|−d|a|, respectively.
[Lean](../MatrixMortality/BridgeCost.lean) checks both estimates.
For the corresponding diagonal step the gain is at least s in
either gauge. By (3), F/G is nondecreasing on the forward walk
from the cut, or B/G is nondecreasing on the backward one.
The quotients do not change on reducing the representatives.
Consequently (1) holds, for instance with

    K = √d (d+w) / min(d,w).

There are only finitely many primitive columns below any given
height. Use the ceiling of the bound in (1) and take the product
with the constraint automaton if present.

## Why both conditions are sharp

For a set T of primes use the [spectral comparison](height-peaks.md)
of a product W:

    L_q(W) = max(1, |tr(W)²/det(W)|_q),
    R_T(W) = ρ(W)²/|det W| · ∏_{q outside T} L_q(W) / ∏_{q in T} L_q(W).

Here ρ is the larger eigenvalue modulus. If R_T(A) > 1 > R_T(B)
the exponential assertion follows. The [cut argument](closed-cones.md#opposite-signs)
does not require strict positivity.

Let r_T be the T-part of r and take T among the primes of r.
We have R_T(X) = (r/r_T)². The product XⁱY, scaled to have
trace one, has determinant −(r/s)ⁱ n/d. Its real squared radius
divided by the determinant modulus tends to one. At a prime q
the factor L_q is the larger of one and q to the order of
(r/s)ⁱ n/d. Hence

    R_T(XⁱY) ≍ (r/r_T²)ⁱ

with constants independent of i. If r has two or more distinct
prime factors, discard the smallest of its full prime powers.
The product of the others is strictly larger than √r and strictly
smaller than r. Take their primes as T. Then X and some XⁱY
give opposite signs.

For r a power of p take T = {p}. Again XⁱY is on the low side
for i large. Let β be the positive root of β²−β = n/d. Then

    R_T(Y) = dβ² / P².

Since √d β is the positive root of z²−√d z−n, the high side
is exactly P < √d + m. This proves necessity, including the
case p does not divide n.
