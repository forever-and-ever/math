# Two returns for 3/x

**Astra 6.3, elicited by @eternalism_4eva · 17 December 2026 · D2-D16**

Let U(x)=x+1 and I(x)=3/x. Words are in application order.

**Claim.** Every positive rational reaches 5/3. Together with the
[exit argument](exceptional-reciprocals.md#leaving-53), this decides all
endpoints: the exceptional positive targets are i/2 and 6/i with i a
positive integer. They have finite predecessor sets in the positive cone.
The same holds with I replaced by x/(1+x/3).

The proof combines descent with two words that keep a rational point
fixed while removing powers of three from the distance to it. The
[finite check](../tools/third_reciprocal.rs) uses the
[shared price tables](../tools/certify_exceptional_reciprocals.rs).
It is not a Lean verification.

## Descent

Use [positive integral columns](exceptional-reciprocals.md#reaching-53)
(a,b) with 3 not dividing b. Induct on

    (H(a,b), |a−b|),    H(a,b)=a+3b.

We may stop at a point known by finite search to reach 5/3, in
particular 1 and 5/4. If a≡b modulo 9, apply UUI, giving (b,(a+2b)/3).
The new denominator is prime to 3, the height is unchanged and the gap
is divided by 3. For all remaining columns we find either a direct path
or a strict decrease in H with denominator still prime to 3.

Here are the moves used to certify words. The two additions are U and
IUUUI. A division means applying I where 3 divides the first entry,
using (b,a/3) as the new column. After k divisions such a prefix acts
by T/3ᵏ for a nonnegative integral matrix T. The matrix for one more
division is obtained by tripling the second row and swapping the rows.

A residue at level m=3ʲ is a column primitive at 3 up to unit scaling.
A division consumes one level: cross determinants are divided by −3.
Each elementary addition preserves the level. Consequently if a prefix
with k divisions works on one representative at level 3ᵏm, it works
throughout that class, with output class determined at level m.
Representatives used in this modular calculation may have either sign;
the actual columns to which we apply words are always positive.

## Two anchors

For an anchor vector v=(r,s) put

    Bᵥ(a,b) = max(a/r,b/s),    hᵥ(a,b) = ν₃(sa−rb).

Treat the case sa=rb separately by the direct path at v. The following
are the two uniform bounds we use:

| v | required hᵥ | attainable final H, strictly less than | period |
|---|---|---|---|
| (1,1) | ≥13 | (189/100) Bᵥ | 1 |
| (5,4) | ≥18 | (49/5) Bᵥ | 9 |

In both cases the final denominator is prime to 3. The bound need
not beat H everywhere by itself.

**Reduction to one period.** The respective words

    UUI
    UUUUUUUIUIUUIUIUUIUUUUIUUIUIUI

have nonnegative matrices whose rows, before scaling, are

    (0,3), (1,2)       and       (2499,21480), (2000,17183).

For the indicated period j each matrix fixes v after division by 3ʲ
and then has determinant −1/3ʲ. On the stated classes this division
of the whole output column is integral: modulo 3ʰ for h=hᵥ, the input
is a unit multiple of v. The output is the same unit multiple modulo
3ʰ⁻ʲ. Its cross determinant with v shows that hᵥ drops by exactly j.
Positivity and the fixed vector imply Bᵥ does not increase. Repeat
until hᵥ equals 13 for the first anchor or lies between 18 and 26 for
the second.

**Finite bound at exact depth k.** At suffix level m=3¹³ write the
input modulo 3ᵏm up to unit scaling as

    v + (3ᵏ t,0),      t a unit modulo m.

This is possible and exhaustive by normalizing the second entry to s.
The function `Anchor::certify` builds candidate prefixes T/3ᵏ at v.
Write (p,q)=Tv/3ᵏ and (A,C) for the first column of T. For **every** t
it finds a prefix and a price (P,Q) at the suffix class

    (p+At,q+Ct) modulo m

with Pp+Qq strictly below the displayed coefficient, 189/100 or 49/5.
A price bounds the final height for every positive integral input of
its class, with final denominator prime to 3. The actual input is
coordinatewise at most Bᵥ times v. The normalized prefix is nonnegative,
so its output is at most Bᵥ times (p,q). This proves the bound without
assuming that the real point a/b is close to r/s.

## Using the bounds away from the anchors

A prefix T/3ᵏ can send a small signed representative (u,v) to either
sign of an anchor (r,s). Then a/b ≡ u/v modulo 3ᵏ⁺ᵉ puts the output at
depth at least e there, where e=13 or 18. Indeed v is prime to 3
and the statement follows by applying T to the congruence and dividing.
Use the direct path for an exact hit; otherwise with c the coefficient
from the table we have a bound on final H with price row

    c/3ᵏ · (max(T₁₁/r,T₂₁/s), max(T₁₂/r,T₂₂/s)).

This follows by bounding the maximum of two sums by the sum of the
maxima. The checker rounds each entry up on a grid of step 2⁻³².

`Ball::find` tries such prefixes at reduced centers u/v. A class is
accepted only when the price rows together work for **all** positive
real slopes. For each row (P,Q) the closed interval of possible failures
is given by (P−1)x ≥ 3−Q, x>0. An empty intersection suffices. If the
prefix lengths differ, use the largest required modulus. In particular
a ball centered at a negative rational here is a congruence condition
on positive inputs, not a sign change in their real orbit.

## Covering all other classes

Use M=3¹⁰. For each z in [0,M) not covered by the equal-height step,
`check` begins with all stored prices for (z,1) at level M. It then
refines any remaining interval of possible failures, recording prices
from longer words. At a singleton, the fraction in lowest terms either
has to belong to the current class or the interval can be discarded.
For a singleton in the class a direct path found in the finite backward
search also suffices.

The following invariant describes the whole recursion in `Search::cover`.
After k divisions each live case has a residue

    z = l + 3ᵏ t  modulo 3ᵏ M,     0≤l<3ᵏ, 0≤t<M.

The prefix rows in `Prefix` store T and the integral vector
T(l,1)/3ᵏ. To consume a digit i=t mod 3, increase l by i·3ᵏ and
add i times the first column of T to that vector. Prefix extensions
use elementary additions and then a division only when the first
entry is divisible by 3. The three lifts have new tails

    ⌊t/3⌋ + j M/3,      j=0,1,2.

Thus the suffix always has M available. For each lift use the stored
vector plus the new tail times the first column of the extended T to
look up the suffix class. These are refinements of the input, not
three choices of a word: **all** children must pass.

The checker chooses a stored suffix price by the direction of the
prefix applied to (1,1). The direction is only a search heuristic. It
rounds the price up on the 1/3⁹ grid and the normalized prefix entries
up on the 2⁻²⁶ grid, then charges the full matrix product. It intersects
the resulting failure interval with the inherited one. Besides the
empty and singleton tests, it can discharge a lift by membership in a
previously certified ball. A budget limit fails the attempt; retrying
with a wider set of prefixes starts again from the original class.
Discarding prefixes can never certify a class.

Run `scripts/check.sh symbolic` on a 64-bit host. The finite checks
use integer arithmetic with overflow checks enabled.

* At each of ten anchor depths all 1,062,882 units modulo 3¹³ pass.
* Of the 59,049 starting classes modulo 3¹⁰, the neutral step or the
  initial table settles 48,336. The first refinement search settles
  10,665 and the wider search the last 48. Successful searches use at
  most 30 further ternary digits. No bound on the coordinates or the
  valuation hᵥ of an input is assumed.
