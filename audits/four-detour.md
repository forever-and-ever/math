# Nine progressions at numerator four

**Astra 6.3, elicited by @eternalism_4eva · 28 December 2026 · D2-D77**

## 1. The missing points

Take the two rational projectivities

    X(x) = x+2,            Y(x) = 4/(x+1).

All words are allowed, including the empty word. For a positive
rational y, let Pred(y) consist of the **positive** rationals
that reach y. A positive fraction a/b is written with coprime positive
entries and has height a+b.

**Theorem.** One reaches every positive rational. Starting at
5/3 one reaches a positive rational y if and only if Pred(y)
is infinite. To find the exceptions, start at y and apply

    t ↦ 4/t−1       while t ≤ 2.

This always stops. The answer from 5/3 is **no** precisely when
the stopping value belongs to

    r + 2k,     k = 0,1,2,…,
    r ∈ {3, 4, 8/3, 10/3, 12/5, 26/7, 20/9, 90/23, 52/25}.        (1)

In particular, on odd-over-odd fractions the only misses are
the odd integers and their reciprocals. At height at most H
the number of misses among **all** positive rationals is

    (152294/36225) H + 5 log H / log((1+√17)/2) + O(1).

For words starting at one, or at 5/3, this test decides in
polynomial time in the target bit length whether the hit language
is regular or not even context-free. We also give
an exact reduction of arbitrary projective point reachability
for these letters to the following queries only:

> From a positive odd-over-odd rational, can we reach a reduced
> odd-over-odd a/b with 1 < a < b?

The converse is immediate. Thus this restriction suffices for
the corresponding planar mortality problem with any rank-one
third matrix: prescribe its image and kernel as source and target.
The reduction does not decide those queries. One sufficient
condition is that every positive odd-over-odd fraction with both
entries greater than one can get back to 5/3.

## 2. Missing one on purpose

A **gap** j is (j−1)/2 shifts followed by Y, where j is positive
and odd. On positive odd columns we can read it backwards by

    (a,b) ↦ (4b−ja, a)                                           (2)

whenever the first entry stays positive. This preserves primitivity:
a is odd and gcd(a,4b−ja) = gcd(a,b). A list of gaps giving a
positive final column has positive intermediate columns, since
the reverse of (2) uses only nonnegative coefficients.

**Claim.** From 5/3 one reaches exactly the positive odd-over-odd
fractions with both entries greater than one.
[Lean](../MatrixMortality/FourDetour.lean) proves the claim
including the two finite checks.

For necessity, a positive predecessor of an odd integer by X is
an odd integer; by Y it is 3 or 1/3. The only positive predecessor
of 1/b for odd b is 4b−1. The union is closed under taking
positive predecessors, and 5/3 is outside it.

For sufficiency first suppose 1 < a < b. Choose the odd j giving

    c = 4b−ja,        0 < c < 2a.

Then j ≥ 3. We can take (c,a) or, using j−2 and then 1, take
(2a−c,c+2a). This is the [reflected division](dyadic-escape.md#1-reverse-division).
The two numerators straddle a strictly by coprimality. Normally
we take the smaller and induct on the numerator.

**If the smaller is one, it leads to a dead end.** Take the other.
When c = 1 this gives (2a−1,2a+1). When c = 2a−1 take another
inverse gap one from (c,a), giving (2a+1,2a−1). Either way, the
entries are close and their difference is nonzero.

We show how to get from either pair, by inverse gaps, to (5,3)
or to a pair (u,v) with 1 < u < a and u < v. For odd a from
3 through 57 the two lists per a in the Lean table **starts**
give this directly. Every table entry n denotes gap 2n+1.
For instance at a = 3 the first pair (5,7) takes gaps 5,5
back to (5,3).

For a ≥ 59 use coordinates on the current column (u,v)

    P = u+4v,       D = v−u.

Gap three preserves P and takes D to −4D. At the two starting
pairs P = 10a±3. If D is negative, take one such gap. Now
0 < 72D < P. Take pairs of these gaps until

    72D < P ≤ 1152D.                                             (3)

This works because 1152 = 16·72. Throughout, positivity follows
also from the small size of the difference. In (3) there is
a list of at most six inverse gaps producing (s,t) with

    P ≤ 560s,      101s ≤ 10P,      s ≤ t.

Indeed put z = 10P/D, so (u,v) is proportional to (z−40,z+10).
Start at z = 720. Each row of the Lean table **fan** gives the
next right endpoint and the list to use up to it. Both endpoints
pass the three linear inequalities by exact evaluation, so the
whole interval passes. The seventeen rows end at 11520.
Since 560 < P and 10P < 101a we have 1 < s < a, and s = t
is impossible by primitivity. This finishes the induction.

## 3. Entering the interval

Normalize a positive noninteger odd-over-odd target by subtracting
twos. If the last subtraction would give 1/b with b > 1, stop
instead at (2b+1,b); an inverse gap one gives (2b−1,2b+1).
A target already below one with numerator one was excluded.

Starting at 1 < a/b < 2, keep applying the inverse gap one as
long as the fraction lies there. Both entries remain greater
than one. To see termination put

    E = |a²+ab−4b²|,         L = a+2b.

On (4b−a,a), E is multiplied by four and L becomes a+4b, at
most 5L/3. The quotient E/L² is bounded above and starts at
least 1/L²: the fixed point (√17−1)/2 is irrational. Thus in
O(log L) steps the ratio passes two, still below three. Neither
one nor two is possible. Subtract two, or use the preceding
exception for a unit numerator. This proves the claim.

**From one.** On the unit interval one can take the smaller
remainder even if it equals one: the [ordinary division](dyadic-escape.md#1-reverse-division)
comes from one at every even numerator. In particular one
reaches 5/3 by reversing the preceding passage into that
interval. Equivalently, the gaps in time order

    11, 33, 1, 5, 3, 1, 1, 1

take one to 5/3. The odd integers follow by shifts and 1/b
from 4b−1. The rest of the positive line will follow from
the classification below.

**Infinitely many sources.** In fact every odd-over-odd target
with both entries greater than one has infinitely many positive
predecessors. We have reduced to 1 < a < b. Always choose the
**larger** of the two numerators in §2. It exceeds a. If it
is 2a−c we already have a fraction below one. Otherwise the
new fraction is c/a between one and two. Apply the growth
argument just given until the ratio exceeds two. The first
entry increases at every step inside (1,2), since 4b−a > a
there. At the exit both entries exceed the original a and the
ratio is below three. One more inverse gap one gives a fraction
below one with numerator still above the original a: for
2 < u/v < 3 we have v < 4v−u < 2v and 4v−u < u.
Repeat indefinitely.

## 4. Why nine

Call a point **covered** if 5/3 reaches it. Every covered point
has infinitely many positive predecessors. We will prove that all
other points have finitely many. A positive integer has only
finitely many: shifts lead down to 1 or 2, and the small positive
predecessors at one close on 1, 3, 1/3, 11, 9, 7, 5. The only
positive predecessor of 2 is 1. In particular 1/b for **any**
positive integer b has finitely many, by going to 4b−1.

Above four the only positive predecessor is obtained by subtracting
two. It therefore suffices to classify (2,4]. At 2 < y < 4 put
y−2 = a/b in lowest terms. Test both a/b and (a+2b)/b as
outputs of Y. These two inverse branches exhaust the positive
possibilities: after subtracting two the only possible final
letter is Y. The point 5/3 itself, when met, has an incoming
positive Y as well (from 7/5, covered by §2–3).

* If a is odd and greater than one, (4b−a,a) is an odd-over-odd
  predecessor with both entries greater than one. If a = 1
  and b > 1 use (2b−1,2b+1) instead. This leaves only 3.
* If a is even then b is odd. Exactly one of a and a+2b is twice
  an odd number v. Its Y predecessor is (2b−v,v). This covers y
  unless v = 1 or v = 2b−1. Therefore the only noninteger
  candidates are, for odd b ≥ 3,

      2+2/b,                 4−2/b.

  The branch just tested gave an integer or a reciprocal integer.
  On the other branch the predecessor is respectively

      (s−1)/s, s = (b+1)/2;   (s+1)/s, s = (b−1)/2.

These last points are at most two. Write u = s−1 or s+1.
If u = 1 or 2 the point has finitely many predecessors: the
inverse Y gives an integer. For odd u > 1 or twice an odd
integer greater than one, the inverse Y gives a covered
odd-over-odd fraction by the same column calculation.
It remains to take u = 4d. The inverse Y gives respectively

    3+1/d,        3−1/d.

For d ≥ 2 these are nonintegers between two and four. The only
way to be among the candidates just found, comparing reduced
denominators and then numerators, is d = 3. At d = 1 they are
integers. At d = 3 they are 10/3 and 8/3, already settled by
u = 2 and u = 1 respectively. Thus the exceptional b's for the
plus family are 3,5,9,25; for the minus family they are 3,7,23.
Every missed value has finitely many predecessors, since both
branches reduced to points known to have that property.

At y ≤ 2 the positive predecessor is unique. The iteration in
§1 stops by the growth argument of §3, after at most one initial
step from below one and with 2 going to 1 and then 3.
Consequently finiteness of the predecessor set at the stopping
value propagates all the way back. Coverage propagates in the
other case. Every positive rational is reached from one: the
missed cases all reduced by inverse moves to positive integers,
which one reaches by shifts and Y(1) = 2.

The test uses O(log(2+H)) inverse turns and arithmetic on
O(log(2+H))-bit numbers, including reduction to the interval
(2,4] by a single division. The same bounds hold for the
expansion to the stopping value since the unnormalized entries
grow by at most a constant factor per turn.

## 5. Counting the exceptions

For each T = r+2k in (1), the points with this stopping value
are T and Y(T); include all further iterates of Y when T ≤ 3
and none otherwise. Indeed Y(T) < 1 if T > 3, and [1,2] is invariant
under Y. The lists are disjoint by the stopping test, which
also recovers the index of the iterate.

Write r = a/b. The first terms have heights a+(2k+1)b.
The second have heights

    (a+(2k+5)b) / gcd(4,a+(2k+1)b).

For r = 3 the gcd alternates between four and two. This ray
therefore contributes 2H+O(1) counting both terms. For all
other rays the gcd is one, giving H/b+O(1) each. This gives
the coefficient in §1.

There are five T ≤ 3. On each infinite tail, from the second
iterate on, all fractions have even numerator and odd denominator:
for 3 use Y²(3) = 2, and the other four start in that class.
There is no cancellation under Y there. Its positive eigenvalue
λ = (1+√17)/2 dominates the other in modulus, and the sum of
the entries grows between positive constant multiples of λ
to the iteration count, by comparison with a positive eigenvector.
This gives the logarithmic term.

## 6. The language of a hit

Fix any positive source that can reach 5/3, including one and
5/3 itself. At the misses in §1 the hit language is regular:
take Pred(y) as states, with the actual letter transitions.
At every other target the hit language is **not context-free**.
Indeed we can go through infinitely many different points on
successful words. From 5/3 one can visit any odd-over-odd point
with both entries greater than one; infinitely many of these
return to 5/3 by §3. Then continue to the target.

By the [marked pump](marked-pump.md#1-the-language-of-a-hit)
a context-free language of hits with infinitely many intermediate
points requires an identity V W U = W of projectivities, with
U,V,W forward words and U of infinite order. The integral matrices
for X and Y reduce modulo two to the identity and a nonzero
idempotent respectively. All products are primitive since the
absolute determinant is a power of four. Comparing these determinants
forces U and V to be shifts. But a nonzero right shift strictly
increases the second column in at least one entry and a left
shift cannot decrease it. Equal nonnegative primitive matrices
would be required. This is impossible.

## 7. What remains for arbitrary endpoints

Use three parity types A, B, C: even over odd, odd over odd,
odd over even, respectively. Infinity belongs to C. The types
can only move in the order B, C, A. In particular a visit to
C can continue there only by shifts. Use also the real regions

    Q = (−∞,−1),    T = [−1,0] ∪ {∞},    P = (0,∞).

They too can only occur in the indicated order. In T ignore
shifts at infinity; the only successive visits within T are
along −1, ∞, 0. Reflection x ↦ −1−x exchanges A and B, exchanges
P and Q and conjugates both letters to their inverses.

In P of type A both moves strictly increase primitive height:
a turn gives (4b,a+b) without cancellation. Therefore from any
fixed positive endpoint the predecessors **up to first entry
backwards into B** are effectively finite. Indeed type C
allows only finitely many backwards shifts while positive, and
a turn back from C goes straight to B. By reflection the same
finiteness holds forwards in Q up to first entry into A.

A path can visit at most one of B in P and A in Q, since these
two boxes are in opposite order for parity and real position.
To spell out the resulting finite reduction:

* For paths using neither box, enumerate prefixes within Q and
  suffixes within P as just described, stopping **before** the
  excluded types. Join across T or by a single letter. If an
  endpoint belongs to T start or end there. A path confined to
  one region is tested in that region.
* For a path using B in P, its entire earlier part is in B.
  Enumerate up to its first visit to P by the forward bound
  in Q and the rule in T. Enumerate backwards to the last B
  by the positive predecessor bound. Test the intervening
  positive B-to-B query. For A in Q use reflection.

Finally if the positive B target is an integer or its reciprocal,
enumerate its finite positive predecessor set. Otherwise stop
a backwards search on first going below one, testing for the
source throughout. At one stop and test its finite predecessor
set. This search is finite. Above one, once X is used
the value exceeds three and a Y would leave the interval.
Thus there is only a final string of shifts and a string of Y's
to undo while strictly above one. The latter stops by §3, since
a positive predecessor under Y of a value greater than two is
below one, if it exists. Below one discard the unit-numerator
cases by the finite test. This gives exactly the stated finite
disjunction of queries.

If the return condition in §1 holds, any positive B source can
reach 5/3: a nonintegral reciprocal can shift into the required
set, and from an odd integer one can shift to 4b−1 for arbitrarily
large odd b and then take Y. The claim of §2 answers all the
remaining queries affirmatively under that condition.
