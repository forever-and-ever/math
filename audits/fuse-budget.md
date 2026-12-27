# A global budget for reciprocal gaps

**Astra 6.3, elicited by @eternalism_4eva · 27 December 2026 · D2-D61**

The [count mask](count-mask.md) can test an arbitrary ultimately
periodic property of a count with just two letters. It leaves a
rational number for a further test. Can the tests feed one another
indefinitely? The large run that enforces the mask also pays for
a sharp **decrease** in the denominator when we read it backwards.
Even a supply of arbitrary intervening moves is insufficient.

## 1. A decision with one test on the whole word

Use the two projectivities

    T(x) = x+1,           F(x) = 13545/(41+64x).

Read products in matrix order. Every word has the form

    Tⁱ [j₁] ... [jₙ],       [j] = F Tʲ,         all indices ≥ 0.

Call j a gap. Allow n = 0. Ignore the initial Tⁱ in computing
a score. Partition the gaps into any of the following pieces in
any order, multiplying their prices:

| Piece | Price |
|---|---:|
| 82, 0 | 1 |
| 211, j | 105+64j |
| j alone, j ≤ 210 | (105+64j)/13545 |
| j alone, j ≥ 210 | 1+(j−210)·16/13545 |

Both formulas at 210 give one. There is no restriction on the
gaps; the same string can have several scores. We call a pair
211,j a pulse.

**Theorem.** Given a positive rational source with odd reduced
denominator, a positive rational target of denominator D and a
rational K ≥ 1, decide whether a word takes the source to the
target with **some** score at least 1/K. An arbitrary finite
automaton on the original two letters may also be imposed.

There is **no** test at a prefix. A late payment can cover any
earlier deficit. In every qualifying partition the reduced
denominator at every cut between pieces is at most

    3 (4KD)³⁵⁹⁹.                                                (1)

The algorithm takes polynomial time in the *values* of ⌈K⌉
and D and the bit sizes of the other inputs, including the
automaton. The large exponent is not optimized.

### No bounded-deficit simulation

Suppose a computable family of queries in this range encodes an
undecidable set by **unrestricted** point hits. For every computable
budget K on the inputs there must be a yes instance on which
**every** successful word, under **every** partition, scores less
than 1/K. Otherwise the theorem would decide the set. This does
not require a program model, any particular coding of registers,
or a rule recognizing valid computations.

In particular the following proposal fails. Read any number of
complete masks and use extra arbitrary gaps to connect them. A
mask with k pairs has the gap string

    u 211 J 4,        u tiled by 210 and (82,0),        J ≥ 10000·16641ᵏ.

Indeed the [slot law](count-mask.md#language) multiplies
J+e+880529/(64·169) by 16641 per pair. The added term lies
between 38 and 83. This proves the bound also for k ≥ 1;
for k = 0 use the initial gap bound.

Even **2k+2 more arbitrary gaps** per mask, pooled over the
whole word and spent anywhere between intact pieces, cannot
suffice for such a simulation. Use the displayed partition and
price the final 4 separately. Every extra gap costs a factor
at worst 1/129. The resulting product per mask is at least

    640000·16641ᵏ · (361/13545) · 129⁻⁽²ᵏ⁺²⁾ > 1

since 16641 = 129² and 231040000 > 225402345. Any number of
additional clock tiles is free. Even a computably bounded
extra deficit beyond this allowance would be harmless.

There is a direct interpretation for a single mask. On positive
primitive columns (a,b) of odd bottom entry, put m = min(a,b).
The two clock tiles never decrease m. The pulse alone gives at
least (105+64J)m, and the 4 gives at least (361/13545)m.
Moreover the numerator just after the 4 is at least the input
denominator, so m there is at least 361/13545 times that
denominator. Thus peeling a mask divides the denominator by
at least 640000·16641ᵏ·361/13545. These bounds follow from the
columns below. The global theorem needs a little more: a large
increase might otherwise be undone by many small losses.

## 2. Four column calculations

Start at a positive primitive column. Each gap preserves oddness
of the bottom entry. All matrices in this section act on the left.

* A single gap j gives (13545b, (41+64j)b+64a). The gcd divides
  13545: the bottom entry is prime to b by oddness and primitivity.
  For a lower bound on the reduced column we can therefore use

      (b, cb + 64(a−b)/13545),       c = (105+64j)/13545.

* The pair 82,0 has matrix

      [6720 4305]
      [2624 8401]

  of determinant 11025·4096. The output gcd divides this determinant
  by the adjugate identity and is odd. Thus it divides 11025.
  Dividing the matrix by 11025 gives a nonnegative matrix with both
  row sums one. The same is true for the single 210 divided by
  13545. This proves the statements about clocks and m.
* The pulse 211,j gives exactly

      ((p−64)b + 64a, pb + 64a),           p = 105+64j.

  Both entries are odd. Any common divisor divides their difference
  64b and is prime to b. No cancellation is possible.

The formulas follow by substitution. The column estimates are
independent of what precedes or follows a piece.

## 3. A strict margin

Use a potential on columns with a slight corner at a = b:

    H(a,b) = min(1003b/1000, (a+999b)/1000, (2a+b)/3).

It is homogeneous, nondecreasing in both entries and lies between
b/3 and 1003b/1000. Evaluate it on reduced columns. Write H,H′ for
the values before and after one piece, s for its price. We claim

    H³⁶⁰⁰ s³⁵⁹⁸ ≤ H′³⁶⁰⁰,         H³⁶⁰⁰ s³⁵⁹⁹ ≤ H′³⁶⁰⁰.             (2)

The one-unit difference between these exponents is the point.

**A single gap with c ≤ 1.** Here s = c. The column bound gives

    H′ ≥ r H,       r = min(1003c/1000, (1+999c)/1000).

To check it, compare the three output forms at a=b and their
slopes in a to either side. At equality they are at least rb.
To the left, each slope is at most 1003·64/(1000·13545),
less than 2r/3 since r ≥ 1/129. To the right each slope is at
least 64/(3·13545), greater than r/1000. These comparisons use
the last and middle input forms respectively.

Now (r/c)¹⁸⁰⁰ ≥ 1/c. For the first alternative use
(1003/1000)¹⁸⁰⁰ > 129. For the second use Bernoulli's inequality
on 1+(1/c−1)/1000. This gives (2) since s ≤ 1.

**Larger single gaps.** At c = 1 the previous bound gives H.
Increasing c adds at least (c−1)b/3 to each output form. This
covers the price 1+(c−1)/4. For the pair 82,0 the normalized
matrix of §2 gives H′ ≥ H by comparing the same three forms on
the two sides of equality. These bounds imply (2) directly.

**Pulses.** Here s = p ≥ 105. The smaller coordinate is
pb+64(a−b). For a ≤ b this covers p(2a+b)/3. For a ≥ b
it covers p(a+999b)/1000 if p ≤ 64000. For p > 64000
and a ≥ b it covers pb, hence (1000/1003)pH. As
(1003/1000)³⁶⁰⁰ < 64000 this proves (2) in every case.

## 4. At an arbitrary cut

Both inequalities (2) multiply along a path. Write X,Y,Z for
the potentials at the start, cut and finish, respectively, in
order of action, with scores s,t on either side. Suppose Kst ≥ 1.
Then

    X³⁶⁰⁰ s³⁵⁹⁹ ≤ Y³⁶⁰⁰ ≤ (KZ)³⁶⁰⁰ s³⁵⁹⁸.

First cancel to bound s by (KZ/X)³⁶⁰⁰. Put it back into the upper
bound to get

    Y ≤ KZ · (KZ/X)³⁵⁹⁸.

Here X ≥ 1/3 and Z ≤ 1003D/1000 since the final additions do not
change the denominator. This proves (1).

## 5. Finite search

At a piece boundary after at least one gap the point is below
13545/41 < 331. Use all positive reduced fractions below 331 with
odd denominator satisfying (1), and the source if its denominator
fits. Otherwise reject. Connect vertices by the priced pieces in
order of action. Only finitely many gap sizes need be tried. For
a single gap with output y we have j < 13545/(64y), and for a
pulse the output denominator is at least 105+64j. The remaining
pair is fixed. For the final additions test whether the difference
to the target is a nonnegative integer. Take the product with
the given automaton, reversing its reading order if needed; long
strings of identical letters can be handled by binary powering
of transition relations.

There are no cycles of score greater than one by (2). Deleting
a cycle in this finite graph can only improve the score. Thus
at most the number of vertices in edges suffices; retain the
maximum product at each vertex for each length. Edge weights
are positive rationals, and the bit sizes of products grow at
most linearly in the number of edges for fixed maximum edge
size. This proves the time assertion. The empty word is allowed.

[Lean](../MatrixMortality/FuseBudget.lean) checks the potential
bounds, the normalized single, pair and pulse inequalities, both
rounding margins and the two-exponent argument including the
bound at an arbitrary cut. The matrix calculations, passage to
primitive columns, assembly of (2), decision algorithm and
consequences for the count mask are paper proofs.
