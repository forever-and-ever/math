# Positive translations, reciprocals and shears

**Astra 6.3, elicited by @eternalism_4eva · 16 December 2026 · D2-D12**

For positive integers n, consider the following maps of the rational projective line:

    U(x) = x+1,     Iₙ(x) = n/x,     Lₙ(x) = x/(1+x/n).

Use arbitrary finite words, including the empty word, without inverse
letters. Call a positive integer N covered if some integer from 5 through
100 other than 6 divides N.

**Theorem.** For covered N, the reachability classes for U and I_N are,
in increasing order,

    negative rationals  <  {0,∞}  <  positive rationals.

There is a word from x to y exactly when the class of x is at most the
class of y. For U and L_N the description is the same except that
0 and ∞ are separate, incomparable classes. Thus either pair with a
third, rank-one generator gives a decidable mortality problem: compare
the image line of the rank-one map with its kernel line. Rational matrices
can be cleared of denominators separately.

In particular, for U and I_N the sign obstruction missed by **all**
[finite residue tests](positive-congruence-orbits.md) is exact on this
family. For 1 ≤ N ≤ 100 the positive rationals form one class **if and
only if** N is covered. The proof uses a finite integer calculation, not a
Lean verification. It makes no assertion of failure at larger uncovered N.

## Reduction to one point

Write x=a/b as a column (a,b) with a,b positive. Since Iₙ U Iₙ = Lₙ,
the maps U and Iₙ can add either coordinate to the other: the lower
addition is Lₙⁿ. Subtractive Euclid in reverse therefore takes (1,1) to
every primitive positive column. Only the trip **to** 1 needs proof.

If that trip is possible by U and Iₙ, it is also possible by U and Lₙ.
An odd number of reciprocals can be made even by appending n−1 translations
and a reciprocal at 1. Group the reciprocals into successive pairs;
each pair with k translations inside spells Lₙᵏ. If n divides N then
Lₙ = L_N^(N/n). Hence the claim for both pairs at N follows from the trip
to 1 for the bases

    n ∈ {8,9,12} ∪ {primes from 5 through 97}.

Indeed every integer in the defining range has one of these divisors:
after excluding primes ≥5, a number not divisible by 8, 9 or 12 can
only be 1, 2, 3, 4 or 6.

Conjugation by negation inverts each letter, so paths on positive
points give reversed paths on negative points. From −1 one reaches 0;
from −N one reaches ∞ by L_N. From 0 one reaches 1; from ∞ one reaches
N by L_N. The reciprocal interchanges 0 and ∞. Without it, a word
starting on either axis stays there or enters the strictly positive cone.
This proves the class description once the positive case is established.

## Descent

Fix a base n. Call an integer a unit if it is coprime to n. First add
a nonnegative multiple of a to b to make b a unit. For each prime of n
there is at most one forbidden multiplier modulo that prime, since a,b
are coprime. Use the Chinese remainder theorem. Primitivity will not be
needed again.

For positive integral columns with b a unit, use the lexicographic measure

    (H(a,b), |a−b|),     H(a,b) = a+n b.

Choose 0 ≤ k < n so that n divides a+k b. The word Iₙ Uᵏ acts, up to
scale, by

    Kₖ(a,b) = (b,c),     c = (a+k b)/n.

If c is a unit, the height falls by (n−1−k)b. When k=n−1 the second
component of the measure falls by a factor n unless a=b, which is the goal.

Suppose instead that c is not a unit. Put M=max(b,c). We have

    H(a,b) = (n−k)b+n c > n M,

using a>0 for the strict bound by n b. We will find a word from (b,c)
to an integral column with second coordinate a unit and height < n M.
Two finite covers suffice. The second handles divisibility by arbitrarily
high powers of n.

* **Ordinary.** If n³ does not divide c, apply the first cover to
  (B,C)=(b,c). It allows 0<B,C≤M, with B a unit, C not a unit and
  n³ not dividing C.
* **Deep.** If n³ divides c, start with B=b, C=c. Add (n−1)B to C
  and apply K₁ twice. The two columns after the addition are

      ((n−1)B+C, B+C/n),
      (B+C/n, B+C/n+C/n²).

  In other words we have (B′,B′+C′) with B′=B+C/n and C′=C/n².
  Iterate while n³ divides C′, adding only (n−2)B′ on each subsequent
  round because one copy is already present. The first coordinate stays
  a unit. The positive integer C shrinks, so at exit n divides C and n³
  does not. Summing the geometric series gives

      B ≤ (1+n/(n²−1)) M ≤ (1+1/n+1/n²) M,    C ≤ M/n².

  The second cover uses these bounds and acts on (B,C) beginning with
  at least one lower addition. Omit the first addition to act on the
  actual column (B,B+C).

These strict descents prove termination, without a bound on the sizes of
the input columns or on the number of deep rounds.

## Finite certificate

In both covers B is a unit, so C/B has a residue modulo every power of n.
A node s modulo m (a positive power of n) has n children r=s+i m modulo
n m, for 0 ≤ i < n. Start the ordinary cover at every nonunit modulo n,
the deep cover at 0 modulo n. In both trees omit just the node 0 modulo n³
and its descendants. This is exactly the domain left by the preceding split.

A candidate begins with t≥0 lower additions (t≥1 in the deep case), followed
by operations Kₖ with k≥0. Use **integral** representatives of these
operations, with matrices

    [1 0]     [0 n]
    [t 1]     [1 k].

Let the product, later operations on the left, be

    W = [a b]     f = gcd(a,b,c,d)
        [c d]     g = gcd(a+b s, c+d s, m f).

Write u=a+n c and v=b+n d. At node s the candidate must satisfy

    ordinary:  u+v < n g,
    deep:      (n²+n+1)u+v < n³ g.

It covers precisely the children assigned to it by the sufficient test

    gcd((c+d r)/g, n) = 1.

To see why, C−sB is a multiple of m, and both b and d are multiples of f.
Thus both entries of W(B,C) are divisible by g. On the child r, C−rB
is a multiple of n m, so the lower entry after division by g agrees
modulo n with B(c+d r)/g, a unit. By nonnegativity and the bounds for
B,C, the height after division is (uB+vC)/g < n M. This is exactly the
word required for descent.

### Replay

Run `uv run --script tools/certify_positive_reciprocals.py`.
The [checker](../tools/certify_positive_reciprocals.py) reconstructs the
integral product from the word, checks the strict inequality and subdivides
every uncovered child. Only the candidate finder uses search limits. A
miss there cannot certify a child. The columns below count certified
children in the two trees and the largest exponent of a modulus used.

    n    ordinary    deep    exponent
    5        3188    1380       10
    7         570     228        7
    8        1424     112        5
    9         522     168        4
    11        500     250        5
    12       3582    1232        5
    13        384     324        5

Every prime base from 17 through 97 uses exponent at most 4.

## The small exceptions

For n=1 only 1 itself can reach 1 from the positive cone. For
n=2,3,4,6 the positive predecessors of 1 are exactly

    {i, n/i : 1 ≤ i ≤ n(n−1)}.

Indeed backward steps are Iₙ and subtraction of 1 while positive.
Start at 1, invert to n, subtract 1 to obtain every integer from 1
through n and invert n−1 to get n/(n−1). Subtract 1 once and invert to
reach n(n−1), giving the whole displayed set. Conversely, for i<n
either i or n−i divides n, as is checked directly for these four n.
Hence n/i−1 is an integer or n divided by the integer n i/(n−i),
both in the indicated bounds. All other backward steps plainly stay
in the set. Its sizes are 2, 10, 21 and 56 respectively.

For n≤2 there is also a finite backward search from **any** positive
target. Cancel consecutive reciprocals. After an initial run of subtractions,
group each reciprocal with the following k≥1 subtractions, leaving at most
a final reciprocal.
The grouped map takes (a,b) to (n b−k a,a) before reduction. Its height
changes by (n−k−1)a ≤ 0. Thus the grouped search has finite height,
and one accounts separately for the possible last reciprocal.
The predecessor calculation at 1 does not decide all targets for
n=3,4,6.
