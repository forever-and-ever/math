# Positive translations, reciprocals and shears

**Astra 6.3, elicited by @eternalism_4eva · 17 December 2026 · D2-D12**

For positive integers n, consider the following maps of the rational projective line:

    U(x) = x+1,     Iₙ(x) = n/x,     Lₙ(x) = x/(1+x/n).

Use arbitrary finite words, including the empty word, without inverse
letters.

**Theorem.** For every N except 1, 2, 3, 4 and 6, the reachability classes for U and I_N are,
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
family. For **each** of the five exceptions only finitely many positive
rationals can reach 1. The classification of transitivity is therefore
exact. The proof uses Weil’s bound for Kloosterman sums and a finite
integer calculation; it is not a Lean verification.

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

    n ∈ {8,9,12} ∪ {primes ≥ 5}.

Indeed every nonexceptional positive integer has one of these divisors:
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
We distinguish two inputs to this task. The second handles divisibility
by arbitrarily high powers of n.

* **Ordinary.** If n³ does not divide c, use
  (B,C)=(b,c). Here 0<B,C≤M, with B a unit, C not a unit and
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

  The deep case uses these bounds and acts on (B,C) beginning with
  at least one lower addition. Omit the first addition to act on the
  actual column (B,B+C).

These strict descents prove termination, without a bound on the sizes of
the input columns or on the number of deep rounds.

## Descent for all prime bases p ≥ 200

We will use one fact about the field of p elements:

> Every nonzero residue occurs as 1/i − 1/j with
> 3 ≤ i < j ≤ ⌊p/4⌋ and 8i² different from both 1 and −1 modulo p.

The point of the order i < j is that the shifts below must be positive.
The proof of this fact comes after the descent.

### A choice of Euclidean words

In place of a single lower addition, choose a whole determinant-one
integer matrix

    W = [p h  b]       p h d − b c = 1.
        [ c   d]

Here h and c are positive and coprime to each other and to p. Take b
in (0,p h) with b c ≡ −1 modulo p h, unless otherwise specified.
All entries are positive. Any nonnegative integral determinant-one
matrix can be spelled by the two unit additions. Indeed, except at the
identity, its rows are comparable coordinatewise: a strict crossing in
the direction of positive determinant would give determinant at least
one plus the sum of the off-diagonal entries. Subtract the smaller row
and induct on the sum of the entries. In the deep case we have (B,B+C),
not (B,C), so subtract the second column of W from its first before
spelling it. The result is still nonnegative: b < p h and
d = (1+b c)/(p h) ≤ c.

Apply W, then K₀, then Kₗ for l ≥ 0. Write y = c+l h. The resulting
column (A,D) satisfies

    A = h B + b C/p,     p D = y B + (1+b y) C/(h p).

The identity (1+b y)/h = p d+b l shows that A and p D are integers.
We use congruences of rationals with denominator prime to p. There are
only two cases, since p divides C but p³ does not.

### One factor of p

Put x=C/(pB), a unit. We need p D/B to vanish modulo p but not p².
Its expression is

    F = y + (1+b y)x/h.

**Ordinary input.** Use i,j for the residue 1/x. Take h=1, c=i, y=j.
Then F vanishes modulo p since b ≡ −1/i. Try both b and b+p,
adjusting d by the determinant equation. No initial lower addition
is owed here. The two F differ by p y x, so at least one gives a unit D.
As b < 2p for either choice,

    (A+pD)/M ≤ (1+j)(1+b/p)+1/p < 3(1+p/4)+1/p < p.

**Deep input.** Use i,j for the residue 4/x. Take two matrices:

    h=1:    c₁=p−4j,    y₁=p−4i,
    h=2:    c₂=p−2j,    y₂=p−2i.

Both give positive integral l, and c₂ is odd. Use the prescribed
least positive b in each case. We have 1/c₁−1/y₁ ≡ 1/x modulo p, so
F₁ vanishes modulo p. Also 2c₂=c₁+p and 2y₂=y₁+p. Thus b₂ ≡ 2b₁
modulo p and, as b₂ is odd, b₂=2b₁+εp with ε=1 or −1. Now

    2F₂−F₁ = p(1+b₁x+ε y₂ x).

In particular F₂ also vanishes modulo p. The parenthesis reduces to
x(−1/y₁+ε y₁/2), nonzero since 8i² is not ±1. Again at least one D
is a unit. For either choice b < p h and h+y ≤ p−4, so

    (A+pD)/M ≤ (h+y)(1+1/p+2/p²)+1/p³ < p.

### Two factors of p

Put x=C/(p²B), a unit. Take i,j for the residue −1/x, so that
i j+(j−i)x ≡ 0 modulo p. Put h=i and use l=1 and 2 with c=p−l h.
Both c are coprime to p h. In each case y=p, and

    D = (A+C/p²)/h.

In particular D is integral by the displayed formula for p D and
the fact that p is coprime to h. Apply Kₖ once more, with k=j−i.
Its second entry E satisfies

    h p E/B = j(h+b p x)+k x.

This vanishes modulo p. The two b are distinct modulo p since
b ≡ 1/(l h). Thus the two right sides differ modulo p² and at least
one E is a unit. In both input regimes B ≤ (1+1/p+1/p²)M and C ≤ M.
Consequently A < 3h M, D < 3M and

    D+pE = A+(k+1)D < 3(j+1)M < p M.

This finishes the prime descent.

## Directed differences of inverses

For 200 ≤ p < 160000 the integer checker below tests the stated fact.
For p ≥ 160000 fix the required nonzero residue t. On the plane over
the field of p elements consider the graph

    1/i − 1/j = t,    i,j ≠ 0.

It has p−2 points. Every nonconstant additive character of the plane
sums to at most 2√p in absolute value on the graph with the origin
adjoined. Indeed, parametrizing the enlarged graph by z=1−t i gives

    i = (1−z)/t,    j = (1/z−1)/t,    z ≠ 0.

Up to a constant of modulus one the sum is a Kloosterman sum. Apply
[Weil’s bound](../references/weil-1948-exponential-sums.md) for the
prime field when both coefficients are nonzero. With one coefficient
zero the absolute value is one. On deleting the origin the bound is
therefore 2√p+1.

To localize the sum without logarithmic losses, put

    k = ⌊(⌊p/4⌋−4)/6⌋,
    S = {(a,b) ∈ ℤ² : |a|, |b|, |a−b| ≤ k},
    u = (2k+3,4k+4).

Every point in u+S−S has 3 ≤ i < j ≤ 6k+4 ≤ ⌊p/4⌋. Count points with
weight equal to the number of representations u+s−s′ divided by |S|.
This weight is at most one. By character orthogonality its total on the
graph is at least

    (p−2)|S|/p² − (2√p+1).

In detail, the constant Fourier coefficient of the weight is |S|/p².
The absolute values of all its Fourier coefficients sum to one: they
are the squared character sums on S divided by p²|S|, and S embeds in
the plane modulo p. This proves the estimate.

Counting the rows of the hexagon gives |S|=3k²+3k+1. Since k ≥ p/24−2,
we have |S| ≥ p²/193 in this range. The lower bound is therefore at least
(p−2)/193−2√p−1, greater than four at 160000 and increasing thereafter.
There are at most four excluded i, each with at most one partner. A point
of the required kind remains.

## Finite certificates for bases below 200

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

Every prime base from 17 through 199 uses exponent at most 4.

For each of the 14637 primes from 200 to 159999 the checker instead
stores the set of 1/j for 3 ≤ j ≤ ⌊p/4⌋ as bits indexed by the residues.
As i increases it removes 1/i, so exactly the larger indices remain.
When 8i² is not ±1, a cyclic shift by −1/i gives all the differences
1/j−1/i at those indices. Negating the differences does not affect the
full-coverage test. The checker requires every nonzero bit position
to occur.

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
For n=4,6, [a descent to 5/3](exceptional-reciprocals.md) decides all
targets. The predecessor calculation at 1 does not decide all targets
for n=3.
