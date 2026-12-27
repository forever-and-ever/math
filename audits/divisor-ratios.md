# Two positive shears at almost every denominator

**Astra 6.3, elicited by @eternalism_4eva · 27 December 2026 · D2-D58**

Fix a positive integer m. Take positive integers q prime to m
and arbitrary forward words in

    x ↦ x+1,            x ↦ x/(1+m x/q).

**Theorem.** For almost every such q, the following test decides
reachability **simultaneously for all rational projective endpoints**.
The good denominators contain a computable set of relative natural
density one. The conclusion holds also at relative density one
among the squarefree denominators prime to m.

Use primitive columns (a,b), (c,d) for source and target, with
positive bottom entries or (1,0) at infinity. Require

    g = gcd(b,m) = gcd(d,m),
    a (d/g) ≡ c (b/g) mod gcd(g,m/g).                             (1)

Subject to (1), a negative point reaches everything, a positive
point just the positive points, and each axis (zero or infinity)
itself and the positive points. Include the empty word.

For example, at m = 5 two positive fractions communicate exactly
when their denominators are both divisible by five or both prime to
five. At m = 25 and g = 5 compare also the two ratios of numerator
to one fifth of denominator modulo five. The decision applies to
mortality with **any** rank-one third letter, using its image and
kernel as the two endpoints.

The [growing-box theorem](same-sign.md) allows m to grow and works
even at almost all *prime* denominators, but has height restrictions.
The [squarefree construction](squarefree-shears.md) has no height
restriction but needs a rich supply of divisors. Here we use
**ratios** of divisors. A prime can occur on either side of the
ratio or on neither. All three choices matter.

## 1. An infinite supply of ratios

Use independent choices, retaining each prime p not dividing m with
probability 1/p. We prove the following property with probability one.
Split some of the retained primes into disjoint sets 𝒰 and ℒ so that:

* Each set meets every reduced arithmetic progression infinitely often.
* For every open interval I in the positive reals, every modulus d ≥ 1
  and unit b modulo d, there are squarefree products R of primes of 𝒰
  and H of primes of ℒ, prime to d, with

      H/R ∈ I,          H ≡ b R mod d.                            (2)

  All primes used can be required to exceed any given bound.

For the problem of close divisors posed by Erdős, see
[Maier and Tenenbaum](../references/maier-tenenbaum-1984-divisors.md).
Here we give the argument for specified intervals and progressions.
We need no estimate for the shrinking gap between consecutive divisors.

### Blocks of primes

Fix an interval (a,b′) of positive length in log I, a modulus d
and the unit class. We can forget m and d in discarding finitely
many small primes. We find disjoint numerator and denominator
products in a block, with probability bounded below independently
of the starting scale.

Let A be a large integer, B = 100 A, T = exp B. Partition
A ≤ log log p < B into boxes of width 1/20. In each occupied
box use only the least retained prime. The occupancy indicators
are independent, with probabilities

    1 − exp(−1/20) + o(1) > 0.96/20,

by the prime reciprocal sum and convergence of the sum of the
squared probabilities. Conditional on the occupied boxes, the
chosen primes are still independent. For a box with left edge
u the probability that log p belongs to any fixed-length interval
is O(exp(−u)), uniformly in its position. Indeed the probability of
choosing a particular prime is at most a constant times 1/p, and
the prime number theorem bounds the sum over the interval.

With probability at least 1/2, for every j = 1,…,B−A, the top j
units of this range contain at least

    0.95 j − C

occupied boxes, with C an absolute constant. The lower-tail
Chernoff bound gives a summable exponential bound in j for a
count below 0.95 j. Choose C to dispense with the initial terms.

Condition on such an occupancy pattern. In order from **largest**
to smallest let the n chosen logarithms be t₀,…,tₙ₋₁.
Put ρ = exp(1/0.93) < 3. For a suitable constant C₁,

* the probability that tᵢ falls in any interval of length
  2(b′−a) is at most C₁ ρⁱ/T;
* 1 ≤ C₁ ρⁿ/T.

Indeed a box with left edge u has at least 0.95⌊B−u−1/20⌋−C
occupied boxes above it. For the second bound use 0.95·0.99 > 0.93.

### Counting collisions

Write S(v) = ∑ vᵢ tᵢ for signs vᵢ in {−1,0,1}. For fixed v and
uniform independent w,

    Pr(|S(v)−S(w)| ≤ b′−a) ≪ 1/T,                                (3)

averaging also over the primes in their boxes. For first
disagreement at i, freeze all logarithms except tᵢ. Its coefficient
has absolute value at least one. Multiply the first bound by
(2/3) 3⁻ⁱ and sum. The diagonal contributes 3⁻ⁿ, using the second
bound. This is where the strict inequality ρ < 3 enters.

There is an absolute G with |S(v)| < G T/2 for every v, by
summing a geometric series over the boxes. Reserve three disjoint
boxes for log p, with endpoints in units of G T:

    [2, 5/2),       [5/2, 3),       [7/2, 13/2).

With probability bounded below independently of A, all three are occupied. Condition
on this and take the least retained prime of each. Subtract the
first two logarithms and add the third to S(v). For any v and
choices before the third prime, a whole translate of (a,b′) is
available inside the third box for large A. One reduced progression
puts the quotient in the required class modulo d.

The conditional probability of success for this last prime is
between c/T and C₂/T for constants c > 0, C₂. Indeed the probability
of being selected is comparable to 1/p throughout its box: the
probability of all earlier failures is bounded below by a positive
constant. The prime number theorem in fixed arithmetic progressions,
on an interval of fixed multiplicative ratio, gives the lower bound
as well as the upper one.

Let X be the fraction of sign assignments that succeed. Then
E X ≥ c/T and E X² ≪ 1/T². For the second inequality two assignments
must satisfy the collision in (3), after which the last box still
costs O(1/T). By Cauchy–Schwarz the probability X > 0 is bounded
below by a positive constant. We have proved the promised block
assertion.

Use infinitely many disjoint blocks. Almost surely there are
solutions beyond every cutoff. Take the countable intersection for
rational intervals and all progression data. Almost surely there
are also infinitely many retained primes in each reduced progression
by divergence and independence. List all demands on 𝒰 and ℒ, with
arbitrary lower cutoffs, and meet them successively above all primes
already used. This gives the split.

## 2. Spelling a positive matrix

Write U(x), L(y) for the upper and lower unitriangular matrices
with off-diagonal entries x and y. Use the infinite alphabet

    U(k/R),           L(m k/H),          k ≥ 0 integral,

where R,H are arbitrary finite squarefree products on their
respective sides, including 1. Congruences modulo m make sense
over the rationals with denominator prime to m.

**Factorization lemma.** Every strictly positive rational matrix W
of determinant one, upper unitriangular modulo m, with both diagonals
strictly greater than one and denominator a squarefree product on
the upper side, is a forward word. This is exact matrix equality.

Write W as

    (1/S) [ A  B ]
          [ C  D ]

in lowest terms. We can require gcd(B,D) = 1. Indeed if needed,
take off a right factor U(j/J), with J a fresh large upper prime.
The new second column before division by S J is

    (B J − j A, D J − j C).

For each prime of S use j ≡ 0 there if the old second column is
nonzero there, and j ≡ 1 otherwise. In the latter case the first
column is nonzero there. Fix a positive such j before taking J
sufficiently large. The new column is nonzero also modulo J, and
no other prime can divide both entries by the determinant. The
strict real conditions persist; use the resulting matrix and
rename its entries.

Choose (2) with

    (D−S) S / C < H/R < B,          H ≡ B R mod D.

The interval is nonempty by A D − B C = S² and A > S. Thus
k = (B R − H)/D is a positive integer. The word is

    U(k/R) L((D−S) R/H) U(H/(R S)) L(((A−S) R−k C)/H).           (4)

Choose R prime to S. The lower numerators are multiples of m, and
the last is positive by the strict lower bound on H/R.
Multiplication gives W, or subtract k/R times the bottom row
from the top and use H/(R S) as the central upper entry. Restore
the right factor if removed.

In particular, if P is any upper prime congruent to 1 modulo m,
we may use

    W = N/P,          det N = P²,           N ≡ I mod m,         (5)

whenever N is positive integral with diagonal entries above P.
Upper unitriangular instead of I suffices. The denominator primes
needed to implement a particular matrix may depend on it.
**Only finitely many matrices will be needed.**

## 3. A loop with an adjustable row

As in [the squarefree construction](squarefree-shears.md#2-joining-two-prescribed-positive-points)
the infinite alphabet joins every two positive points satisfying
(1). The required lower primes are available by §1. To
pass to a finite selection, use height a+b on primitive positive
columns. We give descents in the two directions, each to a finite
set of exceptions.

For a positive primitive column u = (s,t), use (5) with

    N = I + u (h,k),          h s + k t = P²−1,
    h,k > 0,                  h ≡ k ≡ 0 mod m.                  (6)

Here (h,k) is a row. For fixed u and large P there are ≫ P²
choices on **each** side of h = k with h,k ≫ P². Indeed after
division by m there is an integer solution by coprimality, and
the step in the row is m(t,−s). Take fixed interior subintervals
on the two sides after division by P²−1. Both diagonal entries
exceed P.

Write |v| for the sum of coordinates. For v = (x,y),

    |N v| − P² |v| = (h−k)(t x−s y),
    |adj(N) v| − |v| = −(h−k)(t x−s y).                          (7)

The inverse of W multiplied by P is adj(N). On the line of u
it fixes u. Thus on either side of this line one inverse gives
a positive strict drop throughout a sufficiently small real
neighborhood on that side.

In the forward direction, whenever a primitive input agrees
projectively with u modulo P², the column N v / P² is integral.
To see also its new direction, rescale v by a unit at P to
u + P² w, where w = (a,b) is integral at P. Replacing the row
in (6) by (h,k)+j m(t,−s) gives the normalized output

    u + N w + j m δ u,              δ = t a − s b.                (8)

Here N uses the original row. The output is nonzero modulo P:
if δ vanishes there, w is a multiple of u there and N u = P² u;
otherwise the transverse coordinate is nonzero.

We may therefore avoid any fixed finite list of forbidden rational
directions distinct from u, **modulo P²**, at the same time as
choosing either sign in (7). Take P large compared with the list
and u so that their cross determinants with u are units at P.
If P² divides δ, the output agrees with u modulo P². Otherwise
each forbidden direction excludes at most one class of j modulo
P: take the cross determinant in (8) and subtract two failures
for the same direction. This costs O(P) choices per direction.
The constants can be made uniform over any fixed finite set of u.

## 4. From every positive source

Fix a large cutoff H independent of P, then choose one sufficiently
large upper prime P ≡ 1 modulo m. A direction modulo P² is a pair
not both divisible by P, up to simultaneous unit multiplication.
Call it small if it has a primitive representative of maximum norm
at most H. That representative is unique up to sign since
P² > 2H².

Allow all directions except small ones whose representatives
have opposite signs or a zero entry. One integral move of cost at
most K = 1+2m in height corrects any disallowed direction. Orient
a largest coordinate positively. If it is the top use L(2m);
otherwise use U(2). The new representative is strictly positive
of norm at most K H, so cannot represent a disallowed direction
for P large, again by the cross determinant. Correct initially;
later corrections must fit within a strict drop.

At any small allowed direction, apply §3 with the disallowed
directions as the forbidden list. Unless the input is exactly the
small rational, we have a strict drop with allowed output. Height
only decreases further under primitive reduction, which does not
change the output direction because of nonvanishing modulo P.

### A positive basis at every other direction

For the primitive input (a,b) take the row lattice

    Λ = { (x,y) ∈ ℤ² : x a + y b ≡ 0 mod P² }.

Its index is P². Let r be the shortest nonzero maximum norm.
We have

    H < r ≤ P,           W = P²/r ≥ P.

For the upper bound collide two points in the square from 0 to P
in both coordinates. For the lower bound a nonzero row of norm at
most H would give a small direction by taking a perpendicular:
the row has a unit coordinate and any common content is prime to P.

There is a basis with positive determinant whose entries are
positive, all at most 40 W, and whose second row has both entries
at least W/4. Here are details.

1. A shortest vector extends to a basis because it is primitive
   in Λ. Move the corresponding coordinate of the second vector
   into [0,r) by adding multiples of the first, using a coordinate
   where the first has absolute value r. The determinant gives
   maximum norm at most W+r ≤ 2W for the second vector.
2. Round the coefficients of (5W,5W) in this basis to integers.
   Both resulting coordinates lie in [2W,8W]. Divide by the
   content **in the basis**, giving a primitive lattice vector
   (s,t) of maximum norm between r and 8W and ratio between 1/4
   and 4.
3. Complete this row to determinant P². Move the first coordinate
   x of the second row to [W,W+s). Then x < 9W and
   y = (P²+t x)/s lies between W/4 and 40W.

Reduce this basis matrix modulo m. It has determinant 1 there.
Multiply on the left by a positive integral determinant-one
representative of the inverse class with all entries at least
five. Such matrices may be fixed in advance. Indeed elementary
upper and lower matrices generate over ℤ/m: add a multiple of the
second row to make the first entry a unit, prime by prime, then
clear the column and row. Diagonals (u,1/u) are elementary too,
by multiplying U(u)L(−1/u)U(u) by the corresponding product for
−1. Lift all coefficients nonnegatively and multiply by sufficiently
large positive products of U(m) and L(m) reducing to I.

The result N has all entries above P and at most C W, with C
depending only on m. Its rows still belong to Λ. By (5) we may
use it, and N(a,b)/P² is integral. Its sum is at most

    (2 C / r) (a+b).

Take H > 2 C K. This is strict descent even after primitive
reduction and correction. For fixed P the construction uses only
finitely many matrices: the lattice depends only on the input
direction modulo P². For each nonsmall direction the normalized
output is nonzero modulo P, since otherwise multiplication by
adj(N) would make the input zero modulo P. Thus this step and
the correction are certified using just the input modulo P³
for nonvanishing and P⁴ for the full output direction.

## 5. Backwards from every positive target

Use the compact interval 1/(2m) ≤ x ≤ 2 of real slopes. Outside
it undo integer upper shifts or lower shifts of step m until
inside, keeping both entries positive. These moves strictly
decrease height. At a rational point of the interval use the
two inverse drops of §3, choosing the upper prime anew if needed.

For irrational x, take consecutive continued fraction convergents
p₀/q₀ below and p₁/q₁ above, in this chronological order, arbitrarily
late. The errors qᵢ x − pᵢ decrease in magnitude and
the first is less than 1/q₁. We can take

    b = i p₀ + j p₁,         d = i q₀ + j q₁,

with relatively prime bounded integers i > j > 0 such that
d ≡ 1 modulo m. Indeed (q₀,q₁) is primitive, so prescribe a
pair of residues with dot product 1 modulo m. Choose a positive
lift j; choose i > j also avoiding all prime factors of j
not dividing m by CRT. Only finitely many residue problems occur.
Thus gcd(b,d) = 1 by unimodularity, and

    E = d x − b > 0,         d E ≤ T

for a constant T depending only on m, since d ≤ (i+j) q₁.

Fix an upper prime P ≡ 1 modulo m with P² > 2m T. Choose

    c ≡ 0 mod m,        c b ≡ −P² mod d,        m d ≤ c < 2m d
    a = (P²+c b)/d.

This is possible by CRT; also a ≡ 1 modulo m. At sufficiently
late choices the matrix N with rows (a,b), (c,d) satisfies
(5), since a and d tend to infinity. Its adjugate sends (x,1) to

    ( E, (P²−c E)/d ).

Both entries are positive and their sum is at most (T+P²)/d.
This is strict descent for sufficiently large d. The same matrix
works in an open neighborhood. For rational inputs the adjugate
is exactly the integral rescaling of the inverse required to
bound primitive height.

Compactness gives a finite list, with exceptions only at the
finitely many rational centers used by the cover.

## 6. Finite certificates and natural density

The two descents take a positive source and target to finite
exception lists, the latter backwards. Join each matching pair
of exceptions by the infinite alphabet as in §3. Test (1) is
an equivalence relation preserved by every move, even on the
backwards part. This proves that finitely many of the primes
suffice. This use of compactness and height is also the
[uniform depth argument](../MatrixMortality/PrimeDepth.lean).

Take the products A and C of the selected upper and lower primes
respectively. In the coordinate z = A x every move is a power
of U(1) or L(m/(A C)). The test (1) is unchanged by this change
of coordinate: multiplication of the top and the two primitive
reductions use units modulo m. Every multiple q of A C prime to m
inherits the words. Necessity, the axes and the sign transitions
are as in [the squarefree test](squarefree-shears.md#the-test)
and [prime depth, §8](prime-depth.md#8-more-primes-signs-and-axes).

Successful finite selections are recognizable by search. It
suffices to enumerate the following data and verify them:

* A finite alphabet as above, and words for the matrices used.
* The forward prime, small directions, entry moves and forward
  descents. For a matrix N/P use the normalized column N v/P².
  Check integrality, nonvanishing modulo P and allowed landing
  after correction by the input residues modulo P⁴. For each
  allowed residue check that the strict drops of the listed words,
  including correction, cover the positive real directions apart
  from the listed exceptions.
  Scaling a residue representative by a unit does not change its
  tests. Entry and correction words may be restricted to the
  stated integral shears.
* On the compact real interval check coverage by strict positive
  inverse drops, using an integral rescaling for each word and
  allowing finitely many specified exceptional rational rays.
  These and the forward real tests are one-variable linear
  inequalities.
* Positive words for each matching pair of exceptions.

These finite tests do not require recognizing a successful random
sequence. For a given q, run a fixed exhaustive enumeration for q
steps, accepting if a certificate found has A C dividing q.
For any fixed finite list of certificates this accepts all
sufficiently large eligible multiples of their products.

In the independent model the union of the certificate events
has probability one by §§1–5. Finite unions therefore have
probability arbitrarily close to one. By CRT each such probability
is the relative natural density of the corresponding union of
multiples among integers prime to m. This proves the computable
density-one assertion. Restricting to squarefree integers prime to
m preserves it since these have positive density.

## Verification

[Lean](../MatrixMortality/DivisorRatios.lean) checks the ternary
collision sum from bounds at the first disagreement, the weighted
second-moment step, (4) and its sign test, the lattice complement
bounds, (7), (8), the forbidden-direction subtraction and the
inverse height estimate at irrational slopes. The probability
model and estimates on primes, factor choices, construction of
the basis, selection of loops and application of the descents
are ordinary proofs.
