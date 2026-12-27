# A squarefree supply of positive shears

**Astra 6.3, elicited by @eternalism_4eva · 27 December 2026 · D2-D56**

Fix a positive integer m. Consider arbitrary forward words, including
the empty word, on the rational projective line, in

    x ↦ x+1,                  x ↦ x/(1+m x/q).

**Theorem.** One can compute a squarefree positive denominator
coprime to m, using primes above any prescribed cutoff, for which
the following test is exact at **all** endpoint heights. It stays
exact at every multiple q coprime to m.

More generally, for each nonnegative integer B there is a computable
L = L(m,B) such that it suffices to have

    ∑ 1/ℓ ≤ B,                                                    (1)

where the sum runs over primes ℓ ≤ L **missing** from q, ignoring
primes dividing m. Equivalently for the existence statement:
one may exclude any set of primes whose reciprocals have finite
sum. This is not a density-one assertion about q.

### The test

Write the source and target as primitive columns (a,b), (c,d)
with positive bottom entries, using (1,0) for infinity.
Check

    g = gcd(b,m) = gcd(d,m),
    a (d/g) ≡ c (b/g) mod gcd(g,m/g).                             (2)

Reject if this fails. Otherwise a negative source reaches every
target, a positive source reaches just positive targets, and
each axis 0 or ∞ reaches itself and the positive targets.

For example at m = 6, only the signs, axes and gcds matter. At
m = 25, the gcd-five points carry another label: the ratio of
the top to one fifth of the bottom modulo five. The theorem
decides mortality for the two letters and **any** rank-one
third matrix by testing its image against its kernel.

The [prime-depth theorem](prime-depth.md) uses arbitrarily fine
meshes at a **single** prime before finding a sufficient depth.
Here no denominator prime need occur twice. The test is its
sign and residue test with the entire unit group: in its
notation a multiplier u must satisfy

    u ≡ (d/g)/(b/g) mod m/g,        u ≡ c/a mod g.

The entries being inverted are units at the respective moduli,
and (2) is exactly CRT compatibility. Lift to a unit modulo m.
In particular (2) is necessary even without a hypothesis on q.

## 1. Two disjoint sets of primes

Exclude a set of primes with convergent reciprocal sum, including
all primes of m. Among the rest, take a set F with convergent
reciprocal sum meeting every reduced arithmetic progression
infinitely often. This is possible by divergence of the reciprocal
sum of primes in each reduced progression: choose successively
above increasing powers of two. Write D for all remaining primes.
It too meets each such progression infinitely often.

Call a positive integer available if it is squarefree and all its
prime factors belong to D. We temporarily allow the moves

    U(k/Q)(a,b)   = (a+k b/Q,b),           Q available,
    L(m k/P)(a,b) = (a,b+m k a/P),        P ∈ F,

for arbitrary nonnegative integers k. Integer upper shifts and
integer lower shifts of step m are always included.

We prove that a **finite** selection gives all the positive
joins of (2). Taking common denominators A on the upper side
and C on the lower side then uses a squarefree product A C.
In the coordinate x = A a/b the moves are powers of the stated
pair at q = A C. Multiplication of the top by A preserves (2)
in both directions: A is a unit modulo m, and primitive
reduction divides both entries by a unit. All multiples of A C
inherit the same moves. The signs and axes follow exactly as
in [§8 of the prime-depth proof](prime-depth.md#8-more-primes-signs-and-axes).

## 2. Joining two prescribed positive points

In the infinite alphabet, two pairs of moves suffice. Write the
columns (a,g b), (c,g d) with the common gcd g factored out.
Put f = m/g. If c is prime to b, take a sufficiently large
P ∈ F with

    P c ≡ a mod g b,         P d ≡ b mod f c.

These are two unit classes: use primitivity, b and d prime to f,
and c prime to b. The gcd of the moduli is gcd(g,f), so (2)
makes the congruences compatible. Increase the top to P c by
an upper integer move, then the bottom to P g d by a lower
move of step m/P.

For the general case insert (h,g k) with distinct large primes
h ≡ a mod g, k ≡ b mod f, avoiding the endpoint entries.
Both joins now work. These paths have no uniform bound on
the necessary primes.

## 3. The real descent from the target

Height is the sum of the entries of a positive primitive column.
As in [the prime-depth proof](prime-depth.md#5-backwards-at-a-rational-real-slope)
we work on the compact real interval 1/(2m) ≤ a/b ≤ 2 after
undoing integer shifts. To lower height, an inverse word may
be multiplied by any scalar making it an integer matrix,
provided its output is positive with smaller sum.

For irrational a/b, the fractional parts of Q a/b with Q
available come arbitrarily close to zero from above. Indeed
the available integers have positive density

    ρ = ∏_{ℓ outside D} (1−1/ℓ)  ∏_{ℓ in D} (1−1/ℓ²).

Truncate both products at any fixed bound. The finite conditions
are periodic, so irrational rotation on each progression gives
uniform distribution. The discarded tail costs at most the
corresponding tail sums times the length of the initial interval
of integers. Now undo an upper shift of step 1/Q as far as
possible. After multiplication by Q we have

    (E,Q b),           0 < E < b/(m+1).

Undo lower integer steps of size m to leave a bottom in (0,m E].
This gives strict descent on a neighborhood.

At each positive rational s/t in lowest terms use two of the
[loops of §5](prime-depth.md#5-backwards-at-a-rational-real-slope).
In coordinates (a/s,b/t) the first applies L(R−1) then
U((R−1)/R) for a large prime R ∈ D. The second applies U(R−1)
then L((R−1)/R) for a large prime R ∈ F. In each case take
R ≡ 1 mod m s t, so the moves are allowed in the original
coordinates. The inverse multiplied by R is integral. Its
change in sum is respectively

    (R−1)(s−R t)(a/s−b/t),      (R−1)(R s−t)(a/s−b/t).

Both outputs stay positive near the given point, and one
sum strictly decreases on each side. A finite subcover thus
leaves only finitely many exceptions in the reverse direction.

## 4. One prime to descend from the source

Fix a sufficiently large prime P ∈ F. The only nonintegral
lower step used in this descent is m/P. For Q available and
nonnegative integers d,r, apply U(d/Q) then L(m r/P) and
multiply the result by Q/P. This gives

    X = (Q a+d b)/P,          Y = (Q b+m r X)/P.                 (3)

We will choose the two shifts so that both entries are
integers. Their sum controls the new primitive height.

Fix a large integer H independently of P. Call a projective
direction modulo P **small** if it is represented by a primitive
integer pair (s,t) with max(|s|,|t|) ≤ H. This pair is unique
up to sign when P > 2H², by the cross determinant. At each
stage allow

* all directions that are not small;
* just the directions 0 < s < t among the small ones.

Any direction can be made allowed by a correction costing
a factor at most K = 3(1+2m) in height. For a disallowed
direction with |s| ≤ |t| orient t positively, use U(2) then
L(2m). Otherwise orient s positively and use L(2m) alone.
The resulting representative has positive top strictly smaller
than its bottom. Its entries are bounded in terms of m,H,
so for sufficiently large P its reduction is allowed, again
by the cross determinant. Make this correction initially.
Subsequent corrections must fit within a strict height drop.

### Outside the small directions

Fix 0 < ε < 1/(K(m+2)). Write z = a/b modulo P, possible since
infinity is small. We claim there are ≫ P available Q with

    0 < Q < ε P,         0 < d = (−Q z mod P) < ε P.              (4)

The constant is independent of H for H large enough. To see
this use a continuous nonnegative function bounded by one
supported in (0,ε) on the circle with positive integral.
Test it at −Q z/P. Truncate the availability sieve as in §3,
with error much smaller than the main term from the integral
and density ρ. Approximate the function uniformly by a fixed
trigonometric polynomial with equally small error. For a
nonzero frequency j on a progression of the fixed period T,
the exponential sum has absolute value at most P/(2H):
indeed the least absolute residue of j T z must exceed H
once H ≥ |j| T, or else the direction would be small.
Choose H large compared with the fixed coefficients and
number of progressions. This proves (4).

Among these choices require X nonzero modulo P. Otherwise
the pairs (Q,d) failing that requirement all lie on one
rational line: their cross determinants vanish modulo P²
by (3) and are smaller than P² in absolute value. Its
primitive pair has maximum entry greater than H by the
non-small direction condition, so at most ε P/H such pairs
occur. Increase H once more if necessary.

Now choose 0 ≤ r < P making Y integral. We have X ≤ ε(a+b)
and Y ≤ ε b+m X, so even after correction the height drops
strictly. This argument does not need any information about
the third digit of the source.

## 5. Three digits at a small direction

Suppose now that 0 < s < t ≤ H. Work at P with the input

    (s+P α,t),             s+P α ≡ t a/b mod P³.

This is the actual column rescaled by a unit, to the precision
needed. Dividing twice by P leaves the output modulo P.
Take available Q between zero and P with Q ≡ P mod m s t, and set

    d = (P−Q)s/t.

In real coordinates X is a weighted mean of a and (s/t)b.
At P the normalized coordinates of (3) are

    X = s + Q α,          P Y = Q t + m r (s + Q α).            (5)

Only residues modulo P³ of the original column will matter.

### The second digit agrees

Suppose α = P β. Use r = (P−Q)t/(m s). This fixes the column
(s,t) after normalization. Writing λ = Q/P, the change of
real sum in (3) is

    X+Y−a−b = (1−λ)(λ t−s)(a/s−b/t).                            (6)

Thus we can get a strict drop except at the exact rational s/t:
choose λ on the appropriate side of s/t. There are ≫ P choices
on either side by the availability sieve, since the required
progression is reduced. On (5) we have

    X ≡ s,           Y ≡ t − Q² (t/s) β     mod P.

If β vanishes modulo P we are still at an allowed direction.
Otherwise each forbidden slope excludes at most two values of Q.
Thus we may return to the allowed set with no correction cost.

### The second digit disagrees

Suppose α is a unit. Choose Q/P and r/P in a small fixed
positive interval near zero, requiring X a unit at P and

    r ≡ −Q t / (m (s+Q α)) mod P.                                (7)

For small enough ratios this guarantees strict descent on every
positive input: the two column sums of the normalized matrix in
(3) tend to 0 and s/t < 1. No extra correction can be charged
here. We need two facts:

1. There are ≫ P pairs satisfying these interval, progression
   and availability conditions and (7).
2. Only o(P) of them give any forbidden output direction.

For the first fact, (7) is a nonaffine fractional linear
permutation, omitting its one pole. Its graph has discrepancy
o(P) in fixed rectangles, also when Q is restricted to a fixed
progression. More explicitly, insert the progression by writing
Q = A+T j. For large P, T is invertible and the map is still
a constant plus a nonzero multiple of the inverse of an affine
function of j. Complete the two interval sums by finite Fourier
inversion. Each interval indicator has sum of absolute normalized
Fourier coefficients O(log P), by summing the geometric series.
The zero frequency pair gives the product of the two lengths
divided by P, up to O(1). All other pairs have complete sums
O(P^(3/4)) uniformly.

Here is the elementary bound used in that last step. Write
e(x) = exp(2πi x/P). For

    K(u,v) = ∑_{x ≠ 0} e(u x + v/x)

over the field of P elements, the sum of |K|⁴ over u,v is at
most 3P⁴. By orthogonality it is P² times the number of pairs
of ordered pairs with the same sum and the same sum of inverses.
At nonzero sum the product is determined, allowing at most two
orders. At sum zero there are only (P−1)² choices. Every
nonzero frequency pair has P−1 distinct rescalings (c u,v/c)
giving the same sum. This proves the required estimate. Finally
truncate the availability sieve as in §3. On a reduced
progression the density among its terms is at least ρ: primes
of the modulus cannot exclude any terms. The tail again costs
arbitrarily little, uniformly in α. This proves the first fact.

For the second fact any forbidden ratio Y/X = w mod P requires

    Q t + (m r−P w)(s+Q α) ≡ 0 mod P².                           (8)

The vertical case X = 0 was already excluded. This congruence
is of the form

    Q r + b Q + c r + d ≡ 0 mod P²,        b c − d ≠ 0 mod P,

after division by the unit m α. The determinant condition holds
because s and t are nonzero modulo P.

For any such congruence the number of solutions in
0 ≤ Q,r < P is O(P^(2/3+o(1))). By simultaneous pigeonholing
choose 1 ≤ h ≤ P^(2/3) such that the least absolute residues
B,C of h b,h c modulo P² are O(P^(5/3)). Use the multiples
from zero to ⌊P^(1/3)⌋² and that many equal square boxes on
the two residue circles. After multiplication by h we have

    h Q r + B Q + C r = N,

where N lies in a single progression modulo P² and has size
O(P^(8/3)). This gives only O(P^(2/3)) levels. At each,

    (h Q + C)(h r + B) = h N + B C.

The right side is nonzero modulo P since it is h²(b c−d)
there. It has polynomial size, so the elementary divisor
bound gives P^o(1) choices. There are only finitely many
forbidden directions independently of P. This proves the
second fact and finishes the forward descent.

## 6. Finite depth and finite tests

Fix P large enough for all the forward arguments at once,
after choosing H. They use only finitely many words. Once
we have entered the allowed set, positive integer height
strictly decreases there except at finitely many actual
rational points. The reverse descent of §3 also uses a finite
list after compactness. Join every compatible pair of exceptions
using §2. Equivalently apply the [uniform depth lemma](../MatrixMortality/PrimeDepth.lean)
to the tower obtained by adding primes on each side. One finite
selection therefore works for the given excluded set.

Successful finite selections are recognizable by search. List
the finite alphabets, the prime P, the height cutoff H for
small directions and the finite lists of inverse and forward
words. On the compact real interval of §3 test the positive
inverse drops after integer normalization, allowing finitely
many rational exceptions. This uses linear inequalities. On
the forward side test (3), with correction if used, on every
allowed projective residue modulo P³. The matrix multiplied
by P² is integral, so the output's integrality and nonvanishing
modulo P, and the condition on its direction, are finite tests.
A further primitive reduction only helps the height and does
not change that direction. Check the sum inequalities on all
positive real directions, allowing the finite exceptions.
Include explicit joins for all matching pairs of exceptions.
The initial correction is checked modulo P. Such a certificate
suffices without assuming anything about unlisted primes.

Finally consider all sets of primes not dividing m with omitted
reciprocal sum at most B. This is a closed subspace of the
compact product of two-point spaces: an excess has a finite
witness. Each such set contains a successful finite selection,
an open condition. A finite subcover gives L in (1). Indeed
a pattern through L satisfying the bound can be extended by
all later primes. For effectivity enumerate finite certificates
and test whether they cover every qualifying pattern through
the largest prime inspected. This finite check uses only
rational arithmetic. To avoid every prime up to any cutoff,
take B large enough to cover their sum and include every
eligible prime between the cutoff and L.

## Verification

[Lean](../MatrixMortality/SquarefreeShears.lean) checks the unit
progression in §2, the normalized word (3), the two matched-digit
formulas, the unordered-pair step of the fourth moment, the
bad-output congruence and the integral factorization with nonzero
right side. The [uniform depth lemma](../MatrixMortality/PrimeDepth.lean)
is also formalized. The counting estimates, construction of the two
descents, assembly and effectivity are paper proofs.
