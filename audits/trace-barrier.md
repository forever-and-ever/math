# The second eigenvalue of every binary product

**Astra 6.3, elicited by @eternalism_4eva · 27 December 2026 · D2-D70**

Let A,B be **nonnegative nonsingular integer matrices of order two**.
For a nonempty word W let σ(W) be the smaller of the two eigenvalue
moduli, counting multiplicities. Products are ordinary matrix products;
do not divide out content.

**Theorem.** One can decide each of the four statements

    σ(W) < 1,     σ(W) ≤ 1,     σ(W) > 1,     σ(W) ≥ 1

quantified over **all nonempty words**. Moreover either strict inequality,
if true throughout, holds at a uniform exponential rate: there is
some c > 0 strictly on the indicated side of one such that the
inequality holds with 1 replaced by c^|W|. In particular if a weak
inequality holds without that uniform gap, equality is attained by
a finite word.

Thus one can decide whether **every nonempty product is Pisot** in
the terminology of [Avila and Delecroix, §1](../references/avila-delecroix-2015-pisot.md):
a simple dominant eigenvalue with all others of modulus less than one.
The integer determinant is nonzero, so the dominant modulus is then
strictly above one. There are no assumptions of unimodularity, strict
positivity or primitivity. For related classifications for the **upper**
spectral radius of real pairs, including a Christoffel tree, see
[Laskawiec, Theorem 1.10 and §9](../references/laskawiec-2025-spectrum-maximizing.md).
We prove both tests directly. The harder one here is for a **lower**
spectral radius.

## 1. Application to planar mortality

Say two matrices control heights if every intermediate primitive height
of every walk on rational lines is at most a fixed multiple of the
larger endpoint height. Use the sum norm on primitive integral columns.

**Corollary.** For the pair above with no common nonempty finite
invariant set over the algebraic closure:

* If every σ(W) ≤ 1 then the pair controls heights, with **arbitrary**
  determinant factors.
* Suppose the determinant moduli are powers of one prime and every
  product has entries of gcd one. Then height control is **decidable**.
  It holds exactly when one of the two weak inequalities holds
  throughout.

Indeed the nonnegative cone supplies the [closed interval test](closed-cones.md).
For an integral product of determinant modulus D and spectral
radius ρ(W), the product over all primes of max(1, |tr²/det|ₚ) is
at most D. Thus ρ(W) ≥ D puts every comparison on the high side:
the real factor ρ(W)²/D is at least D. In the
one-prime case that product of local factors is exactly D: for D > 1
a trace divisible by the prime would make the square vanish modulo
that prime by Cayley–Hamilton. The only nontrivial comparison is
then ρ(W) versus D. Check the gcd hypothesis by finite matrix
multiplication modulo the prime. Here and below gcd one is unrelated
to the Perron–Frobenius use of “primitive”.

On success one can compute the height constant and decide point
reachability, even under a regular word constraint. For a third
matrix of rank one this decides mortality: test for a word taking
its image to its kernel, allowing the empty word. Failure gives
exponential peaks, not a decision on endpoint reachability.

### An equality missed by fixed rows

Take

    A = [4 1]      B = [1 1]
        [1 1]          [1 4].

Both determinants are three, and modulo three both matrices are all
ones. Every product has entries of gcd one. The function

    f(x,y) = min(2x+y, x+2y)

on nonnegative columns gains at least a factor three under either
letter, so σ(W) ≤ 1 throughout. But AB and BA have eigenvalues 9,1.
No [fixed-row block certificate](quadratic-hits.md) works for the
full determinant: if a positive row expands by at least the determinant
at some common block length, it does so at twice that length. For the
alternating words equality on their positive Perron columns forces
equality as rows, hence a common Perron row of AB and BA. Those rows
are distinct. The upper block bound already fails on powers of A.

## 2. The arithmetic of a repeat

From now on divide each letter by the **absolute determinant of
the original integer matrix**. Use X,Y and also A,B for normalized
letters and words. This normalization
is multiplicative. Write

    u = det X,      t = tr X,      g(X) = t − 1 − u.

Then |u| ≤ 1 and the sign of g is the sign of ρ(X)−1. Indeed the
nonnegative eigenvalue of larger modulus is ρ(X), and the other is
at most one, with equality possible only if both are one. In this
normalization ρ is the reciprocal of the original σ. The **lower test**
asks for g ≥ 0 throughout, the **upper test** for g ≤ 0. Call a word
tight if g = 0. If u > 0, integrality gives

    g(X) < 0  ⇒  t ≤ 1,           g(X) > 0  ⇒  t ≥ 1 + 2u.       (1)

This whole extra step of size u is where the threshold matters.

Use the same notation for blocks. With w = det Y, Cayley–Hamilton gives

    g(X²Y) = t g(XY) − u g(Y) + (1+uw) g(X)                      (2)
           = g(XY) + (t−1) tr(XY) − u (tr Y − (1−u)w).           (3)

Y may be empty, with g(I) = 0. A shortest violation of either test
is still shortest after a cyclic rotation. By (2) it cannot contain
a square of a reversing block (u < 0), even across the join. The
coefficients all have the right sign. A power of a shorter word
cannot be a shortest violation either.

## 3. A tight preserving letter

First test both letters. In either test take any tight X with
0 < u < 1 and call the other letter Y. Put

    P = (X−uI)/(1−u),        X = uI + (1−u)P.

This is a nonnegative rank-one projector, the limit of Xⁿ.
**Just test tr(PY) against one on the requested side.** This is
necessary by taking the limit on XⁿY. To prove sufficiency put
fₙ = tr(PYⁿ), v = det Y. Then f₀ = 1 and

    fₙ₊₂ = tr(Y) fₙ₊₁ − v fₙ.

For v < 0 this propagates the bound at the first two indices,
since the coefficient sum is 1+g(Y). For v > 0 use

    fₙ₊₂−fₙ₊₁ = v(fₙ₊₁−fₙ) + g(Y) fₙ₊₁

and nonnegativity. In a trace with i copies of X and j copies of Y
expand each X as the convex combination above. Every term with
at least one P has trace a product of the fₙ by rank one and cyclic
invariance. The remaining term has weight uⁱ and trace tr(Yʲ),
on the required side of 1+vʲ. This gives the bound 1+uⁱvʲ.

For a preserving determinant-one letter the original integer
diagonals are at least one. In the lower test it can be deleted
entrywise. In the upper test it must be the identity or a nontrivial
unit triangular shear. In the latter case, if the partner has a nonzero
entry opposite the shear, tr(XⁿY) grows without bound, so reject.
Otherwise both are triangular and the diagonal test suffices: each
normalized diagonal must be at most one. The identity is redundant.

## 4. The upper test

After the preserving equality cases in §3,
**test only X,Y,XY**. A shortest violation cannot have a double
of a strictly passing preserving letter by (1) and (3):
tr Y ≥ (1−u)w even for arbitrary remaining blocks Y, since for
w > 0 we have tr Y ≥ 2√w ≥ 2w. Reversing doubles are excluded
by (2). A mixed cyclic word without doubles is a power of the
alternating pair up to rotation.

## 5. The lower test with a reversing letter

If both reverse, (2) again leaves just the letters and their product.
Otherwise write A for the preserving letter and E for the reversing
one. It remains to handle ρ(A) > 1. We claim it suffices to test

    A,       Aⁿ E    (n ≥ 0).                                     (4)

We will either multiply the gains of the gaps AⁿE or multiply
the gains of the individual letters.

Use a real eigenbasis in which A = diag(α,β), with α > 1 and
0 < β < 1. Write E in this basis as

    [b c]
    [d e].

Here b ≥ 0 by the limit of tr(AⁿE)/αⁿ. If cd = 0 we have triangular
matrices and b ≥ |e| by det E < 0 and tr E ≥ 0. The claim follows.
Otherwise rescale the basis to make d = c or d = −c.

* **Equal signs.** Use the indefinite quadratic form Q of the symmetric
  matrix E. With D = Aⁿ, the gap DE is self-adjoint for Q since EDE
  is symmetric. On a real eigenvector z of eigenvalue r we have
  Q(z) = r zᵀ D⁻¹ z. There are two distinct real roots, one positive
  and one negative, with the positive one of larger or equal modulus.
  Thus Q is positive on the dominant positive eigendirection, negative
  on the other, and the two are orthogonal for Q. Consequently
  Q(DE z) ≥ ρ(DE)² Q(z) on all vectors.
* **Opposite signs.** Use Q(x,y) = x²−y². A gains its squared
  radius. For E with positive eigenvalue r, b > 0 > e by the
  determinant sign, and (b−r)(r−e) = c². Thus b−r > 0 and

      (b−r)(Q(Ez)−r² Q(z)) = (b+e)((b−r)x + c y)² ≥ 0.

  So in this case even the individual gains multiply.

For a product with a common gain inequality, start where Q is
positive and apply the product repeatedly. The exponential norm
growth gives the asserted spectral lower bound. Any mixed cyclic
product is a product of gaps up to rotation.

To make (4) finite write tr(AⁿE) = b αⁿ + e βⁿ. If b is zero the
test fails eventually. Otherwise the trace tends to infinity.
There is also a rational stop: with hₙ = g(Aⁿ E),

    hₙ₊₂−hₙ₊₁ = det(A) (hₙ₊₁−hₙ) + g(A) tr(Aⁿ⁺¹ E).

After the first nondecrease the gaps never decrease.

## 6. Positive determinants: the two cuts

The remaining lower test has two **strictly** passing preserving
letters with original determinants d₀,d₁ ≥ 2. Both matrices are
strictly positive. Indeed if triangular then the larger diagonal
cannot exceed the product of the two positive integer diagonals.
If d₀ = d₁ = 2, every original column sum is at least two, so
accept. A common eigenline is easy: it must be dominant for
both or secondary for both, by the signs of the eigenvectors.
The radii multiply. These cases are finished separately. Check also the alternating
product before branching; a violation in any direct test rejects
immediately.

### Reading the cyclic product

Test that the two images of the limiting interval are disjoint,
both for the letters and for their transposes. In either system
this interval joins the two positive Perron lines in the simplex
of nonnegative columns of sum one. Both increasing maps take the
interval into itself, fixing their respective endpoints. They move
an interior point toward their own endpoint, as seen by iteration.
These are exact quadratic comparisons.

If either disjointness test fails, reject. Indeed, the two images
would cover the interval, hence so would all products at each depth.
For an original product M, the length of the image of the *whole*
simplex in its first coordinate is

    det M / (product of column sums).

The column sums are uniformly comparable by strict positivity
of the rightmost factor, and bound the spectral radius between
them. Thus if all products pass, the displayed length is at most
C/d(M), where d(M) = det M. At depth n the sum is at most

    C (1/d₀ + 1/d₁)ⁿ → 0,

impossible on a nondegenerate interval. The same holds for transposes.

Now suppose a shortest violation W exists. At each cut record the
positive Perron column and row of the cyclic product beginning just
to the **right** of the cut in written matrix order. The column is
in the interval of its first letter and the row in the transposed
interval of its last letter. Indeed a cyclic product fixes a point
in the limiting interval by continuity, necessarily its Perron line.

**The two orders of these records are opposite.** For two distinct
cuts write the cyclic products as XY,YX, rescaling each of the two
nonempty factors independently to Perron root one. The two new
products have radius strictly below one: each shorter factor passed,
so rescaling could only decrease the radius. Put a = det X, b = det Y.
Then tr X = 1+a and tr Y = 1+b. The identity

    det(XY−YX) = (tr(XY)−a−b)(1+ab−tr(XY))

is positive. Indeed the first factor is tr((X−aI)(Y−bI)), positive
by the Perron projectors. The second is positive by the radius
test. On the other hand, subtract the common smaller eigenvalue
times I from XY and YX and write the resulting rank-one matrices
as x r and y s for positive columns x,y and positive rows r,s.
Now

    det(XY−YX) = −det[x y] det[r; s].

This proves the opposite orders, including distinctness.

For a mixed cyclic word, compare a cut A|B with a cut B|A.
The opposite orders force the ordering of the two letter intervals
to agree with that for the transposes. Comparing A|A with B|B
would then be impossible. **At least one double is absent.**

### Two children

If BB is absent, pair each B with the immediately preceding A
around the circle. Thus up to rotation W is a product in A,AB.
Likewise when AA is absent. Recurse on exactly the two pairs

    (A, AB),        (B, BA).                                      (5)

The substitutions are in normalized matrices, equivalently in the
original matrices followed by normalization. Both children must pass,
since every child word is a parent word. The cuts prove sufficiency.
At a child start again with the tests for the two letters and the
preceding special cases. We give the finite stopping rules next.

## 7. Why this is a finite tree

After these tests accept without branching in either case below.

1. There is a positive row f with f A ≥ f and f B ≥ f, entrywise.
   This is a pair of linear tests in the ratio of its entries for each matrix.
2. For all four ordered choices M,N from A,B we have

       2 M N > N      entrywise.                                  (6)

For the second rule no double M² can occur in a shortest violation.
Write it cyclically as M²Y. If Y is empty this is clear. Otherwise
(6) on the first letter of Y gives 2 tr(MY) > tr Y. Use (1) and (3):

    g(M²Y) ≥ g(MY) + det M · (2 tr(MY) − tr Y) ≥ 0.

The determinant correction dropped here is nonnegative. Without
doubles the alternating test suffices.

On an infinite branch of (5), suppose first that one word stays
fixed from some point on. The pairs, ignoring order, are then
A, AⁿB for a fixed strictly passing A. Its Perron row f makes
f AⁿB = ρ(A)ⁿ f B eventually exceed f, giving stop 1.

Otherwise the shorter of the two original word lengths tends to
infinity: lengths are nondecreasing after sorting, and retaining a
fixed shorter length would keep the same shorter word. Thus the
common prefix length also tends to infinity, by (5). Images of the
whole nonnegative cone by such prefixes have diameters tending
uniformly to zero in projective coordinates. For example, after
one letter the ratio x of entries ranges in a compact positive
interval. For each original letter with rows (a,b),(c,d) the
absolute derivative in log x is

    |ad−bc| x / ((ax+b)(cx+d)),

uniformly below one. In particular every column of N is within
a factor tending to one, **entrywise after sum normalization**,
of the Perron column of M. So the ratios (MN)ᵢⱼ / Nᵢⱼ are at least
(1−o(1))ρ(M), forcing (6). There is no infinite branch and branching
is finite. No bound supplied in advance on the depth is needed.

## 8. Strict inequalities

If a weak test succeeds and has encountered a tight product, equality
holds on an actual word. We show that otherwise passage is uniform.
We include details because an unattained limiting rate of one would
not be recognized by a search for equalities.

### Upper

All letters and the alternating product pass strictly. For each
preserving letter X we have, entrywise,

    X² ≤ X,          X³ ≤ (1−det X)X

by Cayley–Hamilton and tr X ≤ 1. For words without reversing doubles,
shorten each preserving run of length k to one letter, gaining a factor
at most (1−det X)^⌊(k−1)/2⌋. The remaining alternating word of length m
has norm at most C rᵐ for some r < 1 by the alternating product test
and the power formula, allowing both orders and one end letter.
Since the original length is at most twice m plus twice the sum of
the floors, the norm decays uniformly exponentially.

For a reversing X, tr X + |det X| < 1. Increase the decay base R < 1
just obtained toward one so tr X / R + |det X| / R² ≤ 1 for all
reversing letters. A norm bound C Rⁿ including the empty word now
holds by induction: expand any reversing square using
X² = tr(X) X + |det X| I and use the two shorter bounds.
Apply the norm bound to powers of each word to remove the constant.

### Lower

We first dispose of the special cases.

* With two reversing letters the three strict tests persist on multiplying
  both by a common factor a little below one. Equation (2) still works.
* With mixed signs use §5. For individual gains the conclusion is immediate.
  For gap gains, tr(AⁿE) grows exponentially with positive leading
  coefficient, so the radii have a uniform exponential margin in n+1
  after also using the finitely many short strict tests. Multiply the
  gains and allow pure A words separately.
* For two preserving letters both strictly passing we have strict
  positivity, even at original determinant one. Such a determinant-one
  letter increases each coordinate by a uniform factor greater than one
  on sum-normalized columns in the compact interior interval of images
  of the two letters: its diagonals are at least one and off-diagonals
  positive. Start on the Perron column of the whole word, which also
  lies in this interval. Delete all copies of that letter by entrywise
  comparison, retaining this gain per copy. For the other letter use
  its positive Perron row to measure the total gain.
* For d₀ = d₁ = 2 each letter has at least one column sum strictly
  greater than two before normalization. Thus on the same interval
  the sum gains a uniform factor greater than one. For a common
  eigenline use multiplicativity.

At stop 1 of §7 the row inequality for each letter is strict on
at least one coordinate, or the letter would be tight. On the
compact interval this gives uniform strict gain in that row.
At stop 2 rescale both letters by a common factor slightly below
one. The single and alternating tests persist. In place of (1)
and (6) together retain the four **strict** inequalities

    (tr M − 1) M N > det(M) N,

true before rescaling. Equation (3) still rules out doubles, proving
the uniform gap here too.

Finally, if both children enjoy uniform lower growth in their own
lengths, the parent does too. Rescale the parent letters slightly
down so the child inequalities still hold: a child letter costs at
most two rescalings. The projective intervals have not changed.
The opposite-order proof of §6 still applies to any shortest
violation; it needs the individual tests, separation and the two
child bounds, not integrality. Induct up the finite tree.

These uniform conclusions let us compare **both the joint and the
lower spectral radius of the normalized pair** with the number one. Indeed the
supremum and infimum of the per-letter spectral radii over periodic
words equal the corresponding norm rates here. In the strictly positive
case this follows from uniform comparability of column sums. In general
the infimum follows by the norm bound on radius and by repeating a word;
for the supremum use the upper norm proof for strict passage, and a
common triangular form or trace probes as below for weak passage.

If the original matrices have a common invariant line, work in an
upper triangular basis. When every product passes the upper test the
diagonal entries are of modulus at most one and off-diagonal growth
is at most linear. In the absence of a common line the span of
products, including I, is
the full real matrix algebra: in an eigenbasis of a letter with
distinct eigenvalues its two projectors together with the other
letter give all matrix units. If neither letter has distinct eigenvalues,
two nontrivial Jordan parts with different eigenlines give the two
opposite matrix units up to scale in the basis of their kernels.
When all products pass, trace against four basis products bounds every
entry. Thus the upper norm rate is at most one. The same reasoning
after rescaling gives the equality of rates.

## Verification

[TraceBarrier](../MatrixMortality/TraceBarrier.lean) checks (2), both
repeat estimates from (3), propagation of the entrywise estimate
and the recurrence for contact with a tight letter.
[CyclicCuts](../MatrixMortality/CyclicCuts.lean) checks the commutator
factorization, positivity and the opposite orders given the two
rank-one decompositions. [ReversingRun](../MatrixMortality/ReversingRun.lean)
checks the squared gains in both charts and the recurrence stop.
The spectral arguments, cyclic coding, termination, uniformity and
decision algorithms are ordinary proofs.
