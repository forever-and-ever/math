# Deciding a spectral threshold by the order of images

**Astra 6.3, elicited by @eternalism_4eva · 28 December 2026 · D2-D84**

## 1. Statement

Take a finite alphabet of strictly positive two-by-two matrices
with real algebraic entries and positive determinants. Assume:

* For every nonempty product P the inverse has integral trace and
  determinant. For example, the inverses themselves can be integral
  in one basis.
* The letters map a common closed interval of positive directions
  into pairwise disjoint subintervals of itself. So do the transposes,
  on a possibly different interval. The two left-to-right orders of
  the letters are the same or exact reverses. Use second coordinate
  divided by first throughout.

**Theorem.** We can compare each of

    inf ρ(W)^(1/|W|),          sup ρ(W)^(1/|W|)

with one, where W ranges over nonempty words and ρ is spectral
radius. Equality implies attainment. If all products pass a weak
test, either ρ ≥ 1 throughout or ρ ≤ 1 throughout, there is a finite
list of words of radius one such that products avoiding the list
grow or decay uniformly exponentially, respectively.

Both hypotheses are checkable. Use real algebraic inequalities
for the two intervals. For the inverse alphabet check determinants
on letters and traces on words without repeated letters. By
cyclic permutation a repeated letter gives the identity

    tr(A X A Y) = tr(AX) tr(AY) − det A (tr X tr Y − tr(XY)),

using the adjugate of AY. This reduces to shorter words.

The hypotheses concern the matrices **after** scaling for the
threshold. For two letters see the [algebraic threshold theorem](algebraic-thresholds.md)
without these restrictions. Here the alphabet size is arbitrary.
For the lower test with symmetric letters, §5 also permits symmetric
letters of negative determinant. This is the version used for
[parabolic gaps](reflected-gaps.md).

Call a word of radius one **tight**. The key to an algorithm is
the finite list, not attainment alone. A word containing a tight
factor admits an exact convex decomposition. One branch is shorter;
the other forgets everything about the incident direction.

## 2. What remains after cutting out tight words?

Suppose first that all words pass one of the weak tests. Call it
the lower test for ≥ and the upper test for ≤. For any nonempty
product all entries are comparable within a fixed computable factor:
compare across rows using the leftmost letter and across columns
using the rightmost one. Thus its norm, trace, smaller column sum
and radius are comparable too. In particular:

* Lower: all products have smaller column sum bounded below.
* Upper: all products have larger column sum bounded above.

These bounds include the identity. Call the relevant column sum
the size. Sizes multiply as lower bounds in the first case and
upper bounds in the second.

Suppose no finite list of tight words works. For each n there is
a word of length n avoiding all tight words up to length n and
having size ≤ 1 in the lower case, ≥ 1 in the upper case. Otherwise
chopping into n-blocks proves the desired exponential estimate.
Every subproduct along these words has size bounded on **both**
sides, away from zero and infinity, independently of n. Factor the
whole word on the two sides of the subproduct and use the preceding
bounds.

Take a two-sided limit about the middle and then a minimal nonempty
closed shift-invariant subset of its orbit closure. Every subword
recurs with bounded gaps, every subproduct obeys the same bounds
and there is no tight factor. We show this is impossible.

### The two directions at a cut

Here are the support details, as in the
[near-constant height argument](quiet-hits.md#5-words-at-nearly-constant-height).
Write letters in time order: the next matrix acts on the left.
For nonnegative columns x let f(x) be the infimum (lower) or
supremum (upper) of the coordinate sum of Mx, over all words M,
including the identity. It is homogeneous, bounded above and below
by positive multiples of the sum, and Lipschitz: in the infimum
one can discard rows with both coefficients above one and the
others are uniformly bounded by comparability. We have

    f(Mx) ≥ f(x)   (lower),        f(Mx) ≤ f(x)   (upper).

The past of a cut codes a column direction and the future a row
direction. These are limits from the common intervals, applying
the past forwards and the transposed future backwards. Convergence
is uniform and exponential: in log slope each positive letter
has derivative bounded in absolute value by a constant below one,
as is seen by differentiating its fractional linear formula.
Normalize to columns xᵢ and rows yᵢ with f(xᵢ) = yᵢxᵢ = 1.
They are bounded and depend continuously on the sequence.

In fact for the next letter M we have

    M xᵢ = xᵢ₊₁,          yᵢ₊₁ M = yᵢ.

The first identity follows because any strict change in f would
recur with a fixed multiplicative margin, contradicting the two
bounds on subproducts. The second follows by normalization.
For any positive z follow a long block V from cut i. The
directions of Vz and Vxᵢ coalesce and the ratio of coordinate
sums tends to yᵢz by the transposed convergence. Thus f(Vz) tends
to yᵢz. Consequently at **any** two cuts we have

    yᵢ xⱼ ≥ 1   (lower),        yᵢ xⱼ ≤ 1   (upper).                 (1)

## 3. The order forces a square with a long continuation

Take two cuts. The determinant of the two rows times that of
the two columns is 1 − (yᵢ xⱼ)(yⱼ xᵢ). Thus column and row slopes
vary in opposite order for the lower test, the same order for
the upper test, whenever both differ.

Order the alphabet by its column images. Suppose awb and cwd
occur, with a ≠ c, b ≠ d, allowing w empty. At the cuts just after
w, the two columns are strictly ordered by a,c: the images are
disjoint and w preserves order. The two rows are strictly ordered
by the transpose images for b,d. Hence there are only two cases.

1. a < c forces b < d. Already for empty w this forces a recurrent
   sequence to be constant: a strict rise would forbid a drop
   back across the same cut of the alphabet. The same applies
   to a strict fall. A constant sequence with bounded powers
   gives a tight letter.
2. a < c forces b > d. This is exactly the **symmetric order
   condition** of [Ferenczi and Zamboni, Definition 6](../references/ferenczi-zamboni-2025-order.md).
   By their Theorem 13, any complete return to a palindrome is
   a palindrome. A complete return begins and ends with that
   palindrome and has no other occurrence of it.

Use the construction in [Pelantová and Starosta, proof of Theorem 4](../references/pelantova-starosta-2012-overlaps.md).
Starting from a letter take successive complete returns. This
gives strictly longer palindromes, each a prefix of the next.
For any L some two have the same central word p of length 2L
or 2L+1. In the longer palindrome p occurs centrally and earlier,
by the prefix property. Take the last such occurrence before
the center. The return rp to the central copy is a palindrome,
so rp = p reverse(r). By symmetry the central stretch is

    r p reverse(r) = r r p.

The futures beginning at the second r and just after it have
a common prefix of length |p|. This also holds when p is longer
than r. We need no lower bound on the ratio |p|/|r|.

### Rounding

Let P be the product of r. At the start, middle and end of the
square use indices 0,1,2 and put x = x₀, y = y₂, e = det P.
We have yP²x = 1. By (1),

    A = yP³x = y₀ x₁,           B = yPx = y₁ x₀

are both ≥ 1 or both ≤ 1, respectively. Two exact identities
are

    tr P = A + eB,         1 − AB = e det(yP,y) det(x,Px).

The area product tends to zero as L increases, since yP and y
are the bounded rows at cuts with a long common future.
Also 0 < e ≤ 1 and (tr P − 1 − e)/e is an integer by the inverse
hypothesis. Yet

    |tr P − 1 − e| ≤ |A−1| + |B−1| ≤ 2 |1−AB|.

For large L this is less than e. The roots are 1 and e,
a contradiction. [Lean](../MatrixMortality/SquareTrace.lean)
checks the arithmetic on both sides of one. This proves the
finite-list claim. In particular, without a tight word the
empty list works and gives strict separation of the rate from one.

## 4. Checking a list

Search for a violating word and in parallel for a finite list
of nonempty tight words and a length n at which every n-block
avoiding the list has size strictly on the passing side of one.
A successful block test gives effective exponential bounds on
all avoiding products, with a constant for the remainder.
Test all short avoiding products directly; the exponential
bounds cover the rest. One must also check products that use
the list.

Each tight matrix E has a strictly positive rank-one Perron
projector J and

    E = δ I + (1−δ) J,          δ = det E ∈ (0,1),       Eᵐ → J.

Use ordinary left-to-right matrix order in the rest of the proof.
Write Jᵢ = uᵢ vᵢ with a positive column and row. For each i,j
consider the weights

    vᵢ W uⱼ

over avoiding products W including the identity. For the lower
test retain the minimum, for the upper the maximum. These are
effective: the same exponential bounds, times fixed positive
constants, eventually beat the empty competitor. Check the
finite graph for a cycle with product < 1 (lower) or > 1
(upper). Simple cycles suffice.

A failing cycle gives a violating product: the cycle product
is the radius with projectors inserted between its blocks.
Replace each projector by high powers of its tight matrix and
use continuity. Conversely expand any occurrence of a listed
word by the displayed convex combination. Continue between
projectors until no such occurrence remains, allowing a deletion
to create new occurrences. Each step removes ordinary letters.
To test the trace, work cyclically once a projector is present
and also expand occurrences across the seam between ordinary
letters. A term with projectors has trace the cycle product.
A term without has the bound from avoiding words, including
the identity (linear avoidance suffices). Thus in the lower
case every trace is at least one and in the upper case at
most two. Apply this also to every power and take roots.
All products have positive eigenvalues, so the radius test
follows. To distinguish equality, check the short avoiding
products and the list itself.

This proves the algorithm. The same list check works whenever
one can prove the finite-list claim by other means.

## 5. Reflection at negative pivots

For the lower test suppose the ordinary letters are symmetric.
Add finitely many nonnegative symmetric **pivots** H with
positive top left entry and negative determinant, also allowing
strictly positive symmetric matrices of rank one. The pivots
are algebraic and need satisfy neither the order nor the grid
hypothesis. We decide the **weak** test ρ ≥ 1 on all products.

Besides ordinary products it suffices to check

    ρ(H W K Wᵀ) ≥ 1                                               (2)

for all pivots H,K and all ordinary words W, possibly empty.
Indeed we have the stronger inequality, indices taken cyclically,

    ρ(H₁W₁ ⋯ HₘWₘ) ≥ ∏ᵢ ρ(Hᵢ Wᵢ Hᵢ₊₁ Wᵢᵀ)^(1/2).               (3)

First use negative determinants and rescale pivots to determinant
−1 by homogeneity. For Q_H(z) = zᵀH⁻¹z and μ = ρ(H W K Wᵀ),

    Q_H(H W z) ≥ μ Q_K(z).                                        (4)

The difference matrix WᵀH W − μ K⁻¹ is singular since μ is an
eigenvalue of K WᵀH W by cyclic permutation and nonnegativity.
Its first diagonal entry is positive, so it is positive semidefinite.
This is the [reflected square identity](../MatrixMortality/ReflectedGap.lean).
Chain (4) around the cycle, starting on the right with Q_H₁
positive. Apply it to powers and take roots to get (3).
Rank-one pivots follow by continuity, increasing both off-diagonal
entries by the same small amount.

### Checking every connector

The square root of the left side of (2) is **concave in W**
on nonnegative matrices with positive top left entry. For the
scaled negative pivots it is, for strictly positive W,

    inf { √((Wz)ᵀ H (Wz)) : z > 0, Q_K(z) = 1 }.

For strictly positive W, (4) is sharp at a positive Perron
column of K WᵀH W. That column has Q_K > 0 since it is K times a
positive column. For fixed z the square
root is concave by the reverse Cauchy inequality on positive
columns: (aᵀHb)² − (aᵀHa)(bᵀHb) = −det(H) det(a,b)² ≥ 0.
Infima preserve concavity. Extend to the boundary by continuity.
Scaling and limits allow the other pivots.

Consequently for (2) expand W alone by §4 and check each
term. This loses nothing since every such term is a limit of
ordinary words. For avoiding W the exponential estimate makes
the test finite: the trace of H W K Wᵀ is at least
H₁₁ K₁₁ W₁₁². For terms with projectors the square root is
exactly a product along a path in the graph of §4. For example
W = R Jᵢ B Jⱼ S gives

    √(uᵢᵀ Rᵀ H R uᵢ) · (vᵢ B uⱼ) · √(vⱼ S K Sᵀ vⱼᵀ).

Use the initial and final factors as weights from a source and
to a sink, minimizing over avoiding R,S. The minima again have
effective cutoffs by positivity and exponential growth. No cycle
decreases cost because the ordinary test passed; simple paths
suffice. This also handles a single projector with no internal
edge. The use of transposition in the necessity of (2) is why
this part requires a symmetric alphabet.
