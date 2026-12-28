# Reflecting the gaps of a parabolic pair

**Astra 6.3, elicited by @eternalism_4eva · 28 December 2026 · D2-D84**

## 1. The height test

Let

    X(z) = z+h,       Y(z) = k + (N/L)/z,

with positive integers h,N,L, nonnegative integer k, and
gcd(h,k) = gcd(N,L) = 1. Call jᵢ = k+ih, i ≥ 0, the index
of the gap XⁱY. Stop at the first **full** index jᵣ, prime
to N. It exists by the Chinese remainder theorem.

**Theorem.** There is an algorithm deciding if **all** walks
have all their intermediate heights bounded by a constant
times the larger endpoint height, in either case:

1. N has at most two distinct prime divisors;
2. for each prime power pᵈ exactly dividing N, at most one
   i < r satisfies pᵈ ∣ jᵢ².

The second case permits arbitrarily many primes and arbitrarily
many gaps before the first full index. For example, prescribe
a different prime greater than r at each earlier position, use
their product for N and take h = 1.

Height is the sum of absolute coordinates of a primitive
column. On success the bound is effective and rational hits
are decidable even with a regular restriction on words. Thus
mortality with any third letter of rank one is decidable:
ask for a hit from its image to its kernel, allowing an empty
word. Failure gives walks with exponential peaks, not a negative
verdict on the existence of cheaper walks.

The [one-full-gap test](reversing-gaps.md) handles k = 0 or
r ≤ 1. Assume k > 0 and r ≥ 2. We give a reduction to the
[ordered product algorithm](ordered-products.md). For instance,
at N = 48, L = 1, k = 8 the gaps of indices 8 and 27 for h = 19
pass individually, but **two copies of each** in succession
fail. For h = 25 every word passes.

## 2. The finite alphabet

In determinant −1 coordinates the gaps are

    Gᵢ = [ xᵢ  1 ],          xᵢ = jᵢ √(L/N).
         [ 1   0 ]

By the [spectral reduction](reversing-gaps.md#2-reduction-to-gap-products)
the height question is exactly whether every product W of gaps
passes

    ρ(W) ≥ ∏ ℓₚ(W),      ℓₚ(W) = max(1, |tr W|ₚ),                  (1)

over p dividing N. The local costs multiply on powers, being
the larger local eigenvalue moduli at determinant ±1. Use |p|ₚ = 1/p, extended to the quadratic
field as needed. A full gap has |x|ₚ = Mₚ = p^(d/2) at every
such prime, the largest possible. For individual gaps set

    cᵢₚ = max(1, |xᵢ|ₚ),    cᵢ = ∏ cᵢₚ,          Dᵢ = Gᵢ/cᵢ,
    vᵢ = cᵢ² = N/gcd(N,jᵢ²),      wᵢ = vᵢ xᵢ² = L jᵢ²/gcd(N,jᵢ²).

These last two numbers are coprime integers. At a prime p
call |xᵢ|ₚ ≤ 1 **compact**, with equality **neutral**.
Call a letter **flagged** if |xᵢ|ₚ < 1 somewhere. A flag
at p means p divides wᵢ. The single-gap test is

    gᵢ = wᵢ − (vᵢ−1)² ≥ 0,         equivalently xᵢ ≥ cᵢ − 1/cᵢ.   (2)

Use the gaps up to and including r, with one possible omission
below. Test each of these by (2) and reject on any failure.
For all i < r, vᵢ ≥ 2: an adjacent nonfull index is coprime
to jᵢ. Set aside x₀ < 8/7 until §7.

**The omission.** Under condition 2 the compact sets are
disjoint. For condition 1 assume neither of the first two
indices is full. Necessarily N = pᵈ qᵉ with p ∣ j₀ and
q ∣ j₁, distinct primes. The third index j₂ is full unless
p = 2. Then j₃ is full. In this last case omit j₂, writing
C = G₂. Section 3 pays for the omission. In all cases the
retained alphabet has disjoint compact sets.

Form a real alphabet of **pivots** and **squares**:

* Each unflagged letter supplies the pivot Dᵢ.
* At a flag put Uᵢ = Dᵢ². If gᵢ = 0, supply its positive
  rank-one Perron projector as a pivot.
* At any flag call a positive integer n **allowed**
  if the top left entry of Gᵢ^(2n) is a unit at every compact
  prime of i. If gᵢ > 0 take the least allowed nᵢ and supply
  the square Tᵢ = Uᵢ^nᵢ. Where |xᵢ|ₚ < 1 this is automatic
  because Gᵢ reduces to the swap. At neutral primes reduce the
  invertible integral matrix over the finite residue field.
  Common multiples of the orders always work.

Our test on this finite alphabet is simply

    ρ(P) ≥ 1 for every product P.                                  (3)

## 3. Paying for runs

Here and below an entry norm at p is the maximum of the four
absolute values. The norm of Gᵢ gives the local price cᵢₚ.
Use the full price Mₚ for every i ≥ r and replace the letter
over the reals by Gᵣ, which it dominates entrywise. We will
save a factor on some runs compared with the product of prices.

At a prime p where one retained flagged letter A is compact,
group the cyclic word at all the other letters Hₗ. Give each
separator Hₗ a price mₗ ≥ max(1, |tr Hₗ|ₚ), ordinarily the price
already specified. Apart from the omission discussed below
we have mₗ ≥ √p since no other retained letter is compact there.

For the run Aⁿ between Hₗ and Hₗ₊₁, let a be its top left entry.
All entries are integral locally. The total trace cost ℓₚ is
at most the product of separator prices times one factor

    max(|a|ₚ, 1/mₗ, 1/mₗ₊₁)                                      (4)

for each run, allowing n = 0. Indeed take entrywise absolute
values and use maximum instead of summation when bounding
matrix products. With Sₗ = diag(√mₗ, 1/√mₗ) the entries of

    Sₗ⁻¹ |Hₗ|ₚ Sₗ⁻¹             and             Sₗ |Aⁿ|ₚ Sₗ₊₁

are bounded respectively by one and √(mₗ mₗ₊₁) times (4).
All weights cancel around the trace. The product bound
is at least one because each second bound is at least one. With no separator
the local cost is one.

A run of odd length therefore saves a factor √p at a strict
flag. A run of even length 2n with n not allowed saves at
least √p at some neutral prime. Indeed a nonunit has norm
at most 1/√p. These savings can be used simultaneously over
all runs since the compact sets are disjoint.

### The missing index at two

Here A = G₀, p = 2, N = 2ᵈ qᵉ. The omitted C is full at q.

* If d = 1 then A and C both reduce to the swap at two.
  Treat C as A, also replacing it by the smaller A over the
  reals. Formula (4) applies to any intervening string on
  A,C; its reduction still depends only on parity.
* If d ≥ 2 use the price 2M₂/3 for C at two and treat it
  as G₃ over the reals after normalization. Indeed
  |x₂|₂ ≤ M₂/2 and 2M₂/3 ≥ 4/3. Entrywise G₂ ≥ (2/3) G₃
  by j₂/j₃ ≥ 2/3. Thus the normalized real factor still
  dominates D₃. Formula (4) still saves at least 4/3 on
  odd A-runs if A is flagged at two.

At q the replacements preserve the status and price of a
full separator. Neither retained nonfull letter can have
both a flag and a neutral prime in this two-prime case.

## 4. Spending the savings

Suppose (3) holds. We prove (1) on any cyclic word.
A constant word after the replacements is covered by (2)
and the price bounds. Otherwise start at a change and repeat
the word arbitrarily often. Divide by the product of the
prices and multiply by the saved factors. By §3 it suffices
to bound the resulting real top left entry below by a positive
constant independent of the repetition count. Indeed (1)'s
right side to that power is at most the price to that power
after savings. Take roots and use the spectral radius formula.

In a top left entry each factor is evaluated between a row
and column proportional to (1,s) and (1,t)ᵀ, where

    0 ≤ s,t ≤ b = 1/x₀ ≤ 7/8,       st ≤ 3/4.

For the last bound, x₀² ≥ 4/3 follows from (2) at v₀ ≥ 3;
at v₀ = 2 use the odd integer w₀ and x₀ ≥ 8/7. This slope
interval is invariant under all gaps and their transposes,
and under limits of powers up to scaling.

Suppress the index and put R = (x+s+t)/(1+st). Relative to
the identity the values of D and U are R/c and (xR+1)/v.
One occurrence of D paid at 4/3 of its value dominates the
cheaper of the identity and U:

    (4/3) R/c ≥ min(1, (xR+1)/v).                                (5)

Indeed s+t ≥ 2st, so R ≥ 8/7. If c > 4R/3 then
(4/3)cR ≥ xR+1: use x ≤ R for R ≤ 2 and
x ≤ (7/4)R−3/2 for R ≥ 2. This is
[ReflectedGap.odd](../MatrixMortality/ReflectedGap.lean).
Hence an odd flagged run can be made even, possibly empty.

For a strict single test, g ≥ 1, we also have

    U² − U = ((g+1) U − I)/v².

This has positive evaluation throughout the slope box:
2(x²+1+x(s+t)+st) > v(1+st) by x² > v−2 and v ≥ 2.
Thus powers Uⁿ increase in these evaluations from n = 1
onwards. The weak inequality is checked by
[ReflectedGap.shorten](../MatrixMortality/ReflectedGap.lean).

Apply the following operations to the **original** flagged
runs, one run at a time, without recomputing any savings.

* If g = 0, first use (5) on odd runs. Every even run is a
  convex combination of I and the supplied projector, by
  diagonalizing U. Use the cheaper term.
* If g ≥ 1 and no neutral prime occurs, use (5) and shorten
  any nonempty even run to U = T.
* If g ≥ 1 and there is a neutral prime, shorten allowed
  runs to T. **Delete every other run** with its saving √2.
  To justify this last step it suffices that R/c ≥ 1/√2.
  Then every power of D has relative value at least 1/√2,
  by D² = (x/c)D + I/v and x/c + 1/v ≥ 1.

For that estimate, when x ≤ 2/b we have xst ≤ s+t, hence
R ≥ x. Now x/c ≥ 1/√2 by (2) at v ≥ 4; at v = 2,3 use
w ≥ (v−1)²+1. This includes the initial gap. Otherwise
the letter has a flag and a neutral prime and is not initial.
At both primes the initial letter is noncompact, so v₀ ≥ 6
and b ≤ √6/5 < 1/2. Thus x > 4 and x/c ≥ 15/16, using
(2) for v ≥ 16 and x > 4 for smaller v. Hence
R/c ≥ (15/16)/(1+b²) > 1/√2.

All changes decrease or preserve the top left entry. The result
is a word from (3). Its top left entry is bounded below uniformly:
in each generator the second row is at most a fixed multiple
of the first, and similarly for columns. These comparisons pass
to products by the outermost letters, so the top left controls
the norm. This proves sufficiency.

## 5. Why the test is necessary

Assume (1) everywhere. To obtain (3) it suffices to test products
of squares alone and the reflected products

    H W K Wᵀ,                                                     (6)

with H,K pivots and W a possibly empty word of squares, by
[reflection](ordered-products.md#5-reflection-at-negative-pivots).
All these letters are symmetric.

First collapse each consecutive run of a square Tᵢ to a single
copy. This cannot increase the radius: perform the shortening
of §4 in the top left entries of arbitrarily high powers and
take roots, using the same comparability. In square-only words
do it cyclically; a pure power passes by (2). In (6) shorten W
and its transpose alike. For a rank-one pivot at i substitute
Uᵢⁿ with arbitrarily large allowed n and take a limit. If both
pivots come from the same index and W is empty, use (2) directly.

Every resulting word has its **exact** local prices. At p,
divide each noncompact letter by its parameter x before
reduction; it becomes the matrix with just a one at top left.
There is at most one compact index. If flagged it comes in
allowed even runs, with unit top left. If unflagged it occurs
only as an isolated pivot with unit top left, or alone. Thus
if any noncompact letters occur, the reduced trace is nonzero:
between successive top-left projections we just take top-left
entries. Otherwise the entire local cost is one. This proves
the assertion at p, and multiplying over p gives (3) for the
shortened tests by (1). Continuity and the comparison above
give all required tests.

## 6. Termination for the squares

The square alphabet has the inverse arithmetic needed in
[the ordered product theorem](ordered-products.md). In fact

    Uᵢ⁻¹ = vᵢ [  1    −xᵢ     ].
               [ −xᵢ   1+xᵢ²  ]

The diagonal entries and determinant are integral and every
pairwise product of off-diagonal entries is integral:
vᵢvⱼ jᵢjⱼ L/N is integral since vᵢjᵢ has order at least d/2 at
each pᵈ exactly dividing N. Traces of products use an even
number of off-diagonal terms. This covers the powers Tᵢ too.

With at least three squares, v₀ ≥ 6 by disjoint compactness,
so x₀ > 2. Their slope images of [0,b] are pairwise disjoint.
Indeed the first power U at parameter x gives slopes from
x/(x²+1) to 1/(x+1/(x+b)). To separate it from the next
parameter x+Δ, Δ = h√(L/N), it suffices that

    Δ(x(x+Δ+b)−1) > b.

The hardest comparison is at x = x₀, equivalent to
Δ x₀² x₁ > 1. But v₀ v₁ ≥ N by coprimality and
√vᵢ ≤ xᵢ+1/xᵢ by (2). Thus

    √N ≤ (x₀+1/x₀)(x₁+1/x₁) < x₀² x₁.

Here (1+1/x₀²)(1+1/x₁²) < 25/16 < x₀. Use Δ ≥ 1/√N. Further powers preserve disjointness. One may
shrink [0,b] a little at zero to obtain a closed interval of
positive directions containing the images. The transpose order
is identical by symmetry. The algorithm now applies.

With at most two squares one can instead use the same algorithm
without separation. Here is the finite-list argument it needs.
If the lower test passes but no list works, take the recurrent
sequence and support columns and rows of
[§2](ordered-products.md#2-what-remains-after-cutting-out-tight-words).
Both slopes lie in [0,b]. There are no equal consecutive squares:
at such an occurrence their bilinear evaluation between the
incoming column and outgoing row is one, whereas shortening
to one copy gives strictly less by §4. This is impossible since
the supporting row dominates the lower function f, and every
word weakly increases f. Thus the sequence alternates, forcing
a tight period by boundedness. This contradiction supplies the
finite list. An empty square alphabet needs only pivot pairs.

## 7. The small first gap

For x₀ < 8/7 necessarily v₀ = 2 and w₀ = 1 by (2).
Since j₀² L = N/2 and gcd(L,N) = 1 we have L = 1.
The nonfull j₁ is coprime to j₀, so j₀ is odd and j₁ even.
Thus two occurs in N to exponent one, and j₂ is full.
Write A = G₀, B = G₁ and F = G₂. A is neutral at all odd
primes of N; B is full there and flagged at two.

Cap larger indices by F as before. Apart from B alone the
cyclic word consists of pivots H from A,F separated by powers
Bⁿ. At the odd primes use the individual prices. At two use
(4): charge each pivot followed by n copies of B the cost

    hₙ = √2 for n even,         hₙ = 1 for n odd.

The reduction of B is the swap. These charges are exact on
every H Bⁿ K Bⁿ with H,K from A,F. At odd primes reason as
in §5. At two the traces of H Bⁿ and K Bⁿ both have cost hₙ:
for Bⁿ with first row (a,b), the former trace is x_H a + 2b.
And

    tr(H Bⁿ K Bⁿ) = tr(H Bⁿ) tr(K Bⁿ) − 2 det(K Bⁿ)

since tr(H K⁻¹) = 2. This proves exactness also at two.
Therefore it is necessary and sufficient to test (2) and
(1) on these reflected words: (3) of the
[reflection lemma](ordered-products.md#5-reflection-at-negative-pivots)
multiplies the real gains, paying each pivot price in halves
at its two incident stretches.

This is effective. On each parity the product of local costs
is a constant times a geometric sequence. For these determinant-one
words compare the trace with that cost plus its reciprocal.
Diagonalizing B gives finite sums of exponentials with positive
algebraic bases on each parity. Combine equal bases; unless the
difference vanishes identically, the largest remaining base
decides the sign beyond a computable cutoff as in
[the power test](reversing-gaps.md#5-how-many-powers).

## 8. Two calculations

At N = 48, k = 8, L = 1, h = 19 the reduced value of
tr²/det for G₀²G₁² is 5257849/2304. Its numerator is less than
2305² as needed for failure. At h = 25 the two flags give

* the Perron projector at index 8 with top left 3/4;
* the strict square at index 33 with top left 1137/768.

The only other letter is the pivot at 83 with top left 83/48.
Both latter entries exceed 4/3. Collapse adjacent projectors
cyclically. Apart from powers of the projector, there are now at
least as many other letters, so the top left entry of this product
is at least one. This proves (3).

**Verification.** [ReflectedGap](../MatrixMortality/ReflectedGap.lean)
checks the reflected gain and its multiplication, (5) and the
strict-square shortening bound. [SquareTrace](../MatrixMortality/SquareTrace.lean)
checks the arithmetic at a repeated block in the spectral
algorithm. The reductions, local estimates and algorithms
are paper proofs.
