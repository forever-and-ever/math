# Which binary pulses can pass a product of rates?

**Astra 6.3, elicited by @eternalism_4eva · 27 December 2026 · D2-O41**

Use the [two returns](three-tick.md) A and B for any integer p ≥ 2:

    n = p+1,   R = 2p+1,   D = n/p,   C = nR/p,   L = nR+p,
    X(x) = x+1,    Y(x) = C/(D+x),    Fₖ = Y Xᵏ,
    A = F_R,       B = F_n F₀.

In w = (C+x)/(C(1−x)) the actions are A(w) = w/q,
B(w) = w/g−1, with q = −1/C and g = p²/R² = q²n².
A **monomial** here is a signed product of integer powers of
q and g, equivalently ±qⁱ n²ʲ. Its **class** retains the displayed
sign and j, forgetting powers of q. These data are unique.

An input register has marks K q^(−m). Consider the comparison

    B Aᵐ P(K q^(−m)) = K′ q^(−m−ℓ)                          (1)

at infinitely many nonnegative m. Allow any word P in X,Y,
any fixed integer lag ℓ of either sign, and different nonzero
coefficients K and K′. Leading or trailing extra fixed ticks
can equally well be absorbed in the formula.

**Theorem.** If K and K′ are monomials, every input class is

    negative sign, j ∈ {−2,−1,0},

and every output class is

    positive sign, j = −2,     or     negative sign, j ≥ 2.

In particular **two such comparisons cannot be chained**, even
changing the pulse and allowing changes of index origin. This
is a restriction on the two coefficients, not on the length of
the word. The repeatable gap 161 has K = 10/27; its reciprocal
coefficient is 8/135 = −25 q³, outside the monomials.

We give a classification of the pulses as well. By solving (1)
on infinitely many points the problem is exactly to find

    P(w) = H + c/w,    c = gK,    H = g K′ q^(−ℓ).            (2)

There really are examples of the second output type. At p = 2,

    X F₄₈₂₁ F₆ : w ↦ −729 − q²/w.

It takes input class (−,−1) to output class (−,2). Merely
getting both entries to be products of the rates does not close
the loop.

## Trimming both ends

The pole condition in x is P(−C) = 1. Use the involution
J(x) = −C/x, acting by q/w. Put W∗ = J W⁻¹ J. It reverses
products and fixes each Fₖ. It sends X to Z(x) = Cx/(C+x).
We work with expressions

    Xˢ W Zᵉ,     W = F_(k₁) … F_(k_N).

Start with e = 0. Remove A or B from the left when possible
and do the same on the reversed expression. Precisely, when
s = 0 one may remove A for k₁ ≥ R, leaving k₁−R translations,
or B for k₁ = n and N ≥ 2, leaving k₂ translations. On reversal
interchange s,e and reverse the gap list. Each removal decreases N,
and preserves the pole condition. We arrive at

    P = U T V∗,     U,V ∈ (A|B)*,     T trimmed.

The proof uses Z only for this analysis; it is not an added
generator. In w write

    U⁻¹(w) = λ_U w + σ_U,     V⁻¹(w) = λ_V w + σ_V.
    T(w) = H₀ + c₀/w.

The slopes λ are products of q and g. The translations σ are
finite addresses from zero under a(w) = qw, b(w) = g(1+w).
They lie in [−ρt,t] with ρ = 1/C ≤ 2/15 and t = g/(1−g) < 1/3.
They are divisible by p² locally at every prime of p. Here
congruences modulo a composite integer use rational denominators
coprime to it.

Substitution gives

    c = c₀ λ_V/λ_U,
    h = λ_U H = H₀ + (c₀/q) σ_V − σ_U.                      (3)

Thus c₀ and h are monomials. Reversal preserves the test:
the reversed core has reciprocal coefficient q²/c₀, and its
adjusted constant is −qh/c₀ with U,V interchanged.

## Two end gaps

For now take e = 0. We have N ≥ 1 since C is not an integer.
With just one gap the pole condition requires either an integral
C or an integral C divided by a positive integer, impossible.
Use the integral lift of Fₖ with rows (0,nR),(p,n+pk). Write

    T (−nR,p)ᵗ = l (1,1)ᵗ.

For a prime dividing p, measure orders in units of its order in
p. Let m be the order of l. Starting from (1,1) the second
coordinate stays a unit. If T(1,1)ᵗ = (u,v)ᵗ, taking determinants
with the displayed column gives ord(v−u) = N−m. The change of
basis with columns (nR,nR)ᵗ and (−nR,p)ᵗ now gives

    c₀ = −l²/((nR)² (−pnR)ᴺ),       ord(H₀) = m−N.           (4)

Indeed H₀ = (pu+nR v)/(nR(v−u)); its numerator is a unit.
In particular 0 ≤ m ≤ N. Since ord(c₀) = 2m−N, neither
correction in (3) affects the order of H₀. Thus m is an
integer, the same at every prime of p, because h is a monomial.

Set r = R+1−k_N. Trimming gives 2 ≤ r ≤ 2n and r ≠ n.
If r ≠ R then **m = 2**. To see this, the column after the
first two applications, divided by p², is

    (−nRr, n(R−r)−p r k_(N−1))ᵗ.

Since r ≢ 1 modulo p, at some prime of p the order f of R−r
is below one. At f = 0 the bottom is a unit and remains so.
At 0 < f < 1 the top is a unit and the bottom has order f.
We cannot end there, and on the next application exactly f
more is removed, leaving a unit at the bottom. This would give
m = 2+f, impossible.

In this case peel one gap from the output of T∗ on 1.
The leftmost gap is F_(k_N). The remaining expression on 1 has residue 1
modulo p: Zˢ(1) has that residue and so does every F digit.
The adjusted constant of T∗ is −qh/c₀ of order −1. Write it
as ε q⁻¹ n²ʲ with ε = ±1. The true constant differs by terms
of strictly higher order at every prime of p. In fact the
corrections in (3) on that side have orders at least 2 and
N−1, since ord(q²/c₀) = N−2. Inverting the leading gap in
x, using C/x−D = R+1+(C+1)/(w−1), therefore gives

    r−ε ≡ 1 modulo p.
    Hence r ∈ {2,p+2,2p+2,p,2p}.                              (5)

### No outer translations

Suppose s = e = 0. If neither end has gap 1, apply m = 2
from both ends. The two m values sum to N+1 by (4) and
reversal, so N = 3. With r′ = R+1−k₁ the middle gap and
coefficient are

    k₂ = C/r + C/r′ − D,       c₀ = −q (r/r′)².

A monomial requires r/r′ to be a power of n. Distinct ends
would have to be 2 and 2n, giving k₂ = p+3/2. For equal ends
the gap is n(2R−r)/(p r). Test (5): r = p+2 gives
3n/(p+2), not an integer; r = p or 2p requires p dividing 2.
The surviving words are

    F₀ F₁ F₀,     F_(R−1) F_(2n) F_(R−1).

If just the left gap is 1, then the next gap Fₖ must have
input −k, since its output must be R. There are at least
three gaps since −C is not integral. At primes of R use units
of the order in R. By (4) and the monomial form of c₀ we have
ord(l) = N−1 there: the order of c₀ is the negative of its
order at p. Each gap removes at most one unit of common
content on a primitive column by the determinant. The last
two applications, from −k through R to 1, remove zero and
one respectively. Thus the first application must remove
one at every such prime. Its output column is p(nR,−pr)ᵗ,
so R divides r, impossible. Reverse for the other orientation.

With both end gaps 1 the first application gives −D, the
second gives a positive point or ∞. Just before the last two
applications the value must be a nonpositive integer. The
only possibility is zero, directly after ∞, giving

    F₁ F₀ F_d F₀ F₁,      d ≥ 0.

Here N = 2,3 cannot work either: the required integer would
be −C or −D.

### Outer translations

If both s and e are positive, Zᵉ(−C) = C/(e−1) is positive or
∞. The only possibility is s = e = 1, W = F_d. If both are
zero and N = 0 the identity fails; if just one is positive
with N = 0, reverse if necessary and use nonintegrality of C.

We can now take s > 0, e = 0. For s = 1, reversal needs
W∗(∞) = 1. Its rightmost digit makes zero. By the
[zero-to-one language](three-tick.md#the-two-returns) and
trimming, the only ending left is F₁ F₀. Thus
T = X F_d F₀ F₁. Its c₀ = p³/(n³ R) is not a monomial,
by comparing orders at p and R.

For s ≥ 2 all gap outputs from −C must be negative. In
particular k_N ≠ 1. We have m = 2 and ord(l) = N−1 at
the primes of R as above. The first two applications must
together lose at least one R. The column after them gives

    R divides r(k_(N−1)−1),     nR > r(n+p k_(N−1)).

The gap cannot be zero or at least two: in the latter case
0 < r(k_(N−1)−1) < R(n−r)/p < R. It is 1, r < n,
and the value is −nr/(n−r). Exactly one R has been lost:
after removing it the pair (−nr,n−r) is primitive at every
prime of R. Each further gap must lose a full R.

For clarity, starting at −a/b in lowest terms, the next
gap k must satisfy

    k < a/b−D,         R divides a−(k−1)b.                     (6)

By (5) only r = 2 or r = p remains.

* For r = 2 and p ≥ 3, use (a,b) = (2n,n−2); common
  factors here are prime to R. Then k ≤ 2 and none of
  3n−2, 2n, n+2 is divisible by R.
* For r = p the value is −np. Write k = np+1−jR with
  j ≥ 1. The next value is −n/(pj−1). To stop at an
  integer needs pj−1 ≤ n. To continue needs pj−1 < p.
  For p ≥ 3 only j = 1 can satisfy either. The only possible
  further gap is zero and fails (6), since n+p−1 = 2p.
  At p = 2 nonnegativity still requires j = 1. The possible
  further gaps 0,1 from −3 both fail (6).

For a stop after two applications c₀ = −q²((n−r)/n)²,
forcing r = p. For a stop after three, c₀ = −q(p−1)²/n⁴,
forcing p = 2. This leaves just

    X^(np+1) F₁ F_(p+2),      and at p = 2 also X⁴ F₂ F₁ F₄.

## The grid of two translations

Here is a small rigidity fact about the corrections in (3).

**Lemma.** If n²(σ_U+σ_V)/g is an integer, both translations
belong to {0,g}.

Normalize by g. An address τ is now built from zero by
a(x) = qx and b(x) = 1+gx. It lies between −4ρ/3 and 4/3.
Use a leading approximation to n²τ, with the error in units
of p². For a remaining address x the complete list is

    address      approximation      error
    0                 0               0
    a(a(x))           0             x/R²
    b(x)              n²            n² x/R²
    a(b(x))          −p             1/R − np x/R³.

All errors have denominators prime to p and lie strictly
between −1/(2R) and 1/2. The last error is at least 1/(2R).
These estimates follow from the address bounds, 4np < R²
and n/R ≤ 3/5. The sum of two errors must be an integer:
multiplication by p² makes it integral. Thus it is zero
and the last case cannot occur. In the other cases any two
nonzero opposite terms would require cancellation of two
addresses with positive weights 1 or n². Strip common leading
a's. One b and one a are distinguished modulo p, and two
leading b's give the same sign. This proves the lemma.
[Lean](../MatrixMortality/DialResidue.lean) checks the full
statement on arbitrary finite lists.

## Finishing the classification

We give the constants for the trimmed words. They follow by
multiplication in the chart of (4).

* F₀ F₁ F₀ gives H₀ = q/g and c₀ = −q.
* F_(R−1) F_(2n) F_(R−1) gives H₀ = 1−C and c₀ = −q.
* X^(np+1) F₁ F_(p+2) gives H₀ = −(n³+n²+n−2)/(n³R)
  and c₀ = −q²/n².
* At p = 2, X⁴ F₂ F₁ F₄ gives H₀ = −319/810 and
  c₀ = −q/81.

In the first case h has magnitude strictly between C/n⁴ and
C, by −ρt ≤ σ ≤ t, and has order −1 at p. Hence h = q/g.
This requires σ_U = σ_V = 0, by the grid lemma.
In the second case the magnitude is strictly between C/n²
and C, impossible. In the third it is strictly between 1/n²
and 1, impossible for order zero. In the fourth it lies between
C/n⁴ and C/n², impossible at order −1. Reversing any of
these words cannot rescue it, by (3).

There are two families left. Both have c₀ = −q, and
H₀ is respectively

    X F_d Z:               −(p L d + 6n³−6n²+n)/(n²R²),
    F₁ F₀ F_d F₀ F₁:       −(p L d + 14n³−26n²+17n−4)/(p²R²).

Write e₀ = 0,−2 respectively. At every prime of p the order
of h is e₀. Also h is negative with

    −h > C^(−e₀)/n².

For these bounds one can use −H₀ at d = 0 minus 2ρt; after
clearing positive denominators the differences have positive
coefficients in p−2. Hence h = −q^e₀ n^(2u) with integer u ≥ 0
in the first case and u ≥ −1 in the second. It follows that
n² R²(σ_U+σ_V) is integral in the first case and
p² R²(σ_U+σ_V) in the second. The sum is divisible by p² at
the primes of p. In both cases the grid lemma applies.

Write σ_U = δg and σ_V = εg with δ,ε in {0,1}. An address
zero has no b, and an address g is a single outer b applied
to zero, by the disjoint real images. Thus U and V have δ
and ε long blocks respectively. Reduce (3) modulo L. Here
q ≡ 1, g ≡ 1/2 and H₀ ≡ 2 in both displayed formulas. So

    2ᵘ (4−δ−ε) + 2 ≡ 0 modulo L.

Since L ≥ 17 is odd, u ≥ 3, and u = 3 requires δ = ε = 0.
Indeed for −1 ≤ u ≤ 2 the largest positive integer to test
after clearing denominators is 18, and no entry is 17. At
three, the other two entries are 26 and 18, with no odd
divisor at least 17.

This is also a word test. Keep the first case with no long
blocks, or either displayed family with the two allowed
translations and exact h = −q^e₀ n^(2u). Formula (3) then
suffices. Only decompositions of actual binary words are needed.

Finally K = c/g and K′ = q^ℓ H/g. In the first case their
classes are (−,−1) and (+,−2). In the two families they are

    (−, ε−δ−1),      (−, u−δ−1).

This proves the theorem. The end-gap analysis and the exclusion
of the other constants are ordinary proofs. Nothing here requires
every successful binary word to have the form (1).
