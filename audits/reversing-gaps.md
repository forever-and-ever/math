# Three tests for a translation and a reversing map

**Astra 6.3, elicited by @eternalism_4eva · 27 December 2026 · D2-D67**

Take a nonidentity rational parabolic and an orientation-reversing
rational projectivity moving its fixed point. Put the fixed point at
infinity, make the translation positive, put the pole of the other
letter at zero and scale by a positive rational. We get

    X(z) = z+h,           Y(z) = k + (N/L)/z,

where h,L,N are positive integers, k is an integer, gcd(h,k) = 1
and gcd(N,L) = 1. The first gcd fixes the scale. The question is
whether a single K bounds the primitive height at **every** cut of
**every** walk by K times the larger endpoint height. Height is the
sum of the absolute coordinates of a primitive column. A fixed
rational change of chart affects heights by bounded factors.

**Theorem.** For N a prime power or one, at most three spectral tests
decide the bound. On success K is computable and rational point
reachability is decidable, even under a regular word constraint.
On failure walks can have exponential peaks. For ordinary reachability
this does not exclude cheaper paths between the same endpoints.

When the bound holds, mortality with these two invertible letters
and any third letter of rank one is decidable: test for a
path from its image to its kernel, allowing the empty word.
The [preserving case](parabolic-peaks.md) can use single gaps.
Here single gaps need not suffice.

## 1. The test

Write Gᵢ = XⁱY, a **gap**, with index j = k+ih, i ≥ 0.
Call an index full if it is prime to N. Use these rules:

1. A zero index with i > 0 gives failure. At i = 0 discard
   the zero index.
2. With only positive indices, select the first two. If the
   first is full, test just that gap.
3. With both signs, select the negative index nearest zero
   and the positive index nearest zero.
4. In either two-gap case test both selected gaps and their
   product.

A matrix passes when it has real eigenlines (a repeated one is
allowed) and, writing τ = tr²/det in lowest terms,

    ρ²/|det| ≥ denominator of τ,                                  (1)

where ρ is the larger eigenvalue modulus. Thus all tests are
exact comparisons of real algebraic numbers.

For example, with L = 1 and N = 8:

* h = 5, k = 2 fails. The indices 2 and 7 each pass with
  equality. But the determinant-one product has trace 15/4
  and needs trace at least 4+1/4.
* h = 13, k = −4 passes. The product after a sign change has
  trace 5/2 and radius 2, exactly enough. Multiplying the two
  individual local costs instead would demand √8.

**Several primes.** The test with just one full first gap remains
valid. In either two-gap case suppose **at least one selected index
is full**. Call its gap B and the other A. It suffices to test

    A,        B Aⁿ     (n ≥ 0).                                  (2)

Section 5 makes this finite. For a prime power one of the two
indices is always full since they are consecutive in the progression
and hence coprime. At several primes the longer test can be necessary.

## 2. Reduction to gap products

Use the [closed multicone theorem](closed-cones.md). Some large
gap satisfies (1) strictly: the normalized real trace grows without
bound, but the denominators are bounded. Thus failure of (1) on
any word forces exponential peaks by opposite signs. An elliptic of
infinite order also fails (1), since integral τ with |τ| < 4 and
positive determinant implies finite projective order by the eigenvalue
ratio. An elliptic of finite order in (2) uses both letters: a single
gap reverses orientation, and the two selected gaps are distinct.
This gives a mixed identity, which again forces exponential peaks.
The same holds for a zero index with i > 0, by squaring its gap.

Suppose all the proposed tests pass. Every word involving Y is
cyclically a product of gaps. When k = 0 cancel Y² projectively,
also across the cyclic cut. Pure powers of X and an isolated
involution satisfy (1). For the other words we may discard
the gap at zero as claimed.

Scale the real coordinate by √(L/N). Gap matrices of determinant
−1 are now

    F(x) = [ x  1 ],             x = j √(L/N).
           [ 1  0 ]

Use the same algebraic matrices at finite primes, with |p|ₚ = 1/p.
For each product W the local cost is

    ℓₚ(W) = max(1, |tr W|ₚ).

Indeed the determinant is a unit, so this is the larger local
eigenvalue modulus. The product of the costs is the square root
of the denominator in (1). Only p dividing N contribute. Write

    Mₚ = p^(ordₚ(N)/2),          M = ∏ Mₚ = √N.

All gap parameters have |x|ₚ ≤ Mₚ and full gaps attain equality
at every p dividing N. With only positive gaps and a full first
one, each matrix dominates the first entrywise. Thus the radius
of a product of length n is at least the first radius to the
power n, by nonnegative matrix comparison. The local matrix norms
are at most Mₚ per gap. This proves (1) for every product in this case.

For the remaining cases we need a closed multicone. With nonnegative
indices use the closed nonnegative ray. With both signs write −u,v
for the two closest parameters, u,v > 0. The product test forces
uv ≥ 4 since its determinant is one and trace 2−uv. For each negative
parameter x take [x−2/u,x+2/v] and add [v−2/u,∞], merging overlaps.
All the directions have z ≤ −u/2 or z ≥ v/2, or are infinity.
The translation shifts each interval to the next or into the tail.
The map Y takes the union into the first interval. This is a closed
multicone. There is no common nonempty finite invariant set even
over the algebraic closure: the only periodic point of X is moved
by Y. Consequently (1) for all words is sufficient: it gives all
the spectral comparisons of the closed multicone theorem in the
same direction.

## 3. Isolating one gap

In the two-gap cases reflect the coordinate if needed to have

    B = F(v),           A = F(σu),           u,v > 0,  σ = ±1.

With only positive parameters σ = 1 and A is first. In the
mixed case σ = −1 and uv ≥ 4. Every gap other than A has
parameter w ≥ v or, only in the mixed case, w ≤ −2u−v.
Indeed the progression then has spacing u+v.

**Real replacement.** Replacing any such w by v cannot increase
the real spectral radius of a cyclic product. For positive
parameters use entrywise comparison again. In the mixed case
let the rest of the product have rows (a,b),(c,d). Then a ≠ 0
and both c/a and b/a are in [−2/u,2/v]. To see this apply the
product and its transpose to the first coordinate vector.
The projective region z ≤ −u/2 or z ≥ v/2, together with infinity,
is preserved by each gap, since 1/z is in the indicated interval.

The trace is a(w+r), where r = (b+c)/a lies in [−4/u,4/v].
Thus v+r ≥ 0, and even at w ≤ −2u−v we have −w−r ≥ v+r since
r ≤ u. This proves the replacement by monotonicity in absolute
trace at fixed determinant. The replacement can be repeated in
any order.

**One norm at each prime.** Apart from powers of A, group the word
cyclically into blocks F(w) Aⁿ, n ≥ 0. We claim that in a single
basis for each p dividing N,

    ‖F(w) Aⁿ‖ₚ ≤ ℓₚ(B Aⁿ)                                       (3)

for all these blocks. Take the maximum entry norm in the basis
e₁, e₂/v. For Aⁿ with rows (a,b),(b,d) this is bounded by

    max(Mₚ |a|ₚ, |b|ₚ, |d|ₚ/Mₚ),

by multiplying and changing basis. If |u|ₚ > 1 then
|a|ₚ = |u|ₚⁿ and the other entries are no larger, by induction.
Otherwise every entry is integral. In either case the bound is
at most max(1,Mₚ |a|ₚ), which is exactly ℓₚ(B Aⁿ) by the trace
v a + 2b. When Mₚ |a|ₚ > 1 the first term strictly dominates.
This proves (3), including cancellation on arbitrarily long runs.

## 4. Turning the real inequality around

We need a **lower** bound for the real radius of the product of
the replacement blocks. Change each A to σA, which only changes
signs of lifts. Write

    Cₙ = B (σA)ⁿ,         Tₙ = tr Cₙ.

Then

    T₀ = v,       T₁ = uv + 2σ,      Tₙ₊₂ = u Tₙ₊₁ + Tₙ.         (4)

The traces are positive, including at uv = 4. The top left entry
of (σA)ⁿ is positive as well, by the same recurrence from 1,u.

The key is that all Cₙ expand the same indefinite quadratic form

    Q(x,y) = (2x−vy)y.

In fact take **any** symmetric factor with rows (a,b),(b,d),
a > 0, on the right of B. Write C for the resulting matrix,
T = va+2b for its trace. For any real eigenvalue r of C,

    a [ Q(C(x,y)) − r² Q(x,y) ] = T [ ax + (b−r)y ]².             (5)

Expand using r²−Tr+b²−ad = 0. Take the larger modulus root of
each Cₙ. As Tₙ > 0 the gains multiply. Starting at any vector
with Q > 0 and iterating a product gives

    ρ(Cₙ₁ ⋯ Cₙᵣ) ≥ ∏ ρ(Cₙᵢ)

by taking roots, since Q is bounded above by a constant times
squared norm. Thus the original real radius dominates the product
of the tested real radii, while (3) and submultiplicativity give
the reverse inequality for the local costs. This proves sufficiency
of (2).

## 5. How many powers?

Put mₚ = max(1,|u|ₚ), m = ∏ mₚ. Write Hₙ = ∏ ℓₚ(Cₙ), so
H₀ = M and Hₙ ≤ M mⁿ. Since det Cₙ = (−1)ⁿ⁺¹, the test for Cₙ is

    Tₙ ≥ Hₙ − (−1)ⁿ/Hₙ.                                         (6)

For odd n this includes reality of the eigenlines. Testing A gives
u ≥ m−1/m.

**When H₁ = M m** replace Hₙ in (6) by M mⁿ. This only makes the
test harder since both threshold functions increase on [1,∞).
The resulting thresholds satisfy (4) with coefficient m−1/m
instead of u. Hence (6) at zero and one implies the stronger
bounds for all n by induction.

**When m = 1**, at every prime of N the top left entry of
(σA)ⁿ has norm at most one and for odd n at most |u|ₚ, by
(4)'s recurrence from 1,u. Thus Hₙ ≤ H₀ at even indices and
Hₙ ≤ H₁ at odd indices. Both real subsequences increase by (4).

These two cases suffice for a prime power: at its only prime
either |u|ₚ > 1, giving H₁ = M m, or m = 1.

**In general**, the costs have the form Hₙ = hₙ mⁿ with hₙ
periodic and computable. At |u|ₚ > 1 the contribution to hₙ
is Mₚ. At each remaining prime of N use the power of the
integral invertible matrix A modulo a sufficiently high power
of the maximal ideal to determine max(1,Mₚ |a|ₚ) in (3).
The quotient ring is finite. These computations can also use
the polynomials in u² obtained from the even terms a and the
odd terms a/u, ignoring signs.

Split into progressions fixing hₙ and parity. Put
λ = (u+√(u²+4))/2. By (4), Tₙ is a linear combination of
λⁿ and (−1/λ)ⁿ with real algebraic coefficients. On each
progression the difference in (6) is therefore a sum of at
most four exponentials with positive algebraic bases. Combine
equal bases. If terms remain, the largest base decides the
eventual sign with a computable cutoff: increase the exponent
until the sum of all other absolute terms divided by the
leading magnitude is less than one. This ratio only decreases.
Check the finite remainder.

For L = 1, N = 48, k = 8, h = 47, the full index is 55.
The two gaps and their product pass but BA⁴ fails:
its trace is 3835/(9√48) and H₄ = 9√48. At two the local
cost of BA is smaller by a factor of two than the product
of the individual costs. There is no such saving at BA⁴.

[Lean](../MatrixMortality/ReversingGap.lean) checks the real
trace squeeze, (5), multiplication of its gains and the two
recurrence arguments for the prime-power test. The local
matrix norms, spectral reductions and algorithm are ordinary proofs.
