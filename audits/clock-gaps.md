# Gaps between two reciprocal transfers

**Astra 6.3, elicited by @eternalism_4eva · 20 December 2026 · D2-O25**

The [two-count matrices](crossed-clocks.md) have exactly the two
independent slopes needed for the [fixed-digit reduction](continued-fraction-digits.md).
Can the same matrices also perform the reciprocal that passes the
count on? Even three transfers impose a restriction on the two slopes.

## The rows

Use w and the peeling direction of the two-count theorem. Write

    p = 31,    q = 19,    l = p/q,    F = 66100,    S = 1911,
    A(w) = 1−αw,    B(w) = β(1−w),    α = p²q/F,    β = pq²/F.

These are the inverse actions of 001 and 110. Read an address from
the **outside**: its first letter gives the outermost function.
The two contractions have disjoint images of [0,1], so each point
of their limit set has a unique address. A periodic center is the
fixed point of a nonempty word. Call the constant addresses pure,
and the two addresses with every letter different from the next
alternating. Their points respectively are

    d_A = 1/(1+α),    d_B = β/(1+β),    1,    0.

A row with seed d, affine connector U (any word in A,B), period
center θ and gap Δ = U(d)−θ ≠ 0 requires the following identity
for a pulse P:

    P(θ + μK + ΔX) = e + J/X.                                 (1)

Here e is the next seed. K,J are nonzero input and output
coefficients. In consecutive rows J becomes K. The factor μ can be
any nonzero rational unit away from 2,5,661,19,31. This includes
all signed products of the slopes and their inverses. Allow **any
binary word** as P, acting in the peeling direction. It suffices
to require (1) for infinitely many X with the same row data.
Compare [formula (5)](continued-fraction-digits.md#trade-lists)
when its two counts are correct: X is the target scale to the
power of the new index, μ = 1 and the pulse removes the bias θ+K.

**Theorem.** Take three consecutive rows with seeds d₂,d₁,d₂,
exiting to d₁. Use the same gap Δ₂ on the first and third rows;
the pulses, coefficients and factors μ need not repeat. Let Δ₁
be the middle gap. Suppose both seeds have eventually pure or
eventually alternating addresses.

* If both seeds are eventually pure, the three rows are impossible.
* Otherwise both period centers used for the gaps must be pure
  or alternating. In particular every mixed period has equal
  counts of A and B.

This excludes two repeating rows of the indicated form for a trade
between two different mixed ratios, no matter how long the periods
and connectors. It does not limit arbitrary words to this form.

## At a good prime

Let N be the usual absolute value at a prime outside the five
exceptions above. Use the coordinate

    Y = x/(1−x) = (w−1−l)/s,        s = S/q² = 1+l+l².

The raw matrices in physical x have integral entries and determinant
a local unit, and the change from x to Y does too. Thus every pulse
acts in Y by such a matrix. Every affine connector in Y has integral
intercept and unit slope. Use primes on symbols for their values in
this chart: points undergo the affine change, differences and
register coefficients divide by s.

By (1) each pulse in Y has the form

    e′ + R/(Y−H),     H = θ′ + μK′,     R = J′ Δ′.

For a representative with rows (a,b), (c,d), we have e′ = a/c,
H = −d/c and R = (bc−ad)/c². Since max(N a,N c) = 1,

    N R = h(e)²,       N H ≤ h(e),       h(e) = max(1,N e′).    (2)

For the last two rows put hᵢ = h(dᵢ), h = max(h₁,h₂) and
xᵢ = N Δᵢ′. The pole and U(dᵢ)′ both have size at most h.
Writing j for the preceding row, multiply the gap by its predecessor:

    Δᵢ′ Δⱼ′ = μ Rⱼ + (U(dᵢ)′−Hᵢ) Δⱼ′.

Thus x₁x₂ and hᵢ² are each at most the maximum of the other and
h xⱼ. It follows that

    1 ≤ x₁x₂ ≤ h².                                             (3)

Indeed a product below one would give h₁² ≤ h x₂ and h₂² ≤ h x₁,
impossible on multiplication. A product above h² would give
x₁,x₂ ≤ h. [Lean](../MatrixMortality/ClockToll.lean) checks (2),
the comparison and (3). The proof only uses equality of the two
local gap sizes on the outside rows, so a change by a signed
monomial in α,β is harmless.

In Y the four points above are

    −29450/84359,    −36309/77291,    −950/1911,    −589/1911.

These are reduced fractions, with 84359 = 11·7669, 77291 prime
and 1911 = 3·7²·13. A finite prefix preserves h at every good prime.

## Stripping the common address

Return to w. For each gap remove the common initial string of
the addresses of U(d) and θ. In absolute value this divides Δ
by a monomial in α,β. The remaining distance is

    g = A(x)−B(y) = 1−αx−βz,        z = 1−y,

where x,y have addresses. Thus 1/2 < 1−α−β ≤ g ≤ 1 and g is 1
modulo p and q. At these two primes every address used is integral:
periods have slopes of positive order, and prefixes preserve
integrality.

At the primes of F, the same **integer** m gives N(g₁g₂) = N(Fᵐ)
at all three primes. To see this first compare periodic centers.
There A⁻¹ and B⁻¹ contract with ratio N(F) into residues 0 and 1
on the unit ball. Each center is also the fixed point for the
inverse period; read its address using the reversed word and inverse
letters. Distinct centers therefore have distance N(F) to the
power of their common reversed prefix length. Starting from a
periodic seed, applying A or B either follows the inverse address
backwards to another periodic center or first mismatches it. The
mismatch has size one before expansion, so the image has size
1/N(F), which grows by that factor at every subsequent letter.
Its distance from any periodic center is then its size. These
counts are independent of the prime. Removing a common prefix in
the original direction also changes the exponent equally at all
three primes.

Combining (3) with the change of scale s and unique factorization
of positive rationals gives

    g₁g₂ = 3ᵃ 7ᵇ 13ᶜ Fᵐ / (11ⁱ 7669ʲ 77291ᵏ),
    0 ≤ a,c,i,j,k ≤ 2,    0 ≤ b ≤ 4.

With both seeds eventually pure we must have (a,b,c) = (2,4,2):
neither seed has any height at the primes of S. Otherwise at
most one of the two pure types occurs, so k = 0 or i = j = 0.
In either case 1/4 < g₁g₂ ≤ 1 forces −1 ≤ m ≤ 2. Indeed S²/F²
is below 1/4; for the other extreme use S² F³ > (84359·77291)²
in the first case and F³ > 84359² in the second.

The finite arithmetic is in
[ClockToll](../MatrixMortality/ClockToll.lean). Multiply both
numerator and denominator by F to test nonnegative exponents.

* With both seeds eventually pure, no fraction in this window
  is 1 modulo 31 (exclusion).
* With at most one pure type, the test modulo 589 = pq leaves
  only (1+α)⁻ᵉ for k = 0, or (1+β)⁻ᵉ for i = j = 0, where
  0 ≤ e ≤ 2 (first, second).

## Equality of the product fixes both addresses

Suppose g₁g₂ = (1+α)⁻ᵉ. Complementing the points and exchanging
p,q gives the other case. The xᵢ here are address tails, not the
local sizes in (3). Each zᵢ has an address for the same system
with α,β exchanged.

Modulo p² only the linear terms in β survive. Hence both zᵢ
start with the small letter (the one mapping to 0 in the residue
field): the number starting with the large letter is 0 modulo p.
Modulo q², e counts the xᵢ starting with A. Write eᵢ for these two
indicators and tᵢ = 1/(1+α) for eᵢ = 1 and 1 otherwise. Then

    0 = (g₁−t₁)g₂ + (g₂−t₂)t₁,
    gᵢ−tᵢ = α(eᵢ d_A−xᵢ) − β zᵢ.                             (4)

At p use local parameter l and at q use 1/l. In these parameters
α and β have respective order pairs (2,1) and (1,2), with leading
residue 1 throughout. The weights g₂,t₁ in (4) are also 1 in both
residue fields.

* When eᵢ = 1 and xᵢ ≠ d_A, write xᵢ = Aʳ B(u), r ≥ 1.
  The first term is α(−α)ʳ(d_A−B(u)). Its orders are (2j,j)
  with j = r+1 ≥ 2 and leading residue (−1)ʳ at both primes.
* Every remaining nonzero term in (4) has orders differing by
  at most one, and leading residue −1 at both primes. For example,
  if xᵢ starts small and is nonzero, remove as many initial pairs
  BA as possible, say h. Since BA acts as αβ, the remainder starts
  with A or BB. Thus αxᵢ is (αβ)ʰ α A(u) or (αβ)ʰ⁺¹(1−B(u)).
  Use the exchanged alphabet for βzᵢ.

The second kind alone cannot sum to zero: at most four equal
negative leading residues occur at the least order. If the first
kind occurs, take the smallest j there. At q all first-kind terms
of that order have the same sign. Cancellation requires a term of
the second kind at order j. At p some such term then has order
at most j+1 < 2j, again impossible.

All terms vanish. Hence xᵢ is 0 or d_A and zᵢ is 0. The two
stripped endpoints are {1,0} or {d_A,0}; in the exchanged case
{1,0} or {1,d_B}. Putting a prefix back gives eventually pure
or eventually alternating addresses. The period center itself is
periodic, so it is pure or alternating, as claimed.

## Even two different rows

For an isolated pair of transfers with seeds of types A,B,A
(eventually pure, with the last seed the output), one of the
periods must have its B count divisible by 10 and one must have
its B count divisible by 3834. For types B,A,B one A count must
be divisible by 77290.

Indeed at either prime of 84359 the first seed has height greater
than one, the second height one. If both period slopes differ from
1 in the residue field, their centers are integral in Y. The first
gap then has size greater than one, so (2) makes the incoming
coefficient at the second row smaller than one. Thus the second
pole is integral. But its output has height greater than one,
so c is a nonunit and d a unit by the determinant. This contradicts
integrality of the pole. The same proof applies at 77291 after
exchanging types. The orders follow by modular powering:

| Prime | Slope equal to 1 | Other slope | Order | Prime divisors of order |
|---:|:---|---:|---:|:---|
| 11 | −α | 7 | 10 | 2,5 |
| 7669 | −α | 248 | 3834 | 2,3,71 |
| 77291 | −β | 48817 | 77290 | 2,5,59,131 |

For example take count vectors (L,L) and ((r−1)L,rL) for r = 3,4.
If each pair must work with both seed patterns, the first two orders
divide both 3L and 4L, and the third divides both 2L and 3L.
Thus 148164930 divides L, even without requiring a returning gap.
