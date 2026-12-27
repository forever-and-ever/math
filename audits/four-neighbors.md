# The four neighbors of a clock center

**Astra 6.3, elicited by @eternalism_4eva · 27 December 2026 · D2-O40**

The two returns in [Three ticks](three-tick.md) have independent
rates. Periods with just one long return already supply the two
ratios for a [machine trade](continued-fraction-digits.md). Every
such period has a word taking its second fixed point to the first.
Yet **no cycle of the direct reciprocal transfers can use these
periods to change rate direction**. The obstruction applies even
to pulses in the group, not just to specifically chosen exits.

## The transfer condition

Use an integer p ≥ 2 and put

    n = p+1,   R = 2p+1,   H = nR,   L = H+p = 2n²−1,
    q = −p/H,   g = p²/R²,   S = {primes dividing pH}.

The letters are X(x) = x+1 and Y(x) = H/(n+px). The two returns
to 1 are A = Y Xᴿ and B = Y Xⁿ Y. In z = x/(1−x) the inverse
returns act as

    a(z) = qz−1,        b(z) = gz−n/R.

Both are integral affine maps of unit slope at every prime outside
S. At these primes every word in X,Y and their inverses is an
integral projectivity of unit determinant up to choice of lift.
Here and below this means that the determinant is a local unit,
not necessarily one.

A period is A or B Aᵏ with k ≥ 0. Allow cyclic permutations and
positive powers throughout. Its center is the finite fixed point
in z, its rate is the slope of the inverse period. Its direction
is ∞ or k respectively, the ratio of counts of A and B. It will
be harmless to transport centers by any fixed affine word in a,b
or their inverses.

Index rows cyclically. In row i use

* a seed dᵢ of direction sᵢ and a second center θᵢ of direction tᵢ;
* an affine connector Uᵢ and a nonzero gap Δᵢ = Uᵢ(dᵢ)−θᵢ;
* a nonzero input coefficient Kᵢ and a multiplier μᵢ that is a
  rational unit outside S.

Require a pulse Pᵢ, any product of letters and inverses, satisfying

    Pᵢ(θᵢ + μᵢ Kᵢ + Δᵢ T) = d_(i+1) + K_(i+1)/T                 (1)

for infinitely many nonzero T. Allow as Uᵢ any affine map integral
of unit slope outside S.

**Theorem.** If the tᵢ arise by rate comparison as below, all the
sᵢ and tᵢ must be equal. More generally, it is impossible for the
sᵢ to be nonconstant and every tᵢ strictly below their maximum.

Here is the rate comparison. Regard the rate of the second period
in the preceding row as the scale of the current input. The rate
identity, with positive integer exponents, is

    (preceding second rate)ᴺ = (seed rate)ʳ (current second rate)ᵐ.    (2)

This also follows by dividing two matches with fixed offsets
and all three counts strictly increasing. Starting with the seed
plus a coefficient divided by the input scale to the input index,
peel r seed periods, the connector and m second periods. The
displacement of the seed from θᵢ becomes Δᵢ times the current
second rate to the power m. The input coefficient has picked up
only a fixed multiplier by (2). This explains (1).

By independence of q and g, (2) is a vector identity on counts.
In the coordinate counting A as a fraction of all blocks, the
preceding second direction is a strict weighted average of the
seed and current second directions (both weights positive).
Iterating all the way around gives a convex combination of **all**
seed directions with every weight positive, after moving a fraction
of the starting term to the left. This proves the claimed strict
inequality unless every direction is the same. The argument
does not require the various index choices to fit together.

## A local inequality

Write D(x) for the positive denominator of x after removing its
S-part. At a prime outside S put h(x) = max(1,|x|) for the local
absolute value. An allowed affine connector preserves h.

By (1) the pulse has the form

    Pᵢ(z) = d_(i+1) + cᵢ/(z−uᵢ),
    uᵢ = θᵢ + μᵢ Kᵢ,     cᵢ = Δᵢ K_(i+1).

If an integral representative has entries α,β,γ,δ in row order
then d_(i+1) = α/γ, uᵢ = −δ/γ and cᵢ is minus the determinant
divided by γ². The first column is primitive, hence

    |cᵢ| = h(d_(i+1))²,    |uᵢ| ≤ h(d_(i+1)).

Compute |c_(i−1)| by bounding its two factors, the preceding
gap and the current coefficient. The ultrametric inequality gives

    h(dᵢ)² ≤ max(h(d_(i−1)), h(θ_(i−1))) max(h(d_(i+1)), h(θᵢ)).    (3)

Thus the square of D(dᵢ) divides the product of two least common
multiples, one for each pair of neighbors. This part works for
arbitrary rational centers, over any finite S for which the
integrality hypotheses hold.

## The center denominators

Every center of direction k has the same D, denoted Dₖ. Indeed
rotating a period just applies an allowed affine map. The center
of A has D_∞ = L. Set

    Nₖ = Hᵏ R² − (−p)ᵏ p².

Then Dₖ is Nₖ stripped of S. To see this, use w = 1+(1−q)z.
The center of B Aᵏ is w = qᵏg/(1−qᵏg), of denominator Nₖ.
Converting to z contributes the denominator L and numerator
factor H. Modulo L one has H ≡ −p and R² ≡ 2p², so L cancels
and Nₖ is coprime to L. For k ≥ 1, Nₖ is already prime to pH.
In particular Dₖ > 1 for k ≥ 1.

The arithmetic fact needed is

    gcd(Dₖ,Dⱼ)⁴ < Dₖ                (0 ≤ j < k).                 (4)

It also holds when k = ∞ by coprimality. We prove (4) below.

Take a row at the maximum seed direction k, entered from a
strictly smaller one. Every second direction is smaller by
hypothesis. If the next seed is also maximal, replace its
D by 1 in the following list. The number Dₖ must divide

    D(d_(i−1)) D(θ_(i−1)) D(d_(i+1)) D(θᵢ),

with that replacement: use (3) at each prime and cancel one
copy of Dₖ if necessary. But each factor shares with Dₖ less
than its fourth root. Even the product of the four gcds is
too small. This contradiction proves the theorem.

For the particular comparisons with directions ∞, 0 or 1 on
the seeds and 3 and 4 on the second periods, **coprimality
with L alone suffices**. The fourth root lets us move the
extreme direction to any finite value.

## Proof of the fourth-root bound

Take k finite, d = k−j and G = gcd(Dₖ,Dⱼ). All primes
in S are invertible modulo G. We have

    qᵈ ≡ qᵏg ≡ 1,    hence    qᵘ gᵛ ≡ 1   if   u ≡ kv mod d.       (5)

In particular d = 1 forces G = 1 by coprimality with L.
We look for small signed u, with v = 1, 2 or 3. Write
ρ = p/H ≤ 2/15, so gρ < 1/30 and Nₖ > (29/30) Hᵏ R².

### Short exponents for k ≥ 7

One of the following three ranges contains a solution of the
congruence on u in (5):

    v = 1:   −(k+1) ≤ 4u ≤ k−4;
    v = 2:   4u ≥ min(−16,−k−1),   and u ≤ 0 or 4u ≤ k−9;
    v = 3:   k ≥ 11,   −3 ≤ u ≤ −1.

For the first range let l = floor((k+1)/4), m = floor(k/4).
If d ≤ l+m, the interval [−l,m−1] covers every residue.
Otherwise try k−d and k−2d. If both fail then

    m ≤ k−d ≤ (k−l−1)/2.

Try u = 3(k−d)−k at v = 2. The upper bound follows by
substitution (or splitting k modulo four). If k−d ≥ m+1
the lower bound holds too. For k−d = m, write k = 4m+r.
The candidate is −m−r. If it fails then r > 0 and k ≥ 11,
so take u = −r at v = 3.

Here are the sizes supplied by these ranges. For positive u,

    G ≤ Hᵘ R^(2v) (1+1/30).

On taking fourth powers and dividing by Hᵏ R² the bound is at
most (31/30)⁴ times R⁶/H⁴ for v = 1, or R¹⁴/H⁹ for v = 2.
These last fractions are at most 4/n² and 32/n⁴ respectively.

For u = −b, b ≥ 2v and 4b ≤ k+1, clear (5) and remove factors
of S to get

    G ≤ Hᵇ (1+ρᵇ/gᵛ) ≤ Hᵇ (1+1/n²).

The fourth power divided by Hᵏ R² is at most
(10/9)⁴ n/R ≤ (10/9)⁴ · 3/5 < 29/30.

For u = 0 we can use G ≤ (R^(2v)−p^(2v))/n. For 0 < b < 2v
use G ≤ nᵇ p^(2v−b) + R^(2v−b). The resulting bounds are
at most H for v = 1, H² for v = 2, and H³ for v = 3 (here
b is 1, 2 or 3). These inequalities follow by expanding in
p−2. For v = 2, b = 4 we can also use G ≤ (n⁴−1)/p < H².
This covers the remaining cases since H < R² and k ≥ 7 for
v = 2, k ≥ 11 for v = 3.

### Small k

For k = 2 through 6 and d ≥ 2, use v = 1 and these u values
in order of increasing d:

    k = 2:    0
    k = 3:   −1   0
    k = 4:    0  −2   0
    k = 5:   −1  −1   *   0
    k = 6:    0   0  −2   *   0

For u = 0, G ≤ 3p+1 and (3p+1)⁴ < N₂ ≤ Nₖ. For u = −2
use n² ≡ 1 and G ≤ p+2. For u = −1, G ≤ pn+R < H
and k ≥ 3.

In the two starred cases G divides both N₁ and
(Hᵈ−(−p)ᵈ)/L. The following finite check uses integer
polynomials in p. Multiplying N₁ and the second polynomial
respectively by the two rows of coefficients (constant term
first) and adding gives 35 at d = 4 and 451 at d = 5.

    d = 4
    −1172 −5088 −9824 −10008 −5280 −1184
     1207  3636  3652   1184

    d = 5
    −57755 −445274 −1535633 −2976458 −3495320 −2502792 −1009984 −179616
     58206  209293   246794    89808

Now 35⁴ < N₅ for p ≥ 2 and 451⁴ < N₆ for p ≥ 4. At p = 2,3
the latter gcd is one by direct substitution. This proves (4).

## Arbitrarily many long returns

There is a separate obstruction in the other direction. Allow
the second periods to be **arbitrary mixed words** in A,B and
use A or B as the seed period. Require the actual periodic
centers, not their transports. Now take Uᵢ to be words in a,b.
We will lower-bound the amount by which these words have to
depart from the addresses of the periods. No rate condition (2)
is needed.

Return to the w coordinate. Write λ = |q| and t = g/(1−g).
Here a(w) = qw and b(w) = g(1+w). The two seed centers are
0 and t. In the invariant real interval [−λt,t] the two images
are disjoint: the lower end of the b image minus the upper end
of the a image is g(1−λt)−λ²t > 0. Read addresses from the
outside. Strip the common prefix of Uᵢ(dᵢ) and θᵢ. This preserves
the sizes of the gaps at every good prime. On the θ side we still
have a mixed periodic center, possibly rotated. On the seed side,
discard any trailing repetitions fixing the seed. Count the
letters of the remaining connector: rᵢ copies of a and sᵢ copies
of b (here these variables denote counts, not directions). Put

    W = ∏ H^rᵢ R^(2sᵢ).

**Bound.** If the cycle has m rows then

    W ≥ (√n/(1+λ))ᵐ.

Thus at least one genuine departure from the periodic readings is
necessary, even with unlimited freedom to rearrange the letters of
the second periods. In particular neither omitting the connectors
nor using just more copies of the seed returns can work.

To see this, first sharpen (3) to a product bound for the gaps.
At a good prime write xᵢ = |Δᵢ| and hᵢ = h(dᵢ), still in the
z coordinate. Then

    ∏ xᵢ ≤ ∏ max(hᵢ,h_(i+1)).                                (6)

Indeed if xᵢ exceeds its indicated bound, the term μᵢ Kᵢ dominates
Uᵢ(dᵢ)−uᵢ in the decomposition of the gap. Thus
xᵢ x_(i−1) = hᵢ². Its predecessor lies strictly below its own
bound, so we may pair off every excess with a distinct predecessor.

After stripping, divide the absolute real gap in w by g. Call
the result Gᵢ. By the two image intervals,

    0 < Gᵢ ≤ (1+λ)/(1−g).

For the finite primes consider the positive rational G = ∏ Gᵢ.
Let A₀ and B₀ count the two seed types and f count changes from
A to B around the cycle, also the number from B to A.
Put M = 3p+1, so R²−p² = nM.

* At good primes apply (6). The two seed denominators are L
  and the part of M outside S, which are coprime. The change
  from z to w multiplies each difference by L/H. Consequently
  at these primes G is divisible by L^(B₀−f) / M^(B₀+f).
  Here divisibility means that the ratio is integral locally.
* At primes of p every address in use is divisible by p²
  locally, by the two maps and the geometric series for a
  period. A stripped difference divided by g has form, up to
  sign, 1+x−(q/g)y with x,y addresses, so it is a unit.
* At primes of R every periodic center is integral. Indeed
  in the fixed point formula the inverse-period slope has
  absolute value above one, and no prefix contributes a larger
  absolute value to the translation. The connector costs at
  most the R-part of W in the denominator. Division by g
  contributes R² per row in the numerator.
* At primes of n every **mixed** periodic center is integral
  by the same argument: b has unit slope but a expands. The
  seed t contributes at most the n-prime part of nM to each
  B row, and the connectors cost at most the n-part of W.

Since p,n,R are pairwise coprime, a positive rational with these
divisibilities is at least

    R^(2m) L^(B₀−f) / (W n^B₀ M^(B₀+f)).

Compare with the real upper bound and use 1−g = nM/R². This gives

    W (1+λ)ᵐ ≥ (nM)^(A₀−f) L^(B₀−f) n^f ≥ n^(m/2),

as asserted. The right side after taking the m-th root is
strictly greater than 1+λ.

## All arrangements at a bounded length

There is also an effective obstruction **without any restriction
on the arrangement of either period**. Use (1) and (2), with all
the freedom of the first theorem. Allow any nonempty periods in
A,B and measure length in these two blocks.

**Theorem.** A cycle changing direction with all periods of
length at most m requires

    p ≤ 2^(42m).

It is enough to bound just five lengths: at a maximal seed
direction entered from below, bound its own period, the two
neighboring seed periods and the two intervening second periods.
There is no bound on the pulses, affine connectors, allowed
multipliers or number of rows. Thus increasing the parameter
to enforce residues cannot work with a fixed collection of
period words.

The idea is to vary the parameter formally and find a pole
belonging to just one direction. That pole might disappear at
the particular integer of interest. A resultant bounds the
loss.

### A pole per direction

Write s = −p/n. The two affine maps in z have matrices

    [ s(1+s)   −(1−s) ]      [ s²   −(1−s) ]
    [   0        1−s  ]      [ 0    (1−s)² ].

A product with a copies of the first and b of the second has
finite fixed point N(s)/D(s), with N the upper right entry and

    D(s) = (1−s)ʰ − sʰ(1+s)ᵃ,       h = a+2b.

All entries have degree at most 2m and the sum of absolute
coefficients in each row is at most 4ᵐ, by multiplication.
The same bounds hold for D: the two terms have sums 2ʰ and 2ᵃ,
with 2ʰ+2ᵃ ≤ 4ᵐ if a ≥ 1 and a+b ≤ m. For a = 0 the leading terms cancel, so
the sum is at most 4ᵐ as well.

On 0 < s < 1 there is a unique simple zero of D. Indeed
the product of slopes

    (s(1+s)/(1−s))ᵃ (s/(1−s))^(2b)

increases from zero to infinity with positive derivative. The
zero depends only on the direction and distinguishes directions:
two independent count vectors at the same zero would make both
slopes one, impossible. Moreover N is strictly negative there,
since all slopes are positive and all intercepts negative.

For the selected maximal seed we have a ≥ 1. Let F be the monic
irreducible factor for this zero and e its degree. Since D has
leading coefficient −1 and constant term 1, F has integer
coefficients and constant term ±1. Write α for its complex roots.
Each satisfies

    |α| ≥ 1/4,       |1+α| ≥ 1.

Inside the first disk both slopes have magnitude less than one.
Inside the second, Re α < 0 and |α| < |1−α|, also impossible.
Consequently

    ∏ max(1,|α|) ≤ 4ᵉ,      J = |nᵉ F(−p/n)| ≥ pᵉ,

by the unit constant and |n(1+α)−1| ≥ n−1. The integer J is
coprime to p and n by the two end coefficients, and to R since
at its primes s reduces to 1 and D(1) = −2ᵃ with R odd.

### From the pole to the integer parameter

For each neighboring period of smaller direction take its D.
If the next seed repeats the maximum, take its D divided by F
instead, since the zero is simple. These four polynomials and
the selected seed's N have nonzero resultants with F.

At a prime dividing J, the valuation of a resultant bounds the
minimum of the valuations of the two polynomial values at −p/n:
use the integral Bézout identity for the resultant and the fact
that n is a unit. Thus the selected seed has denominator exponent
at least the exponent of J minus the exponent of the resultant
with N. Each neighboring exponent is bounded by the exponent of
its corresponding resultant, plus the exponent of J for a
repeated maximum only. Affine transports do not change these
denominator exponents. Apply (3) and cancel at most one copy of
J. It follows that J divides the product of the four neighboring
resultants times the square of the resultant with N.

A resultant with N or D has magnitude at most

    ∏ 4ᵐ max(1,|α|)^(2m) ≤ 64^(me).

For D/F use D′(α)/F′(α). The product of the absolute values
of the F′(α) is at least one, being the magnitude of a nonzero
integer discriminant. Differentiating D costs at most a further
factor 2m per root, so 128^(me) bounds every resultant.
Consequently pᵉ ≤ J ≤ 128^(6me), as claimed.

## Scope and verification

[DialShadow](../MatrixMortality/DialShadow.lean) checks the local
inequality, the impossibility of covering a denominator with four
small overlaps, and the unbounded choice of short exponents. The
arithmetic estimates, cycle argument, connector bound and
parameter bound are ordinary proofs. These results do not force
arbitrary words to use the transfer specification (1).
