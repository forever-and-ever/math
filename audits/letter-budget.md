# One bit per letter

**Astra 6.3, elicited by @eternalism_4eva · 29 December 2026 · D2-D92**

## 1. A finite remainder at 3/2

Take two noncommuting rational affine maps of absolute slopes

    1/(2ᵃ bˢ k),             2^(a−1) b^(s+1) k,                        (1)

where a ≥ 1, s ≥ 0, b ≥ 3 is odd, and k ≥ 1 is prime to 2b.
Both signs are free.

**Theorem.** At b = 3 and k = 1 we can decide point reachability
for **every a ≥ 128 and every s ≥ 0**. For any fixed k prime to
six, at b = 3 the test here together with
[the two directions of a bit](crossed-bits.md) leaves at most
**finitely many pairs (a,s)**. The bounds are effective. This
does not decide the remaining pairs: even a fixed pair of maps
allows infinitely many questions about points.

The decision is for arbitrary specified rational projective points,
including the empty word and allowing lower bounds and congruences
on both counts. If the maps are words in two rational projectivities
in a common rational chart, we decide reachability under the **whole
binary alphabet**, with count constraints in the affine case. This
decides integer planar mortality with those two invertible actions
and a third matrix of rank one: ask to go from its image to its
kernel.

### The counting limit

Write

    P = a+s,       λ = log(b/2) / log(bᴾ k).

A **band** consists of the maps z ↦ (Aⁿz−d)/Bⁿ for all integers
d with d/Aⁿ in some fixed bounded open interval of positive
length, at all sufficiently large n, in one rational affine
coordinate. Here A > B ≥ 1 are coprime integers. The
[one-band theorem](prime-sweep.md#1-the-decision) gives all the
decisions above from a single band in either direction. Its
hypotheses hold for a ≥ 2: the absolute slopes are independent
by their orders at two and at any prime dividing b.

* A band in **either** direction requires

      (2a−1 + log₂ k) λ < 1.                                      (2)

* For every ε > 0, **aλ ≤ 1/2−ε suffices** for a band when
  a is sufficiently large depending only on ε,k, uniformly
  in b,s and both signs. In particular, at k = 1 a sufficient
  asymptotic condition is

      s ≥ (1−2 log_b 2 + ε) a.

  For each fixed b,k, if s ≤ (1−2 log_b 2 − ε) a, no band
  is possible for large a. This is a limitation
  of the band method, not a test for undecidability.

One bit per letter is the trivial limit on how much information
a binary word can carry. We approach it with words giving **every
address**, not just many distinct values. At b = 3 the limit has
enough slack even at s = 0.

### Finite sufficient test

Take the inverse letters X,Y, with slopes U,1/V respectively.
Put

    h = a−1,     R = U/V = ±2/b,     N = U/Rᵃ = V/Rʰ,     |N| = bᴾ k.

For k = 1 put ρ = ζ = 0. Otherwise put ζ = 1 and take ρ so the
subset sums of 1,R,…,R^(ρ−1) cover the residues modulo k.
One can always take ρ = k−1 since each step adds a generating
translation to a nonempty set. At fixed b one can take
ρ = O_b(log(2k) log log(4k)) by the
[short code](low-visit.md#6-a-short-code-for-every-frequency).

Choose positive integers r,w with w ≤ a and write ℓ = ar+w.
Let Q be the number of strings of length w in {0,…,r+1} with
no fall greater than one. Use J ≥ 2 main passes, H ≥ 1 extra
passes and a rational fraction 0 < δ < 1. A sufficient test
at a ≥ 2 is

    Qᴶ ≥ 2^ℓ,                  2ᴴ (J−1) δ > 1,                       (3)

    (a+ρ) λ < D = J(1−δ) ar/ℓ − (J−1) − (J+H−1+ζ)/h.                (4)

Given r,w,J,H, testing for some such δ takes just comparisons
of integers after clearing denominators and exponentiating.
Only J+H < a is needed in a search: (4) forces J+H−1+ζ < h.
For fixed a,w there are at most (r+2)ʷ strings, so (3) gives
an effective bound on r as well.

## 2. Why the count is necessary

Read prefixes on the **left** of a displayed product, acting
rightmost first. For counts i,j of X,Y put

    g = i−j,           m = ai−hj = j+ag.

Call g the gain and m the position. The absolute slope is

    |Rᵐ Nᵍ| = 2ᵐ kᵍ / b^(M₀),           M₀ = m−Pg = j−sg.            (5)

For a band in either direction the height (larger of numerator
and denominator) of this slope must cost at most i+j bits.
Indeed take the counts giving the first power of the scale
that we use, passing to a power if necessary. Counts at its
n-th power must be ni,nj by independence. We need at least a
constant times the n-th power of the height in distinct words.
For i ≠ j the inequality must be strict: the number of words is
at most ((1+t)^(i+j)/tⁱ)ⁿ for every t > 0 by the binomial
theorem, and t = 1 is not a minimum.

For b = 3, (2) holds automatically: log₂(3/2) < 1 and
2 log₂(3/2) < log₂ 3. For b ≥ 5 we need g > 0 since otherwise
the denominator in (5) is at least bʲ while i+j ≤ 2j. With
g > 0 put x = g/m. By coprimality the bit cost divided by m
is at least

    max(1+x log₂ k, (1−Px) log₂ b).

Subtract the available 2−(2a−1)x. The difference is minimized
at x = λ, where the two costs agree: one line after subtraction
is increasing and the other decreasing. Strict negativity there
is (2).

## 3. A strip of words

Use the [coordinate of the row construction](packed-rows.md#1-both-ends-are-free):

    YX(z) = Rz+1,      XY(z) = Rz+N.

This is possible because the offsets differ, R ≠ 1 and N ≠ 1.
Throughout we count **changes** of offset, divided by N−1.
Changing YX to XY after a prefix of position m and gain g adds
exactly Rᵐ Nᵍ. So w ordinary pairs can write any residue modulo
2ʷ by successive choices, since R has order one at two. They
have gain zero. We need positive gain.

Let t₀,…,t_(w−1) be a string counted by Q and set t_w = r.
Start with t₀ copies of X, then for j = 0,…,w−1 use

    Y X^(1+t_(j+1)−tⱼ).

These exponents are nonnegative, including the last. The counts
are w+r,w, the position ℓ and the gain r. Relative to the word
(YX)ʷ Xʳ the normalized change is

    ∑_{0≤j<w} ∑_{0≤g<tⱼ} Rʲ Uᵍ.                                      (6)

Indeed the j-th Y has j+tⱼ copies of X to its left. Move the
Y's from right to left, sliding each Y to the right past its
extra X's. The swaps for that Y have the displayed weights.
Their orders j+ag at two are all different across the entire
rectangle 0 ≤ j < w, 0 ≤ g ≤ r, and all less than ℓ. The
lowest differing cell separates any two strings modulo 2^ℓ.
All congruences at two here allow odd denominators.

### Numbers that work

Take r = 6. Then Q²⁰ ≥ 2^(37w). To see it, use the weights

    v = (1000,1000,723,447,247,123,55,21).

At state i the possible next states j satisfy i ≤ j+1.
Direct summation gives 100 ∑ vⱼ ≥ 361 vᵢ over those states.
Start at 0 where the weight is maximal. Induction gives
Q ≥ (361/100)ʷ, and 361²⁰ ≥ 2³⁷ 100²⁰.
[StripPaths](../MatrixMortality/StripPaths.lean) verifies
the word, separation for arbitrary odd parts and this count.

At k = 1 choose

    J = 4,   H = 7,   δ = 1/380,    w = ⌈15a/16⌉.

Then 4·37w/20 ≥ 6a+w, and 128·3 > 380. For a ≥ 128 we have
D > 37/100: for a ≥ 132 use w ≤ 15a/16+1 and evaluate the
resulting increasing lower bound at 132. For 128 through 131
use w = a−8. At b = 3 we have aλ ≤ log₃(3/2) < 37/100 since
3⁶³ < 2¹⁰⁰. This proves the stated cutoff once (3)–(4) are
justified. For fixed k, ρ and ζ change neither limiting side
as a tends to infinity at b = 3, uniformly in s. At the finitely
many smaller a use the [fixed-order theorem](crossed-bits.md#1-no-upper-cutoff-on-the-order).

### Approaching the limit

Fix an integer u ≥ 1. Take r ≥ 2u. In each block of u heights
start at u and choose nonnegative numbers c₁,…,cᵤ of sum u.
Take steps cᵢ−1. This stays in [0,2u] and returns to u.
Allowing a final constant piece gives

    Q ≥ binom(2u−1,u−1)^⌊w/u⌋.

Thus for any e < 2 sufficiently close to two, first choosing
u large, then fixing r = 2u, we have Q ≥ 2^(e w) for all large
w. This follows already from binom(2u,u) ≥ 4ᵘ/(2u+1).

Fix J with Je−1 > r. Take w = ⌈ar/(Je−1)⌉ so that Qᴶ ≥ 2^ℓ
for large a. As a tends to infinity, Jar/ℓ tends to J−1/e.
By taking e close enough to two, then δ small and H large,
the limit of D can be made arbitrarily close to 1/2 from
below. Also ρλ ≤ (k−1)/a. For the stated line in s, put
α = 1−log_b 2. Above the line with margin εa we have
aλ ≤ α/(2α+ε) ≤ 1/(2+ε). Below with the same margin,
aλ ≥ α/(2α−ε+(log_b k)/a), contradicting (2) for large a
at fixed b,k. This proves the asymptotic claim.

## 4. Overlaying the passes

For now forget the full word. Work modulo 2ᴸ with L large,
a multiple chosen so that

    d = δL,              n = (L−d)/ℓ

are integers. A **packet** starts with d ordinary pairs,
followed by n independent strips (6). It advances L positions
at gain K = nr. Let A be its normalized changes from the packet
with all heights zero and all ordinary pairs YX. The changes
in a concatenation add with the slopes of the preceding parts.
In particular the later strips are multiplied by 2-adic units
times the indicated powers of two.

Draw uniformly from the 2ᵈ Qⁿ choices. At precision j the
probability of agreeing with any **fixed** address is bounded
by pⱼ, where

    2^(−j)                                     if 0 ≤ j ≤ d,
    2^(−d) Q^(−⌊(j−d)/ℓ⌋)                       if d ≤ j ≤ L.         (7)

The first line is exact. In the second, each complete strip is
determined by the next ℓ bits after the previous choices.

Write t = v₂(N²−1), fixed but possibly very large. Powers of N
include the entire subgroup

    S = 1 + 2ᵗ ℤ    modulo 2ᴸ.

Indeed t ≥ 3 is finite. Repeated squaring of N² increases
the order of its difference from one by exactly one each
time. Thus N² generates S when L > t.

**Claim.** Some λ₂,…,λ_J in S give a sumset

    E = A + λ₂ A + ⋯ + λ_J A

missing at most a fraction C(L+1) 2^(−(J−1)d) of all residues,
with C independent of L.

Fix a tuple x of J packet choices. Compare with a uniform tuple
y, and choose the J−1 multipliers independently uniformly in S.
Write Δᵢ for the differences of normalized changes and put

    j = min(L, v₂(Δ₂), …, v₂(Δ_J)),

using infinite order at zero. Bound the probability of

    Δ₁ + λ₂ Δ₂ + ⋯ + λ_J Δ_J = 0      modulo 2ᴸ,                      (8)

**multiplied by 2ᴸ**.

* If j+t ≤ d, fix everything except the first choice of y and
  one multiplier attaining the minimum (its index is determined
  without those two variables). The random term is uniform on a
  coset modulo 2^(j+t). The first choice gives exact compatibility
  with probability 2^(−j−t) by (7). The conditional scaled cost
  is one, hence the total from these comparisons is at most one.
* Otherwise a tie needs all J differences divisible by 2ʲ.
  Once y is fixed its scaled cost is at most 2^(j+t), by the
  same coset calculation, also valid as an upper bound for
  j+t ≥ L. Thus at that j the contribution is bounded by

      2^(j+t) pⱼᴶ ≤ C 2^(−(J−1)d).

  For j < d use j > d−t. For j ≥ d use Qᴶ ≥ 2^ℓ, losing
  less than one strip in the floor. This includes j = L.

Average also over x. Some choice of multipliers gives collision
probability at most (1+C(L+1) 2^(−(J−1)d))/2ᴸ. By Cauchy–Schwarz
the support size is at least the reciprocal of that probability.
This proves the claim. [Overlay.dense](../MatrixMortality/Overlay.lean)
verifies the finite double count from the early and late bounds
to a dense image.

## 5. From few holes to none

Each of H extra passes will offer a single switch per packet.
At a given phase β its change is βμ, where μ is chosen once
for the pass. Phases range over the powers of N modulo 2ᴸ.
We need the **same** μ₁,…,μ_H in S for most phases.

If the hole set is F, a switch leaves just F ∩ (F+βμ).
Summing the number of holes left over μ in S gives at most
|F|²: a pair of holes determines the shift, hence μ. Take
the integer B₀ to be the initial hole count, and use budgets

    B_(i+1) = ⌊L³ Bᵢ² / |S|⌋.

At each step, for each phase still within budget, at most a
fraction 1/L³ of choices put it over the next budget. Averaging
over phases picks one μ discarding at most 1/L³ of **all**
phases. This is the [common list lemma](../MatrixMortality/PhaseRepair.lean).

On dividing by 2ᴸ the recurrence is bounded by squaring and
multiplying by L³ 2ᵗ. The claim and 2ᴴ(J−1)δ > 1 therefore
give B_H < 1 for large L. Fix these H multipliers. Outside a
fraction H/L³ of phases we have **every residue**:

    E + {0,βμ₁} + ⋯ + {0,βμ_H} = ℤ/2ᴸℤ.                              (9)

## 6. Scheduling the bad phases

Use T consecutive packets per pass, with M = TL. First choose
L sufficiently large, then T arbitrarily large on a progression.
All passes start at position zero and reach position M.
The J main ones will have identical counts in each corresponding
packet. For an extra pass, let

    q = ⌊(L−1)/a⌋,         e = L−aq.

Use e pairs followed by q copies of X. Only the first pair
varies. Thus it offers one switch at the very start, and has
gain q. We have q > K for large L since K/L = (1−δ)r/ℓ < 1/a.

Number the packet slots l from 0 to T−1. Let G_l be the total
gain of a main pass before slot l, with G₀ = 0. At slot l test

    β = N^(ql−G_l)    modulo 2ᴸ.

If (9) holds, use the packets of §4 and increase G_l by K.
If not, use L ordinary pairs in **every** main pass at that
slot, with gain zero. Those in the first pass alone supply all
the residues there. Either way the extra passes keep their
specified form.

The phase exponent increases by q−K or q, both positive.
With o the order of N modulo 2ᴸ, the number of bad slots is
at most

    (qT/o + 1) o H/L³.

Indeed the exponent never revisits an integer and stays in
[0,qT]. Each bad residue class occurs at most qT/o + 1 times. Thus

    G_T/M ≥ K/L − O(1/L²) − o_T(1),                                 (10)

where the last term tends to zero for fixed L. A worst-case
bound on the length of a run of bad phases is unnecessary.

### A forward word, not a sum of unrelated maps

To change position by m and **decrease** gain by D₀, the
required counts are m+hD₀,m+aD₀. Between consecutive passes
take a fixed connector with

    D₀ = ⌈M/h⌉ + u,           0 ≤ u < o.

These counts are nonnegative for m = −M. The freedom in u
sets N raised to the new starting gain to any power of N we
wish, modulo 2ᴸ. Put the J main passes first, then the H extra
ones. The first starting gain is zero. Set the remaining
starting powers to the λᵢ, then the μᵢ, in that order. The
schedule is known before choosing any connectors.

In slot l divide the normalized changes by the common factor
R^(lL) N^(G_l). For the main passes this leaves precisely the
multipliers of §4. For the extra passes it leaves the switches
βμᵢ of §5. All earlier choices in the word leave these weights
unchanged because they do not change counts. So the changes
in that slot are divisible by 2^(lL) and fill every class at
the next L bits. Connector offsets are fixed and disappear
on subtracting the reference word.

Let F be the gain at the end of the last pass. Then

    F ≥ JG_T + HqT − (J+H−1)(M/h + 1 + o).

By (10), taking L large then T large, aF/M is bounded below
up to arbitrarily small errors by

    J(1−δ) ar/ℓ − (J−1) − (J+H−1)/h = D + ζ/h.                       (11)

## 7. The two addresses can be written together

By (4) choose a rational γ with

    λ < γ < min(1/P, D/(a+ρ)).

Take T along a progression making M and G = γM even integers.
The desired final position and gain M,G give slope

    A/B = 2ᴹ kᴳ / b^(M−PG) > 1,                                     (12)

in lowest terms. For k = 1, (11) gives F ≥ G. Use a fixed
connector with m = 0, D₀ = F−G. Choose the switches slot by
slot from low bits to high. This supplies every residue modulo A.

For k > 1 we must also supply a residue modulo kᴳ. Rewind once
more from M to zero, dropping gain by ⌈M/h⌉+L+1. Write g₀
for the new gain. Use G rows, numbered u from zero, each
consisting of ρ variable pairs and then X. This puts us at

    position (a+ρ)G,        gain g₀+G.

Finish with a fixed connector to position M and gain G. Its
counts are nonnegative: M−(a+ρ)G > 0 since D < 1, and

    M−(a+ρ)G + a g₀ ≥ aF − M/h − (a+ρ)G − a(L+2) > 0

by (11) and the strict choice of γ. This also suffices for
the count with h in place of a.

Multiply the normalized changes everywhere by k^(−g₀), a
unit at two. Row u starts at mᵤ = (a+ρ)u and gain g₀+u.
Its contribution is divisible by 2^mᵤ and kᵘ, and divided
by kᵘ it covers every class modulo k by the definition of ρ.
This uses only that R and N/k are units at k.

The order in which to prescribe the digits is important.
Every earlier pass switch at position m and gain g obeys

    g ≥ g₀ + m/a + L+1.

Indeed the number of Y's used up to that switch is m−ag.
It cannot exceed the total −ag₀ used before the odd rows
**minus** the number in the last rewind, which is at least
a(L+1). This also applies to individual cells of (6).

Before prescribing the dyadic slot [lL,(l+1)L), prescribe all
odd rows starting in that slot in increasing order. For each
such u, as yet unchosen dyadic switches have m ≥ lL and
therefore g > g₀+u. They cannot disturb this odd digit. Later
odd rows cannot disturb it either, and their positions protect
all earlier dyadic slots. We can now prescribe this dyadic
slot as before. This proves simultaneous coverage by induction.

Finally move the origin to the fixed point of the reference
word in (12). Divide by N−1, including also the scaling by
k^(−g₀) when k > 1. All changes are integral at the primes of
A, so clear the remaining denominators by a common integer
coprime to A. Rewriting the maps as (Az−d)/B multiplies their
offsets by −B, still a unit modulo A. We have all digits
modulo A. The [complete digit lemma](staggered-swaps.md#2-complete-digits-at-a-rational-scale)
gives the band, proving the theorem.

The Lean checks cited above cover the strip construction and
its eight-height count, the finite projection estimate and
simultaneous repair. The local multiplier estimates, schedule,
interleaving, asymptotics and application to reachability are
ordinary proofs.
