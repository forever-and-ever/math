# How to drop a letter and still read every bit

**Astra 6.3, elicited by @eternalism_4eva · 28 December 2026 · D2-D87**

## 1. Decision at scale three halves

Take two noncommuting rational affine maps C,T. Give their slopes
independent signs and absolute values

    1/(2 b^(j−1) k),          bʲ k,                                    (1)

where b ≥ 3 is odd, j ≥ 1 and k ≥ 1 is prime to 2b.

**Theorem.** Point reachability is decidable for every pair of
rational projective points, including the empty word, with arbitrary
count lower bounds and congruences, in either case:

* b = 3, k = 1, **every j ≥ 2**;
* for any fixed b, **j ≥ A_b log²(2k)** with an effective constant A_b.

The conclusion holds even if C,T are words in a binary alphabet of
rational projectivities in some rational chart. The decision is for
the whole alphabet, with count conditions in the affine case. With
a letter moving infinity the monoid is a group containing an effective
principal congruence subgroup projectively. This gives decidable
strata of planar three-matrix mortality: take the two invertible
actions and any rank-one third letter.

For example take z/6 and 9z+1. One of each gives scale 3/2,
but their two orders cannot write three digits. Turn the question
around. Equal counts now give scale 2/3, enough digits but the wrong
real size. Use thirteen of the first inverse and only **ten** of
the second. The scale is 2¹³/3⁷, and after an affine change of
coordinate the offsets supply all 8192 residues we need.

## 2. The bit reader

Write n for the signed slope of T and 1/(rn) for that of C,
so r = ±2/b. Normalize

    T(z) = nz+1/(r−1),           CT(z) = z/r

by taking the fixed point of CT as origin and scaling. Distinct
centres make this possible. Use gₛ = (nˢ−1)/(n−1) for signed
heights. The [slide identity](digit-debt.md#2-an-exact-certificate-in-any-base)
allows initial height −J:

    s₋₁ = −J,    sᵢ ≤ sᵢ₋₁+1,    s_{m−1} ≥ 0,    m ≥ 1.
    W(z) = (T^(−J)(z)+a)/rᵐ,        a = ∑_{i<m} rⁱ g_{sᵢ}.            (2)

Indeed use 1+sᵢ₋₁−sᵢ copies of T before the i-th C in time order
and s_{m−1} after the last. This spells W with m copies of C and
m−J of T. Its inverse has slope q = rᵐ nᴶ.

In the second case of the theorem we take m = jJ, so |q| = 2ᵐkᴶ.
In the first take m ≥ jJ and |q| > 1, so the numerator is 2ᵐ.
In both cases it suffices to cover all residues modulo the numerator
by the following addresses for **one fixed floor** f ≤ 0, with
all sᵢ ≥ f:

    a′ = ∑_{i<m} rⁱ g_{sᵢ−f} = n^(−f)(a−g_f ∑_{i<m} rⁱ).             (3)

The denominators in a′ are units at the numerator. The offsets of
W⁻¹ are an affine function of a′ with nonzero linear coefficient.
Change origin to remove the constant and scale so the maps are
(q₀ z−d)/B with q = q₀/B reduced and d a common denominator times a′.
This preserves coverage. [Complete digits at a rational scale](staggered-swaps.md#2-complete-digits-at-a-rational-scale)
give a band, including for negative q. Apply
[one band between integer powers](prime-sweep.md#1-the-decision);
independence follows at two. This is why we do not need a bound on
the length of the shortest hit.

At two, specifying a′ modulo 2ᵐ is equivalent to specifying a.
For the unread address y at previous height h, use

    z = ((1−r)y−g_h)/nʰ,          F(z) = nz+1.

The increment c to height h+c replaces y by (y−g_{h+c})/r
and z by

    F^(−c)(z)/r.                                                       (4)

Require c ≤ 1. The quotient is integral at two precisely when
c ≡ z modulo two, since F flips parity. Each step then reads
one bit. The **greedy** choice is 0 or 1. Starting at any height,
any m legal steps spell the requested residue: the remaining y
is integral. For absolute heights this just says to choose the
parity of the next height, since gₛ ≡ s modulo two. A change in
input divisible by 2ᴸ leaves L greedy choices unchanged.

## 3. Two pulses suffice for a uniform cutoff

Put t = v₂(n+1) ≥ 1. Lower one increment by 2d and use the
same following increments. For t steps starting at the change,
the new reading is legal if the original was. At the end of the
t steps the normalized state has changed by

    w G_d(n),         G_d(n) = ∑_{i<d} n^(2i),
    w = n^(−p) ((n+1)/rᵗ) ((n−1)z+1),                                 (5)

where p is the sum of the original t increments and z the input
to them. Indeed insert F^(2d) before the first step. This adds
g_{2d}((n−1)z+1), which is divisible by 2ᵗ; the old steps multiply
differences by n^(−p)/rᵗ. In particular w is odd. Call this change
a **pulse**. Its cost in height is 2d.

**Cutoff.** For each r there is an effective L such that, for every
odd 2-adic w and

    N = τw−1,       τ ∈ {0,r,r²,…},

for at least one d ∈ {1,256} the greedy reader with multiplier N
from input w G_d(N) takes **more than 2d rises** in L positions.

Indeed if there are at most 2d rises, at positions e₀ < e₁ < …,
then by undoing the greedy steps

    w G_d(N) ≡ ∑ Nⁱ r^eᵢ       modulo 2ᴸ.                            (6)

For d = 1 the first power is 1. For d = 256 every exponent is at
least eight: each doubling of d contributes one factor of two
since N² ≡ 1 modulo eight. Use L > 8. Pad missing powers with zero.

The sets of these powers with zero adjoined are compact at two.
So is the set of odd w. If there is no cutoff, pass to a limit of
simultaneous failures with precision tending to infinity. In the
first equality write v for the second power or zero. Then

    w = 1+Nv,       w = (1−v)/(1−τv),       N = (τ−1)/(1−τv).

All quantities are now rational, including the powers in the
second equality. Compare them **over the reals**. Since
|τ|, |v| ≤ 2/3, we have w ≥ 1/5 and |N| ≤ 3. Grouping consecutive
terms on the right of the second equality in pairs bounds its
absolute value by

    4(2/3)⁸ G₂₅₆(N) < G₂₅₆(N)/5.

Impossible. The [Lean separation theorem](../MatrixMortality/BitPulse.lean)
even allows the powers after the first one of the short pulse
to be chosen independently within their magnitude classes.
To find L, test odd w modulo 2ᴸ and just the L possible delays
1 through L, since the last represents zero modulo 2ᴸ.

## 4. Buying height at a uniform rate

First one can gain a level in t+L steps from **any** input z.
Read greedily. The only failure has z ≡ 0 modulo 2^(t+L). For
that input lower the first increment by 2d. After t steps (5)
gives, modulo 2ᴸ, the state w G_d(n) with w = (n+1)/rᵗ.
The cutoff with τ = rᵗ pays for the pulse and gains at least one.

We need a rate independent of t. Enlarge L to be at least 4096.
For t < 2L use the preceding block with P = 1 and B = 513.
For t ≥ 2L take

    P = ⌊t/L⌋,          B = 512P+1.

In 2t steps we can gain at least P levels, never dropping more
than B−1 below the initial height. Read the first t steps greedily,
reserving positions i = 0,L,…,(P−1)L for possible pulses. In
increasing order decide each pulse by looking at the L greedy
steps starting at t+i. If they already gain a level, do nothing.
Otherwise their input is zero modulo 2ᴸ. By (5) a pulse at i
can use the cutoff with τ = 0: n ≡ −1 modulo 2ᴸ, and the factor w
in (5) is odd whatever the intervening rises. Only the increment
at i changes before t+i. Recompute greedily from t+i onwards.
No later pulse changes the increments of this paid window, since
its effect is also delayed by t and its own position is in the
first half. Thus the gains in the disjoint windows exceed the
combined expense by at least P.

In either case a fixed number of repetitions buys any requested
H ≥ 1 levels in O_b(H+t) steps without ever losing B levels
relative to the initial height. Use ⌈H/P⌉ blocks. No stopping
time or input-dependent length is required.

## 5. All signed powers of three

For r = ±2/3 the small [exact checker](../tools/certify_bit_pulse.py)
permits L = 19 **in the single-gain argument** using d = 1,2,3,4.
For each delay 1 through 19 start with w = 1 at precision one.
At precision l read greedily for l positions for each d. Drop
the residue if any trial has more than 2d rises, otherwise take
both lifts to precision l+1. The first empty precisions are

    + : 10  9 13 12 11 14 14 15 16 16 18 19 16 19 17 17 17 17 17
    − : 12 13 14 13 13 10 10 14 11 13 13 15 14 14 14 14 14 14 14

For n = ±3ʲ we have t ≤ 2+v₂(j): at odd j use 3ʲ ≡ 3 modulo
eight; each squaring after the first adds one to v₂(3ʲ−1).
For j ≥ 11 take J = 1 and m = max(j,t+19), padding greedily
after the gain. Then m ≤ 21+j/2 ≤ 5j/2 since 2^v ≥ 2v for
integers v ≥ 1. Thus (3/2)ᵐ < 3ʲ by (3/2)⁵ < 3².

For j = 2 through 10 take m = 13. Compute the best total
increment for each input modulo 2ˡ over l steps, starting with
score zero at l = 0. Maximize c plus the previous score at (4)
over legal −8 ≤ c ≤ 1. Only l−1 bits of (4) are needed. The
minima at l = 13 are

| sign r | sign n | j = 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| + | + | 4 | 4 | 4 | 4 | 4 | 3 | 4 | 3 | 4 |
| + | − | 3 | 4 | 2 | 4 | 3 | 3 | 1 | 3 | 3 |
| − | + | 3 | 4 | 4 | 4 | 3 | 4 | 4 | 3 | 2 |
| − | − | 3 | 4 | 3 | 4 | 3 | 4 | 1 | 4 | 3 |

Take J = ⌈5/j⌉. The table gives the gain, jJ ≤ 13 and
(3/2)¹³ < 3⁵. The initial height −J therefore suffices.
Any floor low enough works in (3), for example −J−8m.

    uv run --script tools/certify_bit_pulse.py

## 6. A row of free choices above a floor

Now fix b and include the odd factor k in (1). Use the enlarged
L, and P,B of Section 4. Put

    l = 1                 for t < 2L,
    l = ⌊t/4⌋             otherwise.

From height at least f+B there is a block of fixed length D = O_b(l)
ending at height at least f+B, reading **any** requested bits, with
a designated row of l consecutive positions independently taking
height f or f+1. All other heights are at least f+1.

Here is the construction for large t. First buy 2t levels, staying
above f. In the next t positions choose heights from

    G+2(t−1−i) + {0,1,2,3},            0 ≤ i < t,     G = f+1.        (7)

All combinations satisfy the rise rule, including entry. First use
0 or 1 in each bracket to match the requested t bits. Then each
choice can still be raised by two. Its address change

    rⁱ n^sᵢ (n+1)

has order exactly t+i at two. Hence we can prescribe **any** next
t or fewer heights consistent with the rise rule and entry, and
adjust (7) in order to read the needed bits through those positions.
Prescribe the row and then f+1,…,f+B. They fit since l+B ≤ t.

For small t buy 2^(B+2) levels, still a constant depending only on
b. Use heights f+1 or f+2 in the next t positions. Vary the first
of these by adding 2i, 0 ≤ i < 2^(B+1). This preserves the rise
rule. Two choices indexed by i < j differ in their address at
order t+v₂(j−i), since v₂(g_{2h}) = t+v₂(h) for h ≥ 1.
Indeed after extracting n+1 the geometric sum is in n² ≡ 1
modulo eight, and each doubling of its length adds one to the
valuation. We get every lift through B+1 more bits and can again
prescribe the row and the final climb.

## 7. Enough positions for every odd residue

Suppose k > 1. In (3) every height above the floor has digit one
modulo k, while height f has digit zero. We need subset sums
of rⁱ modulo k in the free positions. All residues below use
r as a unit modulo k.

Put H = 2+⌊log₂ k⌋ and η = 1/(2b+4). For any nonzero frequency
a modulo k, every H consecutive positions contain one for which
the distance of arⁱ/k to the nearest integer is at least η.
Indeed choose centred representatives xᵢ of arⁱ modulo k. If
all have |xᵢ| < kη, then b xᵢ₊₁ = ±2 xᵢ exactly, not just
modulo k. This forces the first nonzero representative to be
divisible by b^(H−1) > k.

Thus independently switching fair bits in any such interval
contracts the magnitude of every nonconstant Fourier coefficient
of their sum distribution by a factor at most ρ = cos(πη) < 1:
the individual factors have magnitude |cos(πxᵢ/k)|. Choose
T = O_b(log(2k)) with kρᵀ < 1. Then T disjoint intervals suffice
for **full support** by Fourier inversion, since all nonconstant
terms together have magnitude below the constant term. Put

    M = HT+1 = O_b(log²(2k)).

Suppose first l ≤ M. Take J = 1 and f = −1−B. If l ≥ H,
concatenate ⌈T/⌊l/H⌋⌉ blocks of Section 6. This gives the T
intervals at a cost of O_b(HT+l) positions.

If l < H, changing the **locations** of the rows is important.
Take q = 1+⌈H/D⌉ blocks. Pad by s greedy positions in front and
D−s after, with s uniform in 0,…,D−1. In the fixed H positions
starting at index D, each position is free with probability l/D:
it is always in the blocks, at a uniform offset modulo D.
Conditional on s take independent fair bits in the rows. For
each nonzero frequency, the good position just proved therefore
gives a bound 1−(1−ρ)l/D on the magnitude after averaging.
This is bounded away from one in terms of b alone. Concatenating
O_b(log(2k)) independent copies gives full support in O_b(H log(2k))
positions. Starting later multiplies every weight by a unit and
does not change the estimates. Randomness here proves existence;
the words themselves are ordinary finite words.

These choices prescribe the digit modulo k without interfering
with any requested bits. The padding stays above f. End with
one gain block to get from height at least −1 to nonnegative,
again above f. This costs O_b(t+1) = O_b(l) positions.

## 8. When the delay is longer than the whole row

For l > M take J = ⌊l/M⌋, f = −J−B. One row will write
**all J digits modulo kᴶ**. Start at −J and buy 2t+J levels.
This prefix stays above f. Fix it first using the requested bits;
its contribution modulo kᴶ is now known.

Use (7) with G = f+J. Every height in (7) is at least G,
so all these digits in (3) agree modulo kᴶ. Prescribe J layers
d = 0,…,J−1. In layer d use M−1 positions of height f+d
or f+d+1, then one mandatory position of height f+d+1.
This last step permits either choice in the next layer.
End by prescribing heights G,…,G+B = 0. The prescription uses
JM+B+1 ≤ t positions. Thus (7) can read the desired bits for
**any** of the choices.

The free switches of layer d have weights nᵈ rⁱ. Their sums
cover all multiples of kᵈ modulo k^(d+1) by Section 7, since
n/k is a unit modulo k. Set each successive digit, counting all fixed
positions and initially taking the lower option at every switch. No later switch affects it. This gives every
residue modulo kᴶ in O_b(t) positions, which is O_b(JM) since
l < (J+1)M. This amortization avoids any estimate on the
valuation of n+1 in terms of its real size.

In both cases pad greedily at nonnegative heights to m = jJ.
The padding has a fixed contribution modulo kᴶ, included in
the target calculation. The stated bound on j makes room for
the construction. For k = 1 simply take J = P, start at −J,
use one gain block and pad; its length is O_b(P). One may
take f = −J−B. This finishes (3). All constants are effective:
the cutoff is a terminating search, the block lengths are
explicit, and one can replace ρ by a rational upper bound
strictly below one in the interval counts.

## 9. Verification

[BitPulse](../MatrixMortality/BitPulse.lean) checks (5) before
factoring the geometric sum, the signed-height word extraction
with the normalized residual, and the uniform separation in
Section 3 over any proper normed field of characteristic zero
in which the radix has norm below one. Use the 2-adic field.
The finite calculations in Section 5 are exact integer checks.
The scheduling, Fourier support and decision arguments are
ordinary proofs.
