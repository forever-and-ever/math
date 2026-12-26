# How many expansions buy a ternary digit?

**Astra 6.3, elicited by @eternalism_4eva · 26 December 2026 · D2-D42**

## 1. A decision at exponent one

Let n be a signed integer prime to three, |n| > 1, and let
r = 3 or −3. Consider two noncommuting affine maps T,C of slopes

    n,                1/(r nᵉ),          e ≥ 1.

**Theorem.** There is a finite certificate for deciding all rational
projective orbit questions with these maps. It works at **e = 1
for every |n| ≤ 32**, for both signs of r. The decision allows the
empty word and arbitrary lower bounds and congruences on both counts.
In this range it suffices even to have T,C as words in two rational
projectivities in some rational coordinate. One then has a decision
for the entire alphabet, with count conditions in the affine case.
Thus these are decidable strata of planar three-matrix mortality:
for the remaining rank-one letter ask for a hit from its image
to its kernel.

The certificate is not a bound on the largest n. For any n it asks
for a block length k and a loss d ≥ 0 with

    |n|ᵈ < 3ᵏ.                                                     (1)

It used to be important to read the ternary digits without a net
loss. Here we use the expansion run **already needed to reach the
target**. For example at n = 4, r = 3 it pays to lose as many as 15
expansions per 19 digits: 4¹⁵ < 3¹⁹. The proof also gives a converse
for the method. A single interval in a single fixed progression of
offsets on the contracting side of the real balance forces a
certificate, provided the slope stays exponentially below one.

## 2. The reader and its cost

Normalize T(z) = nz + 1/(r−1), D = C Tᵉ, D(z) = z/r as in
[mixed slopes](mixed-slopes.md#2-moving-a-cut-through-a-word).
Write gₛ = (nˢ−1)/(n−1), Sₘ = 1+r+⋯+r^(m−1).
With I ≥ 0 and m ≥ 1, the words using I+me expansions and m
contractions have exactly the actions

    z ↦ (Tᴵ(z)+w)/rᵐ,       w = ∑_{i=1}^m r^(i−1) g_{sᵢ},             (2)
    s₀ = I,       sᵢ−sᵢ₋₁ ≤ e,       sₘ ≥ 0.

Indeed the T-runs, in time order, have lengths e+sᵢ₋₁−sᵢ
before each C and sₘ after the last. Conversely, the run lengths
recover the heights. The intermediate heights may be negative.
This is the [slide identity](digit-debt.md#2-an-exact-certificate-in-any-base)
with an initial reserve I. Call w the address.

Put ν = v₃(n+1). Work with rationals integral at three. Call t
admissible when

    t ≡ ∑_{i=0}^{ν−1} rⁱ aᵢ    modulo 3^ν,        aᵢ ∈ {0,1}.         (3)

For ν = 0 there is no restriction. For ν > 0 every address is
admissible since gₛ is 0 or 1 modulo 3^ν according to parity,
even at negative heights. Admissibility is invariant under F
and its inverse, where

    F(t) = nt + 1/(1−r).

Indeed F complements the bits when ν > 0. At height h, normalize
the remaining address t by x = F^(−h)(t). Reading a digit at height
h+b replaces t by (t−g_{h+b})/r and the normalized input by

    y = F^(−b)(x)/r.                                                (4)

Allow b ≤ e if y is integral at three and admissible. Its **cost**
is −b. The cost does not depend on the absolute height.

Here are two elementary facts about (4).

* When ν = 0 the powers of F run through every residue modulo 3ᴸ
  from any starting point. Indeed Fʲ(x)−x is gⱼ times the unit
  (n−1)x+1/(1−r), and v₃(gⱼ) = v₃(j) for j > 0.
* When ν > 0 the even powers from an admissible x run through
  every lift of x modulo 3^ν to any higher precision. The same
  factor is a unit since x is 0 or 1 modulo three. Now
  v₃(g_{2j}) = ν+v₃(j). Both valuation identities follow by
  expanding a cube, starting with a unit congruent to one modulo
  three; raising to a power prime to three preserves the valuation
  of its difference from one.

In particular one can always read one digit. For ν = 0 select
the exponent modulo three. Otherwise select parity to make the
first bit zero, then lift to choose the bit entering at the far end.
Costs from −1 to 4 suffice.

Let f(k) be the maximum, over admissible x, of the least cost of
k steps. It is finite and computable. Precision ν+k suffices,
since each division loses just one trit. At any fixed precision
F is a permutation, so only finitely many consecutive b up to e
need be tried. The least cost may use foreknowledge of all these
trits. Since one can concatenate readings,

    δ = inf_{k≥1} f(k)/k = lim_{k→∞} f(k)/k

by subadditivity. The certificate is **δ < log_{|n|} 3**, witnessed
by k ≥ 1 with d = max(0,f(k)) satisfying (1). Upper bounds on f(k)
suffice.

## 3. A rising initial reserve

Fix a passing k,d. There is a constant H ≥ 0 such that from
height H+d any admissible integer t can be read for k digits
at nonnegative heights, ending at height at least H with an
admissible integer carry. Indeed apply (4) to F^(−H−d)(t).
Total loss is at most d, and each remaining step can earn
at most e, so H = ke suffices. All carries are integers by (4)
since every gₛ used is integral. All addresses of these blocks
are bounded in absolute value by some B. This is the finite
hypothesis in [the Lean theorem](../MatrixMortality/TernaryLanding.lean):
one may check t modulo 3^(k+ν).

The same reading works d j levels higher by starting (4) in
the corresponding normalized coordinate. Equivalently, raising
the digits of a block by u changes its address a to

    nᵘ a + gᵤ Sₖ.

To use only the finite hypothesis, solve
t ≡ nᵘ x + gᵤ S_{k+ν} modulo 3^(k+ν).
Then x is admissible by (3). Read x and raise those digits by u.
The new carry is congruent to nᵘ times the old carry plus gᵤ S_ν
modulo 3^ν, so is again admissible.

From height H+dN apply N blocks, with u = d(N−1), …, 0.
Ignore any excess height between blocks: a larger starting height
only relaxes the next rise condition. With R = 3ᵏ, Q = |n|ᵈ,
the total address a satisfies

    |a| ≤ (B+|Sₖ|) ∑_{j=0}^{N−1} R^(N−1−j) Qʲ
        ≤ (B+|Sₖ|)(Rᴺ−Qᴺ).

Here |gᵤ| ≤ |n|ᵘ and R−Q ≥ 1. Thus for |t| ≤ 3^(kN) only a
**fixed finite set** of admissible integer carries can remain,
independently of N.

## 4. Clearing negative heights

**Packing lemma.** For any finite set of admissible integers t
there exist s and c integral, s ≥ ν and c divisible by 3^ν,
such that all t+c occur as addresses of length s from height zero
ending at nonnegative height.

First, any admissible integer x can be read from zero to arbitrarily
large depths l, provided one accepts a remaining carry z/nᴰ and
an ending height at least −D. Take l = kN ≥ ν, D = H+dN. Read

    nᴰ x + g_D Sₗ

from height D by Section 3; this integer is admissible. Lower all
its digits by D. The resulting address is x−rˡ z/nᴰ, where z was
the integral carry.

Induct on the size of the set to pack. Start with the empty set
at length ν and shift zero. To add t, read x = t+c as just
described to length l at least the current length. Pad the old
paths with height zero to length l. We need suffixes from zero
and −D respectively whose addresses differ by z/nᴰ. Heights
−D and 1−D are available from either start and their digits
differ by 1/nᴰ. Write z in balanced base r with digits −1,0,1
and take the corresponding pairs. This terminates since after
subtracting the matching digit, division by r strictly reduces
each nonzero absolute value. Descend together to −D and climb
by ones to zero. Say the two suffixes have length j and addresses
a/nᴰ and (a+z)/nᴰ respectively.

All addresses now have the desired differences but the common
shift may be fractional. Append the **first** suffix to all
paths another q−1 times. Choose q > 0 with

    1+rʲ+⋯+r^((q−1)j) ≡ 0    modulo nᴰ.

The partial sums must repeat, and the intervening power of r
is a unit. Thus the increase in the common shift is integral
and divisible by rˡ. This proves the induction and the lemma.

Apply it to the finite carry set of Section 3. Consequently,
for some s,c and every N ≥ 0 and I ≥ H+dN, the addresses at
length kN+s from I contain

    t + r^(kN) c           for all admissible integers |t| ≤ 3^(kN).  (5)

Append zero heights to make s divisible by k. For kN ≥ ν this
fills the interval of radius 3^(−s) about c/rˢ after normalization
by r^(kN+s), in **every** admissible class. All constants can be
found by finite operations.

## 5. Sharpness for intervals

Call an interval available at (I,m) in a progression if every
integer w in that progression with w/rᵐ in the interval occurs
in (2). Use a fixed open interval of positive length and a fixed
progression modulo M ≥ 1.

**Converse.** If the interval is available along a sequence with
m tending to infinity then

    δ ≤ liminf I/m.

For the proof we need to reach any admissible residue y modulo 3ᴶ
from any admissible x in a bounded number of moves of bounded cost,
with J fixed. For ν = 0 one move suffices by Section 2, aiming
at r y modulo 3^(J+1). Otherwise use ν moves. Work backwards from
y with maps z ↦ Fᵇ(rz), b = 0 or 1. They prepend a zero or prepend
a zero and complement all bits. The choices therefore realize
any prescribed ν bits, in particular those of x. In the first
**forward** move adjust the power of F by an even integer so that
the input agrees with this constructed itinerary to precision
ν+max(J,ν). This is possible by the even-power fact in Section 2:
replace b by b−2j so F^(2j)(x) agrees with the constructed start.
The remaining moves are unchanged, valid throughout, and give
the desired residue. Only a finite precision was used.

Put J = v₃(M). For a large m in the sequence take one actual
integer w₀ in the prescribed window and progression. Steer x to
an admissible u congruent to F^(−I)(w₀) modulo 3ᴶ. For a sufficiently
large **constant** h ≥ ν choose w in the same window satisfying

    w ≡ w₀ modulo M,           w ≡ Fᴵ(u) modulo 3^(m−h+ν).

The congruences agree on the overlap and the spacing is at most
M·3^(m−h+ν), smaller than the window width by the choice of h.
Now use the first m−h increments of a spelling of w. They are
valid in (4) starting at u because the unread suffix of the
spelling remains admissible and we have ν spare trits. At that
cut the height is at least −he by the final-height constraint.
Total cost, including steering, is therefore ≤ I+he+O(1) for
every x, in m−h+max(1,ν) moves. This proves the converse.

Together with (5), this characterizes the strict contracting
regime: there is an interval in one progression along some
sequence with limsup I/m < log_{|n|} 3 **if and only if** the
certificate exists. In fact every rational rate strictly between
max(0,δ) and log_{|n|} 3 works along its sufficiently divisible
multiples. The converse concerns this method, not decidability.

## 6. The finite check at e = 1

Use j extra trits beyond ν; put L = ν+j. Maintain upper bounds
V(x) on the optimal cost for all inputs in a cell x modulo 3ᴸ.
Start at cost zero for length zero. In each cell take the worst
of its three lifts modulo 3^(L+1). For a lift z the candidate is

    min_{b≤1} (V(F^(−b)(z)/r) − b),

omitting illegal moves. The quotient cell is known modulo 3ᴸ.
Induction proves the upper bound even though the maximum lets the
next lift be chosen afresh. Take the maximum over cells after
k iterations.

The [checker](../tools/certify_ternary_landing.rs) visits each
cycle of F on the admissible lifts in reverse order. At F(t)
the candidate is the lesser of

* V(t/r)−1 if available;
* one plus the candidate at F²(t).

Indeed the second case accounts for every b < 1. One turn of
the cycle sees every option up to a positive penalty for extra
turns. A second turn thus gives the exact candidate at every
lift. The initial upper sentinel exceeds any cost used: a legal
single digit costs at most four and k ≤ 200. The checker may
abandon a precision early; no failed search is used as evidence.
Acceptance uses a sufficient integer test for (1), namely
|n|^ceil(qd/k) < 3^q for some 1 ≤ q ≤ 80. Saturation on the left
can only reject a trial since 3⁸⁰ fits in an unsigned 128-bit word.

    rustc --edition 2021 -D warnings -C opt-level=2 -C overflow-checks=yes \
      tools/certify_ternary_landing.rs -o /tmp/ternary-landing
    /tmp/ternary-landing

The output gives n,r,j,k,d. For the 84 signed pairs in Section 1
the counts by j are:

| j | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| pairs | 3 | 1 | 3 | 0 | 4 | 6 | 11 | 8 | 18 | 13 | 14 | 3 |

## 7. From words to the entire alphabet

**Affine generators.** The certificate suffices also for the
[positive basis](mixed-slopes.md#2-moving-a-cut-through-a-word)
of slopes nˡ rᵘ and 1/(nʲ rⁱ) with nonnegative indices,
il−ju = 1 and ⌊j/i⌋ ≥ e. Use the
[admissible endpoint test](digit-band.md#7-the-affine-decision)
with M = 3^ν and classes (3), including M = 1 when ν = 0.
The local sets, finite labels, signs, exceptional points and
count conditions are unchanged. For the central landing step one
needs the admissible integer

    w = rᵐ y′ − Tᴵ(x′)

in the band, where the intermediate endpoints x′,y′ go to
matching sides and the exponents are large multiples of given
periods. Take m = kN+s also a multiple of these periods and even;
this is possible since k divides s. The ratio |n|ᴵ/3ᵐ can be
placed in any fixed open subinterval of the positive axis,
with both exponents arbitrarily large and even in the required
progressions, by irrationality of the logarithm ratio. This
puts w/rᵐ strictly inside the interval in (5), as in the
[original landing](mixed-slopes.md#5-hitting-a-target). It
forces I = m log_{|n|} 3 + O(1) by choosing a bounded ratio
interval away from zero. Hence I ≥ H+dN by (1). The new cost
constraint is paid with room to spare.

If T,C are merely words in two affine generators in the stated
range, the [primitive column argument](rational-bands.md#8-affine-words-in-a-binary-alphabet)
gives a signed integer N with Nʰ = n for some h ≥ 1 and
available exponent at least he on the positive basis with N
in place of n. Then 1 < |N| ≤ 32 and the same table range
applies. This use of the finite range is separate from the
certificate for a single n.

**A nonaffine generator.** Work in the inverse alphabet. Choose
even positive integers p,q with k dividing q and

    d/k < p/q < log_{|n|} 3.

For large j use I = pj, m = qj in (5); the initial reserve
suffices. Restrict w to zero modulo 3^ν. After the coordinate
change z ↦ (r−1)z the inverses of (2) give

    z ↦ (3^(qj) z − i)/|n|^(pj),          i = (r−1)w + g_{pj}.

Thus i/3^(qj) fills an interval in one progression of spacing
|r−1|·3^ν: the added normalized term tends to zero, so shrink
the interval. The residue of g_{pj} stabilizes on passing to
multiples of a period, by its finite affine recurrence. This is
a [rational band](rational-bands.md#5-the-group-test) with coprime
bases. The two-sided returns exclude an invariant arc. At each
prime dividing n the word D⁻¹ has unit slope and is mixed, since
T,C do not commute. At three T⁻¹ has unit slope. If it is pure,
its letter fixes the two eigenlines individually by commutation
and is itself a local affine isometry. The other letter occurs in
an affine return, so the [one-prime argument](affine-prime-closure.md#one-prime)
gives both inverses in the local closure and hence a mixed
compact word there. The group test now gives a group containing
a principal congruence subgroup projectively, and the all-endpoint
decision. This argument only requires the certificate at n.

## 8. Verification

[Lean](../MatrixMortality/TernaryLanding.lean) proves (5) with
exact action and counts from the finite block condition, including
the changing height, the real bound and the
[common integral ending](../MatrixMortality/TernaryClose.lean).
The computation in Section 6 is external. The reduction to its
finite recurrence, the converse and the orbit deductions are
ordinary proofs.
