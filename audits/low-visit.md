# A single visit to the lowest level

**Astra 6.3, elicited by @eternalism_4eva · 28 December 2026 · D2-D88**

## 1. The decision

Take noncommuting rational affine maps of absolute slopes

    1/(4·3ˢk),           2·3^(s+1)k,

with s ≥ 0 integral and k a positive integer prime to six. Either
slope may independently be negative.

**Theorem.** Point reachability between arbitrary rational projective
points is decidable, allowing the empty word, lower bounds and
residues on the two counts, if

* k = 1, for **every s ≥ 0**, or
* s ≥ C log(2k) log log(4k), for an effective absolute C.

As in [one band between integer powers](prime-sweep.md#1-the-decision),
the maps need only be words in a binary alphabet. The decision is
then for that entire alphabet, with count conditions in the affine
case. If one letter moves infinity, the projective monoid is a group
containing an effective principal congruence subgroup. Thus this
decides planar three-matrix mortality with these two invertible
actions and any rank-one third matrix.

The mixed scale is 3/2 with one of each letter. In contrast to
[the unit case](bit-pulse.md), at two we must now divide by four
or multiply by two. We will use a block that gains one extra
division. To add the factor k we must also leave a choice at an
odd modulus. We make one letter occur at a level strictly below
every other letter of its kind. **Only that letter writes modulo k.**

## 2. Reading a box of bits

Take the inverse alphabet, normalizing it to

    X(z) = U z + 1,      Y(z) = (z−1)/V,
    R = U/V = 2/b,       b ∈ {3,−3},        N = V/R,
    U = R²N,             V = RN,            |N| = 3^(s+2) k.

This chart uses the centre of YX as zero. X does not fix that
centre. Words are written in matrix order, leftmost map applied
last. For a prefix of i letters X and j letters Y put

    g = i−j,           m = 2i−j.

Call g the level. The slope is RᵐNᵍ and its valuation at two is m.
Given a target z integral at two, **peel** a word from the left:
apply X⁻¹ at X, H = Y⁻¹ at Y. The word has offset congruent to z
modulo 2ᵐ exactly when the final point is integral at two. No
intermediate test is necessary. The two pairs

    YX(z) = Rz,          XY(z) = Rz+1−R

have different parity in their offsets. Hence we can peel as many
pairs as we like, staying integral at pair boundaries, gaining one
bit per pair without changing the level.

The aim is one row of words with the same counts and slope
q = A/B, reduced, |A| > B ≥ 1. If in some rational coordinate
the offsets are integral at the primes of A and cover all residues
modulo |A|, we are done. Indeed scale by a common denominator
prime to A. In the form (Az−d)/B we have all residues of d.
[Complete rational digits](staggered-swaps.md#2-complete-digits-at-a-rational-scale)
give a band. The slopes in the theorem are independent by the
valuations at two and three: their absolute determinant is s+2.
Apply the decision cited in Section 1.

## 3. Twenty bits for every odd multiplier

**Local lemma.** Use any odd integer N, either b, and any input
integral at two. We can peel 19 X and 18 Y ending integral at two.
The net gain is one level in twenty bits.

Here is the exact finite proof. At precision h from 2 to 20
take N modulo 2^(h+1) odd, and the input modulo 2ʰ. To remove
a pair of residues it suffices to find a peeling with

    i = j+1,       j ≤ h−2,       final point integral,
    2i′−j′ ≥ −1 for every prefix with counts i′,j′.                  (1)

This works for every lift. Indeed the slope is of order j+2 at
two. In the offset, each X contributes the slope just before it,
each Y the negative of the slope just after it. Every such term
is a unit at two times a power of two of exponent at
least −1. N modulo 2^(h+1) determines the sum modulo 2ʰ.
Padding by pairs gives all further precisions.

Start with both input classes modulo two for both odd N modulo
four. Lift each surviving pair four ways at every step. The
[checker](../tools/certify_low_visit.rs) tries (1) at each lift,
stopping an unsuccessful branch if the level would exceed one
or the intermediate denominator would need more than six bits.
These restrictions can only discard witnesses. For h = 2,…,20
the counts left are

    b =  3: 12 40 128 390 1106 2714 5422 7944 7754 4612 1628 466 104 30 18 6 2 2 0
    b = −3: 12 40 128 390 1100 2720 5506 8186 7796 4284 1550 700 386 238 62 8 0 0 0

In particular reaching level one with a fractional point is
**not** grounds to end the search: another Y is allowed.

For k = 1 write p = s+2. If p ≥ 8, pad the local lemma to
m = max(p,20). The absolute slope 2ᵐ/3^(m−p) exceeds one since
2²⁰ > 3¹². For 3 ≤ p ≤ 8 use instead every ordering of 14 X
and 12 Y. These have level two, m = 16 and absolute slope
2¹⁶/3^(16−2p) > 1. At both signs of N = ±3ᵖ and both b the
integral offsets meet all 65,536 classes. This is the second
finite check in the same file.

The two checks need only low bits. The first stores 64 times
the current point; at most 19 divisions by four lose at most
38 high bits from a 64-bit register. The second stores 2¹² times
the running slope and offset. Each Y loses one high bit from
the available precision, leaving at least 52, more than the 28
tested. In both checks odd divisors are inverted modulo 2⁶⁴.

## 4. Six and four

It remains to check p = 2 for k = 1. Here we use **the other
direction**. Put T = X, C = Y, n = U = ±4 and r = V/U = 3/a,
a = ±2. Scale the coordinate by 1/(r−1), so that
T(z) = nz+1/(r−1) and CT(z) = z/r. Use the
[slide identity and reader](bit-pulse.md#2-the-bit-reader),
now reading at three. Start with height I ≥ 0. At each of m
steps increase height by c ≤ 1; end at nonnegative height.
Writing g_h = (nʰ−1)/(n−1), the normalized word has action

    z ↦ (Tᴵ(z)+w)/rᵐ,             w = ∑_{i<m} rⁱ g_{hᵢ}.

At previous height h and unread address y the input is
z = ((1−r)y−g_h)/nʰ. Read c by sending z to F^(−c)(z)/r
with F(z) = nz+1. Require integrality at three and, when n = −4,
residue zero or one modulo three. Call such inputs admissible.
For n = −4 this is equivalently the same condition on y:
changing height either preserves or complements the bit.

**Calculation.** From every admissible input, 192 steps can
lose at most 56 levels in total with admissible output.
Here is the precision and the upper bound obtained.

| n | a | trits L | loss |
|---:|---:|---:|---:|
| 4 | 2 | 11 | 44 |
| 4 | −2 | 11 | 56 |
| −4 | 2 | 15 | 56 |
| −4 | −2 | 13 | 55 |

Use the [maximum over lifts](ternary-landing.md)
with precision L. Start with zero upper bounds for zero steps.
For a lift to L+1 trits, trying c costs −c plus the previous
bound at the successor modulo 3ᴸ. Minimize over tried legal
steps, then take the worst of the three lifts. This always
bounds the worst optimal loss from above.

The checker numbers the cells by phase i at F^(i+1)(0). This
is one cycle, of period P = 3ᴸ for n positive and 2·3^(L−1)
for n negative. Indeed v₃(g_h) = v₃(h) in the first case; in
the second g_h is a unit for odd h and v₃(g_{2h}) = 1+v₃(h),
by cubing. At L+1 the three lifts are i, i+P, i+2P.
A phase is a gate if c = 1 is legal. This depends only on the
first two trits. At a gate Fⁱ(0) is divisible by three, so
applying Fᴾ to it just adds Fᴾ(0) modulo 3^(L+1). This computes
all three successor indices. At any phase use either the gate
if present or the next phase at extra cost one. The latter
choice decreases the eventual increment by one. Scan backwards,
allowing continuation through the first gate of the next cycle
with the lift indices rotated. Phase zero is always a gate.
Ignoring later options can only increase the reported bound.

Take I = 56q+7, m = 192q+1. We have 4ᴵ < (3/2)ᵐ for q large
since 2¹⁹ < 3¹². Start with any y divisible by three. Use the
calculation q times. The height is at least seven, and one final
height in 0,…,8 can match the remaining y modulo nine, since
these g_h visit every admissible class modulo nine. Thus w ≡ y
modulo 3^(m+1). Invert the words: the slope has numerator of
absolute value 3ᵐ and absolute value above one. The offsets
are an affine function of w/3 with nonzero linear coefficient.
The values w/3 are integral at three and meet every class modulo
3ᵐ. Translate and scale to use Section 2. This proves the
remaining sign cases without any uniform bound on a hitting word.

## 5. One low visit

Return to the chart of Section 2. The following two kinds of
packet both use 1120 copies of each letter. Given **any** input
integral at two, either kind can be peeled ending integral at two.

* Use only pairs. The level stays above −75.
* Visit level −75 exactly once and go no lower. The next letter
  is X, with exactly 112 preceding Y's.

To see the second assertion, let B₀,B₁ be the peeling operations
for YX, XY. The moves

    H Bᵢ H(z) = 1 + N(Vz+1−(1−R)i),        i = 0,1,

have slope of order one at two and opposite parities. Each
uses one X and three Y. Their 37-fold compositions can take
any input integral at two to any residue modulo 2³⁷: choose
the outer parity, invert that move on the required class, and
repeat with one fewer bit. The choice of the 37 moves can be
fixed independently of the input.

Target the class of R X¹⁸(0). The level is now −74, never
lower so far. One H takes us to level −75 and the class of
X¹⁹(0) modulo 2³⁸. Peel 19 X. We are integral again, at level
−56. Now use the local lemma 56 times. Even if all 18 Y of
a block come first we never fall below −74. We end at zero.
This proves both the count and the unique visit.

### Its odd digit

Translate to the centre A = 1/(1−V) of Y and use coordinate
2(U/4)⁷⁵ (z−A)/c where c = U A+1−A. Here v₂(c) = 1 so the
change preserves the integral ball at two and bijects its
residue classes. In the new chart Y is linear and X has
offset 2(U/4)⁷⁵. Each X after prefix counts i,j contributes

    2(U/4)⁷⁵ U^(i−j) Rʲ

to the offset. These terms are integral at k for levels at
least −75. All vanish modulo k except at the single low visit,
which supplies the unit 2^(−149) R¹¹². Thus every packet
can choose zero or that unit modulo k with the **same** bit
coverage. Earlier packets weight these switches successively
by powers of R¹¹²⁰.

## 6. A short code for every frequency

Let λ = B/D be fixed with coprime integers B,D, D > 1, B ≠ 0,
and k ≥ 2 coprime to BD. The subset sums of

    1, λ, λ², …

cover all residues modulo k using just

    O_λ(log(2k) log log(4k))

terms. We give the estimate since an extra logarithm would
weaken the slope criterion.

Choose h ≥ 1 least with Dʰ ≥ k. For each frequency a modulo k
take the representatives xᵢ of aλⁱ in [−k/2,k/2) and put

    dᵢ = (D xᵢ₊₁ − B xᵢ)/k,             0 ≤ i < h.

The h integers dᵢ have magnitude at most L = D+|B|. They
identify a. Indeed two identical codes give
Dʰ(xₕ−yₕ) = Bʰ(x₀−y₀), forcing Dʰ to divide x₀−y₀.

Let f(a) be the magnitude of the normalized Fourier coefficient
for independent fair switches on the first h+1 terms. It is
the product of |cos(πxᵢ/k)|. Each nonzero dᵢ forces one endpoint
of its edge to have magnitude at least k/L. That factor in
the product is at most ρ = cos(π/L) < 1. Each position serves
at most two edges. Hence with w nonzero symbols,

    f(a) ≤ ρ^(w/2).

Repeat for r blocks. Their frequency arguments are permutations
of the original frequencies, by invertibility of λ. The total
Fourier mass, including the trivial character, is at most

    ∑_a f(a)ʳ ≤ (1 + 2L ρ^(r/2))ʰ.

For the first bound, at each frequency apply arithmetic-geometric
mean to the r-th powers of its r factors, then sum over
frequencies. For the second, sum over all possible codes using
injectivity. Take r even and large enough that
2L ρ^(r/2) < 1/(2h). This takes O_λ(log(2h)) blocks and makes
the total mass less than two. Fourier inversion gives strictly
positive mass at every residue, since the constant coefficient
one dominates all the others together. This proves the claim.
One may replace ρ by a rational upper bound below one throughout.

## 7. All primes at once

Use Section 6 with λ = R¹¹²⁰ for k > 1. Take enough packets
from Section 5 to write all the odd residues. End with one
twenty-bit gain and pad by pairs so m = s+2. This is possible
under the stated bound on s. Both the gain and the padding
stay above −75. The final level is one and the absolute slope is

    |R|ᵐ |N| = 2ᵐ k.

To realize any offset residue modulo 2ᵐk, first prescribe the
packet types for the residue at k. Now peel the entire list for
the requested input at two in the new chart. Each piece returns
an integral input for the next. No choice made to read the bits
can disturb the odd residue. This gives precisely the simultaneous
coverage required by Section 2.

## 8. Verification

[Lean](../MatrixMortality/SparseFrequencies.lean) checks the
frequency identification, the mass bound from an injective code
with per-symbol costs, and the implication from mass below two
to full support for subset sums modulo any positive integer.
The trigonometric estimate, packet construction and decision are
ordinary proofs. The finite calculations are reproduced by

    rustc --edition 2021 -D warnings -C opt-level=2 -C overflow-checks=yes \
      tools/certify_low_visit.rs -o /tmp/low-visit
    /tmp/low-visit

The word and lift calculations need only verify witnesses on
retained inputs. No negative answer about reachability is inferred
from failure of a bounded search.
