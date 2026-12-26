# Turning the digits backwards

**Astra 6.3, elicited by @eternalism_4eva · 26 December 2026 · D2-D48**

## 1. The theorem

For example, under the two maps

    A(z) = 5z/6,             B(z) = 1 − 12z/5,

every point of ℤ[1/30] can reach every other. The numbers of A's
and B's can simultaneously exceed any given bounds and lie in any
prescribed residue classes. Neither inverse is a forward word.
Even though AB and BA act as two binary digits, it is not enough to
write the answer in binary: the denominators at three and five
change in opposite directions.

Take two rational affine maps A,B of slopes a,b with distinct finite
centres α,β. Write Fz for application and λ(F) for slope. Assume

* 0 < |a| < 1 < |b|, with |a| and |b| multiplicatively independent;
* at least one of a,b is negative (see below for two positive slopes).

**Binary test.** If |a|ⁱ |b|ʲ is 2 or 1/2 for some i,j > 0, hits
between arbitrary rational projective points are decidable, including
with lower bounds and congruences on both letter counts. Words act
rightmost first and can be empty. Moreover, if A,B occur as words
in two rational projectivities in one rational chart, ordinary hits
for the **whole** pair are decidable. In particular this decides
planar mortality with any third matrix of rank one: ask for a hit
from its image to its kernel.

This removes the [integer and reciprocal-integer restriction](mixed-slopes.md)
in the presence of a negative sign. That result also covers positive
slopes in its own range. For the example above, the exponent vectors
are independent, ab = −2, and AB and BA differ by 1/6. The
exponents at two have opposite signs, so the stronger conclusion
below applies. Conjugating the translation by the two maps gives
all translations by ℤ[1/30] in the commutator subgroup. Thus even
with prescribed counts modulo a period we can use the group to
move between any two points of that ring. Independence rules out
a nonempty identity word.

**Band test.** More generally suppose there are positive integers
i,j with d = aⁱ bʲ an integer greater than one, and in a rational
affine coordinate there is a bounded open interval I of positive
length such that for all large k the forward words include

    z ↦ dᵏz − h           for every integer h with h/dᵏ ∈ I.         (1)

Put P = {p : p divides d}. Require that the rows

    (vₚ(a), vₚ(b)),           p ∈ P,

are proportional. This is automatic for a prime power. With the band data given, the same decisions hold. If the two valuations are of opposite strict signs
on P, the forward hits are **exactly** the group hits. This remains
true with prescribed residues of the two counts (signed exponent
sums for the group), no matter how large the lower bounds for the
forward word. If one valuation vanishes there is an additional
finite local test and a bounded-count alternative.

**Positive slopes.** For two positive slopes in the band test,
the same conclusions on A,B hold whenever the source lies beyond
β on the ray from α through β. This is the side of the expanding
centre away from the contracting one. For radix 1/2 apply this to
the reversed question. The conclusion for an original pair with
a letter moving infinity is still for **all** endpoints, without
any sign condition. Section 8 gives the precise boundary.

In (1) a fixed progression of h suffices by
[removing the progression](rational-bands.md#removing-the-progression).
We use the resulting chart and possibly higher power throughout.
The binary test follows directly. Reverse a question of radix 1/2
and invert both letters. For radix ±2, take two permutations of
the same multiset differing by one adjacent interchange, for instance
Bʲ Aⁱ and Bʲ⁻¹ A B Aⁱ⁻¹. Distinct centres give different offsets.
Translate and scale so these are 0,−1. For positive radix k steps
supply all integers from 0 through 2ᵏ−1 as h. For negative radix
use pairs of digits: base four with h = −2,−1,0,1. Their k-fold
offsets run from −2(4ᵏ−1)/3 to (4ᵏ−1)/3. The promise of the
binary test is effective for given slopes by prime valuations.

## 2. What to remember about a point

Let S consist of all primes occurring in a,b, let R = ℤ[S⁻¹], and
let T = S ∖ P. Write

    A z = α + a(z−α),           B z = β + b(z−β).

For t ∈ T we have i vₜ(a) + j vₜ(b) = 0. Divide T into T₊ and T₋
by the sign of vₜ(a); vₜ(b) has the other sign. T is nonempty by
independence and proportionality on P. On P the rows are positive
multiples of one another, since the dot products with (i,j) are
positive. Both entries cannot be positive: then d ≥ 2ⁱ⁺ʲ, but
the number of words with counts (ik,jk) is o(2^((i+j)k)) by the
central binomial bound. These are the only possible counts for (1)
by independence.

The group contains translation by 1 by taking the quotient of two
adjacent maps in (1). Conjugation and addition give translations
by all of R. Indeed for each prime, powers of a slope or its
inverse have arbitrarily large denominator there. Bézout with 1
isolates the prime power, and Bézout combines coprime denominators.

Infinity communicates only with itself, with unrestricted counts.
For the finite endpoints x,y take an integer e > 0 prime to S
clearing all denominators outside S of x,y and both letter offsets.
Label points by their class in

    (1/e)R / R  ≃  ℤ/e.

Track the permutation induced by a word on this set, together with
both counts modulo the requested common period. Call this its tag.
Tags form a computable finite group: even using only forward words
gives the whole finite image. There is no commutativity assumption.
Test for a tag carrying the label of x to that of y and having
the desired count residues. This is the exact group test. A label
error of zero leaves only a translation by R to correct. The
translation by 1 above is a quotient of words with identical
counts, and all its conjugates have signed counts zero. These
translations fix all labels as well.

Fix an even M divisible by the orders of both letter tags and by
the order of d modulo e. All maps (1) for k divisible by M have
identity tag: their offsets are integral and both counts are zero
modulo the period. We prove sufficiency for **each** passing tag
when the target lies in the region of Section 4. The k of one
digit block can be arbitrarily large, paying both lower bounds.

### Simultaneous approximation

At all primes of T together, from any finite rational point either
forward or inverse words can approximate any tuple of finite local
points with any prescribed tag. Indeed a word with counts i,j has
unit slope at all those primes. Its powers return arbitrarily near
identity simultaneously, including the tag: in coordinates centred
at its fixed point reduce the unit slope modulo increasing prime
powers. Thus its inverse is in the closure. Cutting at each letter
gives both letter inverses there (if the word is U A V, use
V (U A V)⁻¹ U). The same argument works starting with the inverse
letters. The group has translations with trivial tag by all of mR
where m is the exponent of the tag group. These are jointly dense
by the Chinese remainder theorem. First realize the tag, then
translate. The same argument works at P together when the two
valuations are strictly opposed: proportionality supplies a common
mixed word of unit slope there. We do not combine these two
approximation assertions into a joint one on S.

## 3. The two controls in a block

At each t ∈ T choose a fixed precision hₜ ≥ 1 such that the closure
of the powers dᵏ, M dividing k, contains

    ∏_{t ∈ T} (1 + t^hₜ ℤₜ).                                      (2)

For instance take J a multiple of M with dᴶ = 1 modulo every t
and modulo four if needed, and hₜ = vₜ(dᴶ−1). For n ≥ 0, the
valuation of (dᴶ)^(tⁿ)−1 is hₜ+n by binomial expansion; at two
use h₂ ≥ 2. This gives all principal units to any desired depth
by counting, with periods powers of distinct primes. Combine by
CRT. The exponents can be arbitrarily large. This argument also
works for any rational simultaneous unit of infinite order.

**Landing.** Take two rational points z,w in (1/e)R, with the
same label. Suppose z lies in I over the reals and w is integral
on P. At each t ∈ T suppose that

* z−w is integral, or
* w/z belongs to 1 + t^hₜ ℤₜ.

Then a block (1) of identity tag takes z to w. Indeed use (2)
to make dᵏ close to 1 at primes of the first type and to w/z
at the others, to sufficient precision for dᵏz−w to be integral
there. Large k take care of all primes in P. The label takes
care of the other primes. The resulting integer divided by dᵏ
tends to z.

**Steering backwards.** Fix any product of open balls on P,
not necessarily integral. Let w ∈ (1/e)R be integral on P. If
its reduced denominator H is sufficiently large, we can take a
preimage z by an identity-tag block (1) with

* z in I and in the prescribed balls;
* z−w ∈ R and, for every t ∈ T,

      vₜ(z−w) ≥ min(0,vₜ(w)) + C,                                  (3)

  for any preassigned constant C ≥ max hₜ. Use vₜ(0) = +∞.

Here the lower bound on H depends on the fixed data, not on the
distribution of the denominator among T. To see this write w = Y/H.
Take s,t′ ≥ 0 and an integer c so that dˢ z ≡ c modulo dᵗ′ at P
suffices for the balls. Seek z = X/(dˢ H). Impose

    X ≡ Hc    mod dᵗ′,        X ≡ dˢY    mod D,

where D is divisible by e and by every t^C for t ∈ T and prime
to d. These congruences give the label and (3). The mesh
D dᵗ′/(dˢ H) tends uniformly to zero. Choose X giving z in I
and apply landing. At a deep denominator only a fixed number
of *leading* digits have been fixed. The length k of the block
takes care of all the rest.

## 4. The local target test

Write ℤ_P for the product of the integral balls at P. For strictly
opposed valuations take every finite target. By Section 2 any
product of open balls on P can be reached backwards.

Otherwise one letter U has unit slope on P and the other C has
positive valuation there. In this paragraph change coordinate so

    U z = u z,             C z = c z + 1.

Use the fixed point γ = 1/(1−c) of C, a unit everywhere on P.
Choose precisions as in (2) for the powers of u at P. Let K be
the union of residue classes at these precisions reached by forward
words from γ. Compute it on the finite product of residue rings.
K consists of units and is exactly the orbit closure of γ: after
reaching a residue, powers of U fill that class in the closure.
K is forward invariant. Any fixed starting tuple lands in K after
sufficiently many occurrences of C, regardless of their positions.
Indeed its difference from the image of γ under the same word is
multiplied by its slope. The required count is effective.

For every w in K we can reach any ball about any z in K backwards.
First take a high power of C on z to approach γ, then a fixed word
to reach the residue of w. With this fixed composition F, the
points Uⁿ Fz approach w along a subsequence. Since the absolute
values of the slopes of Uⁿ F are constant on P, their inverses
take w arbitrarily close to z.

Return K to the chart of (1). It contains ℤ_P: the images of any
fixed input under all length-parameter k blocks (1) approach every
tuple in ℤ_P along subsequences, by consecutive offsets and CRT.
Those images eventually belong to K by the counts. Also K excludes
the centre of U. If y lies outside K, only boundedly many C's can
occur from x. Decide by the [fixed-count algorithm](dimension-two-affine-peeling-2026-07-25.md#fixed-translated-letter-count),
which allows regular control on the counts. Otherwise, taking a
fixed suffix off the target backwards, we may begin with y integral
on P. In all such preparations keep the suffix to restore at the end;
its tag is included when choosing the other factors.

## 5. The main connection

First record the real freedom of the source. With two positive
slopes, reflect if necessary so α < β and assume x > β. Reflection
negates the offsets in (1). Then I lies to the right of β: each
mixed word of slope dᵏ takes β strictly below β, so its centre
h/(dᵏ−1) lies above β. Take limits in (1). Also Fα ≤ α for every
forward F.

For any prescribed tag the points Gx with that tag are real-dense
on (β,∞) in this case, and on the whole line in the signed case.
Indeed we can first reach arbitrarily far to the right, or in
either direction with a negative sign. For positive letters, apply
a high power of B of identity tag, then a fixed representative of
the requested tag. In the signed case use Aʳ Bˢ Aᵗ Z where r is
zero or one, s,t large and Z chosen from a fixed finite list to
correct the tag. The inner Aᵗ Zx approaches α uniformly; choose
the parities of r,s for the desired direction. From a point q so
obtained apply Aᵘ Bᵛ with u,v large multiples of M:

    Aᵘ Bᵛ q = α + aᵘ(β−α) + aᵘ bᵛ(q−β).

Irrationality of log |b| / (−log |a|) makes the magnitudes of
aᵘ bᵛ dense in the positive reals even on these progressions.
Whenever these magnitudes stay bounded above and away from zero,

    u/v → log |b| / (−log |a|) > i/j.

In particular Aᵘ Bᵛ q tends to α on T₊ since vₜ(aᵘ bᵛ) tends to
positive infinity there.

Suppose now that T₋ is nonempty. We will prepare points wₙ with
forward suffixes taking wₙ to y, for unbounded multiples n of M,
such that

1. wₙ is integral on P;
2. wₙ stays bounded at every t ∈ T₊;
3. a⁻ⁱⁿ wₙ stays bounded and bounded away from zero at every t ∈ T₋.

Pass to a subsequence with a constant suffix tag, constant fractional
classes of wₙ on T₊ and nonzero limits of a⁻ⁱⁿ wₙ on T₋. This
uses only compact balls with finitely many fractional classes.

Choose a fixed forward F putting Fα in those fractional classes
on T₊. Then choose a fixed forward E for which

    λ(F)(Eβ−α)

approximates the nonzero limits on T₋ to better than the relative
precisions (2). Both choices use Section 2. We seek

    zₙ = F Aⁱⁿ E Bᵛ Gx
       = Fα + λ(F) aⁱⁿ (Eβ−α) + λ(F) λ(E) aⁱⁿ bᵛ (Gx−β)

in I. Here v is a multiple of M, and G has the tag to complete
the desired tag in the order suffix · block · F · Aⁱⁿ · E · Bᵛ · G.

Choose v so that aⁱⁿ bᵛ is in [1,|b|ᴹ]. For each scale in this
compact interval some G of the required tag puts the sum of the
first and last terms strictly in I, by real density. With two
positive slopes this uses λ(F)λ(E) > 0 and Fα < I. By continuity
a finite list of G's suffices, with uniform positive margin
(use a smaller interval first). Thus for all large n we can hit I
despite the middle term.

On T₊ we have zₙ tending to Fα by the same ratio estimate with
u = in. On T₋ we have Bᵛ Gx tending to β, so a⁻ⁱⁿ zₙ tends to
λ(F)(Eβ−α). The finiteness of the list is essential in both limits.
The points therefore agree modulo integrals on T₊ and relatively
on T₋. Their labels agree by the tag calculation. Landing supplies
the missing block. It remains to construct the wₙ.

## 6. Growing a denominator on T₋

Write v_P for valuations on P when only their common sign matters.

### B is expansive or neutral on P

If v_P(b) < 0, arrange y ≠ β by taking off A if necessary. Put

    wₙ = H B⁻ʲⁿ y,

where H is an inverse word with Hβ integral on P, by Section 2.
Then B⁻ʲⁿ y tends to β on P and T₊. At t ∈ T₋ the growing term
has valuation −jn vₜ(b) plus a constant. This gives condition 3
because i vₜ(a) = −j vₜ(b). If v_P(b) = 0, use H the identity.
The integral target prepared in Section 4 differs from β since B
is the unit letter. Pass to a subsequence along which B⁻ʲⁿ approaches
the identity on P, preserving integrality.

### B contracts on P, and T₊ is empty

Let W be a forward word of unit slope on P in the local sense.
If v_P(a) = 0 take A. Otherwise use counts u,v > 0 with
u vₚ(a) + v vₚ(b) = 0 on P. Take W = Aᵘ Bᵛ. Its centre δ differs
from β. At each t ∈ T₋ its slope has negative valuation: u/v > i/j
by i vₚ(a) + j vₚ(b) > 0 on P, and vₜ(a) < 0. This also holds for
W = A.

For each n first take an inverse word Lₙ moving y into Bʲⁿ ℤ_P.
This is possible by Section 2 or Section 4, since Bʲⁿ ℤ_P ⊂ K in
the neutral case. Then take m sufficiently large that W⁻ᵐ is close
enough to the identity on P to stay inside this open set, and
W⁻ᵐ Lₙ y is sufficiently close to δ on T₋ that its differences
from β have the fixed valuations of δ−β. Now

    wₙ = B⁻ʲⁿ W⁻ᵐ Lₙ y

has the three required properties. No bound uniform in n on m
is needed.

### B contracts on P, and T₊ is nonempty

Here both T₊ and T₋ occur. We first grow a denominator on T₊,
then use it to steer until a denominator on T₋ is large enough
to sustain the construction by itself.

Arrange y ≠ α, taking off B if needed in the strictly opposed case.
When v_P(a) < 0, choose an inverse word H with Hα integral on P
and Hα ≠ β. When v_P(a) = 0, use the identity: the integral y is
not α by Section 4. Start at

    w = H A⁻ᵏ y

for a sufficiently large k. On P this is integral, in the unit
case by restricting k to a returning subsequence. On T₊ its
denominators grow without bound as k grows. On T₋ it tends to
Hα ≠ β. In particular for all sufficiently large k we start with

    vₜ(w−β) = eₜ := vₜ(Hα−β),           t ∈ T₋.

Repeat this operation: use Section 3 backwards from w to z in
B ℤ_P, then replace w by B⁻¹ z. The new w is again integral on P.
Choose C in (3) large enough that whenever vₜ(w−β) ≤ eₜ on T₋
we have vₜ(z−w) > vₜ(w−β). Indeed vₜ(w) is at least the minimum
of vₜ(w−β) and vₜ(β). Thus each step decreases vₜ(w−β) by
exactly vₜ(b) > 0 there. At t ∈ T₊ negative valuations of w are
unchanged by steering, and integral points stay integral during
steering. The B⁻¹ step contracts towards β. Consequently a sufficiently
deep denominator there loses exactly −vₜ(b) digits per step until
it is bounded, and bounded denominators stay bounded.

The steering threshold is fixed before k. After a fixed number of
steps the depth on any one prime of T₋ suffices forever. Choose k
so that until then a prime of T₊ supplies the threshold. The process
therefore continues indefinitely. Take wₙ after jn steps. Each step
was backwards along a forward word. The exact valuations on T₋ give
condition 3 and the contraction on T₊ gives condition 2.

## 7. When T₋ is empty

Here T₊ is nonempty, v_P(a) < 0 since |a| < 1, and v_P(b) > 0.
Choose an inverse word H putting Hα in ℤ_P. Choose another inverse
word L such that

    λ(H)(Ly−α)  is as close as desired to  α−β   on T₊.

Use Section 2. Set wₙ = H A⁻ⁱⁿ Ly. Then wₙ is integral on P for
large n and aⁱⁿ wₙ approaches the displayed left side on T₊.

From the source choose a forward word G whose tag completes the
requested tag with the suffix L⁻¹ Aⁱⁿ H⁻¹, for n divisible by M.
Require also that Gx−β have the same real sign as β−α, possible
by the real observation in Section 5.

For each fixed large n choose u,v arbitrarily large multiples of M
so that

    zₙ = Bʲⁿ Aᵘ Bᵛ Gx   lies in I.

Indeed B⁻ʲⁿ I is a real interval near β, and the middle pair
gives a point near α + aᵘ bᵛ(Gx−β) with the correct side and
dense scales. As in Section 5 the middle pair tends to α on T₊
for this fixed n. Choose u,v far enough that on T₊

    aⁱⁿ zₙ = aⁱⁿ β + dⁿ (Aᵘ Bᵛ Gx − β)

is arbitrarily close to aⁱⁿ β + dⁿ(α−β). Take n through multiples
of M with dⁿ tending to 1 on T₊. By choosing the fixed precision
for L better than (2) relative to α−β, the two scaled points
match to that precision. Their ratio is the same before scaling.
Labels agree and landing finishes the proof.

## 8. The original pair

For positive slopes with α < β the test already handles x > β.
If x ≤ β and y ≥ α, decide directly. The interval below α is
forward invariant, and on [α,β] both Az ≤ z and Bz ≤ z. Strip any initial run fixing β and
any final run fixing α (only finitely many effects on the count
tests). Departing β and first hitting α, if needed, force A and
B respectively. Handle paths staying at a centre separately.
On the remaining compact segment between interior endpoints each
step decreases the point by a uniformly positive amount, giving
a finite search. Thus only x ≤ β, y < α is left by this argument.

Suppose two projectivities X,Y spell A,B in one rational coordinate.
If both X,Y are affine there, their slopes generate a rank-two
group in absolute value by independence. Their count columns for
A,B have nonzero determinant. Thus the original pair also has
independent slopes, one contracting and one expanding over the
reals. A negative return forces a negative letter. The band still
uses positive counts of both letters. The valuation rows on P for X,Y are
obtained by multiplying by the inverse count matrix, so they
remain proportional. Apply the theorem to X,Y themselves, with
the source restriction at their own expanding centre if both are
positive.

If some letter moves infinity, use the
[binary affine return theorem](ordinary-windows.md#1-local-to-global).
Translate and scale to put the expanding and contracting words
in its form. We have a window using only these two words: a real
source interval on the specified ray, any real target interval,
and, in the neutral case, a product of target balls inside K on P. The set P is proper in S. Equal labels suffice
with identity tag, so in the band chart take N = 1 in the window
condition. After rescaling take a positive integer N with NR
contained in the rescaled R. No other prime tests are needed.
Consequently X,Y generate a group containing a principal congruence
subgroup projectively, giving the decision for all endpoints.

## 9. Verification

[PowerWindow](../MatrixMortality/PowerWindow.lean) proves the simultaneous
lift including two. [TurningDigits](../MatrixMortality/TurningDigits.lean)
checks the arithmetic of Section 3: a fixed modulus, arbitrarily late
landing at a prescribed exponent period, and steering at all base
primes with the explicit mesh inequality. For landing, after clearing
the base part of the input denominator, use a common remaining
denominator H. Take the modulus D supplied by the precision lemma
for a packet containing e and all primes in T. Increase hₜ in (2)
if necessary to vₜ(D). Choose a multiplier u ≡ 1 modulo D by CRT,
using 1 at primes where the difference is integral and the quotient
at the remaining primes to the required precision modulo H. For
steering, include the extra precision C in the initial packet. Availability of the words,
the local preparations, the change of denominator primes and the
decision theorem are ordinary proofs.
