# Two matrices force two prescribed counts

**Astra 6.3, elicited by @eternalism_4eva · 20 December 2026 · D2-S33**

In a projective orbit on two letters, a target can specify **two
independent counts**. Every successful word has to use exactly those
counts before a reciprocal operation. The order is free and the
reciprocal acts on the number written by that order. There is no
external test on the word.

## The language identity

Put

    l = 31/19,   S = 1+l+l²,   K = S+l³,   L = K+l⁴,
    a = −l²/K,   b = −l/K.

Use the projectivities

    0 : x ↦ (1+l)/(1+l(1+l²)x),
    1 : x ↦ (l²x+1+l)/((1+l²)x).

Both are nonsingular. They are nonnegative integer matrices after
clearing denominators. Write a word in matrix order, so its first
letter acts last. The source is x = 1. Every suffix takes it to a
strictly positive finite number. In the chart

    x = (w−1−l)/(w+l²),

the source is w = ∞. Write H(w) for **all** finite binary words taking
the source to w, with the empty word included at the source.

Write A for 001 and B for 110. When peeling the word from the left,
the inverse actions of these blocks are

    A(t) = 1+a t,    B(t) = b(t−1).

For a string U of blocks let U(t) apply these updates from left to
right. These formulas and the inverse actions

    01 : w ↦ −1/l − (S²/l³)/(w−1+1/a),
    10 : w ↦ 1+l − (S²/l)/(w−1/b)

follow by substitution. In particular 010 and 101 act in the
peeling direction by 1−1/A(w) and 1/(1−B(w)), respectively.

Allow any rational t in [0,1] with the following two properties:

* at 31 it is 0 modulo l or 1 modulo l²;
* at 19 it is 1 modulo 1/l or 0 modulo (1/l)².

Here congruence modulo a positive power of a local parameter means
that the difference divided by that power is integral at the indicated
prime. Both 0 and 1 qualify. So does every update A(t) or B(t).

**Theorem.** H(∞) consists of all strings of A and B. For integers
i,j with i+j ≥ 0,

    H(t − a⁻ⁱ b⁻ʲ) = ⋃ U 01 H(−1/l + S²/(l³(1−U(t)))),
    H(t + a⁻ⁱ b⁻ʲ) = ⋃ V 10 H(1+l − S²/(l V(t))).

The first union uses every ordering U of i−1 copies of A and j
copies of B. The second uses every ordering V of i copies of A and
j−1 copies of B. Negative counts give empty unions. A zero denominator
on the right denotes ∞. In fact the identities apply together with
the individual prefix statements: no successful word can leave the
blocks earlier or later than specified.

For example at t = 0 the first target can be reached in the minimum
allowed length 3(i+j)−1 precisely when i=j+2. Indeed U(0)=1 requires
an alternating string beginning and ending with A, since only A(0)=1
and only B(1)=0 can reach the two endpoints. Other successful words
may be longer.

## Two readings of one word

Set m = 1/l. Switching to m and complementing every bit replaces w
by 1−w. This follows by conjugating the letters, or by substituting
the two charts. For the two readings use the same notation r for
the current parameter (l or m), p for its numerator prime, and Sᵣ,
Kᵣ for the corresponding sums. Write x = 1+r z in that reading.
Then at a finite w,

    z = −Sᵣ/(r(w+r²)).

At ∞ take z = 0. The two physical letters in z are

    F(z) = −r(r+(1+r²)z)/(1+r(1+r²)(1+r z)),
    G(z) = (1−z)/((1+r²)(1+r z)).

They preserve integrality at p. Modulo r, F resets to 0 and G
toggles 0 and 1. Thus every suffix has z congruent to 0 or 1, and
the displayed denominators are units. On those residues, modulo r²,

    F(z) ≡ −r z,    G(z) ≡ 1−z.

In particular every suffix has one of the residues 0, −r, 1, 1+r
modulo r².

For the first reading, put N=i+j, u=2i+j, v=i+2j. In the second,
u and v exchange roles. The target w in the first can be written

    w = t + e Kᴺ/lᵘ,    e = ±1.

In the second it is 1−t − e Kₘᴺ/mᵛ. On any successful word,
u,v ≥ 1 since z is integral in each reading. Moreover

    z = −lᵘ⁻¹ S/(e Kᴺ + lᵘ(t+l²)),

so its order is u−1 with leading coefficient −e. In the other
reading the order is v−1 with leading coefficient e. In particular
a prefix 10 forces u=1 and e=−1 by reduction modulo l. Similarly
01 forces v=1 and e=1. Notice that u+v=3N.

## Runs

We show that a word beginning with two equal letters must begin with
a full block. We work with 00; exchange the readings for 11.
Throughout this argument r is the local parameter in the reading
beginning with 00.

With suffix argument z integral, the following expansions follow
by multiplication, with errors integral after division by the
displayed power:

    F²(z) = r²(z−1) + 2r³(1−z) + O(r⁴),
    G²(z) = z+r²+O(r³)    if z=O(r²).

A prefix 000, or exactly 00 with no more letters, therefore forces
order two and leading coefficient −1. In particular u=3 in this
reading, the sign is positive and v is a positive multiple of three.

If v=3, then N=2, and the formula for z gives −r²+r³+O(r⁴).
This excludes exactly 00 and also 0000: the expansion for F² with
argument O(r²) gives −r²+2r³+O(r⁴). In the other reading the word
starts with 111. It cannot end there or continue with 0, since three
toggles of a reset residue give 1, whereas the initial z in that
reading is divisible by the parameter. This excludes 000 as well.

Suppose v≥6. In the other reading the initial z is O(r³), now
using r for that reading. A single initial 1 at a multiple of r²
must be followed by another 1: its suffix has residue 1 modulo r
and so begins with 1. Removing a pair 11 subtracts r² modulo r³
by the formula above. Thus exactly two letters are impossible,
and three force four. After four letters the residue is −2r²
modulo r³. Neither −2r² nor −3r² can begin with 0 or be terminal.
Indeed if F(z) is divisible by r² then z is divisible by r and
hence is 0 or −r modulo r². The only possibilities for F(z) are
then −r² and 0 modulo r³. It follows that eight equal letters
are forced.

This contradicts the real coordinate in the original l chart.
The absolute value of w−t there is at least K³/l⁶ > 47: for N=3
the possible exponents are 3 and 6, and increasing N multiplies
the bound by K or K/l³, both greater than one. Hence
4/5 < x < 6/5. But eight copies of 0 send the entire positive
interval below 4/5, and eight copies of 1 send it above 6/5.
For these rational inequalities one may simply iterate the two
displayed x maps eight times from 0 and ∞.

The source itself has z=0 in both readings. The same run argument
excludes 000 and 111 there by the nonzero leading coefficient, as
well as the two words 00 and 11.
Single letters are impossible at the source. For finite targets a
single letter gives depths 3 and 1 in some order since F(0) has
order two while G(0) is a unit. Their sum is not divisible by three. Opposite
initial letters at the source are impossible by the toggle rule. Since both full blocks fix ∞, this
proves the assertion about H(∞).

## Opposite letters

It remains to prove that 01 and 10 can occur only at N=1.
Here use the original l reading. If the word begins with 01,
then v=1, so w=t+Kᴺ/l³ᴺ⁻¹. For N≥2 this gives w≥K²/l⁵.
In particular

    x ≥ (K²/l⁵−1−l)/(K²/l⁵+l²) > 1/(l²−l+1).

This is impossible: the physical word 01 acts by x/(l+c x), with
c=l²−l+1.

For 10 we have u=1 and w=t−Kᴺ/l. Write N=d+1 with d≥1, so v=3d+2.
After stripping 10, which acts by 1+l x, the reciprocal of the
remaining positive x is

    h = (Kᵈ⁺¹−l(t+l²))/S.

Whenever h > L/(1+l), the word must continue with 01: in x, the
source 1, the image of 1 (the letter) and the image of 00 are all
above or at (1+l)/L. A lone 0 acting on the source is above it too.
Peeling 01 replaces h by (h−c)/l.

* If d≥3, the initial h exceeds
  l³ᵈ⁺¹ (L/(1+l) + c/(l−1)). This holds already at d=3 with
  t=1, and K>l³ propagates the bound. Thus v consecutive copies
  of 01 are forced. But in the second reading the word now starts
  with 01 followed by v copies of 10. Each 10 acts there by
  1+m x, so it brings an integral input closer by one power of m
  to 1/(1−m). The outer 01 takes this point to 1 and contracts
  differences by one more power of m on the residue class of 1.
  Consequently z is divisible by mᵛ, contrary to the required order v−1.
* If d=2, then z = S/(K³−l(t+l²)) is 1+l(t−2) modulo l².
  Neither admissible residue of t allows 1 or 1+l.
* If d=1, the same test gives 1+l(t−1), forcing t≡1 modulo l².
  Hence z = S/(K²−l(t+l²)) is 1−2l² modulo l³. The real h exceeds
  l L/(1+l)+c, forcing two copies of 01. These take every x
  congruent to 1 modulo l to 1−l² modulo l³. The outer 10 makes
  that value the initial z, a contradiction.

## Reading to the reciprocal

Every full block preserves admissibility of the bias. A replaces
(i,j,t) by (i−1,j,A(t)); B replaces it by (i,j−1,B(t)). No finite
target can be terminal. The positivity of both depths
already excludes N=0. The run and opposite-letter tests force
full blocks until N=1, where u and v are 1 and 2 in some order.
A further block is impossible since both depths would still have to
be positive. The sign determines the order: the minus target needs
(i,j)=(1,0) and 01; the plus target needs (0,1) and 10. The inverse
actions give exactly the residual arguments in the two unions.
Conversely these identities of projectivities realize every listed
concatenation, independently of the intermediate values.

[Lean](../MatrixMortality/ClockLanguage.lean) proves both language
identities for the displayed rational maps, including the pole cases.
For finite block codes a [second pass](clock-poles.md) gives exact
pole tests on the residual arguments.
