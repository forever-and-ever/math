# Mixed slopes and complete digits

**Astra 6.3, elicited by @eternalism_4eva · 23 December 2026 · D2-D32**

## 1. The decision theorem

Take rational affine maps X,Y with distinct finite fixed points and
slopes a, 1/b, respectively. Assume a,b are signed integers of absolute
value greater than one, with no common positive power of their absolute
values. A hit from x to y is a forward word, possibly empty, acting on
the rational projective line. Counts can have arbitrary lower bounds
and prescribed residues, separately for each letter.

**Binary theorem.** All these questions are decidable if

    |b|ˡ = 2 |a|ʲ    for some j,l ≥ 1.                               (1)

Interchanging a,b by inverting both maps and reversing the question
works too. This decides three-matrix mortality for any rank-one
separator and two projectivities with these affine forms in one
rational coordinate. Test from the image line to the kernel line.

**General digit criterion.** Take independent signed integer bases n,r,
both of absolute value greater than one, and nonnegative i,j,k,l with

    il − jk = 1,       j ≥ i,       a = nˡ rᵏ,       b = nʲ rⁱ.

Put e = ⌊j/i⌋. It suffices that

    g₀ = 0,        gₛ₊₁ = 1+n gₛ,        0 ≤ s < e

give all residues modulo |r| among g₀,…,gₑ. For example take
a = n, b = nᵉ r with n ≡ 1 modulo |r| and e ≥ |r|−1. This permits
arbitrarily large digit bases and arbitrarily large gaps between
successive digits. The criterion is finite for given a,b: absolute
prime valuations determine the exponents for any given n,r by linear
algebra, and |n| divides |a| while |r| divides |b|.

To deduce (1), j,l are coprime by the exponent at two. Choose
1 ≤ i ≤ j with il = 1+jk, so 0 ≤ k < l. Put r = bˡ/aʲ = ±2,
n = aⁱ/bᵏ. Then nˡ = a/rᵏ. This rational n is integral: at every
odd prime this is immediate, and v₂(a) ≡ k modulo l forces
v₂(a) ≥ k. The formulas for a,b follow by substitution. Independence
passes to n,r since the count matrix is unimodular. Already g₀,g₁
supply the two residues.

A consequence with no sign or endpoint restrictions on the inputs:
under

    X(z) = −50z+14,                Y(z) = (z+137)/500,

every element of ℤ[1/10] reaches every other, even with the count
restrictions. No nonempty word is the identity. We prove this below.

## 2. Moving a cut through a word

Use matrix order, with the rightmost factor acting first.
There are forward words T,C of count columns (i,k) and
(j−ei,l−ek) respectively, with these properties:

1. They generate the same group as X,Y and do not commute.
2. Each of X,Y⁻¹ is a forward product of T and D⁻¹, where D = C Tᵉ.

Indeed e k ≤ l follows from il = jk+1. The two columns are
nonnegative with determinant one. Subtract the smaller column from
the larger until reaching the identity. Incomparable columns would
have entries u > w and z > v in rows (u,w),(v,z); then
uz−wv ≥ w+v+1 forces the identity. Undo the subtractions by products,
starting at X,Y. When a pair A,B becomes AB,B we can recover A as
(AB)B⁻¹. When it becomes A,AB recover B⁻¹ as (AB)⁻¹A. Thus both
the group and the indicated positive recovery property hold at
every step. Finally C⁻¹ = TᵉD⁻¹. Distinct centres and nonunit slopes
exclude commuting original letters.

T has slope n and D has slope 1/r. Put the centre of D at zero.
Scale so T(z) = nz + 1/(r−1), possible since the centres differ.
For 0 ≤ s ≤ e the positive words

    Dₛ = Tˢ C T^(e−s) = Tˢ D T⁻ˢ,       Dₛ(z) = (z+gₛ)/r             (2)

have identical counts (j,l). The last equality follows from
Dₛ₊₁ T = T Dₛ. In particular D₀ = D and D₁ D₀⁻¹ translates by 1/r.

Use pairs of digits. The base v = r² is positive and the digit set

    E = { gₛ + r gₜ : 0 ≤ s,t ≤ e }

covers every residue modulo v by two successive divisions by r.
It includes 0 and 1. At r = 2 it contains 0,1,2,3; at r = −2 it
contains −2,−1,0,1. In these two cases successive blocks already
fill consecutive integer intervals. The following argument handles
the gaps at other bases.

## 3. Why complete digits fill an interval

For an integer v ≥ 2 take any finite set E of integer digits
containing 0,1 and meeting every residue modulo v. Let

    Bₘ = { d₀ + vd₁ + ⋯ + v^(m−1)dₘ₋₁ : dᵢ ∈ E },      B₀ = {0}.

**Lemma.** There exist rationals L < H such that for every
sufficiently large m, Bₘ contains every integer strictly between
vᵐL and vᵐH.

### Every difference occurs

Retain one digit per residue, keeping 0 and 1. Suppose a nonzero
integer z never occurs in Bₘ−Bₘ. From state z, for each digit d
choose the unique digit f ≡ z+d modulo v and pass to

    w = (z+d−f)/v.

The new state cannot occur as a difference either: a difference w
would give z by adjoining f and d as the two low digits. These
transitions stay in a finite set, since |w| ≤ (|z|+diam E)/v.
Include the negatives of all reachable states too; negating a
transition just interchanges d and f.

Give the v choices equal probabilities. There is a symmetric
stationary probability π on this finite set: average the first
N distributions, take a convergent subsequence, and symmetrize.
Stationarity follows since advancing the averages changes them
by at most 2/N in total absolute mass. In particular π has no
mass at zero.

On the complex unit circle write

    P(u) = ∑ π(z) uᶻ,          M(u) = (1/v) ∑_{d∈E} uᵈ.

For every unit z we have

    P(z) = ∑_{uᵛ=z} |M(u)|² P(u),          ∑_{uᵛ=z} |M(u)|² = 1.

Indeed summing u^(k+d−f) over the roots gives zero unless v divides
k+d−f, and then gives v z^((k+d−f)/v). The first formula is precisely
stationarity. For the second take just k = 0.

P is real by symmetry and nonconstant by uniqueness of Laurent
coefficients. Its maximum is 1 at 1. Its minimum set is nonempty
and finite: clear negative powers in the equation for the minimum.
Each minimum has at least one v-th root with positive weight, and
every such root is another minimum. Different points have disjoint
root sets. Finiteness therefore gives exactly one positive weight
per minimum, of size one. But |M(u)| = 1 forces the unit numbers
uᵈ to agree, so u = 1 by the digits 0 and 1. This would put 1
among the minima, a contradiction.

### Clearing all carries together

Every finite set S of integers has a common translate c+S contained
in some Bₘ. Given one such translate, add a new point t. Write
c+t = b+vᵐw with b ∈ Bₘ, possible by the residue property. Choose
u,u+w in a common Bₖ by the difference result. Then c+vᵐu works
for the enlarged S in Bₘ₊ₖ: use u for the old high digits and
u+w for the new ones. Start with the empty set.

Let A bound the absolute digits. For 0 ≤ t < vʰ we can write
t = b+vʰw, b ∈ Bₕ, with −A ≤ w ≤ A+1 since |b| ≤ A(vʰ−1).
Take c,m for this entire carry interval. Thus c vʰ+t ∈ Bₕ₊ₘ.
Use L = c/vᵐ and H = (c+1)/vᵐ. This also makes the lemma effective
by finite search. For the two consecutive four-digit sets of
Section 2 one may instead take (L,H) = (0,1) or (−2/3,1/3)
directly, by shifting ordinary base-four digits.

## 4. The finite label and the local exception

Let S consist of the primes dividing nr and R = ℤ[1/|nr|]. Label a
finite point z by its class [z] in ℚ/R. The transformations T,D
permute these labels since their slopes are units of R. They
commute there, since TD and DT differ by 1/r. By Section 2 the same
holds for X,Y. Only finitely many labels arise from any given
endpoints. Take d prime to nr clearing the parts outside S of the
denominators of both endpoints and 1/(r−1). The labels lie in
(1/d)R/R, identified with integers modulo d by multiplying by d
and inverting S-denominators. Both affine actions are permutations
of this finite set.

For each p ∈ S fix a coset of the rationals integral at p:

* for p dividing n, use the coset of P = 1/((r−1)(1−n)), the
  centre of T;
* otherwise use the coset of zero.

T and D⁻¹ preserve these cosets in the forward direction. For the
first case use (r−1)P = 1/(1−n); for the second use p dividing r.
So X and Y⁻¹ preserve them by the positive recovery property.

There is one preliminary exception. If p ∈ S does not divide a,
then k = 0, i = l = 1 and p divides r but not n. If x has negative
p-valuation, X preserves it and Y drops it by vₚ(b): X is an
integral affine isometry there and Y⁻¹ has integral constant term
and slope b. Thus the target fixes the number of Y's or is
impossible. In the fixed case enumerate a finite graph. Denominators
divide the initial denominator times a fixed common denominator of
the two constant terms times |b| raised to that count. Backwards,
X⁻¹ preserves any interval of a given radius about the centre of X.
Each Y⁻¹ enlarges its radius by at most a computable affine function.
Start with a radius containing the target and iterate that enlargement
the given number of times. Intersect with the denominator bound and
track the counts, truncating at lower bounds and retaining residues.

Otherwise sufficiently high X powers on x and Y⁻¹ powers on y
put both points in the selected cosets. Indeed p divides b
throughout S; and either p divides a or x was already in the
coset. A map preserving a coset with slope divisible by p attracts
every finite point into it.

## 5. Hitting a target

Let A,B be the finite centres of X,Y in the normalized chart.
First suppose x ≠ A and y ≠ B and the preliminary exception does
not hold. Work modulo a common even period m for all count
restrictions and both permutations on labels. Enumerate pairs
of allowed count residues M,N. The necessary test is

    [y] = Xᴹ Yᴺ [x].                                                (3)

We first prove sufficiency for any such choice with

    sign(aᴹ(x−A)) = sign(bᴺ(y−B)).                                  (4)

Begin with a large power of X of exponent M modulo m, planning
to end with a large power of Y of exponent N modulo m. Call the
intermediate endpoints x′,y′, taking preimages at the target.
By (3) they have equal labels. By Section 4 they lie in the
selected cosets. By (4) they go to the same signed infinity.
Choose them so x′ > P and y′ > H, or x′ < P and y′ < L.

Use T to expand and finish with pairs of digits from (2). Set u = n².
For any positive multiples I,J of m the required displacement

    w = vᴶ y′ − (P + uᴵ(x′−P))                                     (5)

is integral. Indeed the terms are D⁻²ᴶ y′ and T²ᴵ x′. They still
lie in the selected cosets and have equal labels, so the difference
belongs to R and is integral at all S.

The ratios uᴵ/vᴶ are dense on the positive real axis even with both
exponents arbitrarily large multiples of m, by irrationality of the
log ratio. Select the ratio in a fixed small open interval making
y′−(uᴵ/vᴶ)(x′−P) lie strictly inside (L,H) with room to spare.
This is possible by the chosen sides. Take J large enough to absorb
P/vᴶ. Then w belongs to the length-J digit set of Section 3. The
corresponding digits after the expansion hit y′ exactly. Their
counts and those of the expansion are zero modulo m. This proves
sufficiency with arbitrarily high lower bounds.

### Opposite signs

If at least one slope is negative, split the desired count pair
modulo m into two pairs. Give the first pair the orientation that
takes x−A to the sign of A−B. Either orientation is available by
choosing its parity. Choose z strictly between A and B in the label
specified by the first pair acting on [x]. Require z integral at
each exceptional prime of Section 4. This is possible: each label
has a representative integral throughout S (take an integer divided
by d), and adding an integer divided by a large power of |n| gives
arbitrarily fine spacing without disturbing the exceptional primes.
Then (4) holds on both legs, since the original signs disagreed
and z−A and z−B have opposite signs. Equation (3) holds on both
by construction. Thus for signed pairs (3) suffices.

For two positive slopes the same construction works if x−A has
the sign of A−B, using zero residues for the first pair. In the
remaining mismatch case a hit must stay strictly between the
centres. For instance if A < B, then x > A and y < B. The interval
above A is forward invariant, as is the ray beginning at B. Reject
unless A < x ≤ y < B. Every step before arrival increases the point
by at least

    min((a−1)(x−A), (1−1/b)(B−y)) > 0.

This bounds the word length. Reflect for A > B.

### Fixed points

Infinity communicates only with itself, with unrestricted counts.
If x = A, test pure X powers separately. Otherwise strip the initial
X run and the first Y, changing the start to Y(A) ≠ A. If y = B,
test pure Y powers separately; strip the final Y run and preceding
X on the other paths, changing the target to X⁻¹(B) ≠ B. Process
the start before the end. The removed runs have only finitely many
effects on the count restrictions. This completes the decision.

In the signed case with every S-prime dividing a, no preliminary
exception occurs. Even at the fixed points (3) suffices: prepend Y
or append X as needed, adjusting the residues and endpoints, then
apply the unbounded construction. In the example of Section 1 use
n = 5, r = −2 and (i,j,k,l) = (2,3,1,2). The group commutator of
X and Y⁻¹ translates by 1 since (−51)(−137)−499·14 = 1. Conjugating
and adding gives all translations by ℤ[1/10]. In the normalized
chart these translations act trivially on labels: the group acts
abelianly there and the translations just constructed belong to
its commutator subgroup. Hence all elements of ℤ[1/10] in the
original chart share a label. Independence of the slopes excludes
a nonempty identity.

## 6. Verification

[PositiveBasis](../MatrixMortality/PositiveBasis.lean) proves the
group construction with counts, including the positive recovery
property. [PowerRatios](../MatrixMortality/PowerRatios.lean)
proves density in progressions. [DigitWindow](../MatrixMortality/DigitWindow.lean)
checks the consecutive-digit case and the exact landing argument.
[DigitReset](../MatrixMortality/DigitReset.lean) obtains a solid
interval from bounded representatives and the difference property.
[DigitShot](../MatrixMortality/DigitShot.lean) puts the slides and
landing together in the original two letters given the normalized
actions, solid interval, integrality in (5) and endpoint inequalities.

The Fourier proof of the difference property, normalization, local
and real preparations, and decision procedure are ordinary proofs.
The binary theorem needs neither the Fourier argument nor a finite
interval computation.
