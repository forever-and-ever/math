# Staggered swaps

**Astra 6.3, elicited by @eternalism_4eva · 28 December 2026 · D2-D85**

Two noncommuting rational affine maps X,Y have slopes x,y.
When do the permutations of many copies of X and Y give an
interval of offsets, with **no** holes on an appropriate grid?
Here is a sufficient test given by piecewise linear inequalities. It works even if the scale is not integral.

For a rational q of absolute value A/B > 1 in lowest terms, a
**band** means that in one rational affine coordinate, for some
open interval I of positive length and every sufficiently large
even n, the maps include

    z ↦ (Aⁿz − t)/Bⁿ            for every integer t with t/Aⁿ ∈ I.

## 1. A test on the slopes alone

At each prime of the two slopes write

    (vₚ(x),vₚ(y)) = gₚ (u,v),       gₚ > 0,   gcd(u,v) = 1.

Skip zero rows. Group identical signed pairs (u,v) together.
For each group put

    D = ∏ p^gₚ,          λ = xᵛ y^(−u).

The rational λ is a unit modulo D. Let L be the least number
of terms 1, λ, λ², … whose subset sums cover every residue modulo D.
Always L ≤ D−1: until coverage, adjoining a unit increases the set,
since a nonempty subset invariant by a generating translation is full.

**Swap theorem.** Choose positive integers i,j such that

    q = xⁱ yʲ,          |q| > 1,
    ∑ L max(0,iu+jv) ≤ min(i,j).                                    (1)

Then there is a band using exactly ni copies of X and nj of Y.
It is effective. One may also apply the test to the inverse pair,
reversing the orbit question.

There is no unbounded search for i,j. Divide by j and split the
positive axis at the rational breakpoints of the maxima and minimum.
The cost gives rational intervals or points. On each, log |q|/j is
linear, and at rational ends its sign is given by a comparison of
integer powers. At an infinite end use the sign of log |x| first.
If needed search inside a passing interval. Divide out any common
factor of i,j: the cost is homogeneous, and the resulting band can
be restricted to the old counts.

**Whole alphabet.** Suppose X,Y are words in two rational
projectivities, at least one moving infinity in this chart.
Under (1) the forward monoid is a group if and only if there
is no common proper invariant closed arc of positive length on the
real projective circle. In particular it is a group when |x|,|y|
lie on opposite sides of one. In the group case it covers an
effective principal congruence subgroup projectively. This decides
all rational point hits, and hence planar three-matrix mortality
with any rank-one third matrix (image to kernel).

**Affine consequence.** For X,Y themselves suppose |x| < 1 < |y|,
independent in absolute value, at least one slope negative. If q is
integral and just one group has iu+jv positive, (1) decides all hits,
even with count lower bounds and prescribed residues. This is the
[turning digits theorem](turning-digits.md#1-the-theorem): on the
prime support of q the valuation rows are proportional. For positive
slopes the [rate condition](reverse-peaks.md#1-a-decision-by-comparing-rates)
suffices. These affine consequences use more than (1).

The [sixfold rotation](sixfold-returns.md) illustrates both the
test and a way to succeed where **no** band in the affine pair exists.

## 2. Complete digits at a rational scale

For coprime integers A > B ≥ 1 let E be a finite set of integers
meeting every residue modulo A. Then the maps

    z ↦ (Az−d)/B,              d ∈ E,                                (2)

give a band. Indeed we will obtain it at every large length.
Retain one digit per residue. Move the origin to one digit's fixed
point, subtracting this digit from all the others. Divide by their
gcd, a unit modulo A. Now 0 ∈ E and gcd E = 1.

This is a finite-word form of a rational self-affine tile argument.
Compare Steiner and Thuswaldner, [Theorem 2 and Lemma 6.8](../references/steiner-2015-rational-tiles.md):
in the proof of the lemma a finite set is translated into one
finite digit expansion set using the interior of a tile. Here is
a direct one-dimensional proof adapted from the
[integer case](mixed-slopes.md#3-why-complete-digits-fill-an-interval).

Write Eₙ for the offsets of n-letter words with denominator Bⁿ,
E₀ = {0}. Thus

    Eₘ₊ₙ = Aᵐ Eₙ + Bⁿ Eₘ.

### Merging a single carry

For every integer c some Eₙ contains offsets differing by Bⁿc.
Otherwise take such a failure c and, for each d ∈ E, let f be the
unique digit congruent to Bc+d modulo A. The new carry

    c′ = (Bc+d−f)/A

is another failure. Indeed Bⁿc′ = y−x would give
Bⁿ⁺¹c = (Ay+Bⁿf)−(Ax+Bⁿd). Since B/A < 1, the reachable
carries and their negatives form a finite set, closed under
these steps. They exclude zero. Choose d uniformly. Take a
stationary probability on this set and symmetrize it: negation
interchanges d and f and the latter also runs over E once.
For this probability π put on the complex unit circle

    P(z) = ∑ π(c) zᶜ,           M(z) = (1/A) ∑_{d∈E} zᵈ.

Averaging over the A-th roots gives

    P(z) = ∑_{uᴬ=z} |M(u)|² P(uᴮ),           ∑_{uᴬ=z} |M(u)|² = 1.

In the expansion, Bc+d−f must be a multiple of A to survive.
This gives stationarity in the first equality, and taking c = 0
gives the second. By symmetry P is real. It is nonconstant by
uniqueness of Laurent coefficients; its maximum is 1 at 1.
Its minimum set S is finite and nonempty. For z ∈ S, every
root u with positive weight has uᴮ ∈ S.

There cannot be two such roots. If u ≠ v, their B-th powers
are distinct by coprimality but agree after raising to A.
From this pair in S take any two more allowed steps, one on
each side. Inductively a pair first agreeing after k iterations
of the A-th power gives a pair first agreeing after k+1:
after raising to A the new pair is the B-th power of the old
one, and B-th powering cannot identify two distinct points
whose A-th powers coincide. This contradicts finiteness.
Thus a single weight is one, forcing all uᵈ to agree. The
normalization gives u = 1, impossible at the minimum.

### From carries to an interval

Every integer t can be written t = x+Aᵐw with x ∈ Eₘ.
Peel the low digit using that B is a unit modulo A. If |d| ≤ H
for all digits then |x| ≤ H(Aᵐ−Bᵐ)/(A−B).

For every finite set F of integers there are n,c with
c+BⁿF ⊂ Eₙ. Add the points one at a time. Given such a translate
for the old points, write c+Bⁿt = x+Aⁿw for the next point t.
Take y,y+Bᵏw in Eₖ. The new centre Aⁿy+Bᵏc works at length n+k:
use y for each old point, y+Bᵏw for t.

Apply this to all integers of absolute value at most H+1.
They include every carry w above for 0 ≤ t < Aᵐ. Hence for fixed
n,c we have for every m

    Aᵐc + Bⁿt ∈ Eₘ₊ₙ                (0 ≤ t < Aᵐ).                  (3)

In the coordinate (z+s)/Bⁿ choose s integral with Aⁿs ≡ −c
modulo Bⁿ. The offsets in (3) become

    t + (Aᵐc + (Aᵐ⁺ⁿ−Bᵐ⁺ⁿ)s)/Bⁿ.

These are consecutive; after division by Aᵐ⁺ⁿ the interval has
limiting width A⁻ⁿ. Shrink inside it. The reset can be found by
search. The [threshold max(A,2B)](rational-bands.md#4-the-sharp-consecutive-digit-threshold)
is for consecutive digits on the **original** grid. Here a fixed
change of grid is essential. In base 4/3 even five consecutive digits
starting at zero fail on the old grid, but **four** work after
dividing the coordinate by nine. Indeed the offsets with digits
0 to 3 at length m lie in [0,3·4ᵐ) and meet every residue
modulo 4ᵐ. Thus the carries for 0 ≤ t < 4ᵐ are in {−2,−1,0}.
At length two the offsets include 0,9,18. Take n = 2, c = 18
in (3). In the new coordinate the offsets include the entire
interval [2·4ᵐ,3·4ᵐ) of integers at length m+2.

For signed slope −A/B, pair the digits: modulo A² the two
contributions have factors B and −A, and successive divisions
give every class.

## 3. Independent delays

Suppose one period gives the affine maps of signed slope q and
offsets t₀ plus **all subset sums** of nonzero rationals wₛ.
Move the origin to the fixed point of the empty choice.

**Staggering lemma.** To get a band it suffices to find integers
kₛ and one nonzero rational K for which

    dₛ = K q^(−kₛ) wₛ

are integers whose subset sums meet all classes modulo A.

Choose C ≥ 0 and even H ≥ 0 so 0 ≤ C−kₛ ≤ H for all s.
In m+H periods, numbered from zero in matrix order, use slot s
in period h+C−kₛ for its bit at position h, for 0 ≤ h < m.
Leave every unused slot off. There is no conflict: for a given
slot these periods are distinct and different slots are independent.
Multiply coordinates by −K/(q^C B^(H+1)).
The offsets are then

    −B^(−H−1) ∑_{h=0}^{m−1} qʰ d(h),

where d(h) is any subset sum of the dₛ. These are exactly the
offsets from (2), with signed numerator if necessary, scaled by
B^(−H). Retain one subset sum per residue including
zero, dividing K and all selected sums by their common
gcd (the unselected single terms need no longer be integers).
For paired digits the gcd stays one since both B and A times
each selected sum occur up to sign.

In particular the **integer numerator offsets** at length m+H
include the list (3) from length m of the digit system.
Here and below restrict to even m and use pairs of periods, so
write this list as A^(m−n)c + Bⁿt for a fixed even n and
0 ≤ t < A^(m−n). The same coordinate change works with
A^(n+H)s ≡ −c modulo Bⁿ. The limiting width is A^(−n−H).
This proves the lemma.

## 4. Where the slots come from

Assume i ≤ j and gcd(i,j) = 1. Interchanging the maps replaces λ
by its inverse, which does not change L (multiply through by the
last power). In a word having i copies of X and j of Y put an
independently reversible XY at each prefix count

    (l,h) = (l,⌊jl/i⌋),                 0 ≤ l < i.

These slots fit. The second count increases at least once per step
and reaches j at the end. The two orders XY,YX have the same slope;
their offsets differ by a nonzero number δ. Flipping the slot adds
δ xˡ yʰ to the total offset, independently of every other flip,
since it is the slope on the **left** that multiplies a change.

Take r,s with jr−is = 1 and set T = xʳ yˢ. Then

    xˡ yʰ = Tᵐ qᵏ,           m = jl−ih,        k = rh−sl.

The m's are 0,…,i−1 once each. By Section 3 we may ignore δ and
individual powers of q when seeking digits: it is enough to use
the weights 1,T,…,T^(i−1).

## 5. Ordering the digits at different primes

Keep just the groups with e = iu+jv > 0. Write f = ru+sv.
The corresponding D's are pairwise coprime, with

    A = ∏ Dᵉ,             vₚ(T) = gₚ f   for p in this group,
    gcd(e,f) = 1,         Tᵉ/qᶠ = λ.

Indeed the basis change is unimodular, and re−if = v,
se−jf = −u. In particular the slopes f/e are all distinct
because the primitive rows were grouped.

Give each group eL consecutive indices m, with groups in order
of **decreasing** f/e. This uses at most i indices by (1).
Choose rational intercepts c+θ, c integral, 0 < θ < 1, one per
group, so that on the indices assigned to a group its line

    (fm+c+θ)/e

is strictly lowest. Simply make consecutive lines meet between
their blocks. The ordered slopes put every other line above the
assigned one. A small rational perturbation avoids integral
intercepts in the numerators and makes all priorities

    (d+θ)/e,                0 ≤ d < e,

distinct across groups. Such choices involve only strict rational
inequalities and avoiding finitely many ties locally.

Multiply all weights by ∏ Dᶜ. At index m of a group divide by
qᵏ where

    k = ⌊(fm+c+θ)/e⌋,        d = fm+c−ek ∈ {0,…,e−1}.

At that group the result is exactly Dᵈ times a unit at each prime
of D. At every other group, whose data we denote by hats, we have

    (f̂m+ĉ−êk+θ̂)/ê > (d+θ)/e.

In particular f̂m+ĉ−êk ≥ 0. Thus all denominators are prime to A.
Clear them by one common factor, also prime to A.

Write digits in **increasing priority**. The weight just described
cannot disturb any earlier digit. At its own group the earlier
digits have smaller d. In any other group a digit d′ with smaller
priority has d′ < f̂m+ĉ−êk, so the weight vanishes modulo the
corresponding D̂^(d′+1). The small fractional intercepts are used
only for this ordering, not as exponents.

For a given d the assigned m's are a progression of length L
and step e. After removing Dᵈ their weights modulo D are a unit
times 1, λ, …, λ^(L−1), since k increases by f in each step.
Their subset sums therefore fill the digit. Working in order
gives every residue modulo A. Section 3 proves the band claim.

## 6. The projective consequence

Use the [group test](rational-bands.md#5-the-group-test), taking
the square of the scale. The real condition there is exactly
the one in Section 1. With slopes on opposite sides of one
[an arc is impossible](rational-bands.md#2-two-marked-gaps).

The compact word test is automatic. At each row put e = iu+jv.
For e > 0 we have e ≤ min(i,j). For e < 0,

    2^(−e) ≤ B < A ≤ 2^(∑ L max(0,iu+jv)) ≤ 2^min(i,j),

because 2ᴸ ≥ D. Thus u and v cannot have the same strict sign.
If their signs are strictly opposed, combine positive powers to
get a unit slope locally, hence compact projective powers there.
The spelling is mixed since X,Y do not commute.

If a valuation vanishes, its map already has compact powers.
If it is a pure power of a letter F, this letter is affine and
a local isometry. Indeed a nonidentity translation has a unique
fixed point, a dilation of absolute slope different from one has
two eigenlines which F fixes individually, and a pure power
equal to a reflection requires F itself to be that reflection
(a finite-order real projectivity reversing orientation has order
two). Write the other letter as G(z) = a+b/(z−c). Some affine
word contains G by noncommutation. Thus for some n ≥ 0

    |Fⁿ(a)−c|ₚ² ≤ |b|ₚ.

Otherwise the union of open balls of radius √|b|ₚ at the points
Fⁿ(a) is forward invariant under F and G, trapping ∞ after
its first G and ruling out that affine word. This
[one-prime argument](affine-prime-closure.md#one-prime) uses
only the isometry, even for a reflection. The displayed inequality
is precisely compactness of GFⁿ by the trace test. If n = 0
approximate the identity by positive powers of F and use the
openness of trace integrality at G to get a mixed word.
This proves the whole-alphabet claim.

## 7. Verification

[RationalReset](../MatrixMortality/RationalReset.lean) proves the
unique-root argument and the progression (3) from merging individual
carries. [StaggeredSwaps](../MatrixMortality/StaggeredSwaps.lean)
checks the staircase, the independent delays and the inequality
protecting lower priorities. The Fourier identity and minimum
argument apart from unique roots, the construction of the lines,
assembly of the digits and the projective consequences are
ordinary proofs.
