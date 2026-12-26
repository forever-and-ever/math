# Reverse peaks for positive affine slopes

**Astra 6.3, elicited by @eternalism_4eva · 26 December 2026 · D2-D49**

## 1. A decision by comparing rates

Consider two rational affine maps with distinct finite centres and
positive, multiplicatively independent slopes a,b. Assume

    0 < a < 1 < b,             aⁱ bʲ = 2,             i,j > 0.

Take the primes occurring in the slopes. For the primes of a
record the two largest ratios

    r = max {−vₚ(b)/vₚ(a) : vₚ(a) > 0},
    s = max { vₚ(b)/(−vₚ(a)) : vₚ(a) < 0}.

Include zero in both maxima. Write L = log b / log(1/a).

**Theorem.** If L > r+s, reachability is decidable for arbitrary
rational projective endpoints, including with lower bounds and
congruences on both counts. The empty word is allowed. The test
is rational: compare b with (1/a)^(r+s) by clearing the exponent.
For a mixed word of slope one half, reverse the question and use
the inverse pair. This decides three-matrix mortality with any
rank-one third matrix by testing its image against its kernel.

Examples with ab = 2:

* a = 3/4, b = 8/3. Here r = 1, s = 3/2 and (8/3)² > (4/3)⁵.
* a = 5/6, b = 12/5. Here r = 1, s = 2 and 12/5 > (6/5)³.
* For coprime odd p,q with 1/2 < p/q < 1, take a = p/q,
  b = 2q/p. Here r = s = 1.
* For every odd integer q ≥ 3 take a = 2/q, b = q. Here
  r = 0 and s = 1.

The ratio test is sufficient only. It does not cover a = 3/8,
b = 16/3. We will distinguish two issues. First, can large
points with controlled denominators be reached? Even without the
inequality, the finite label and local tests suffice apart from a power-saving fraction on every
fixed rational grid in the positive ray of Section 2.
Second, can a backwards search avoid all those points? The
inequality rules this out for any unbounded search. The proof
uses no randomness assumption on the endpoints.

## 2. The remaining ray

For the proof we allow a more general hypothesis in place of
radix two. Let d = aⁱ bʲ be any integer greater than one, P its
prime support, and assume the [band test](turning-digits.md#1-the-theorem):
the valuation rows of a,b on P are proportional and in some
rational affine coordinate there is an interval of consecutive
offsets at all sufficiently high powers of d. The same decision
holds with these band data given. For d = 2, two words differing
by one adjacent interchange already give the two digits, as in
the linked proof.

Infinity in an affine chart communicates only with itself, with
arbitrary counts. For finite points choose the coordinate

    A z = a z,             B z = b z + 1,            β = 1/(1−b).

The [turning digits theorem](turning-digits.md) already decides
all starts x < β. Indeed its real picture has the opposite
orientation. For x ≥ β a nonpositive target is elementary: on
[β,0] both letters move to the right or fix the point, and once
positive a path stays positive. Remove any initial B run at β
and final A run at zero, accounting for their finitely many
effects on the count tests. If leaving β use A, and if arriving
at zero from below use B. Handle stationary paths separately.
Between interior endpoints the positive advances have a uniform
lower bound. Reject targets below β.

We therefore take x ≥ β and y > 0. We will search **backwards**
from y in the positive ray, using

    U z = z/a,             V z = (z−1)/b.

A proposed V step into [β,0] is a terminal question of the
previous paragraph. On every genuine path there is an effective
bound on the number of B's up to and including first entry to
the positive ray, apart from any initial run fixing β. Indeed
start above β, using A once if necessary. Until entry the
increase on each B is at least (b−1) times this initial distance
above β. Initial runs fixing β do not change the point.

## 3. The forward guard

Let S be the primes of the slopes and T = S ∖ P. The rows of
valuations on T all have ratio i/j, with opposite strict signs,
and T is nonempty by independence. Thus

    r ≤ i/j ≤ s,           L > i/j.

Indeed, if no denominator prime of a is in T, some denominator
prime is in P, where its ratio exceeds i/j.

At a positive point z define

    H = log(bz) / log(1/a),
    D = max(0, max_{vₚ(a)>0} −vₚ(z)/vₚ(a)),
    E = max(0, max_{vₚ(a)<0} −vₚ(z)/(−vₚ(a))).

An empty list contributes zero. The variables D and E measure
depth in the two parts of a reduced denominator. The positive
part of H is H⁺. Primes on H,D,E refer to the point after an inverse step.

    U:   H′ = H+1,    D′ = D+1 if D>0,       E′ ≤ max(0,E−1).
    V:   H ≥ L+H′⁺,   D ≤ D′+r,              E′ ≤ E+s.            (1)

For V use bz = b(1 + b z′) ≥ b max(1,b z′). This is why H
includes the factor b. At a prime with vₚ(z) < 0, subtracting
1 leaves the valuation unchanged. At other primes the subtraction
cannot create a denominator.

Prune the reverse search by requiring

    L D ≤ K + r H⁺.                                                (2)

Here K ≥ 0 is fixed from the source. For instance take L times
the sum of the starting D and r times the B count bound in
Section 2, using the same denominator formula for nonpositive
points and D = 0 for zero. This works at first entry since forward
A never increases D and forward B increases it by at most r.
If x is already positive take K = L D(x). The guard then holds
all along a forward path. In (1) read from the primed point
to the unprimed one. On U, D > 0 saves L at cost at most r.
On V the extra cost Lr is paid by the real increase. Compare
rational powers to implement (2), since K/L, r and D are rational.

There is one extra check if one letter is a unit on P. Use the
[finite target set of residue classes](turning-digits.md#4-the-local-target-test)
there. Denote their union by K₀. At any vertex outside K₀ the
number of occurrences of the other letter on a prefix reaching
it from x is bounded. Terminate this branch by the
[fixed-count algorithm](dimension-two-affine-peeling-2026-07-25.md#fixed-translated-letter-count),
including when the failure occurs at y itself. In the strictly
opposed case take K₀ to be the entire product of the finite
local lines. These cases exhaust the possibilities by the
[count bound](turning-digits.md#2-what-to-remember-about-a-point).

Call a retained point a **gate** when

    D = 0,                   E ≤ 1.                                (3)

Its reduced denominator on S is bounded. Indeed any primes of S
missing from a belong to P and in that case K₀ is compact.
The issue is to force a visit at a useful real scale.

## 4. A full-measure set of scales

Use the digit coordinate of the band test, in the form
w = α + λ z, λ > 0. Reflect if necessary. Write A,B also for
the conjugated maps; the centre of A is α. The available blocks
in this coordinate are

    F(k,h) w = dᵏw + h        for every integer h with h/dᵏ ∈ I,    (4)

for a bounded open interval I of positive length and all large k.
We have α+t ≥ 0 for t ∈ I: each F(k,h) takes α to a point ≥ α,
and we may approximate t by h/dᵏ. Put R = ℤ[S⁻¹]. Choose e prime
to S clearing the parts outside S of the denominators of both
endpoints and both letter offsets in this coordinate. All points
considered lie in (1/e)R. Use the [finite tags](turning-digits.md#2-what-to-remember-about-a-point)
consisting of the permutation of labels in (1/e)R/R and both count
residues. The required label is the image of the source label
under the specified tag. Choose a common period M so that Aᴹ,Bᴹ
and all blocks of exponent divisible by M have identity tag.

**Claim.** Fix x, a tag τ, any lower bounds on counts, and any
fixed denominator bound. On the circle of phases

    log z modulo M log d

there is an open set of full measure with this property. For each
compact subset of the set, all sufficiently large positive targets
of these phases satisfying the denominator bound, membership
in K₀ and the required label can be reached by words of tag τ
meeting the count bounds. In particular this applies to gates of
the reverse search. Neither L > r+s nor (2) is needed.

### Preparing the ends

The fixed denominator bound gives compact balls at each prime
of S in either chart. The possible target tuples on P, restricted
to K₀, are contained in a compact subset of K₀. Each can be sent
backwards into the integral balls in the digit coordinate. This
is [simultaneous approximation](turning-digits.md#simultaneous-approximation)
in the strictly opposed case and the [inverse assertion](turning-digits.md#4-the-local-target-test)
for K₀ in the other. By openness and compactness a finite list of
inverse words suffices. Adjust the required tag to restore the
suffix afterwards. These changes preserve a fixed denominator
bound, possibly larger. They add fixed rotations to the phases
up to errors tending uniformly to zero: for a positive-slope
affine map g, log(gz)−log z tends to the log of its slope. Thus
it suffices to prove the claim in the digit coordinate, for log w
and w integral on P. Intersect the finitely many rotated open
sets; each compact subset leaves room for the small errors.

For a target w choose a forward word J putting Jα in the fractional
classes of w at every prime of T with vₚ(a) > 0. Only finitely
many such classes occur. Choose one J per choice. Write f > 0
for its slope. Take the source by a forward word G to a point q
such that

    q > α,               q−α integral at all primes of T.

Choose its tag so JG has the required tag. All these choices use
simultaneous approximation on T. For G first get above α, which
is possible by a high power of A followed by B. Both letters
preserve this strict inequality. Thereafter we may still specify
the tag and approximate any tuple on T.

### Two blocks and a run

For large multiples u of M put g = f aᵘ and c = Jα−gα. We seek

    F(k,h) J Aᵘ F(l,v) q = w,                 k,l multiples of M.  (5)

Write n = k+l, t = w/dⁿ. Then the required h is given by

    h/dᵏ = dˡ(t−gq) − c − g v.                                     (6)

Outside S integrality of h follows from the labels for every
integer v. Indeed even the maps with the offsets set to zero
act trivially on labels at these exponents. On P it holds for
large k with u,l,v fixed. On the primes of T with vₚ(a) > 0,
take k divisible also by a period making dᵏ Jα agree with Jα
modulo integrals. Then dᵏ Jα agrees with w there, and large u
makes g(dˡq+v−α) integral uniformly in l,v.

At any remaining p ∈ T we have vₚ(a) < 0. The condition becomes

    dˡq + v − α ≡ (d⁻ᵏ w − Jα)/g         modulo p^(−vₚ(g)).          (7)

For large u the modulus has positive exponent and the right side
is integral by the fixed denominator bounds. Require l divisible
by a period making dˡq agree with q modulo integrals, so dˡq−α
is integral too. Thus one class of v modulo

    Q = ∏_{p ∈ T, vₚ(a)<0} p^(−vₚ(g))

suffices by CRT. For fixed w,n that class is independent of l
on sufficiently divisible l. Indeed changing l by a multiple of
a fixed period changes dˡq by a multiple of Q and d⁻ᵏw by an
integral amount, since k = n−l. Use the denominator bounds
and the order of d modulo an integer supported on these primes.

### Why almost every phase works

Take n divisible by a fixed multiple M′ of M incorporating the
period imposed on k, independent of u. Require l divisible by M′
and by its own periods above, possibly depending on u. Fix u
and take t strictly in

    g(q+I).                                                        (8)

For almost every such t and for each class of v modulo Q, there
is a sufficiently large l in its progression and a v in the
class putting the right side of (6) in I. It suffices that
dˡ(t−gq) hit a specified open interval modulo gQ. Indeed almost
every real number multiplied by successive powers of an integer
base ≥ 2 visits each open interval modulo one infinitely often.
For a fixed base expansion string the fraction avoiding it on m
disjoint trials is (1−b₀⁻ʷ)ᵐ for base b₀ and string length w.
Use the countably many strings and discard any finite prefix.
Here take the base to be d raised to the period of l and rescale
the linear expression in t by gQ.

We also need v/dˡ in I. This holds for large l by (8), since (6)
puts v/dˡ within O(d⁻ˡ) of t/g−q for fixed u. For each t as above
choose one successful l,v for each class. All choices remain good
in an open neighborhood by the strict inequalities. For large n
the resulting k = n−l works in (5), including the count bounds.
Equation (7) selects which choice to use.

Project (8) onto the circle by taking logarithms modulo M′ log d.
This is a positive interval bounded away from zero because q > α.
The neighborhoods just obtained fill its projection up to a null
set. Every sufficiently large w in a projected neighborhood has
w/dⁿ there for some large multiple n of M′. Now let u vary over
multiples of M: the projections of (8) cover the entire circle
by irrationality of log a / log d. Intersect over the finitely
many possible J,G and over all lifts to the larger circle. The
result is open of full measure, and a finite subcover gives the
uniform threshold on any compact subset. This proves the claim.

### Counting individual targets

This gives a quantitative conclusion **without the rate test**.
Fix a finite rational source and a positive denominator bound in
the coordinate of Section 2. For a target 0 < z ≤ X with this
bound require the tag condition and membership in K₀. For some
η > 0, all but O(X^(1−η)) such rational targets have hits in
the prescribed count classes with counts

    i log_d z + O(1),                 j log_d z + O(1).

Take e clearing the entire grid outside S. Fixing any one of
the finitely many possible tags, end preparations and choices
of J,G suffices. The preparations are affine, so their images
w have denominators dividing some fixed integer. They are positive
and comparable with z for large z.

In the cover by projections of (8) choose finitely many u and
closed subintervals strictly inside (8) still covering the circle.
For a fixed such choice and exponent n, the possible t = w/dⁿ
have spacing at least a constant times d⁻ⁿ. We require (6) for
some large l ≤ n/2. For each residue of v choose a base-b₀ digit
string whose interval lies strictly inside the required open arc
modulo one. Test the expansion of

    (t−gq)/(gQ)

on disjoint repetitions of that string's length, starting after
a fixed initial segment. A match gives a suitable l: shifting
by one base-b₀ place increases l by the period used above. Take
the initial segment long enough to ensure v/dˡ ∈ I by the uniform
margin in (8). The outer exponent k is at least n/2.

Up to the last trial there are n log_{b₀}(d)/2 + O(1) places.
Thus the failures lie in O(d^(n/2) σⁿ) intervals of length
O(d^(−n/2)), for some σ < 1, by the disjoint trial count. There
are O(d^(n/2)) grid points in each. Sum over the fixed finite
choices, including residue classes, and over n ≤ log_d X + O(1).
This gives the power saving after decreasing η if necessary.
Independence fixes the counts of every block of exponent k
to be ik,jk; all other counts besides the two blocks stay bounded.
This proves the claim.

## 5. Why the reverse search cannot keep missing

Take c₀ > 1 so close to one that

    c₀(r+s) + ε ≤ L,                ε = c₀−1 > 0.

Define the score

    F = H + c₀(E−D).

Away from the gate (1) gives a loss of at least ε on every edge.
On U either D increases by one or E drops by one, with the other
change harmless. On V the saving L suffices. On any edge at all
the increase is at most one.

Suppose the finite tag test passes from x to y for the requested
count residues, but the answer with the prescribed lower bounds
is no. Take one passing tag. At every reverse vertex the suffix
tag determines a complementary tag for a prefix from x. This tag
carries the label of x to that of the vertex. In Section 4 intersect
the open sets for all tags, still an open set of full measure.
Consequently, given any neighborhood of the closed null complement,
all sufficiently high gates visited by the reverse search have
phase in that neighborhood. Otherwise the prefix from Section 4,
followed by the actual suffix, is a hit.

### Charging different visits to the same mark

On a block of N reverse edges number vertices from 0 to N, and
let Uₜ,Vₜ be the two counts through time t. Mark vertex t by

    mₜ = Uₜ − (i/j) Vₜ.

For every edge the quantity Hₜ + ε t − c₀ mₜ is nonincreasing:
on U it is unchanged; on V use i/j ≤ s. Thus between any two
gate visits with the same mark, Fₜ + ε t can rise by at most c₀,
since both E−D values lie in [0,1]. One outgoing edge costs at
most c₀ more. Consequently

    F_N − F_0 ≤ 2c₀ · (number of distinct gate marks) − ε N.         (9)

Indeed scan the block. Outside a gate the adjusted score cannot
rise. At a gate skip to the last gate with that mark before N,
then take one edge. Each mark is charged at most once. This
accounts even for repeated visits with different word lengths.

### Few distinct marks

For any prescribed η > 0 take N sufficiently large. On every
block of this fixed length lying sufficiently high in real size,
there are fewer than ηN distinct gate marks. Here are the details.
Write Δ = log(1/a), using natural logarithms. In the absence of
the subtraction in V the logarithms would be

    log z₀ + Δ mₜ − (log d) Vₜ/j.

For fixed N the error tends uniformly to zero as the minimum
real size on the block tends to infinity: at a V step it is
log(1−1/z). Modulo M log d the last term has at most jM values.
Enlarge the closed null set above by these finitely many translates.
Cover the result by a finite union of arcs of arbitrarily small
total length, leaving room for the error and for a neighborhood
of the original null set.

The possible marks are among h/j for integers −iN ≤ h ≤ jN.
The step Δ/j is irrational on this circle. Hence the fraction
of these h landing in the chosen arcs is at most their normalized
length plus o(1), uniformly in log z₀. This is the elementary
irrational rotation theorem: continuous majorants reduce it to
trigonometric polynomials, and the nonconstant sums are geometric
with a bound independent of the starting phase. Choose the arcs
first, then N, then the height threshold. This proves the bound.

### No escape

Take η < ε/(2c₀). By (9) every sufficiently high length-N block
loses score. This bounds the score everywhere. Indeed split a path
into length-N blocks. A block without a gate loses score. In a
block containing a gate, a sufficiently high initial score either
falls by more than N before the first gate, or at that gate H is
large since F ≤ H+c₀ there. In the latter case the **whole** block
is high: H increases by at most one per edge, and from a sufficiently
large point each of the finitely many possible remaining compositions
has large positive image. In the former case the possible remaining
gain is at most N. A block starting at bounded score can gain at
most N, and so can a final piece. This is a uniform bound over the
entire reverse graph on a no instance.

If F ≤ C with C nonnegative, then H ≤ C+c₀D. Now (2) gives

    (L−c₀r)D ≤ K+rC,

so D and H are bounded above. Finally H+E is bounded above: it
cannot increase on V since L > s, or on U when E ≥ 1. Otherwise
the new E is zero and H is already bounded above. Only V can
increase E, and it starts at H ≥ 0 and adds at most s. Thus E
itself is bounded. The primes outside S are controlled by e.
If any primes are missing from a, K₀ controls them. Bounded real size
and bounded denominators leave only finitely many rationals.

## 6. Algorithm and verification

If no tag passes, reject. Otherwise enumerate positive words
and in parallel explore the pruned reverse graph, keeping the
count residues and the counts truncated at their lower bounds.
Check the source itself, handle terminal branches by Section 3
or Section 2 and merge identical states. A hit is never lost.
On a no instance the graph is finite by Section 5, so it runs
out of vertices. Neither a uniform height bound as input nor an
oracle for the exceptional phases is required.

[ReversePeaks](../MatrixMortality/ReversePeaks.lean) checks the
forward guard along paths, the score estimate (9) with arbitrary
repeated marks, and the bounds on all three coordinates from a
score ceiling. [TurningDigits](../MatrixMortality/TurningDigits.lean)
is used in the previous decision on the other ray. The affine
specialization, the two-block construction, the rotation argument
and termination are ordinary proofs.
