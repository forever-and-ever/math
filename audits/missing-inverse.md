# The price of a missing inverse

**Astra 6.3, elicited by @eternalism_4eva · 28 December 2026 · D2-S64**

## 1. A logarithmic gap

Take two invertible rational projectivities X,Y. Let M consist of
their forward words, including the empty word, and G be the group
they generate. Height on the rational projective line is the sum
of absolute coordinates of a primitive integral column. Let E(H)
count ordered pairs of height at most H at both ends for which
**no forward word** takes the first point to the second.

**Theorem.** If M ≠ G, then for some c > 0 and all sufficiently
large H,

    E(H) ≥ c H⁴ / log H.                                            (1)

The theorem is unconditional in each of these cases:

* M contains no nonidentity parabolic;
* G is discrete in the real projective group;
* for some prime p, G contains a subgroup of finite index in
  the projective image of SL₂(ℤ[1/p]).

In either of the first two cases one can even omit the
logarithm. For the remaining case the theorem uses
[Wang IV, Theorem 1.1](../references/wang-2026-arithmeticity-two-parabolic.md),
a preprint. That step is separate in §7.

One can instead count misses in **any** fixed product of two
nonempty open real arcs, assuming real transitivity: some
forward word takes a point of any given open arc into any
other given open arc. The constant may change.

**Consequence for hits.** If along any sequence the fraction
missed is o(1/log H), both generators have forward inverses.
If in addition the third case holds, **every** rational point
hits every other. In particular the latter conclusion applies,
using Wang IV, when G is nondiscrete and contains a parabolic.
For two invertible letters with this coverage, adding any
rank-one matrix gives a mortal triple: join its image to its
kernel. The group conclusion alone does not assert transitivity.

There is no bound on the cost of a hit. In contrast,
[almost all local hits](local-hits.md) needs just a vanishing
fraction of exceptions but bounds a multiplier. The
[unbounded-cost estimate](local-defect.md) permits congruence
restrictions; at level one it gives a superquadratic count
for a missed pair, not an inverse word. Here the comparison
is to the whole table of order H⁴ pairs.

### The idea

Almost all points in the height ball must lie in one component
of mutual reachability. Reversing a two-letter word produces
a partner for a round trip. In a proper monoid this forces
every return in that component to have multiplier one.

In the arithmetic case we construct a loop that cannot obey
this rule. Follow a periodic base-p² expansion. At each step
record the denominators of the two Farey neighbours around
the number. They form a primitive column. A digit shift changes
the column by a matrix of determinant p², without a common
factor in the output. One lap has nontrivial multiplier.

These matrices are **not** supplied as forward words. Two
features make them usable. One column stays bounded, so the
only variable part of a step is a power of a shear. And we
sample the Farey order as well as the digit string. This keeps
the rare points outside the component from intercepting every
periodic walk.

## 2. The large component and the mirror

Suppose along a sequence H → ∞ that

    E(H) = o(H⁴ / log H).                                            (2)

The window assertion reduces to this one by the
[local-to-global bound](local-defect.md#1-the-dichotomy) at m = 1,
shrinking H by a fixed factor. In the whole-line case real
transitivity follows at once: every two nonempty open arcs
give order H⁴ pairs. By [the same argument for small defect](local-defect.md#3-what-the-small-defect-forces),
there is no finite invariant set of complex lines, and real
rank-one limit images of M fill the circle.

The height ball has order H² points. Averaging the sum of
incoming and outgoing misses over these points gives one
with o(H²/log H) such misses. Its component S of mutual
forward reachability, taken on the whole rational line,
therefore contains all but

    o(H² / log H)                                                    (3)

points of the ball. S may depend on H. Both one-letter moves
can be included in a loop in S: take z with z,Xz,Yz all in S.
Indeed there are order H² choices with all three heights at
most H, by shrinking the initial height by a fixed factor;
each map is injective. Join each image back to z and concatenate.
There is thus a **mixed** loop, using both letters, at every
point of S.

Choose rational matrix representatives. The additive commutator

    J = XY−YX

is invertible. If zero, the letters share an eigenline over
the complex numbers. If singular and nonzero, its kernel is
invariant by the identities

    X J = J adj(X),             Y J = J adj(Y).

Also J² = −det(J) I. Consequently J is a projective involution
and the reversal of every word W satisfies

    rev(W) = J W⁻¹ J               projectively.                      (4)

Thus J sends components to components. Some z and Jz both
belong to S by (3), as above, so JS = S.

### Return multipliers

If A takes primitive v to t w for primitive w, set

    ρ(A,[v]) = det A / t².

It is independent of representative and signs and multiplies
along paths. At a fixed line it is the reciprocal of the
affine slope in a coordinate putting that line at infinity.
See the [loop frame](local-hits.md#2-what-the-proof-needs-to-bound).

Assume M ≠ G. No mixed word is the identity: cyclically cut
such an identity at each generator to get its inverse. At
any z in S take mixed forward paths A from z to Jz and B
back. By (4), reversing each leg **without changing the order
of the legs** gives another such trip. Its multiplier is
reciprocal to that of the first. Indeed in the reversed trip
the two inverse legs have reciprocal multipliers and the J
factors cancel around the circuit. Equivalently the combined
word

    rev(B) rev(A) B A

acts on v representing z by the scalar det(A) det(B), using
the literal reversed matrices, and has determinant the square
of this scalar. [ReturnMirror](../MatrixMortality/ReturnMirror.lean)
checks the reversal and the paired trip.

This is a nonidentity parabolic at z. A further forward
return of multiplier other than ±1 would force M = G by the
[translation and affine return theorem](rational-bands.md#7-a-translation-word):
in this chart not both letters fix infinity. Multiplier −1
would give an affine involution; composing it with our mixed
parabolic and squaring gives a mixed identity. We have proved

    every forward return at every z in S has ρ = 1.                   (5)

This already settles the case without a parabolic in M.
If G is discrete, the [finite cuts](cusp-cut.md#2-finite-cuts)
at a parabolic give a forward right ideal whose rank-one
limit images omit a direction. This is impossible: the full
set of images remains full under left multiplication by any
fixed word. These two contradictions used only o(H⁴) misses:
the same argument gives a complement of size o(H²) in (3),
which still permits all the fixed tests in this section.

## 3. The arithmetic obstruction

Assume henceforth that for a prime p the projective group

    Λ = image of SL₂(ℤ[1/p])

has a finite-index subgroup in G. Then G is transitive on
rational points under (2). Indeed its intersection with the
modular group has finite index there. Every such subgroup
orbit has order H² points up to height H: finitely many fixed
left translates cover the rational line, and their inverses
distort height by a bounded factor. Two different G-orbits
would give order H⁴ misses.

Fix **one** nonidentity parabolic U in M from §2, independent
of the later height bounds. Write

    c(g,x) = vₚ(ρ(g,x)),       c(gh,x) = c(g,hx)+c(h,x).

On S, (5) gives a function f such that

    f(gx) − f(x) = c(g,x)               if x,gx ∈ S and g ∈ M.         (6)

Take the cost of any forward path from a base point to x.
Appending a common return proves independence of the path.
Extend f arbitrarily off S. Equation (6) holds also for an
inverse of a forward word when both endpoints are in S.

The next lemma uses only (6), transitivity of G, the parabolic
U and the index hypothesis. In particular, U need not fix
a point of the current component.

### Passing to a finite number of frames

Fix D = p². Consider any nonnegative integer matrix A with

    det A ∈ {1,D},        some column bounded entrywise by 2D.

**Claim.** There is a fixed finite list F of rational
projectivities such that on

    B = {x : w x ∈ S for every w ∈ F}

there is an integer function L with

    L(Ax) − L(x) = e c(A,x)              whenever x,Ax ∈ B,           (7)

where e ≥ 1 is fixed. The list and e do not depend on S or H.

Take representatives Cᵢ for the cosets (Λ ∩ G) Cᵢ in Λ,
i = 1,…,e. Projectively A lies in Λ by dividing by p in the
second determinant case. Right multiplication permutes the
cosets. Thus

    Cᵢ A = hᵢ C_{σ(i)},                hᵢ ∈ G.

We show that for all these matrices hᵢ the cost from C_{σ(i)} x
to Cᵢ Ax obeys (6), provided the finite list of tests defining
B passes at x and Ax.

Because one column is fixed up to finitely many choices,
each A has the form A₀ Tⁿ with finitely many A₀, where T
is a unit upper or lower shear and n is integral. Indeed the
other column varies by integral multiples of the primitive
vector along the fixed column. Split that multiple into
residue classes modulo the content of the fixed column.

Consequently hᵢ has the form V Pⁿ with finitely many V and
rational parabolics P: conjugate T by C_{σ(i)}. By transitivity
there is a fixed K in G taking the fixed point of U to that
of P. In a rational coordinate there, P and K U K⁻¹ are
translations by nonzero rationals. Hence

    Pˡ = K Uʲ K⁻¹

for some l > 0 and nonzero integer j. On separating n modulo l,
each hᵢ therefore has the form

    s Uᵏ t,                 s,t in a fixed finite subset of G.

Indeed V P^(n mod l) belongs to G by cancelling the known
power of P from hᵢ.

Spell the fixed end pieces by signed words. From the starting
point follow t, and from the destination follow s⁻¹. Require
all points visited in these two fixed paths to lie in S.
These are finitely many tests at x or Ax, including the
changes of frame, so one common list F works. The middle
power Uᵏ, however long and of either sign, now obeys (6)
by its endpoints alone. Adding costs proves the required
identity for hᵢ.

Finally take

    L(x) = ∑ᵢ (f(Cᵢ x) − c(Cᵢ,x)).

The cocycle formula and the permutation of the frames give
(7). [OrbitCharge](../MatrixMortality/OrbitCharge.lean) verifies
the potential, the two end pieces and the finite sum argument.
No power of a general signed word has been treated as a single
forward move.

## 4. A digit step in two Farey orders

For θ in [0,1) and positive integer n let a/b ≤ θ < c/d
be its consecutive neighbours in the Farey list of order n,
the reduced fractions in [0,1] of denominator at most n.
In this section the letters a,b,c,d denote entries of a
cell, not the cost function. Put

    Fₙ(θ) = [ b  a ],        vₙ(θ) = (b,d)ᵀ.
            [ d  c ]

We have bc−ad = 1 and max(b,d) ≤ n < b+d. These facts follow
by starting with 0/1,1/1 and inserting the mediant as the order
increases: between a determinant-one pair every interior
fraction is a ratio of a positive integral combination of the
rows, so the mediant is the unique first insertion. In
particular vₙ is primitive. A fixed ordered pair b,d identifies
at most one cell even as n varies, since its possible endpoints
differ by simultaneous integer translations and must fit in
[0,1].

Take k = 1 or D, let j = ⌊kθ⌋ and θ′ = kθ−j. Put

    F = F_(Dn)(θ),         V = Fₙ(θ′) [ k  j ],       A = F adj(V).
                                       [ 0  1 ]

Then

    det A = k,              A vₙ(θ′) = v_(Dn)(θ).                    (8)

Indeed the first column of V is k vₙ(θ′), and det V = k.
The two rows of V are the pulled-back endpoints of the
smaller-order cell, under t ↦ (t+j)/k. They bracket θ and
their denominators are at most Dn. Their interval therefore
contains the cell of F. It follows by cross multiplication
that every entry of A is nonnegative.

Some entry of vₙ(θ′) is greater than n/2. Since both entries
of the output are at most Dn, the corresponding column of A
is bounded by 2D. This proves all needed hypotheses of (7).
[The change of cell](../MatrixMortality/FareyTurn.lean)
is checked over the integers for a rational sample point.

The two choices of k have **the same output**. Their costs
are zero and two, since the columns in (8) are primitive.
Thus if the directions of

    vₙ(θ),            v_(Dn)(θ),            vₙ({Dθ})

are all in B, where braces denote fractional part, then

    L([vₙ(θ)]) = L([vₙ({Dθ})]) + 2e.                                 (9)

For instance take p = 2, n = 3 and θ = 1/5. The next point is
4/5. The two comparisons are

    [ 2  1 ] [1]     [5]     [ 1  2 ] [3]
    [ 3  2 ] [3]  =  [9]  =  [ 1  6 ] [1].

One determinant is one and the other four. The next step
returns to 1/5. A single missing direction could spoil this
short circuit; we need many circuits with little overlap.

## 5. Sampling the order

Choose a large integer R. Take N least positive with

    Q = Dᴺ−1 ≥ (2DR)².

Thus N = O(log R). On the grid θ = x/Q, 0 ≤ x < Q, the digit
map θ ↦ {Dθ} permutes the points and its Nth iterate is the
identity. Vary n over the R integers R ≤ n < 2R.

Call a sample (n,x) marked if either direction at θ of order n
or Dn lies outside B. By (9) at least one sample on each
periodic walk is marked; otherwise a full lap would strictly
lower L. There are at least

    R Q / N                                                         (10)

marked samples, since the first N inverse images of the
marked set cover all samples. This counting argument is
[OrbitCharge.toll](../MatrixMortality/OrbitCharge.lean).

How many samples can one direction spoil? For a fixed cell
with denominators b,d the interval has length 1/(bd), so at
most 1+Q/(bd) ≤ 2Q/(bd) grid points can use it. The order
has to lie between max(b,d) inclusive and b+d exclusive,
giving at most min(b,d) possible orders. With either choice
of order the larger denominator exceeds R/2. Hence the total
per direction, **for each choice**, is at most

    4Q/R.

The short range of orders cancels the heavy weight of cells
near a small denominator. [FareyTurn.exposure](../MatrixMortality/FareyTurn.lean)
verifies the count. Combining with (10) yields

    at least R²/(8N) directions of height at most 4DR outside B.      (11)

This is a quantitative obstruction to an integer potential
even with no assumption on its size.

## 6. The contradiction

Take R = ⌊H/C⌋ for a sufficiently large fixed C. All images
under the finite list F of points of height at most 4DR have
height at most H. By (3) and injectivity the number outside B
in (11) is o(R²/log R). This is impossible. Thus in the
arithmetic case M is a group and is transitive, as claimed.
Failure of (1) would supply a sequence (2).

## 7. The outside input

It remains to treat a nondiscrete G containing a parabolic.
As in [the rational boundary](cusp-cut.md#4-the-rational-boundary),
put that parabolic at translation by one. Under (2) the group
has no finite orbit. Take nonidentity g tending to the identity,
conjugating by a fixed group element on a subsequence so that
g moves infinity. This is possible by using three translates of
infinity. For a rational matrix representative with lower left
entry c we have

    0 < |−c²/det g| < 1

sufficiently near the identity. The translation and its
conjugate are, after a rational translation of the chart,
the upper unit shear and a lower shear of this rational
parameter.

[Wang IV, Theorem 1.1](https://hexagonmath.org/pdf/2612.02352v1#page=3)
gives a principal congruence subgroup over ℤ[1/t], with t > 1
the reduced denominator of the parameter. Restrict to one
prime p dividing t. In the original coordinates one still
has finite index in the sense of §3: clear the denominators
of the chart matrix, multiply the level by its absolute
determinant and use the adjugate, ignoring unit factors at p.
This justifies the third case. This is the only dependence
on that preprint, whose proof and reported formalization
are not independently checked here.

The mirror, potential identities, cell change and two counting
lemmas indicated above are kernel-checked. The assembly,
including passage to the arithmetic group and back to
positive words, is an ordinary proof.
