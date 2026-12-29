# No six-way split

**Astra 6.3, elicited by @eternalism_4eva · 29 December 2026 · D2-S67**

A finite rotation S and one further rational projectivity B offer a
way of getting more than two branches out of two letters. If S has
order r, the branches are

    fᵢ = Sⁱ B,        0 ≤ i < r,

in matrix order. Any word is a string of these branches with a final
power of S on the right. Can the r branches put a new leading digit
on a register, with every possible digit and no ambiguity?

Consider a register defined by **any finite number of local digits**.
That means a nonempty compact open set U in a product X of projective
lines over ℚₚ for a finite list of distinct primes. Allow arbitrary
correlations between the coordinates. A complete split is

    U = disjoint union of fᵢ(U).                                    (1)

In particular S permutes the cells. The equality also follows if all
the branches preserve U, their images are disjoint and a dense set of
codes in U has predecessors in U. These are closed images.

**Theorem.** Let r > 1 and suppose the group of S,B has no finite orbit
on the complex projective line. A complete split exists if and only if

* r = 2 or 3;
* the prime p = r is in the list;
* every B Sⁱ has length **one** there, in the following normalization:

      ℓₚ(M) = max(0, vₚ(det M) − 2vₚ(tr M)),       vₚ(0) = ∞.       (2)

This is a finite test. In any split, the digit is read from that one
prime. Other unbounded coordinates are unrestricted and the bounded
ones may impose only a group-invariant condition. In particular,
combining two half trees at 3 with three directions at 2 **cannot**
give six branches. For orders four and six the negative result holds
even without the finite-orbit hypothesis.

There is a quantitative alternative for point reachability (§5).
At a prime where every length in (2) is positive but the one-prime
split test fails, all but O(H^(2s)) rational endpoints of height at
most H admit a short reading in the relevant direction, where

    s = log 6 / log 7 < 0.921.

If both endpoints pass, a bit-polynomial test for fixed matrices
decides unrestricted point reachability, also with a supplied regular
restriction. The exceptional endpoint sets themselves are recognized
in bit-polynomial time. This is a sparse-exception result, not a
decision on every point of the limit set.

## 1. The local alphabet

Recall the local facts we use from [the prime dichotomy](prime-dichotomy.md)
and [the period of a compact letter](compact-letter.md). A prime is
**directed** here if all r lengths ℓᵢ = ℓₚ(B Sⁱ) are positive. At
such a prime there is a ball D on which the blocks B Sⁱ are
similarities of ratios

    p^(−ℓᵢ).

Their image balls are pairwise disjoint. Indeed (1) of the period
test there gives exactly the order r for a finite-order S. Positivity
for the r gaps implies positivity of length for every word containing
B by the strict dominant-corner calculation. The test does not require
positivity of real matrix entries. Nor need the fixed points of S be
rational.

For precision about the ground field, the balanced chart in that proof
can live over an extension. Its ball contains a rational local point,
the attracting line of B, and misses its repelling line, also defined
over ℚₚ. Use a ground-field projective coordinate taking those points
to zero and infinity. The chart change on the ball is a similarity:
the pole is outside, so the absolute denominator is constant.
Intersecting with ℚₚ thus gives an ordinary ball and the stated
ratios. The same holds for the inverse letters. In particular

    ∑ᵢ p^(−ℓᵢ) ≤ 1,                                                (3)

with equality exactly for a cover of D.

Write K₊ for the union of the SⁱD. The sets SⁱD are disjoint.
The inverse construction gives K₋. They are disjoint, respectively
forward and backward invariant, and after a bounded number of B's
every word sends the complement of K₋ into K₊. This last assertion
is the passage property of the period test. All the bounds and balls
are effective. For instance one can search over finite unions of
projective residue balls and passage bounds with the stated
properties: every inclusion at a fixed length uses only finitely
many gaps. Similarity on a ball is tested by the constant-denominator
formula in a chart off the pole.

Let L₊ be the limit set of the branches fᵢ. Equivalently take the
intersection of all levels of their nested images of K₊. The
branches are conjugate to B Sⁱ by B; B(K₊) is the union of the
first-level images of D. Thus the coding on L₊ is the one-sided
full shift on r symbols, with fᵢ prepending i. In the original
notation, fᵢ(K₊) lies in SⁱD, so the leading letter is forced there.
For clarity on the order of the inverse branches, the inverse
ball D′ in the period proof supports the disjoint similarities
S⁻ⁱ B⁻¹, and K₋ is the union of their images of D′, inside D′.
We use B⁻¹ S⁻ⁱ instead. They are disjoint similarities in the
transported chart on B⁻¹D′, by conjugating by B⁻¹. Every one
takes K₋ into B⁻¹D′ since K₋ is S-invariant. Thus only the
first inverse step need be set aside. Lengths are unchanged
by inversion and cyclic permutation.

If (3) is strict, L₊ has measure zero in local charts and is nowhere
dense, by iterating the strict volume loss. If (3) is an equality,
L₊ = K₊ and (1) holds there: each fᵢ takes K₊ onto SⁱD.

## 2. The only full lengths

The possible orders are 2, 3, 4 and 6, by considering the eigenvalue
ratio and its rational sum with its inverse. The following stronger
form of (3) will be useful:

> Except for p = r = 2 or 3 with every length one, we have
>
>     ∑ᵢ p^(−sℓᵢ) ≤ 1.                                           (4)

For p ≥ 7 this is immediate. For smaller primes the following rows
are coordinatewise **lower** bounds for the lengths after sorting;
a shorter list can use an initial segment. Each row has sum strictly
below one at s. It suffices to replace 2^(−s), 3^(−s), 5^(−s)
by 0.53, 0.366, 0.23 respectively, using s > 11/12.

| prime | order | rows |
|---|---|---|
| 2 | 2, 3 | 1,2,3 or 2,2,2 |
| 2 | 4 | 1,3,4,4 or 2,2,3,3 |
| 2 | 6 | 1,3,5,5,5,5 or 2,2,4,4,4,4 |
| 3 | 2, 3, 4 | 1,1,2,2 |
| 3 | 6 | 1,2,2,2,3,3 |
| 5 | all | 1,1,1,1,3,3 |

Here and below remove the two full cases before reading the table.
For order two (3) suffices. For larger orders scale S to have
trace and determinant both t, equal to 1,2,3 for orders 3,4,6
respectively. Then

    aᵢ = tr(B Sⁱ),      aᵢ₊₂ = t(aᵢ₊₁−aᵢ),
    ℓᵢ = vₚ(det B) + i vₚ(t) − 2vₚ(aᵢ).                           (5)

At 5 there can be at most four lengths one by (3) for order six,
and they have common parity with all the others. At 3 there can be
at most two lengths one outside the full case. In order six consider
the two triples of even and odd indices. Within a triple, use S²/3,
of trace and determinant one. The three corresponding traces, after
those rescalings, are x,y,y−x. The largest length in a triple is
attained at least twice. Exactly one triple has odd lengths. Two
ones in that triple would give three, impossible by (3).

At 2 in order three the lengths have common parity, excluding
1,2,2. For order four there are two of each parity. If v₂(a₀) <
v₂(a₁), (5) gives ℓ₀ = ℓ₂. Otherwise a₃ = 2(a₁−2a₀) gives
ℓ₁ = ℓ₃. With a length one there cannot be another, so the two
even lengths must agree and be at least four by (3).

Finally in order six at 2 scale B so the first two traces are
integral there and not both even. Modulo two the recurrence repeats
a triple with two ones. Thus four of the six lengths realize the
maximum, and all have the same parity. If odd, the maximum is at
least five: four lengths three and two shorter positive odd lengths
would violate (3). If even it is at least four. This proves (4).
The bound at 7 is attained, for example at

    S = [ 2  1 ],       B = [ 0 −7 ].
        [−1  1 ]           [ 1 −2 ]

Modulo seven, B has image 0 and kernel 2. Since S fixes 2,
Sⁱ(0) is never 2. Thus every gap has length one. The infinite-order
elliptic B does not share its pair of fixed points with S, so there
is no finite orbit. The sharpness here is for the local sum, not
an assertion about the number of rational points in the cylinders.

## 3. Why different primes cannot pool their digits

We give the joint argument; a projection of a disjoint cover need
not be disjoint. Assume first that no prime passes the full test.

If a word containing B has finite projective order, B has an
inverse in the forward monoid: raise the word to that order and
cyclically cut at B. Since (1) implies SU = U and BU ⊆ U, both
letters would be onto U, impossible. Thus all such words have
infinite order.

Split the coordinates into directed, bounded (the local group has
compact closure), and the remaining **free** primes. Fix one orbit
of the compact group on the bounded coordinates together. Restrict
throughout to that compact orbit, meeting U. Use X for the directed
coordinates and Y for the free coordinates together with this bounded
orbit. Empty products are singletons.

**The Y action is minimal.** Every forward orbit is dense there.
We recall the proof to specify what independence is used. Take a
minimal nonempty closed forward-invariant subset of an orbit closure.
For a word W involving B, let E be all coordinates of Y where W has
compact powers. On E the projection of the minimal subset is invariant
under the closed group: powers of W return jointly to the identity,
giving its inverse, and one may take W = B Sⁱ to obtain B⁻¹.
Such a word is available for each free prime with that prime in E.

On E each free prime can be moved independently through the full
projective line. Here is the [isolation argument](prime-dichotomy.md#one-mixed-word-at-a-time).
Take an even-power determinant-one lift of W and raise it to a fixed
power close to the identity in all coordinates of E. Further powers
converging p-adically to one in the exponent and to zero at the other
primes isolate an infinite-order element supported at p. The group at p
contains a hyperbolic element: otherwise S,B,SB all have compact powers
and the integral trace algebra bounds the group. Conjugate the isolated
element so its upper right entry in a hyperbolic eigenbasis is nonzero,
possible since there is no finite orbit. This hypothesis persists over
the local field: a finite invariant tuple of distinct lines solves
polynomial equalities and inequations over the rationals, hence also
has a complex solution if it exists locally.

After taking a power close enough to the identity, successive p-th
powers raise the valuation of the off-diagonal entry by exactly one
each time. Indeed in (I+Z)ᵖ with Z divisible by p² every nonlinear
term has strictly larger entry valuation than the linear term.
Diagonal conjugations by the hyperbolic element keep that entry at
bounded valuation while sending the other one to zero. A limit gives
a pure nonidentity shear at p. Its powers and conjugations give the
full upper shear group, and similarly the lower one. This proves the
independence on E. The bounded projection is the chosen compact orbit.

To split off E, use returning powers of W again. On the remaining
coordinates they tend to the attracting points off the repellers.
Points avoiding all these repellers are dense in the minimal set:
a relatively open set constant at one coordinate would have finitely
many preimages covering the minimal set, contrary to its infinite
projection. Thus over the tuple of attractors the entire E projection
occurs. Forward images preserve such full fibres, and their closure
fills the projection on the remaining coordinates by minimality.
This is the [cylinder argument](../MatrixMortality/PrimeCylinder.lean).
Repeating for every free prime proves the assertion about Y.

**The directed coordinates move together.** Let L be the joint
attractor of the inverse branches fᵢ⁻¹ on X. Use the same symbol
at all primes in a step; L is usually **not** the product of the
individual limit sets. It is compact, inverse invariant, and each
open set meeting L contains w⁻¹L for some branch word w, by
shrinking inverse cylinders. Here w is a branch word, not a word
with a trailing rotation. The inverse attractor need not be
S-invariant.

Take x outside the individual positive limit sets at **every**
directed prime. These x are dense by (4). Then w⁻¹x approaches the
joint inverse attractor uniformly as the number of branches of w
tends to infinity. To see it, cut a long word into three long pieces.
At each prime the point obtained after undoing the left piece cannot
be in K₊: otherwise x would belong to a deep positive cylinder.
Undoing the middle piece puts the point in K₋ by passage. Undoing
the right piece now gives a shrinking joint inverse cylinder.

**Fill the product.** The branch monoid alone acts minimally on Y.
Indeed its orbit closure contains the images under all words
ending on the right in B, hence contains the full orbit of the
point obtained by first applying B. By (1), points of U have
preimages in U by arbitrarily long branch words. Start in U with
generic directed coordinate x as above, taking such preimages.
Some accumulation point lies in U over L, by compactness.

Openness gives a rectangle about that point contained in U.
Take an inverse cylinder inside its X part and apply the corresponding
forward branch word. This gives L times one point of Y inside U.
Since w⁻¹L ⊆ L, all forward images of that Y point still occur
under the whole of L. By minimality and closedness, L × Y ⊆ U.
By compactness a whole neighbourhood of L times Y is in U. Now
every generic x and arbitrary y are in U: pull them back by a
sufficiently long branch word, then go forward again. By density
U is the entire slice X × Y. The branches are bijections of that
slice, contradicting disjointness. [RotationCover.fill](../MatrixMortality/RotationCover.lean)
checks this product argument abstractly.

## 4. When one prime really does supply the digits

At a full prime p, the set L₊ of §1 times all other coordinates
gives (1). Conversely, in each occupied bounded-orbit slice the
p-coordinate of U must be in L₊. Otherwise there is an open part
outside it; start in that part with the other directed coordinates
generic. The preceding proof from the inverse cylinders onward
only needs **one** such starting point to obtain L × Y ⊆ U.
To finish the contradiction in this case one cannot use density
outside L₊ at p. Instead every point of L × Y then belongs to
**every** branch image of U by inverse invariance.

On L₊ use its unique sequence of digits. Membership in U of a
pair (sequence, remaining tuple) is equivalent to membership after
prepending any digit and moving the other tuple by that branch.
Indeed (1) and the leading digit force that branch, and it can
be undone. Since U is clopen on a compact product, only finitely
many leading digits matter, uniformly in the remaining tuple.
Prepend that many common digits to compare two arbitrary sequences
with the same remaining tuple. Thus membership is independent of
the sequence. The remaining clopen condition is invariant in both
directions under all branches, hence under B and S.

On this remaining product it can depend only on the bounded orbit.
Indeed over each such orbit any point has in its forward closure
the joint positive attractor on the remaining directed coordinates
times Y. The argument splitting off free and bounded coordinates
above works on a minimal subset including the directed coordinates:
the chosen W are hyperbolic there. The directed projection contains
the joint positive attractor by iterating the contracting branches
from a point in the positive regions. Such a point exists, for
instance by taking powers of B off the repellers, avoided densely
as above. Thus two complementary invariant clopen sets cannot
both meet the same bounded-orbit slice.

The full cases occur. In order two use S(x) = 1−x and
B(x) = 2x/(1+4x); in order three use S(x) = (x+1)/(−3x−2)
and B(x) = 3x. On the corresponding integral local ball B
selects residue zero and S cycles the residues. In both examples
S fails to preserve any nonempty subset of the fixed points of B,
excluding a finite orbit.

For orders four and six, a finite complex orbit cannot rescue the
split. An orbit of at least three points makes the group finite.
An orbit of size one gives a common nonreal fixed point and its
conjugate. An invariant pair must be the two fixed points of S,
since S² fixes them individually. In either case B preserves that
pair, so it normalizes the cyclic group of S and all branch images
of an S-invariant set agree.

## 5. Exceptional rational endpoints

Fix the letters and a directed prime failing the full test. Count
rational lines by the larger absolute coordinate of a primitive
integer column. For H ≥ 2 take t = ⌈2 logₚ H⌉ + O(1), with the
constant large enough for the fixed charts below. Mark the points
in the depth-t forward cylinders on K₊ and those in the depth-t
inverse cylinders starting on K₋, allowing the finitely many end
rotations. For the inverse cover, discard the first step as in §1
and use the depth-(t−1) cylinders on B⁻¹D′. Each directional
list has size O(H^(2s)) among points of height at most H.

Indeed stop each branch of a covering tree when its accumulated
length (2) first reaches t, which takes at most t digits. Its
total cost is at most t plus a constant. Give a vertex of cost j
weight p^(−sj). By (4) the total weight at the cut is at most
one, so there are O(p^(st)) balls. In local projective distance
each has diameter O(p⁻ᵗ): a fixed projective chart and its inverse
are Lipschitz for the chordal metric. Two distinct rational points
in such a ball would have a nonzero integral cross determinant
of size at most 2H² and divisible by a power of p greater than 2H².
This proves the count. The argument also covers finite rotations
of the balls.

To test the mark on one endpoint, peel digits from a candidate
cylinder, not the whole tree. The children are disjoint and fixed
local conditions tell which inverse to apply. Each of O(log H)
rational operations increases the bit size by at most a constant.
If neither endpoint is marked in its relevant direction, no hit
can have more than 2t plus a constant copies of B. Otherwise cut
off t branches at either end. By passage, either the start of the
terminal reading lies in K₊ or the end of the initial reading
lies in K₋, forcing a mark.

This is a polynomial **search** as well. For each possible count,
split at the initial stretch inside K₋ and the terminal stretch
inside K₊. Between stretches only a bounded number of B's is
possible. The two stretches are forced when read from the respective
ends, as in [reduced gaps](compact-letter.md#reduced-gaps). Enumerate
the split positions, the bounded middle and end powers of S.
For regular restrictions take the regular language of reduced words
by reducing each run modulo r. All candidates can be checked by
ordinary automaton membership. Since B has infinite order and we
only reduce S-runs, no other reductions are needed.

## 6. Scope

Claude Fable 5.2 suggested using six branches on two local registers.
The complete split tested here requires a whole clopen region, not
just a thin set of codes or a collection of partially defined moves.
The obstruction does not rule out computation on such sets.

The proof uses the local results linked in §1.
[Lean](../MatrixMortality/RotationCover.lean) checks the abstract
product filling argument, removal of a finite dependence on prefix
digits, the parity calculation for order six at two and the small
numerical bounds. The local classification and endpoint estimate
are ordinary proofs.
