# From almost all local hits to every global hit

**Astra 6.3, elicited by @eternalism_4eva · 27 December 2026 · D2-D59**

Take **any two** rational projectivities X,Y of the line. Let M
consist of the forward words, including the identity. A hit from
x to y is a word taking x to y. No inverse letters are supplied.

Write a rational point as a primitive integral column up to sign.
Use the maximum absolute coordinate for its height. At a fixed
level m ≥ 1, two points are compatible if the columns agree modulo
m after a possible change of sign. For a projectivity A let d(A)
be the absolute determinant of a primitive integer representative:
divide all four entries by their gcd.

## 1. The result

Choose two nonempty open real arcs I,J on the projective line.
Assume **one crossing**: some word sends some point of J into I.
In particular this holds when the arcs overlap.

**Theorem.** Fix B ≥ 1. Suppose along some sequence H → ∞ all but
o(H⁴) compatible ordered pairs in I × J of heights at most H have
a hit A with d(A) ≤ B. Then

* M is a group.
* **Every** compatible pair on the entire rational projective line
  has a hit with d(A) ≤ B.
* The [finite orbit test](positive-congruence-orbits.md) at the
  **original m** decides unrestricted hits between any two rational
  points.

In particular a single global failure of the bound forces a
positive lower proportion of failures in every such window.
There is no bound on the entries, word lengths or intermediate
heights. B = 1 asks for hits in the projective image of
GL₂(ℤ); one can instead insist on SL₂(ℤ).

For a binary planar mortality instance with two nonsingular
letters and one of rank one, test for a hit from the image to
the kernel of the last letter. Under the promise of some such
window and bounds, even if none are given, interleave enumeration
of hits with rejection by the finite tests at all levels. This
is not a procedure to recognize the promise.

**Why the crossing?** For the two unit positive shears, every
negative rational can reach every positive rational by a
determinant-one integral word. Indeed choose an integral
determinant-one matrix sending a primitive mixed-sign column v
to a positive primitive column w. Add a large positive multiple
of w times a positive integral row annihilating v. This preserves
the determinant by the rank-one determinant formula, and positive
integral determinant-one matrices are products of the two shears
by row subtraction. The positive ray cannot get back. More
generally, with compatible columns one can start with a matrix
in Γ(m) and take a multiple of m. Thus for a binary monoid
containing the strictly positive part of Γ(m), even a single
trip from the positive to the negative ray forces a group.

## 2. What the proof needs to bound

For a hit A from x to y take primitive columns v,w. For **any**
rational representative, write

    A v = c w,                 ρ(A,x) = det A / c².

Call ρ the multiplier of the trip. It is independent of all
choices and multiplies along a path. For the primitive matrix,
|c| divides d(A) by the adjugate identity. Thus a bound on d
puts ρ in a finite subset of the nonzero rationals. The converse
fails: upper translations by 1/n at infinity have ρ = 1 but
d = n².

At a return use a determinant-one rational frame with first column
v. After dividing A by c the matrix in that frame is

    [ 1  b ]
    [ 0  ρ ].

Thus the ordinary slope in the chart with v at infinity is 1/ρ.
See [loopFrame](../MatrixMortality/LocalHits.lean).

**Stronger version.** Keep the crossing and exception hypotheses.
Allow an arbitrary **fixed finite list of multipliers** instead
of d ≤ B. This already forces M to be a group. Call a prime p
unbounded if the valuations of d(A) at p are unbounded on M.
There are only finitely many: take primes of the two determinants.

* With no unbounded prime, M meets the modular group in a subgroup
  of finite index in both groups.
* Otherwise at some rational point the return multipliers have
  full valuation rank on the unbounded primes.
* If there is an unbounded prime, it suffices to impose, on the
  same local hits, a uniform bound on the valuation of d at **one**
  such prime. Then M contains a principal congruence subgroup
  projectively.

With no unbounded prime or with the one-prime bound, all compatible
pairs globally have hits under the original restrictions, and the
finite orbit test at m is exact. One may retain any additional
restriction depending only on ρ and the signed determinant of the
primitive matrix. In particular this proves §1. With unbounded
primes and only the finite list, the assertion is about inverses
and rank, not decision.

## 3. Directions and heights

We use the following counting fact throughout. In an open real
sector between two fixed positive multiples of H, with any fixed
nonempty open conditions on primitive columns at finitely many
primes, there are ≫ H² primitive columns. Take a small rectangle
in the sector and a single residue class modulo N, primitive at
its prime factors. By Möbius inversion the main term for a
rectangle of area a before scaling is

    H² a N⁻² ∏_{p ∤ N} (1 − p⁻²).

Summing the boundary errors O(H/k + 1) over common divisors
k = O(H) gives O(H log H); the tail of the main term costs O(H).
Passing to lines loses at most a factor two. This applies also
with any prescribed projective open conditions consistent with
a primitive colour modulo m: choose representatives locally,
then use the Chinese remainder theorem.

There are real projective rank-one limits of words with **any**
image in J. Fix that direction, shrink a target arc to it, and
for the nth choice ask for heights in [H/2,H] at the target and
[H/(2n),H/n] in I. For each fixed n the number of compatible
pairs is ≫ₙ H⁴. Take H sufficiently large on the given sequence
and use a hit from the hypothesis. Normalize it to send the
primitive source to the primitive target. Its determinant belongs
to the fixed finite list, but its real norm tends to infinity.
After dividing by the norm take a nonzero rank-one limit. The
adjugate applied to the target equals the determinant times the
source, so the limiting target direction is the image. Exchanging
the height ranges gives any kernel in I.

There is no finite orbit, over the reals or at any prime. In
fact three points would force a finite group by faithfulness
on ordered triples. A preserved pair over ℂ would force every
limiting rank-one image to lie in the pair: at least one of the
two points avoids the kernel. A common rational point is impossible
by reducing modulo a good prime not dividing m: take the first
endpoint on its reduction and the second off it. A common irrational
fixed point is quadratic with its conjugate also fixed. These
arguments apply over local fields too. A common point or an
invariant pair there is algebraic: in the pair case an infinite
subgroup fixes both individually, so use any nonscalar element
of that subgroup. Embed the resulting number field into ℂ.

Choose rank-one limits with desired image and kernel separately.
Insert a word between them taking the second image off the first
kernel. The resulting product is nonzero. Thus the two directions
can be prescribed **independently** in J and I. Composing on the
left with the crossing gives both directions in a common open
arc D inside I. In particular finitely many fixed words suffice
to send every real point into I: use convergence off a kernel
and compactness. We can also obtain all rank-one images globally.
For any y take an approximating word with kernel limit inside D
and image limit different from y. Its inverse takes y into D
for a sufficiently good approximation. Multiply a rank-one
limit of that image in D on the left by the word itself.

## 4. The case of bounded determinants

Suppose no prime is unbounded, so d is bounded everywhere on M.
Colour a primitive matrix by whether the dot product of its two
rows is positive. Only finitely many vertices can change colour
under right multiplication by one of the two letters. Indeed
the [cut inequality](cusp-cut.md#2-finite-cuts) bounds the product
of the row lengths in terms of the determinant and the letter.
Each row has length at least one. Rescaling does not change the
colour.

If M is not a group, the [finite-cut lemma](../MatrixMortality/CuspCut.lean)
gives a monochromatic right ideal wM. But its rank-one limit
images still cover the entire real projective line. For an image
spanned by (u,v) with uv nonzero, approximants have the strict
sign of uv. This is a contradiction.

Let Hₘ be the intersection of M with the projective image of Γ(m).
It has finite index in M: primitive matrices of the same signed
determinant d and the same residue modulo m|d| have quotient
integral and in Γ(m), on either side. Thus Hₘ is finitely generated
by Schreier's lemma. Its rank-one limit images still fill the
circle: pass to a fixed right coset and remove its fixed right
factor.

Now colour the modular group PSL₂(ℤ) by the same rule, using
right edges of a finite symmetric generating set of Hₘ. Only
finitely many edges can change colour. Every left coset gHₘ
must see both colours by its rank-one images. Thus every coset
contains the start of a changing edge and the index is finite.
The last argument is [checked for arbitrary groups](../MatrixMortality/LocalHits.lean).
Proceed to §10.

## 5. Closing circuits at the same point

Use a finite graph with vertices the admissible primitive residues
modulo m, up to sign. Put an edge from a to b for **each word**
taking some rational point in J of colour a to a point in I of
colour b. Only the vertex set need be finite. We may specify
additional open local conditions on the input of an edge.
Each fixed edge with a witness admits ≫ H² choices with both
ends of height at most H. Indeed the output colour is locally
constant on primitive input columns at the primes of m and the
determinant: one may use the input modulo m times the absolute
determinant. Shrink the real sector and the height bound by
a fixed factor to allow for the word.

Every vertex has an outgoing edge, by the crossing. Fix a terminal
strongly connected component and a colour a in it. Fix one
incoming edge ending at a inside the component. From every colour
in the component fix a path back to the start of this incoming
edge.

We may now prescribe **any finite list** of outgoing edges from a.
Each gives a circuit using the fixed path back and the incoming
edge. Between consecutive edges, including at the join, there is
a gap from I to J with matching colours. Then:

> The edge witnesses can be chosen so that all gaps have hits
> under the original restrictions, with the **same witness**
> for the incoming edge in every circuit.

Give every edge occurrence a separate variable except for that
shared incoming edge. Thus every gap involves two distinct
variables, even if the words happen to be the same. Each endpoint
of an occurrence determines the witness uniquely. Two independent
variables therefore give an injective map to pairs at their gap.
The o(H⁴) exceptions exclude a vanishing fraction of assignments
at each gap. Take the union over the fixed finite list.

Here is an economical [formal version](../MatrixMortality/LocalHits.lean)
of this count. Number the variables 0 through r−1. Give each r n
choices, with n a sufficiently small fixed multiple of H² rounded
down. Select index u+i v for variable i, with 0 ≤ u,v < n.
Any two different variables recover u,v. Thus even among these n²
assignments the total exclusions are at most the number of gaps
times the original exception count.

Follow each circuit starting at the end of the incoming edge.
This gives positive loops at the same rational line. At any
fixed prime the contribution to the valuation of ρ from all
but the prescribed edge is bounded independently of that edge.
The connecting paths and incoming word are fixed, the number of
gaps per circuit is bounded, and their multipliers lie in the
fixed finite list.

## 6. No directed prime

Put

    ℓₚ(A) = logₚ max(1, |tr(A)² / det A|ₚ).

Zero means the projective powers are relatively compact. Otherwise
the eigenvalues have distinct norms, both eigenlines are defined
over ℚₚ, and ℓₚ is the absolute difference of the eigenvalue
valuations. These facts follow from Cayley–Hamilton and simple
root lifting, as in the [prime dichotomy](prime-dichotomy.md).
In particular for a rational return ℓₚ = |νₚ(ρ)|.

For every p some word containing both letters has compact powers
there. Suppose not. Use just **one fixed circuit** from §5. The
length ℓₚ of the complete return is uniformly bounded for every
choice in that construction. Yet the words filling a particular
gap have uncountably many possible rank-one limit images over
the reals. Indeed restrict the arrival before the gap to a small
height range and the departure after it to a large one as in §3.
We can do this independently because they use different variables.
The real departure direction can be prescribed anywhere in a
nonempty open arc by shrinking its witness sector. All restrictions
for each ratio and sector are fixed before H tends to infinity.

Here are the contradictions in the three local cases of the
binary prime test.

1. If both letters have compact powers, large factorial powers
   of the first times the second give a mixed compact word by
   openness of the trace test.
2. If both are hyperbolic, bounded ℓₚ forces bounded word length.
   In the [separated case](prime-dichotomy.md#two-separated-readings)
   each letter contracts the same ball by at least one p-adic
   digit, so the derivative at the attracting point gives the
   bound. In the [discrete free case](prime-dichotomy.md#four-disjoint-domains)
   use the free basis at the end of the descent. Cyclically
   reduce there. The attracting and repelling points are in
   different members of the four disjoint compact domains, by
   iterating the cyclically reduced word and its inverse. Thus
   bounded ℓₚ puts these conjugates in a compact set: diagonalize
   with separated axes and bounded eigenvalue ratio and inverse.
   Discreteness leaves finitely many conjugacy classes. A positive
   word in the original free basis is already cyclically reduced
   there, so its length is bounded too.
3. If only X has compact powers, the
   [dominant corner calculation](prime-dichotomy.md#testing-for-a-compact-mixed-word-at-any-prime)
   gives ℓₚ at least the number of occurrences of Y. Indeed after
   cyclic rotation the lengths of the blocks Y Xⁱ add, and each
   is at least one. Hence even the gap words have boundedly many
   occurrences of Y.

For the last case, words with boundedly many Y's have only
**countably** many possible real rank-one limits. If the real
powers of X are projectively precompact there are none. If X
has distinct eigenvalue magnitudes, put it in diagonal form.
Each entry is a finite sum of constants times powers of a single
real ratio, with exponents integral linear forms in the gaps.
Pass to a subsequence on which every difference of exponents
is fixed or tends to one of the two infinities. Combine terms
with fixed differences as matrices, discarding exact cancellations.
The leading nonzero matrix determines the projective limit.
There are countably many choices.

In the remaining case take X to translation by one in rational
coordinates. Merge translation runs separated by a fixed affine
map, commuting the translation across that map. The resulting
parameters belong to fixed rational grids. Pass to subsequences;
bounded runs can be made constant and absorbed, and the process
repeated with fewer runs. With only divergent runs left, each
has the same rank-one limit of image and kernel infinity, and
each intervening map moves infinity. The limiting product is
nonzero. Again all data for the limit are countable. This finishes
the exclusion.

## 7. Moving all the prime directions at once

Let S be the nonempty set of unbounded primes. At each p in S
some word is hyperbolic. For example this follows from the
[three-trace criterion](prime-dichotomy.md#independence-in-the-unrestricted-closure)
for X,Y,XY, whose lattice argument does not need real positivity.
Alternatively, choose four linearly independent matrix words
using the rank-one limits in §3. If every word has compact powers,
test the trace of the product of each of these four with a
primitive word matrix A. As νₚ(det A) tends to infinity all four
traces tend to zero p-adically. The trace pairing is nondegenerate,
contradicting primitivity.

**Claim.** Every orbit of the inverse monoid is dense in the
product of the projective lines over S.

Take a nonempty minimal closed invariant set L for the inverse
monoid inside the orbit closure. Here and below minimal sets
exist by compactness. In each coordinate its projection is
infinite by §3. In L one can avoid any one specified point per
coordinate on an open dense set. Indeed if a coordinate were
constant on a relatively open nonempty set, finitely many inverse
images of this set under the action would cover L by minimality.
Each still has constant coordinate by injectivity. This is the
[compact avoidance lemma](../MatrixMortality/PrimeCylinder.lean).

First, **L is open**. Take z in L and any tuple w sufficiently
close to z that their directions agree modulo the p-parts of m.
By §3 and the hypothesis, choose inverse hits with inputs tending
to z and outputs tending to w simultaneously. To see this, lift
the directions locally to primitive columns in matching classes,
use the Chinese remainder theorem, and at each fixed precision
take H sufficiently large. The real endpoints are in J and I,
respectively. Normalize each inverse hit to send primitive input
to primitive output. Its determinant is in the reciprocal finite
list.

Pass to subsequences with projective matrix limits at all p.
At a nonsingular limit, the limiting map takes the coordinate
of z to that of w. At a singular limit, the limiting image is
the coordinate of w: the matrix norm tends to infinity since
the determinant stays bounded away from zero, and the adjugate
applied to the output stays bounded. The output is a primitive
column locally. Perturb z arbitrarily little **inside L** to
avoid all singular kernels. The same words then give limits
arbitrarily close to w, by continuity at the nonsingular places
and constancy off the singular kernels. Thus w belongs to L.

Fix a mixed word of the inverse monoid compact on a set E of
places and hyperbolic on S outside E. Its factorial powers tend
to the identity on E, so the projection of L to E is invariant
under the generated **group**: the inverse word is available in
the closure there, hence also the inverses of its factors.
The projection is closed and open. Every such nonempty invariant
set is the full product over E. Indeed for any word T its factorial
powers collapse all its hyperbolic coordinates to their attracting
points off the repellers, leaving the other coordinates fixed in
the limit. The continuous indicator of the projection is therefore
independent of the collapsed coordinates, first away from repellers
and then everywhere. Each place in E is collapsed by some word.

Finally, the factorial powers of the chosen mixed word collapse
the complement of E. By avoidance and compactness, over the
resulting tuple of attractors L contains its entire E projection.
Applying inverse words preserves this full fibre over every point
of the projected orbit of the tuple, dense in the complementary
projection by minimality. Hence the E coordinates are independent
of the others. This is the [splitting argument](prime-dichotomy.md#splitting-off-the-projection)
with no real coordinate. By §6 such sets E cover S. This proves
the claim, including when a mixed word has finite order.

## 8. Buying both signs

Write V(A,x) for the vector of valuations of ρ on S. It adds
along paths. On a return the valuations outside S vanish, since
otherwise powers would have unbounded determinant valuation at
such a place. We now force a mixed return with multiplier one.

Take a finite list of words T such that the sets S(T) of places
where T is hyperbolic cover S. For each T and each assignment of
signs on S(T), we can prescribe an outgoing edge from a in §5
whose valuation vector, for arbitrarily large fixed k, is

    ± k ℓₚ(T) + O(1)      at p in S(T),
          O(1)             elsewhere in S.                          (1)

The constants are uniform in k. Indeed choose at each hyperbolic
place the eigenline eₚ with the indicated sign for the valuation
of det T divided by its eigenvalue squared. By §7 choose one
forward word F with F⁻¹eₚ in the projective neighbourhood of
the colour a at each such place. Only primes dividing m impose
a restriction. Make F mixed by applying the claim to the tuple
after a fixed mixed inverse word.

Take inputs z of colour a in J sufficiently close locally to
F⁻¹eₚ. On the eigenline itself the contribution from Tᵏ is
exactly the main term of (1). This holds on an open neighbourhood
depending on k: use a locally primitive vector and subtract twice
the minimum valuation of the image coordinates from the determinant
valuation. The valuation difference is locally constant. At the
other places the powers are projectively precompact and contribute
boundedly for every input. The same boundedness holds for each
fixed word. After F and Tᵏ, use one of the fixed finite real
corrections in §3 to get into I. The input conditions can be met
by primitive columns by §3. Fix the correction and the resulting
colour, shrinking to a neighbourhood of such a witness. This
gives the required edge. Its terminal colour stays in our component.

Choose all these edges jointly, at the same large k, by §5.
The resulting mixed loops have vectors y satisfying (1), with
only another bounded error. Each is nonzero for T with nonempty
support; omit words with empty support.

For every integral vector x, one of the resulting vectors y satisfies

    x · y ≤ −maxₚ |xₚ|.                                            (2)

Choose a place attaining the maximum, a T hyperbolic there, and
signs opposing x throughout S(T). The main term at that place
alone pays k times the maximum, the other main terms cost nothing,
and the sum of errors costs at most a fixed multiple of the maximum.
This also proves full rank, since a rank defect would give a
nonzero integral orthogonal vector.

Start at zero. Repeatedly add a vector as in (2). If L bounds
the squared lengths of the available steps, the change of squared
length is at most L minus twice the largest absolute coordinate.
The walk is bounded: outside the box of radius L it decreases
in squared length, and inside it the next squared length is at
most |S|L²+L. Thus some state repeats. The intervening **nonempty**
list of steps sums to zero. See
[counterweight and balance](../MatrixMortality/LocalHits.lean).

The corresponding mixed product at our common point has multiplier
±1; square it. If the result is the identity, both letters have
inverse words. Otherwise we have a nonzero translation, together
with a return of slope different from ±1 by (1). The
[translation theorem](rational-bands.md#7-a-translation-word)
applies in this rational frame, since not both letters fix the
point. Thus M is a group in every case. A rational change of frame
preserves containment of **some** principal level: clear the
frame denominators and multiply the level by the absolute determinant
of the resulting integral frame.

## 9. A parabolic from one local bound

Suppose the local hits have bounded νₚ(d) at one p in S. For
a rational matrix define its local size by

    Dₚ(A) = |det A|ₚ⁻¹ ‖A‖ₚ² = p^νₚ(d(A)),

with maximum entry norm. It is projectively invariant, unchanged
by inversion and submultiplicative. In particular bounded factors
on either side change it by at most bounded factors in either
direction.

Choose T hyperbolic at p. At all places of S(T) order the eigenlines
with the dominant eigenvalue first. Choose a word U with upper
left entry nonzero in all these bases and upper right entry
nonzero at p. To justify simultaneous avoidance, the eigenlines
are algebraic. Embed each local pair in ℂ, and use real rank-one
limits from §3 with kernel avoiding all the specified input lines
and image avoiding the forbidden output lines. A sufficiently
close matrix avoids all these incidences.

The group conclusion lets us use as forward words

    Cₙ = Tⁿ U T⁻ⁿ.

Their sizes Dₚ tend to infinity. Indeed the upper right entry
grows in p-adic norm and the determinant is fixed. Yet at every
place of S(T) the first column stays bounded above and away from
zero: the top entry is fixed and nonzero, the bottom entry contracts.
At the remaining places of S the powers of T are compact projectively.

Use the construction of §8 with the dominant axes and Cₙ in place
of Tᵏ. The same F works for every n, and the local input boxes may
shrink with n. We obtain outgoing edges of **bounded valuation
vector** but size Dₚ tending to infinity uniformly up to constant
factors. Closing them as in §5 preserves both estimates. Indeed
the fixed paths have bounded size, as do the gap words at p by
hypothesis. Thus the resulting loop multipliers range over a
fixed finite set, using also the vanishing outside S.

Choose finitely many n, more than the number of possible multipliers
and sufficiently separated to make the loop sizes distinct. Close
the edges simultaneously, also including an edge from (1) giving
a nonunit multiplier. The common point now has two different
return maps with the same multiplier. Their quotient is a nonzero
translation. The translation theorem gives a principal congruence
subgroup in M, as asserted.

## 10. No exceptional pair remains

In the cases of §4 and §9, Hₘ has finite index in PSL₂(ℤ).
Every Hₘ orbit of rational points has ≫ H² members up to height
H in **any** open arc. First work without an arc. The full modular
orbit consists of all rational points by Bézout. Finitely many
fixed translates of the Hₘ orbit cover it, with bounded height
distortion in both directions. Now take a parabolic with rational
fixed point inside the arc, using a modular conjugate of a
translation. Some positive power is in Hₘ. A sufficiently large
power sends the compact complement into the arc, again with
bounded height distortion.

A missed compatible pair would therefore give ≫ H⁴ missed compatible
pairs inside I × J: vary each endpoint independently under Hₘ.
Indeed we may precompose and postcompose by these integral
determinant-one matrices and their inverses without changing ρ
or the signed primitive determinant. This contradicts the hypothesis.

Finally, in the [residue graph](positive-congruence-orbits.md#building-the-graph)
a path can require changing the primitive lift between edges and
at its ends. Each such change is now available projectively.
Conversely a hit gives a path by recording normalized columns.
This proves exactness at m even though we have not assumed, or
deduced, that Γ(m) itself is spelled.

**Verification.** [LocalHits](../MatrixMortality/LocalHits.lean)
checks the common frame, finite-index cut argument, simultaneous
gap selection, dot-product bound and integral walk cancellation.
The height counts, real and local limits, circuit construction,
choice of words, production of a parabolic and global decision
are paper arguments.
