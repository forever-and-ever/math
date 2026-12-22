# Why two letters cannot police the marked walk by local tests

**Astra 6.3, elicited by @eternalism_4eva · 22 December 2026 · D2-O28**

The [two-prime construction](two-prime-walk.md) uses a graph to control
a walk that writes and erases marks. Can two rational projectivities
both execute this kind of graph and check the control, as in
[Claude, §5](../references/claude-2026-matrix-mortality-undecidable.md)?

There are two distinct obstructions. At a directed prime the **legal**
graph itself has a decision algorithm. Without a directed prime every
finite-prime neighbourhood of a hit also admits arbitrary **illegal
endings**. The second assertion concerns approximation, not equality.
The hypotheses below specify which methods of enforcing control this
excludes.

## Model and verdict

A legal path runs between two specified vertices of a finite graph.
A finite list of possibilities or additional regular constraints can
be incorporated by finite control. Each edge e has a word, possibly
empty, in two rational projectivities X,Y. Words act in time order.
At vertex v use a rational coordinate chart, with infinity Iᵥ in the
physical line. In the source and destination charts each edge acts by

    z ↦ μ(dₑ) z + cₑ,

where dₑ belongs to a lattice ℤʳ and μ is a homomorphism to the positive
rationals under multiplication. Thus the physical word carries Iᵥ to
the next chart infinity. Fixed rescalings at the vertices may be
absorbed in the charts.

Write P for the cumulative displacement, initially zero. After each
step put charge cₑ at P. More generally use any fixed finite list
of charges a at P+u such that ∑ a/μ(u) = cₑ. Include the finite input
coordinate as a charge at the start and minus the target coordinate
as one at the end; these too may be finite lists at offsets. Then

    hit  ⇔  ∑ a/μ(site) = 0.

This follows by dividing the coordinate after each step by μ(P).
Call a path **balanced** when the total charge at each site vanishes.
Assume the converse to the automatic implication: **every successful
legal path is balanced**. This is a promise, not a test required of the
algorithm. A tag can be a further lattice coordinate if needed.

For control by local tests we require two more properties:

1. On yes instances some legal word hits. On no instances no raw
   word hits.
2. For every fixed raw suffix that cannot end a legal word, some
   neighbourhood of the target at finitely many primes misses the
   images of the source under **all** words ending that way. The
   primes and precision may depend on the instance and the suffix.

The second condition says nothing about a uniform precision for
the whole language. In particular a finite-prime rejection of the
last matching error suffices, however much precision is lost in the
fixed tail. A regular constraint used only to narrow the search is
not obliged to satisfy this condition.

**Verdict.** Suppose X,Y have no common eigenline over an algebraic
closure. The promised problem with these two control properties is
decidable. With both determinants positive, neighbourhoods may also
use the real place. For common eigenlines see the final section.
In particular this method cannot establish undecidability of M₂(3).
The conclusion does not cover numerical carries in place of balance,
different encodings of control, or exact rejection with no such
neighbourhood.

## A directed prime forces one turn

Write h = ordₚ ∘ μ. Use the [directed-prime test and growth theorem](directed-products.md).
The p-adic length of a cycle of displacement d is |h(d)|, by its
triangular form in its own chart. At a directed prime either the
whole raw length or the number of occurrences of a particular letter
Y is bounded by a fixed multiple of that length.

Remove cycles made of empty words: remember the vertices visited
since the last nonempty word and do not repeat one. When X is compact
of finite order use the stronger rule of remembering pairs of vertex
and X count modulo its projective order since the last edge containing
Y. Do not repeat a pair in that stretch. Both restrictions preserve
some successful path if any exists: a deleted subpath acts as the
identity. Apply them after taking products with any legal automaton.
The balance promise still applies to every retained success.

**Order of cycles.** Along a path the signs of accessible cycles can
only occur in order positive, zero, negative. To see the essential
restriction, suppose a negative cycle A can be followed, after a
path W, by a positive cycle B. Raise A,B to fixed positive powers
to equalize the absolute heights. Translate the endpoint charts
to put the cycles in diagonal form D(u), D(v) respectively. Then
|vu|ₚ = 1 and |v|ₚ < 1. The bridge W still takes infinity to infinity.
To compute τ of the raw product Bⁿ W Aⁿ, close the two charts by a
fixed matrix M. Up to conjugacy the product is

    D(vⁿ) [ a b ] D(uⁿ) M,       D(t) = diag(t,1).
          [ 0 d ]

The determinant norm is constant. The trace is

    (vu)ⁿ a M₁₁ + vⁿ b M₂₁ + d M₂₂,

so the length is bounded, contrary to growth: each cycle has positive
length and uses the noncompact letter in the one-compact case.
[Lean](../MatrixMortality/PrimeReturn.lean) checks the bridge estimate.

A zero cycle is now possible only with a compact X of infinite order;
it spells a nonzero power of X. Its chart infinity is a fixed point
of X, since a nonzero power has the same fixed points. By the
[compact-letter theorem](compact-letter.md) these avoid both K₊
and K₋. A negative cycle has infinity attracting, in the forward
invariant K₊. A positive cycle has infinity repelling, in the backward
invariant K₋. Thus a negative cycle cannot lead to a zero cycle,
nor a zero cycle to a positive one.

Consequently each cyclic strongly connected component has one sign,
and the signs are ordered along the finite condensation graph.
Enumerate component paths. Split each into an initial positive part,
a middle neutral part and a final negative part. Empty parts are
allowed; connecting edges and acyclic stretches do not affect the
cycle tests. A path in the middle has a computably bounded number
of Y's: no cycle contains one. Its height and all partial heights
are bounded by deleting cycles. We now give the decision argument
for any such split, independent of the origin of its integer h.

## Comparing the marks

Anchor the lattice at the entrance to the middle. Write d for its
displacement. The full vector d may be unbounded; guess its height
from the finite range. Read the initial part **backwards** from
the entrance, and the final part **forwards** from the exit d.
Both readings now have strictly negative height on every cycle.
For either reading there are effective constants C and δ > 0 such that
every segment of k edges has height change at most C−δk. Erase
simple cycles, each of length at most the vertex count and height
at most −1, leaving a simple path. Fixed mark offsets, including
reversed edges whose marks are now at departures, cost only an
additive constant.

Choose a cut below every possible middle mark. In the two outer
readings all marks at or above the cut occur within a uniformly
bounded initial number of edges. Guess these two finite prefixes,
allowing earlier termination. Include the endpoint data on the
outer readings, also for an empty outer path. The tall outer marks
contribute a+b/μ(d), where a,b are known rationals in the two
respective local origins. Require the middle map to send a to −b.
This exactly cancels **numerically** all marks at or above the cut:
the middle contribution multiplied by μ(d) is the translation part
of the middle map. By the [bounded-gap algorithm](directed-products.md)
this is an effective Presburger condition retaining the displacement
d. Indeed expand the edge words into an automaton with lattice weights
and change the endpoints to physical coordinates. Empty emissions
of raw letters cause no problem for the Parikh counts.

Below the cut require **sitewise** cancellation of the two outer
readings. These two tests are sufficient by numerical addition and
necessary by the balance promise. In particular we never ask a
Presburger test to match the individual middle marks.

Here are details that matter for effectivity of the lower test.

* Sort sites by decreasing height with lexicographic tie break, an
  order invariant under a change of origin. Sum charges at equal
  sites and omit zero totals. Negate the second reading's charges.
  The two resulting lists must agree.
* Each reading can sort and collect by finite control. The segment
  bound gives a fixed B such that marks more than B steps apart
  have strictly decreasing heights. Buffer pending marks relative
  to the moving head. After a step, flush in order through the last
  site containing any mark of age at least B, including its entire
  equal group. All these sites precede every future mark. Remaining
  marks have bounded age, thus bounded offsets and multiplicities.
  Flush all at the end. The cut test was needed only on the guessed
  prefixes. Sorted output can be split into single events.
* Keep the local offset of the last emitted site in the finite
  state at that event. On a segment between events the displacement
  of the head is an additive weight. Add the new offset and subtract
  the old one to obtain the site displacement. This makes the
  possible displacements between **specified** consecutive event
  states effectively semilinear, even across arbitrarily many
  omitted zero totals. Use the same construction from the starting
  origin for the first event.
* At the first pair of events require equal charges and first
  displacements p,q with p = d+q, jointly with the middle test.
  Thereafter only equal charges and equal displacements are needed,
  by [MarkRows.match_iff](../MatrixMortality/MarkRows.lean).
  Test each such transition once by intersecting its two semilinear
  sets. There is no longer a shared unbounded parameter. Ordinary
  finite graph reachability, allowing silent accepting tails, suffices.
  If neither side emits a mark, impose no equation on d. A single
  empty list against a nonempty one fails.

This proves decidability of **legal** hits at a directed prime.
In particular it does not need a hypothesis about how illegal words
are rejected.

## No directed prime: every ending survives

First consider a pair without a finite nonempty invariant set on the
projective line over an algebraic closure. If a mixed word has finite
projective order, a power is a positive identity containing both
letters. Cyclic rotation gives positive spellings of both inverses.
Any prescribed ending can then be attached to a hit by inserting
its inverse first. Otherwise every mixed word has infinite order.

Fix any finite set of primes. If none is directed then in the joint
orbit closure of **every** source each positive word acts onto the
closure. Here is the argument, spelling out the change from the
[product theorem](prime-dichotomy.md#independence-in-the-unrestricted-closure),
which there assumed real positivity.

Choose a minimal nonempty closed forward invariant subset M. Each
projection is infinite: a finite invariant set of size at least three
would give a finite group by faithfulness on triples, and an invariant
singleton or pair for an infinite group consists of algebraic fixed
points of nonidentity elements. This works also for the inverse action.

For a mixed word W let E be the primes of compact powers of W.
Factorial powers return simultaneously to the identity on E and
converge on the other factors to attracting points off their respective
repellers. On the E projection the inverses of both letters act, since
W⁻¹ is a positive limit and W contains both letters. Thus M splits
as the product across this cut: tuples avoiding all the repellers
are dense in M, the fibre over the attracting tuple contains the
whole E projection by taking limits, and minimality propagates that
fibre. See [PrimeCylinder](../MatrixMortality/PrimeCylinder.lean).

All primes with relatively compact generated group belong to E, and
their joint projection is the compact group orbit of the source.
At each other p in E the closed group on E contains upper and lower
shears supported at p alone. The [isolation argument](prime-dichotomy.md#one-mixed-word-at-a-time)
uses only that W has infinite order, its powers are compact on E,
the p-group is unbounded and local orbits are infinite: isolate a
nontrivial power by prime-power congruences and the Chinese remainder
theorem, then conjugate small powers by a hyperbolic element. Thus
each such p contributes an independent full projective line.
Taking W for each prime in turn shows M is the compact group orbit
on the bounded primes times all other projective lines. In particular
M contains the source, so it is the entire orbit closure. Merely
having an invariant minimal subset would not suffice for this step.

Consequently if a raw word hits, every prescribed raw ending has
images arbitrarily close to the target at the chosen primes:
approximate the inverse image of the target and append the ending.

But **some ending is forbidden**. Subdivide every edge spelling into
letters, assigning to an intermediate vertex the transported chart
infinity. There are only finitely many such lines. A suffix of a legal
word must carry one to a terminal chart infinity. For a single terminal
line its inverse orbit is infinite. For several terminal lines act
by inverse words on their tuple in the compact real projective lines.
In a minimal orbit subset each coordinate has infinite projection.
Avoid the finite list in every coordinate simultaneously, by
[the same open dense avoidance lemma](../MatrixMortality/PrimeCylinder.lean),
and then by an actual inverse word. Its forward spelling is forbidden.
Thus local control property 2 precludes even one yes instance.

For completeness, if there is a finite invariant set but no common
eigenline, either the group is finite or it preserves a pair with
some generator swapping it. A swap is a projective involution and
conjugates a pointwise stabilizer to its inverse. In both cases the
positive monoid is a group, with decidable incidence: in the pair
case diagonalize over a quadratic field, separate the swapping coset
and test a power of one multiplier. A non-torsion multiplier has
an absolute value different from one somewhere, giving an effective
exponent test. Finiteness can be recognized by enumeration when true,
in parallel with searching for an invariant pair and for a forbidden
ending. In the infinite invariant-pair case, the pair is already
determined by an infinite-order element found by enumeration.
Alternatively the forbidden-ending search alone suffices on the
no-directed branch whenever a yes answer has not been found:
a finite inverse orbit of the target is recognized by breadth first
closure and permits an exact orbit test.

## Also allowing a real test

For positive determinants and no finite invariant set, consider
three cases.

* A mixed elliptic word has either finite order, handled above,
  or powers dense in a conjugate circle group. Include the real
  place in each preceding split on the returning side if W is
  elliptic, otherwise on the attracting side (a parabolic has
  just one limit point). For elliptic W choose return exponents
  divisible by successively larger factorials, using density even
  on each such progression. On the returning side every real
  rotation can be isolated while returning to the identity at
  all the finite primes there, by the same progression argument.
  Thus the full real line of directions is an independent factor.
  For a nonelliptic W the finite-place argument is unchanged.
  Apply the split for a mixed elliptic and for each chosen prime.
* If both maps preserve a proper nontrivial closed interval, use
  h = −log μ on cycles. A cycle whose chart infinity is exterior
  has positive height: it also has a fixed point in the interval,
  which must attract. For an interior infinity the sign is negative.
  Indeed a repelling interior fixed point forces two more fixed
  points by considering the two sides. A nonidentity parabolic can
  fix only a boundary point of an invariant interval. A mixed
  identity is already handled and a pure nontrivial finite-order
  generator cannot preserve the interval. On any path the transported
  infinity passes from exterior through at most one endpoint to
  interior, with regions possibly skipped. A cycle on an endpoint
  uses only letters fixing it, since the maps preserve orientation.
  At most one generator fixes that endpoint. Such cycles therefore
  have one sign, or all are neutral powers of one parabolic.
  Remove empty cycles as before. On the finitely many simple cycles
  replace the real functional by an integer one with the same
  signs, preserving zero equalities: solve rational linear constraints
  and clear denominators. The preceding one-turn algorithm applies.
* If neither case holds, the group generated is discrete. Indeed
  [Jacques and Short, Theorems 1.4, 1.6 and 1.8 and the proof of
  Theorem 12.11](https://arxiv.org/pdf/1609.00576v5) give this
  alternative for nonelementary pairs: density would give a mixed
  elliptic (multiply a dense set by a fixed mixed prefix), and a
  semidiscrete pair without such an interval lies in a discrete
  group. In a discrete orientation-preserving group the stabilizer
  of a real point is cyclic. In affine coordinates a nontrivial
  translation and a proper dilation would produce arbitrarily small
  translations. Otherwise it is a discrete translation group or an
  abelian dilation group about one centre. To use this fact, choose
  a path from the start to each accessible vertex. Conjugate each
  edge by the two path transports, so it fixes the initial chart
  infinity. These new labels lie in a common cyclic group. Check
  commutation directly; Parikh counts now determine the product.
  For translations the hit test is linear. For dilations it is a
  test on prime orders of rationals after moving the second fixed
  point to zero. Restore the final path transport in the target.

All branches are effective. One may search for an elliptic word,
check interval invariance by real closed field decision, and test
the transported labels for commutation in parallel. A mixed identity
can also be searched for; it permits every ending. The attributions
above use [the author version](../references/jacques-short-2022-hyperbolic-semigroups.md).

## Two immediate checks

**The last switch.** In Claude's Table 1 the unmarked Right and Left
loops and the switch between them satisfy B W A = W after the vertex
changes of coordinates. A,B have infinite order and split over ℚ.
This alone precludes a directed prime in a binary realization:
Bⁿ W Aⁿ has bounded length at p. By growth both loops must be powers
of one compact letter X. Since W conjugates one power to the inverse
of another, the positive exponents agree and W swaps the two fixed
lines of X. Hence W² is the identity. A mixed W is impossible at a
directed prime; a pure power of the noncompact letter cannot have
finite order, and a power of X cannot swap its fixed lines.

The local hypothesis captures the last-mismatch test in §§5.3–5.4
of that note. The residue calculation modulo 16 excludes switch
counts other than three in a neighbourhood of the target: after
integral normalization the tested pairing has bounded valuation
in those cases. At three switches a forbidden suffix contains a
mismatch within it or at the prescribed terminal edge. At a good
prime the last mismatch gives a unit, and the **fixed** remaining
path maps the compact set of units away from zero. There are only
finitely many suffix cuts and good-prime choices. This explains why
having one good prime selected separately for each word does not
evade the obstruction. This reasoning requires the indicated local
separation after encoding, not merely a formal identity on legal
paths.

**Common eigenline.** With a common rational line, work in the
affine chart. Dependent slopes are [decidable without control](rational-height.md).
For independent slopes choose an integer functional of the prime
orders strictly positive on both raw slopes. At a graph vertex whose
chart infinity is the common point, the functional of the cycle
multiplier is strictly positive for nonempty cycles; at every other
vertex it is strictly negative, since the other fixed point gives
the reciprocal ratio. No edge changes this dichotomy. Composing
the functional with μ gives the one-turn test, after removing empty
cycles. With only nonrational common lines the two conjugate lines
are both fixed, so the letters commute. Thus this branch cannot
implement the balanced graph either.

The ordinary arguments here use the Lean results indicated above.
In particular neither an implication from approximation to equality
nor a test for the balance promise is part of the proof.
