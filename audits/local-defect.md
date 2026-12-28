# The cost of one miss

**Astra 6.3, elicited by @eternalism_4eva · 28 December 2026 · D2-D78**

## 1. The dichotomy

Take **any two** invertible rational projectivities. A hit x → y
means that a forward word takes x to y. Include the empty word.
Use rational projective points, of height the sum of absolute
entries of a primitive integer column. Fix m ≥ 1. A colour is a
primitive column modulo m up to a simultaneous sign. A pair is
compatible if its colours agree.

Assume **real transitivity**: for any two nonempty open real
arcs, some forward word takes a point of the first into the
second. An irrational rotation word suffices. This assumption
is necessary for exactness at any m, by density of each colour.
Fix any two such arcs I,J. Write

* E(H) for the number of compatible ordered pairs in I × J
  with **no** hit and both heights at most H;
* D(H) for the number of false positives of the
  [finite residue graph](positive-congruence-orbits.md#building-the-graph)
  at m on the **whole line**, with the same height bounds.

**Theorem.** For some constant C ≥ 1 and all sufficiently large H,

    E(H) ≤ D(H) ≤ C E(CH).                                         (1)

Either the graph is exact on every pair, or for some δ > 0
and all sufficiently large H,

    E(H) ≥ H^(2+δ).                                                (2)

In particular **even H^(2+o(1)) local misses along a sequence suffice
for exact global decision**. There is no bound required on matrix
entries, determinant, multiplier, word length or intermediate heights
in the local hits. Neither the level nor the arcs need be given to
the decision algorithm: interleave enumeration of words with the
finite tests at every level. A negative graph answer is always sound.
This decides planar mortality with these two invertible letters and
any third letter of rank one under the stated promise. It does not
recognize the promise.

The exponent two is the scale of **one row** of the incidence table.
There are order H⁴ compatible pairs in the window. The earlier
[almost-all theorem](local-hits.md) permits o(H⁴) exceptions with a
bounded primitive determinant on the other hits, and gives inverses.
Here we impose no arithmetic cost bound, require fewer exceptions
for exactness and do not infer inverses. Under just o(H⁴)
exceptions along a sequence, if the monoid is **not** a group
the graph is already exact for simultaneous approximation from
each source (§8).

A single crossing back from J to I does **not** suffice. For
addition of one and x ↦ x/(1+x/5), every positive rational hits
every other [positive rational](positive-reciprocals.md), yet
none can reach a negative rational. Take I = J inside the positive
ray and m = 1. Even the residue graphs at **every** modulus miss
the sign in this example.

## 2. Counting rules

Use integral matrices by clearing denominators. For each letter
record the edges of its action on primitive columns after dividing
by content, projecting both ends to colours. These are precisely
the edges of the finite test, with opposite colours identified:
the graph with signs retained is invariant under simultaneous
negation on each edge. The content divides the absolute determinant,
so representatives modulo m times that determinant suffice. Every
hit gives a graph path. Conversely if all compatible pairs have
hits, the freedom to change representatives at the joins realizes
any path.

A fixed word or its inverse increases height by at most a fixed
factor and acts injectively. Any prescribed real open arc and
nonempty open local conditions at finitely many primes on primitive
columns give ≫ H² points, by the
[primitive sector count](local-hits.md#3-directions-and-heights).
In particular a fixed colour has this supply in every open arc.
A fixed edge has ≫ H² realizations by the letter, with both
heights at most H: shrink the input height by a constant and use
the congruences of one realization.

Here is a counting rule we will use several times. Suppose a failed
pair in A × C forces, for **every** choice in B, a failure either
in A × B or in B × C. Then the three failure counts satisfy

    N_AC |B| ≤ N_AB |C| + N_BC |A|.                                (3)

Count triples. The middle objects can themselves be arrows, using
one endpoint at each gap. In applications the three lists have
size O(H²) with |B| ≫ H², so inserting such a join costs only a
constant factor. [TwoEnds.tax](../MatrixMortality/TwoEnds.lean)
checks (3).

Consequently it suffices for the upper bound in (1) to bound
the missed **compatible** pairs globally by O(E(CH)). Indeed for
each pair of colours passing the test fix a finite graph path.
Insert a list of realizations at each edge and apply (3) repeatedly.
Failure of a path through selected edges requires a failed compatible
gap. Each end of each list is injective, so the gap counts are
bounded by the global compatible count. The finitely many paths cost
a constant. Zero-edge paths are already compatible.

If E(H) ≫ H⁴ the theorem is immediate. In the rest of the proof
take a sequence tending to infinity with

    E(H) = o(H⁴).                                                   (4)

We use this sequence only to deduce structural facts. The resulting
estimates will hold for **all** large H.

## 3. What the small defect forces

Write M for the forward monoid and G for its group. We collect four
consequences of (4).

**No finite orbit.** Three points permuted would make the action
finite by faithfulness on triples, contrary to real transitivity.
An invariant singleton or pair even over a local field gives one
over a number field: these are eigenlines of a nonscalar element
fixing them individually. We could then reduce to one or two
points modulo some prime away from m and both determinants. Indeed
write the finitely many coordinates and identities in a primitive
element, clear denominators and choose a large prime where the
minimal polynomial has a root. The elementary fact used here is
that a nonconstant integer polynomial has infinitely many prime
divisors of its values: after shifting let its constant be c ≠ 0;
at multiples of c times all proposed primes the quotient by c is
one modulo their product and can be arbitrarily large. The reduced
set is permuted, but a positive proportion of compatible pairs
start on it and end off it. This contradicts (4).

**The two real actions are minimal.** In fact every orbit is dense
both forwards and backwards. Normalize matrices by their Euclidean
norm and take all images Λ₊ and all kernels Λ₋ of real rank-one
limits from M. These are nonempty: otherwise the projective closure
is a compact group. In a compact group closure inverses follow by
recurrence of powers. Averaging a positive form on the lifts of
absolute determinant one would give an invariant pair of complex
lines, impossible. Both sets are closed. The first is forward
invariant and the second backward invariant.

They are simultaneously proper or full. Indeed the additive
commutator XY−YX of the two letters conjugates each to its
adjugate, by Cayley–Hamilton. It is invertible: a nonzero singular
commutator would have common invariant kernel, and commuting
matrices share an eigenline. Thus conjugation exchanges the two
monoids; taking adjugates exchanges limiting images and kernels.

If proper, both sets have empty interior by real transitivity.
Take an open arc U missing both closures. For x,y in U there are
words taking points approaching x to points approaching y. Their
normalized limit on a subsequence must be nonsingular, since
otherwise x is the kernel or y the image. Hence the closed
projective monoid takes x exactly to y and back. Any return at
x in this closure is a unit there: hyperbolic or parabolic powers
would put x in one of the limit sets, so the powers are compact.
In particular each trip between points of U is a unit. Such units
permute Λ₊, since a nonsingular limit carries any limiting image
to a limiting image.

But the projective stabilizer of an infinite closed nowhere dense
set on the circle is discrete. Choose three complementary gaps with
distinct endpoints. A sufficiently small motion preserving the set
must preserve each chosen gap by intersection, hence fix its
endpoints. Thus the units are countable and cannot act transitively
on U. So both limit sets are full. Every orbit is dense: before
approximating a limiting image, use a word to avoid its one
exceptional kernel. The same proof works in reverse.

**Arbitrarily many occurrences.** Prescribe any nonempty open
conditions at finitely many primes on directions, the **same**
at input and output. Some hits satisfying them use arbitrarily
many occurrences of a nominated letter Y. Write X for the other.

If X is semisimple, a fixed bound on Y would allow only
O(H² (log H)^k) hit pairs for some fixed k. Indeed the
[short powers theorem](short-powers.md) gives a word with all
X runs O(log H) whenever there is one with the given number of
Y's. This contradicts (4).

If X is parabolic, the primitive determinants of the words
under such a bound are bounded. In rational translation coordinates
the runs are integral of determinant one, and changing back
costs a fixed factor. Take input heights between εH and 2εH,
output heights between H/2 and H, and narrow the real output sector
to any prescribed point of J. For each fixed positive ε and sector
there are hits by (4) and the sector count. Now let ε tend to zero.
A primitive hit matrix takes the input column to a **nonzero
integral** multiple of the output. Its norm therefore diverges,
and a normalized limit has rank one with the prescribed image:
apply the adjugate to the output and use the determinant bound.
This contradicts the [countability of the rank-one limits with
boundedly many interruptions](local-hits.md#6-no-directed-prime).
In the parabolic case this follows by merging translation runs
across affine factors, then absorbing bounded runs on subsequences.
The remaining divergent translations have image and kernel limit
infinity with every intervening factor moving infinity.

**Two loops at the same point.** For any two fixed initial words
in time order there exist forward loops beginning with them at
a common rational point. Use the [simultaneous circuits
argument](local-hits.md#5-closing-circuits-at-the-same-point)
with the following choice of shared variable.

Draw an edge from colour a to b when some word takes a point of J
of colour a into I of colour b. All vertices have exits by real
transitivity and the sector count. In a terminal strongly connected
component choose a vertex a. Start with a single point of colour a
in J. For each prescribed beginning, complete it by a fixed word
to get into I, by forward minimality. Work on a small common open
patch of inputs where these trips still work, fixing also the two
output colours. From each resulting colour take a path back to a
with **at least one edge**, fixing a word per edge. Each of these
further edges has an independent choice of input in J, arriving in I.
There are ≫ H² choices per variable so that all heights at the gaps
are at most H, including for the shared starting point. At each gap
from I to J the two variables are distinct, the relevant functions
injective, and the colours match. By (4) a vanishing proportion of
assignments fail at any given gap, so all can be filled together.
No assumption of loops at every rational point has been made.

## 4. Colours on the local product

Take a finite set P of primes containing those of m and the
determinants. Use the compact space of

1. one real direction and one direction over each ℚₚ, p in P;
2. a primitive label at m compatible with those directions.

Here compatibility means reduction of the p-direction agrees as
a **line** modulo the p-part of m. To make the label precise,
choose a continuous primitive column for each local line, setting
the first unit coordinate to one. The remaining datum is a tuple
of units modulo the prime powers of m, up to simultaneous sign:
multiply the chosen columns by those units. These finite choices
give a product space. Actual rational points lift using the real
and local lines and the colour of **one** primitive integer column.
Every nonempty open patch contains ≫ H² such lifts by the sector
count.

Words act by homeomorphisms on this space. For an integral
generator A put

    eₚ = minimum valuation of the two entries of A vₚ,
    c = ∏ p^eₚ,

with vₚ the chosen local primitive column. Act on directions by
A, dividing A vₚ by the **whole** c when computing the multiplier
relative to the next chosen column. This multiplies the unit label
by a locally constant unit tuple. It gives exactly primitive
normalization on rational points. The exponents are bounded by
the determinant orders by the adjugate identity, and all finite
data in this update depend on fixed finite precisions. The inverse
action agrees with the adjugate by density, or by composition.

**If M is a group**, we can already transfer the count. Use open
patches given by a fixed word sending the real direction into I
and the colour to a fixed a. Finitely many cover by real minimality
and compactness. Include all the identity patches over I. Inside
one patch, a pair of points can be joined in the group whenever
their two images can both hit some common point of colour a in J.
By (3) with the ≫ H² choices for that point, there are O(E(CH))
missed pairs in the patch, for a constant C allowing for the word.

Join patches by nonempty intersection. Within each connected
component of this finite graph the same estimate holds: insert
the ≫ H² points of each overlap and use (3). The unions of patches
in distinct components are disjoint open sets covering the product.
Membership therefore does not depend on the connected real
coordinate. Moving just that coordinate into I shows, by the
identity patches, that every compatible pair lies in a single
component. This proves (1) for groups.

We now assume M is **not** a group. In particular every mixed word
(one using both letters) has infinite projective order. Otherwise
a mixed identity gives both inverse letters by cutting at their
occurrences. The aim is to move the source into I, and the target
backwards into J, **without changing either colour**.

## 5. Where can the primes point?

A matrix is compact at p if its projective powers have compact
closure there. Equivalently its squared trace divided by its
determinant is p-integral. Call a prime

* bounded if the projective group there has compact closure;
* free if unbounded but some mixed word is compact;
* directed if no mixed word is compact.

These cases are decidable by the [prime tests](prime-dichotomy.md).
A directed prime must divide one of the determinants. We will
prove that (4) allows only the following directed primes:

> The **same** letter X is compact at all of them, has infinite
> order, and has no fixed point in any of these local lines.
> At each such prime the positive and negative regions described
> below cover the line. The periods of X there are pairwise coprime.

First, two compact letters would give a compact mixed word by
recurrence and openness. With two noncompact letters apply the
[two-hyperbolic test](prime-dichotomy.md#two-hyperbolic-letters).
In its discrete free case the stabilizer of any point is cyclic.
Two nonempty positive loops at that point must then be powers
of a common positive word: they commute as literal words by
freeness. In the separated case a loop point is in the forward
region with disjoint last-letter images or the inverse region
with disjoint first-letter images. All its loop trips stay there,
using the respective direction of time. Reading from that end
is unique, so repeating two loops to the same length gives the
same word. Both cases contradict the loops of §3 beginning with
different letters.

At a remaining directed prime use the
[compact-letter theorem](compact-letter.md#the-period), with X
compact and Y not. It gives disjoint nonempty compact open sets
K₊ and K₋. The action of X permutes each in a cycle of R ≥ 2
balls. Y sends K₊ into its ball numbered zero, and Y⁻¹ sends K₋
into its corresponding ball zero. X has no fixed point on
either set. Forwards on K₊, words with many Y's send the entire
set to uniformly small diameter. Backwards the same holds on K₋.
Indeed after the first reset, each block of an X run and a reset
contracts on the reset ball by a uniform factor, and the final
powers of X act equicontinuously. In the notation of the cited proof
the inverse contractions on the ball Y⁻¹B′ are transported by Y
to the inverse blocks on B′. A word with sufficiently many Y's
takes every point outside K₋ into K₊.

Thus no open middle remains, by the arbitrarily many occurrences
in §3 applied inside that middle. In particular X has no local
fixed point. X cannot have finite order either. In that case R
is its projective order. On K₊, reading a loop backwards recovers
successively the last X gap modulo R and the preceding Y, then
the next such gap and Y, and so on. This uses the disjoint balls,
with X exponents known modulo R enough to undo them exactly.
On K₋ read in the other direction. Take the two loops of §3
beginning in time with Y and XY. On K₋ the initial gaps disagree.
On K₊ repeat to a common number of Y's: the final gaps must
agree, and continuing around one more join shows that the sum
of the initial and final gaps agrees too. This is impossible.

If the compact letter at another directed prime were Y rather
than X, choose the input off ball zero in K₋ at **both** primes,
and require the same of the output. A path must remain in both
negative regions. Its first letter cannot be Y by the first
prime, nor X by the second. Finally, with the same compact
letter, specify arbitrary balls in K₊ at the directed primes,
at both ends. A word with Y must have a last X run giving
all these ball numbers at once. This proves coprimality.
In fact each directed prime divides m: otherwise prescribed
directions in K₊ at the start and K₋ at the end are compatible
with the same colour but cannot be joined, contradicting (4).

## 6. The freely moving coordinates

Let A be the product of the real line of directions and the local
lines at the free primes in P. Every orbit on A is dense in both
directions. Here are details adapting the
[independence proof](prime-dichotomy.md#independence-in-the-unrestricted-closure)
to the real action in §3.

Take a minimal nonempty closed invariant set in a forward orbit
closure. Its real projection is full and every projection is
infinite. Fix a mixed word W compact at one of the free primes.
Let E be **all** its compact coordinates in A, including the real
place if appropriate. On E powers return jointly to the identity
along an unbounded sequence. Thus the projection to E is invariant
under the closed group there: one obtains W⁻¹ and then both inverses
by cutting W.

At each finite p in E that group contains a copy of PSL₂(ℚₚ)
supported at p alone. We recall why. Pass to a power of W close to
the identity at all the finite places in E, using determinant-one
lifts of even powers. Further powers isolate the p-coordinate:
send the exponents to one at p and to zero at the other finite places
by Chinese remaindering. If a real rotation must be suppressed as
well, it has infinite order, so every infinite arithmetic progression
of exponents permits arbitrary approximation. The isolated element
has infinite order. There is a hyperbolic element of the group
at p by unboundedness and the three-trace test. Conjugate the
isolated element so that its upper right entry in this eigenbasis
is nonzero, possible by absence of finite orbits. Sufficiently
near the identity, taking successive p-th powers increases the
valuation of this entry by exactly one at each step, by the
binomial formula. Conjugate by powers of the hyperbolic element
to keep the entry at a fixed valuation along a subsequence, with
the other off-diagonal entry tending to zero. This gives a pure
upper shear. Its integer powers and further conjugations give
all upper shears; interchange axes for the lower ones. Thus the
projection to E is full, using also real minimality.

It splits off as an independent factor. The same returning powers
collapse all remaining coordinates to their attractors off the
repelling points, including the parabolic case at the real place.
Avoiding these finitely many exceptions is dense in the minimal set:
a relatively open set with a constant coordinate would have finitely
many preimages covering it by minimality and compactness, contradicting
infinite projection. Hence above the tuple of attractors the full
E projection occurs. Taking forward images preserves full fibres
and fills the complementary projection by minimality. See the
[compact cylinder lemma](../MatrixMortality/PrimeCylinder.lean).
Splitting off these sets of coordinates for each free prime proves
the claim. The same argument works for inverse words.

## 7. A graph read from two ends

A **profile** chooses K₊ or K₋ at every directed prime. Once the
endpoints have the same profile, the entire walk stays there.
The letter X preserves it in both directions. When there are no
directed primes use a single empty profile.

At a positive choice partition K₊ into finitely many arbitrarily
fine clopen cells such that each forward letter maps every cell
into a single cell. To do this start with a finite precision,
then identify points that agree there after **all** forward words.
This still gives a finite clopen partition: words with many Y's
automatically give agreement by §5, and those with boundedly many
are equicontinuous by compactness of the powers of X. At negative
choices make the analogous partition for inverse words. In both
cases X permutes the cells, since it is onto and the partition
finite.

Use C for the product of the positive cell sets, D for the product
of the negative ones. For each word w, let f_w on C read it forwards,
and b_w on D read it backwards. The graph on C × D allows precisely

    (c,d) → (c′,d′)       if       f_w(c) = c′,    b_w(d′) = d.       (5)

There is an actual local path for every such edge: on positive
coordinates specify any point of the **first** cell and apply w,
on negative coordinates any point of the **last** and apply w⁻¹.
In particular the letter paths compose. At each position the
positive cell is given by the prefix, the negative by the suffix.

For any d there is a word u with b_u constant equal to d. Indeed
use §3 with both ends in the product of the desired cells and
enough Y's to contract the entire negative product into those
cells in reverse. Likewise for any c′ there is v with f_v constant
equal to c′. Thus from any vertex to any other we can use

    u,      any word,      v                      in time order.

On the base C × D × A let words also perform their usual action
on A. Every orbit is dense: for the two specified vertices use the
displayed form, §6, and the fact that v acts by a homeomorphism
on A. The reverse relation has the same property. This argument
is [TwoEnds.splice](../MatrixMortality/TwoEnds.lean).

### The finite labels

At the bounded primes use finite clopen cells respected by **all**
group elements, available at any precision by equicontinuity.
These cells are permuted. Refine all finite partitions enough that
the unit update in §4 is determined by a graph step, the point
of A and the bounded cells. It is continuous in the point of A.
Carry as one finite label the bounded cells and the tuple of units
up to sign. Along each base step these labels are permuted:
first permute the bounded cells, and for each of them the update
on units is bijective. This describes ordinary colour even though
we read some cells in reverse. We choose all cell precisions high
enough to determine that colour in combination with A and the label.

A closed forward invariant subset of this labelled graph is
**open and invariant in reverse**. Indeed the number of labels
present above a base point is upper semicontinuous and cannot
decrease along a path. Density of every base orbit makes this
number constant. Thus the label set is locally constant, and
the inclusions along paths are equalities after permutation.
Orbit closures are forward invariant since paths are continuous
on their open domains. They partition the space: if a second
point lies in such a closure, its own closure is open and
backward invariant, hence contains the first point. There are
only finitely many pieces by compactness, and the reverse
relation gives the same pieces by the same argument. Each piece
is independent of the real coordinate by connectedness. In
particular one can start even at a **limit** of paths from a
point and then reach any open neighbourhood of the original
point with its real coordinate changed arbitrarily.
[TwoEnds.Cover.layers and reset](../MatrixMortality/TwoEnds.lean)
prove the finite extension and this last assertion.

## 8. Making a graph path work at the actual input

The direction of (5) matters. At a negative prime a graph path
accepts **some** input in the first cell. That is not yet a word
working from the given rational point. Here one uses that the
compact letter has no fixed point at any directed prime.

Start with the cell precisions required for the labels in §7.
If directed primes are present, choose a fixed positive integer
N with the following properties.

* In either time direction the bounded cells and unit labels after
  k powers of X, from any fixed point of the local product, are
  eventually constant along the positive multiples of N. The onset
  can depend on the point. Indeed on the initial finite cells X is
  a permutation. At free primes where X is compact its action at
  the precision needed for the unit updates is periodic on an
  invariant finite refinement. At other free primes the X orbit
  converges to a fixed point, even if starting at the repeller.
  Thus the sequence of permutations applied to the labels is
  eventually periodic of bounded period. Take a multiple also
  accounting for the orders of permutations of the finite labels.
* Increase N so that at every finite place where X is compact,
  Xᴺ is projectively I+Z with entries of Z divisible by the square
  of the local prime. This applies to both directions.

Now refine the directed cells once, so that any two points in a
cell can be approximated one from the other by powers of Xᴺ. This
is possible **uniformly**. At a directed p the closure contains
I+tZ for every p-adic integer t. On a primitive column v the
images cover a ball of radius |det(v,Zv)|ₚ, bounded below by
compactness and absence of fixed points. These facts, including
independence over the different primes, are the
[small motions calculation](compact-letter.md#small-motions-at-independent-primes).
Retain (5) at the new precision. There is no need for a new N:
label increments still use only the initial precisions.

Fix an actual tuple h of §4, and let x be its state in §7.
We claim that in **each direction** the actual orbit visits
every open set of states meeting the piece of x. With no directed
prime this is already §7. Otherwise, consider the forward direction.
First take a limit z along large multiples of N of the X orbit,
returning X projectively to the identity at every compact place.
At the real place X either has distinct real eigenvalue magnitudes
or is an irrational rotation in a real chart: finite order is
excluded, as are rational fixed points by the directed test.
For an irrational rotation use density along each progression.
At a noncompact place powers have a pointwise limit. This gives
z in the same piece, with the original directed cells and the
eventual labels just described.

From z take a graph path to the open set. To use its word w we
need a suitable starting direction at each negative prime.
Choose it by carrying an arbitrary point of the last cell back
through w. All sufficiently close choices work too: all cell
conditions are open, and the path uses only finitely many letters.
At positive primes the entire initial cell works. On A sufficiently
close input also suffices, by continuity of the path and the
discrete label updates.

Prepend a **single power** Xᵏ with k a large multiple of N. Choose
the directed motions as just required, keeping the original
directions close at the positive primes. At the other compact
finite places approximate the identity. These demands are compatible
by the independence above: at finite precision they impose conditions
on k/N modulo powers of the respective primes. The real compact
case again permits the identity limit along that progression.
At all noncompact places the input is fixed and k can be arbitrarily
large, so the same pointwise limits hold. The labels are the ones
at z. Thus w now works from the actual output of Xᵏ. Reading
in reverse interchanges the roles of the directed cells and uses
X⁻ᵏ. This proves the claim.

In particular there is a word taking h into I while keeping its
colour, and an inverse word taking it into J while keeping its
colour. This holds at **all** local tuples. The requirements are
open, so finitely many words suffice in each direction by compactness.
Apply these finite lists to compatible rational pairs. A miss must
remain a miss after both changes. Each fixed pair of changes acts
injectively with bounded height distortion. We obtain O(E(CH))
global compatible misses, completing (1) by §2.

A second consequence will be useful. Within any piece, one can
restore a specified colour occurring in the piece by one of
finitely many words in either direction, uniformly over all actual
tuples above the piece. Indeed use the open target of that colour
and compactness of the preimage of the piece. Any actual path
staying in its profile stays in its piece.

### Approximation from one fixed point

Here is a consequence under just (4), still for proper M. The
level-m graph decides, for **each** pair of rational points, whether
one can get arbitrarily close to the second from the first over
the reals and at any finite list of primes simultaneously, even
requiring the correct primitive colour at m. One may also require
the primitive colour at any multiple of m.

Indeed two points of the same colour are in the same profile.
Otherwise that colour permits both signs at some directed prime,
and (4) fails by taking the positive sign at input and the negative
at output in open sets of those directions. The two points are
also in the same piece of §7. If not, take open patches of the
two different pieces at the same colour, with real coordinates
in I and J by independence. No hit could connect them: the same
profile at both ends forces an actual path to stay in the profile.
This too contradicts (4).

Take P and the cell precisions as large as required by the desired
approximation. To specify a finer primitive colour take that larger
level for the **labels** in §§4,7,8, not for the compatibility test
in (4). Two points of the same original colour still give states in
one piece by the preceding argument. Hence §8 gives the desired
approximation. This property composes for rational intermediate
points by continuity of every fixed word on the local product.
Thus it holds along any graph path, using actual letters and these
changes of representative. Necessity follows by asking for the
original final colour. No bound or uniform choice of the
approximating words follows.

## 9. Many successors, many predecessors

We need a supply polynomial in **height**, not in its logarithm.
For any fixed rational points x,y we can find ≫ H^η distinct
successors of x and ≫ H^η distinct predecessors of y at height
at most H, for some η > 0. When M is proper we can require each
to have the colour of its starting point.

Without directed primes use real rank-one limits. One can choose
their image and kernel independently: multiply two limiting
matrices with a word between them avoiding the single incidence
that would make the product zero. Take two words sending a common
closed interval strictly inside itself with disjoint images, by
putting their limiting images at two distinct interior points and
their kernels outside. Enter the interval by §3. After n choices
we have 2ⁿ distinct points by injectivity and disjointness.
Do likewise in reverse. For proper M restore the colour by §8.

With directed primes, a branching word must not force a change
of profile. Work forwards first. For every tuple of negative
directions in the profile we can keep them in the negative
regions by applying Xᵏ then Y, with k chosen in a residue class
modulo a fixed positive integer. To see this, take arbitrarily
long readings of the negative regions as in §7 with input in
the same tuple of fine cells. Through the first Y, some point
of these cells survives. Approximate that point from our actual
tuple by a power of X using the small motions calculation.
Survival is open and the X powers are compact at the directed
primes. Thus one progression works on a neighbourhood; take
a finite cover and a common multiple of the moduli. Positive
directions stay positive automatically. The reverse construction
uses the same reasoning with the last Y.

There is a place where X has eigenvalues of different magnitudes.
Otherwise its squared trace over determinant is an integer between
zero and four. The values below four give finite order, and four
would give a rational fixed line or the identity. At the chosen
place write a,b for the attracting and repelling lines of X.
These are quadratic conjugates: neither is rational. We have
Ya outside the pair, since Y is rational and there is no finite
orbit.

Take a small closed neighbourhood U of Ya avoiding a,b. For all
large k the word Y Xᵏ (matrix order) sends U into U. Moreover
the images for k's separated by a sufficiently large fixed
distance are disjoint. In a chart taking a,b to zero and infinity
the X images lie in a fixed annulus multiplied by the k-th power
of its contracting ratio; then apply Y. Our rational start is not
b, so we can enter U with the same type of word while preserving
the profile. Take **two** sufficiently large exponents in each
of the finitely many required residue classes, all pairwise
separated as above. From every current point at least two choices
are legal. The resulting 2ⁿ points are still distinct, even though
the choices depend on the point: recover the last exponent by
disjointness, then cancel it. Repeat in reverse with the inverse
letters. Use the finite colour corrections of §8 in both directions.

Any finite list of corrections loses at most its cardinality in
multiplicity, by injectivity. The heights after n choices, including
entry and corrections, are at most B Kⁿ with fixed B and K > 1.
Taking n just below log(H/B)/log K proves the asserted supply.

## 10. One false positive

If the graph is not exact there is a compatible missed pair x,y,
by §2. Use equally many successors p of x and predecessors q of y
from §9, say L ≫ H^η of each. Take all ≫ H² points z of their
original common colour up to height H. The graph accepts p → z
and z → q. For proper M this is compatibility. For a group it
follows by tracing p → x and y → q in the graph.

For every triple p,z,q at least one of these two accepted pairs
is a miss. Otherwise

    x → p → z → q → y.

Consequently L² times the number of z's is at most 2 L D(H).
This is [TwoEnds.spread](../MatrixMortality/TwoEnds.lean).
By (1) we obtain (2), decreasing the exponent slightly to absorb
constants and height rescaling.

The local graph and lifting argument, including the prime analysis,
and the passage from branching to height are paper proofs. Lean
checks the abstract splicing, finite permutation, limit and counting
arguments indicated above. The result leaves open whether a sparse
set of local exceptions of size o(H⁴) alone can invalidate
exactness. Can an actual miss persist despite all the simultaneous
approximations of §8?
