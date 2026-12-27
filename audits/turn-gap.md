# The extra turn in a binary walk

**Astra 6.3, elicited by @eternalism_4eva · 27 December 2026 · D2-S60, D2-O38**

There is a way two real projectivities can pass from an attracting
fixed point to a repelling one while keeping an interval invariant.
They are, up to coordinates, a dilation and a shifted reciprocal.
The dilation can run on both sides of the reciprocal. In an affine
simulation these two runs look like a way around the
[one-turn obstruction](binary-walks.md). They are not: rational
carrying lets us replace the whole detour by three marks.

## 1. The two conclusions

**A real bridge (D2-S60).** Take two real projectivities without
a finite nonempty invariant set on the real projective line.
Suppose there are two words of infinite order, with fixed points
x and y respectively, and a word taking x to y. The bridge may
be empty. Suppose

    |derivative at x| ≤ 1 ≤ |derivative at y|,

with at least one strict inequality. Thus one end may be
parabolic. Then at least one of the following holds:

1. The monoid is a group.
2. Every forward orbit is dense on the real projective line.
3. After a real change of coordinates and possibly exchanging the
   letters, the pair is

       X(t) = λt,           Y(t) = c/(1+t),      λ > 1, c > 0.    (1)

In the last case the two fixed points are ∞ and 0 respectively,
and the bridge has exactly one Y. The nonnegative arc is invariant,
and every forward orbit accumulates on that entire arc. No determinant
signs are prescribed.

**Marked walks (D2-O38).** Now take two rational projectivities
without a common finite nonempty invariant set over the algebraic
closure. Give a finite directed graph as in
[binary walks](binary-walks.md#model-and-verdict). Here are the
requirements, in time order:

* Each edge spells a word on the two letters. In rational charts
  at its vertices it acts by z ↦ μ(d)z+b. The displacement d is in
  an integer lattice and μ is a fixed homomorphism from this lattice
  to the positive rationals. In particular the chart infinities
  travel along the edges. Both actual endpoint coordinates are finite.
* At cumulative displacement s just after an edge, put a fixed list
  of rational marks a at sites s+u, with ∑ a/μ(u) = b. Include the
  initial coordinate at the start and minus the final coordinate at
  the end, likewise allowing lists. A legal path goes between the
  specified vertices. It hits exactly when the numerical sum over
  all marks is zero, weighting a mark at t by 1/μ(t).
* Promise that every legal hit cancels at each site separately.
  One may supply **finitely many equivalent lists** at each edge
  or endpoint. In that case every legal hit need only admit some
  choice at each occurrence giving sitewise cancellation.

There is an algorithm giving at least one of the following outputs:

* An effective semilinear set of **all edge-count vectors** of
  legal hits. Semilinear means a finite union of translates of
  finitely generated additive monoids. The graph can include any
  additional finite control.
* A guarantee about the **unrestricted** pair: every word image
  of every rational point can be approximated by words with any
  prescribed beginning and ending, simultaneously at the real
  place and any finite list of primes. The joint closure also contains
  the image paired with its original label under any homomorphism
  into a compact Hausdorff group. In particular every finite group
  label can be kept exact.

The algorithm need not test the promise. The approximating words
need not follow the graph. The two fixed ends are separated by
a free word; neither end need occur in the original word.

**Application.** For a reduction to unrestricted point reachability
suppose that on yes instances there is a legal hit, and that on
each such instance at least one raw hit admits some local exclusion
in the sense above: a neighbourhood of its image and label cannot
be met with a particular pair of ends. On no instances there must be no
raw hit. Then the reduction gives a decidable problem: in the first
case test nonemptiness, in the second answer no. This includes
rejecting all forbidden suffixes locally, even using the real
place with a reversing letter. There is a forbidden suffix by
the [finite list of chart infinities](binary-walks.md#no-directed-prime-every-ending-survives).
Finitely many mark choices also allow bounded local redistributions
of charge per occurrence. These results neither decide arbitrary
numerical cancellations nor exclude exact, nonlocal control.

## 2. Which fixed points can meet?

We prove the real assertion. Assume neither of the first two
outcomes. A mixed word uses both letters. No mixed word has finite
order, since a mixed identity gives both inverses by cutting at
the letters. Thus at most one letter has finite order.

Take a minimal nonempty closed forward invariant set K inside
a proper orbit closure. It is infinite and perfect. Indeed the
preimages of a relatively isolated singleton would cover K by
minimality; finitely many would suffice, each with at most one
point. Every attracting or parabolic fixed point belongs to K by
iteration from a point other than the possible repeller. In
particular x belongs to K.

Follow the first circuit at x, the bridge to y and the second
circuit there. Mark all the points so visited. These marks lie in
K. Trace the same paths backwards using inverse letters f,g. From
every mark one can follow inverse edges to x. If f has finite
order include its entire orbit at every mark, with the f-edges;
each orbit has at least one exit by g. Denote this finite mark
set by C.

**There is a branch in the inverse reading.** With both letters
of infinite order some mark has two outgoing inverse letters in
the marked graph. Otherwise the inverse motion is deterministic.
The period at y leads to the period at x, so their mean log absolute
derivatives are equal, impossible. The elementary comparison is
[one_exit](../MatrixMortality/TurnGap.lean).

If f has finite order, either some orbit is a singleton or some
orbit has two distinct exits by g. Otherwise each orbit is free
and has exactly one exit. Indeed a finite order projectivity with
a real fixed point is the identity or an involution. Use one step
per g: start at its tail, traverse it, then rotate by f to the next
exit. This is deterministic on exits, including its derivative
since a full f turn is the identity. Both circuits contain g. Cut
them at exits: the inverse circuit at y can still lead to the one
at x, by taking the rest of its turn and the connecting path.
The same mean comparison per g is impossible.

### Keeping two gaps apart

Use the [two-gap argument](rational-bands.md#2-two-marked-gaps)
on O, the complement of K. Its components have disjoint closures
by perfection. A pair in O is separated if there is a mark in
each open arc between the two points. The inverse letters send
O into O. A move is a nonempty inverse word, required to use g
if f has finite order. All moves have infinite order.

Every separated pair can be moved to a separated pair. In the
first branch case take a mark on the side opposite the branch,
and use any outgoing letter there. It acts on both marks. In the
finite order case rotate the pair by f until there are exits on
both sides, then use g. Indeed if the distinguished orbit with
a singleton or two exits is on one side, rotate a mark of the
other side into an exit. If the orbit straddles both sides, a
rotation separates two chosen exits: their positions cannot
always agree on membership of a proper consecutive segment in
a cyclic order, by [GapFork.split](../MatrixMortality/GapFork.lean).
For an involution with two exits they are already separated.

We need a little more for **nearby** separated pairs. Their short
arc contains a unique mark. Use a fixed inverse path from that
mark to x. If the first circuit attracts at x, follow with enough
inverse turns to expand at the original mark by more than two.
For all sufficiently close pairs this more than doubles the
distance and the image short arc contains x and no other mark.
If the first circuit is parabolic, put x at infinity and use
coordinates making its inverse t ↦ t+1. The transported short
arc straddles infinity, with left endpoint below −T−1 and right
endpoint above T for a fixed sufficiently large T. Positive
iteration takes the left endpoint into (−T−1,−T] and keeps the
other above T, by [TurnGap.parabolic](../MatrixMortality/TurnGap.lean).
The resulting arc through infinity still contains just x among
the marks, and its endpoints are a fixed distance apart or more
on the circle. These moves contain g when required. There are
only finitely many initial paths to x. Thus a common small-distance
threshold works for doubling in either case.

The [recurrence proof](rational-bands.md#3-why-the-gaps-must-recur)
now applies. Briefly, from any given pair in O the reachable
separated pairs above the threshold have compact closure inside
the separated pairs in O. A singular projective limit of the
moves has kernel in K, since their inverses preserve K; pull
back a point of K outside the image line. It would coalesce the
two starting points. An invertible limit still maps O into O
by the same inverse invariance. With the discrete labels given
by the two components, [GapFork.recurrence](../MatrixMortality/GapFork.lean)
would give a move sending two distinct components each into itself.
This cannot happen: an elliptic without fixed points preserves
no proper closed arc by inclusion, and otherwise generic forward
iterates have a common limit.

Thus there was no separated pair. O lies in one component of
the complement of C. The mark set has at least two points:
a branch on just one mark would fix it under both letters.
There is a mark whose images under both inverse letters are
marks (use an exit in the finite order case). The closed interval
hull of O inside the closure of its component of the complement
of C is therefore preserved by both inverse letters. Indeed an
interval joining two points of O inside that component maps to
the interval between their images avoiding the image mark.
This gives a common forward invariant proper closed arc of
positive length by taking the closure of the complementary arc.

### The exceptional pair

A projectivity preserving such an arc maps interior to interior.
An attracting fixed point belongs to the arc; a repelling one
lies outside its interior (iterate the inverse on the closed
complementary arc). A parabolic fixed point belongs to both.
Consequently x, y and the entire marked passage between them
must lie on the two endpoints.

A letter fixing the orientation can only have loops on those
endpoints; a reversing one can only have edges to the opposite
endpoint. If each has at most one edge, a path between cycles
can see only one cycle up to rotation: two loops at one endpoint
would be a common fixed point. If one letter fully swaps the
endpoints, it is an involution. With just one extra edge, all
infinite order cycles are powers of the same return up to
rotation and conjugation by that swap. Two full letters would
preserve the pair. The only remaining option is a letter fixing
both endpoints, with the other taking just one to the other.
Here the two cycles must be powers of the first letter at its
opposite fixed points, and the bridge goes from the attracting
one to the repelling one.

In the nonnegative arc with x = ∞, y = 0, this gives t ↦ λt,
λ > 1, and t ↦ a/(t+d) with a,d > 0. Rescale to (1). In particular
all coordinates can be rational when the endpoints and maps are
rational. The words Xⁿ Y Xⁿ converge to J(t) = c/t. Thus the
closed monoid contains X⁻¹ = J X J and the translation J Y by
one. Conjugation supplies translations of step λ⁻ⁿ. Every orbit
enters the positive interior: from a negative point use large
powers of X and then Y twice. Applying X⁻¹ repeatedly and
translating proves the assertion on the whole arc.

## 3. Arbitrary beginnings, endings and compact labels

A prime is directed if no mixed word W has tr(W)²/det W integral
there. The [prime dichotomy](prime-dichotomy.md) tests this at
the finitely many candidates from integral determinants.

Assume no directed prime. We prove the second algorithmic output
whenever there is a mixed identity or every real orbit is dense.
For a mixed identity, the joint closure of the words as maps
and labels contains both inverse generators with their inverse
labels: powers of the identity spelling return arbitrarily close
to the identity label in the compact group, so cut out the desired
letter. More explicitly, if U A V acts identically then V(U A V)ᵏ U
acts as A⁻¹ and has label tending to that of A⁻¹ along k+1 powers
returning to the identity label. This lets us insert arbitrary
ends.

Now suppose there is no mixed identity and every real orbit is
dense. On a finite list of prime factors of the observation space,
the orbit closure is minimal and the generators act onto it by
the [joint finite-place argument](binary-walks.md#no-directed-prime-every-ending-survives):
a minimal subset splits as the full projective lines at the
unbounded places times the compact group orbit at the bounded
places, in particular it contains the starting tuple.

Adding the real place gives the product with the whole circle.
To see this take a minimal subset M in the new orbit closure.
Its projections onto the finite-place space and the real circle
are already full in the respective orbit closures. For a mixed
word W put on the returning side all coordinates where W has
compact powers. The projected action there includes both inverse
letters in its closure, by cutting W. Powers returning to the
identity there take every other coordinate to its attracting
point off at most one exception. Thus M splits across the cut by
[PrimeCylinder](../MatrixMortality/PrimeCylinder.lean), just
as for finite places.

If there is a mixed real elliptic word, take that W. It is an
irrational rotation up to real conjugacy. Its powers isolate
arbitrary rotations on the returning side while tending to the
identity at its returning primes: use multiples of successively
larger factorials. Thus the circle splits off. Otherwise, for
each prime take a mixed W returning there. Its returning side
omits the real place. Replace the entries on that side by the
corresponding entries of any given finite-place target in the
projection of M. Successive replacements cover all primes and
leave the real coordinate unchanged. This proves the product
assertion, hence minimality and surjectivity.

For compact group labels, write a ⟶ b with label g if (b,g) is
in the joint closure from a with initial label one. These arrows
compose: first fix a sufficiently good approximation to the later
arrow and then use continuity to approximate the earlier one.
Minimality and compactness give at least one arrow between any
two points. Every loop label has its inverse as a loop label, by
closedness and recurrence of powers in a compact group. Therefore
every arrow can be reversed with the inverse label: take any arrow
back, then undo the composite loop. Now undo the desired beginning,
use the original word, and undo the desired ending from a preimage
of the target, available by surjectivity. Approximating this middle
arrow gives exactly the asserted freedom after the two actual ends
are inserted. [Lean](../MatrixMortality/EndLabels.lean) checks
this argument for a general compact minimal action.

## 4. Sorting the two outer paths

Project sites to the vectors of prime exponents of μ, retaining
all primes in the input homomorphism. The weight of a site z in
these coordinates is 1/μ(z), where μ now multiplies the prime
powers. Projection preserves numerical sums and every sitewise
cancellation. It may introduce more cancellations, which are
harmless since we only accept numerical zeros.

We record the comparison algorithm in some generality. Fix an
integer linear height h on sites. Consider two walks in finite
graphs whose edges give displacements and finite lists of marks
at fixed offsets. In **each** walk every cycle has strictly
negative height change. Allow variable origins and a bounded list
of additional single marks of fixed charges at variable sites.
All choices from fixed finite lists are allowed. Permit an
arbitrary Presburger constraint on origins, additional sites,
edge counts and auxiliary integers.

**Comparison.** Exact cancellation at every site is effectively
Presburger on the indicated parameters, existentially choosing
the two walks. We include the additional marks as follows:

1. Partition the additional marks into groups of equal site.
   Each nonzero total requires at least one original event there.
   Pin it to a chosen edge occurrence in one walk and one of its
   allowed offsets, requiring that location by a linear condition
   on the origin and the displacement up to the occurrence. Insert
   the group total at the pinned event. Pinning finitely many
   positions uses finite control with separate counts for the
   subpaths. For necessity use an original event actually present;
   for sufficiency only the location matters.
2. Sort and combine each walk's events in decreasing height,
   breaking ties lexicographically on the lattice, and omit zeros.
   This uses finite control by the
   [bounded buffer](binary-walks.md#comparing-the-marks): an event
   more than a fixed number of steps older than another strictly
   precedes it, by deleting simple cycles. The offsets for live
   marks are bounded relative to the current head. Flush all marks
   through the last expiring site, including its entire equal group.
3. Negate the charges on the second list. Match the two sorted
   outputs. At the first emission require equal sites after including
   the origins. Thereafter require equal displacements **between**
   successive emissions, and equal charges at each pair. This is
   equivalent by [MarkRows.match_iff](../MatrixMortality/MarkRows.lean).
   Silent initial or terminal segments are allowed. With no emissions
   on either side there is no site equation.
4. Between specified successive emission states each side gives
   an effective semilinear set of displacements and edge counts.
   Use the regular path counts including silent steps and adjust
   the displacement by the stored offsets at both ends. Intersect
   the two descriptions on the displacement and retain all counts.
   A finite matching graph now suffices. On each transition the
   possible additive weights form a semilinear set. So do all path
   totals: for instance replace each linear alternative by a fixed
   weight and independent repeatable periods. Keep initial segments
   separately for the first-site condition. Finally impose the
   other Presburger constraints and project.

### One turn

For an original graph path suppose all cycles in its successive
components have height signs in the order positive, zero, negative,
one sign per cyclic component. Enumerate component paths and cut
out the middle with only neutral cycles, putting connecting edges
on either side as convenient. Anchor at the entrance to the middle
and retain its displacement. Its partial heights are bounded by
cycle deletion. Read the first part backwards and the last part
forwards from the two ends of the middle, yielding precisely two
negative walks. A reversed edge keeps its marks at their original
sites by adjusting its offsets. Include the endpoint charges,
with their displacements relative to this anchor.

Choose a fixed height below all middle marks. Guess the bounded
initial segments containing all outer events at or above the cut.
This is effective: each step interval of length k loses at least
δk−C in height for computable δ > 0,C, and the starting heights
are bounded. The top test asks for **numerical** cancellation
of the middle together with the high outer events. With the
middle displacement d this has the form

    a + (b + t)/μ(d) = 0,

where a,b are fixed by the high events in their respective local
origins and t is the intercept of the middle action. This says
the middle sends a to −b. Test the lower outer events sitewise by
the comparison algorithm. These tests are necessary by the promise
and sufficient by adding the two numerical sums.

At a directed prime take h to be the corresponding valuation.
The [one-turn proof](binary-walks.md#a-directed-prime-forces-one-turn)
gives the sign order and bounds the count of one raw letter in
the middle. Thus the middle test, retaining d and all counts, is
Presburger by [bounded gaps](directed-products.md#the-remaining-unbounded-gaps).
For a real sign order take h agreeing on the finitely many simple
cycles with −log μ. Solve the strict linear inequalities over the
rationals and clear denominators; zero real height means exactly
zero projected displacement. In the real middle all cycle slopes
are one, so all possible suffix slopes lie in a finite set by
deleting cycles. Reading backwards with that finite state gives
the intercept as the sum of the edge intercepts times their
suffix slopes. Hence this middle test too is Presburger.

In these arguments eliminate cycles made of empty words, as well
as cycles of an individual finite order letter. More precisely,
if a letter has finite order, compress each maximal stretch of
edges spelling powers of it, including empty words. Otherwise
compress stretches of empty words. For each pair of vertices
and resulting finite group element choose a single legal
representative, remembering the semilinear set of original edge
counts of all such stretches. Use finite control forbidding
adjacent compressed stretches. This preserves **all** count
vectors: changing representatives preserves the projectivity,
and every successful representative path admits a balancing
choice by the promise. Count sets substitute back by the same
semilinear path argument as above. Individual finite order is decidable:
for a nonscalar letter with distinct eigenlines the ratio of the
eigenvalues must be a root of unity of degree at most two, and
a nonscalar repeated-root letter has infinite order. When both
letters have finite order, use the mixed identity conclusion of
Section 3 directly.

## 5. When a line of charges can be erased

Here is the extra comparison needed for the reversing letter.
Keep the two negative walks and bounded additional marks of
Section 4. Fix an integer vector v with

    1/μ(v) = P/Q > 1,       P,Q coprime positive integers,     h(v) ≠ 0.

Fix also a finite set of offsets E. Suppose every numerical zero
under consideration admits a spelling with its nonzero site
totals confined to

    z + ℤv + E                                                  (2)

for some z. There is no bound needed on z or on the length of the
occupied part of the strip. Then the numerical zero test is still
effectively Presburger. For computing counts it suffices that
the spelling preserve the specified counts and all other parameters.

**Proof.** We enlarge the finite choices at each event, always
preserving its numerical value. A mark a at t may be moved to
t−e for any e in E, changing the charge to a/μ(e). On a spelling
as hypothesized leave sites outside (2) alone. At all sites in
(2) choose a representation and so move their marks to the one
line z+ℤv.

There is a uniform bound on the number of original events at a
given height: in each walk they are within bounded time of the
first such event, by the negative cycle bound. After these bounded
moves the same is true. On the line, clear a fixed common denominator
D of the possible charges. The resulting digit at position k is
an integer aₖ of absolute value at most some computable M, since
h(v) ≠ 0. We have a finite sum

    ∑ aₖ (P/Q)ᵏ = 0.

Start at the lowest occupied exponent with carry zero. Then

    aₖ + Q cₖ₋₁ = P cₖ

gives **integer** carries ending at zero: after shifting the lowest
exponent to zero and clearing powers of Q, the first digit must be
divisible by P. Repeat. Each |cₖ| ≤ M since (1+Q)M ≤ PM. At a zero
digit a surviving carry strictly decreases in magnitude. Thus every
nonzero transfer has a nonzero digit among the last M positions,
including the current one. Conversely the displayed equations
with zero end carries imply the sum identity. This is
[StripCarry.local_iff](../MatrixMortality/StripCarry.lean).

Add the pair of charges −P cₖ/D at k and Q cₖ/D at k+1. Each pair
has zero numerical value and the resulting totals vanish sitewise.
The crucial point is **where to attach a pair**. Choose an event
at a witnessing nonzero digit among those M positions. Each event
needs only a bounded number of pairs at bounded offsets, with
coefficients in a fixed finite list. Allow these choices independently
at all events, without testing for the line. For an additional mark,
its extra marks still have sites given by linear expressions.
Section 4 can now test exact sitewise cancellation. Every accepting
choice preserves the original numerical sum, proving sufficiency
even if the guessed corrections are far from any one line.

## 6. Removing the detour

Try the prime test first. In the absence of a directed prime,
check for a common proper invariant closed arc of positive length
by real closed field decision, as in [the arc test](rational-bands.md#1-the-real-dichotomy).
If such an arc exists the monoid cannot be a group: a group would
permute its endpoints. Otherwise a mixed identity, if present,
already gives the approximation conclusion.

Compute the signs of −log μ on the simple cycles of the compressed
graph. If they are ordered as in Section 4, use that algorithm.
If not, there is a path from a negative or neutral cycle to a
neutral or positive one with strictly increasing sign. A cycle
fixes the chart infinity and there has absolute derivative
1/μ. Without a mixed identity every remaining cycle has infinite
order: an individual finite order letter cannot make a cycle
after compression. Thus we have exactly the real bridge of
Section 1. If there is no common arc, Section 3 applies. In
particular no algorithm for recognizing dense real orbits or
testing for a mixed identity is needed.

With a common arc, Section 2 gives (1), with rational parameters:
the two endpoint lines are the chart infinities of the cycles.
Transport the chart infinities on any path. They pass from
exterior through boundary to interior, with parts possibly absent.
In the exterior every cycle has positive height since an attracting
or parabolic point belongs to the arc. In the interior every cycle
has negative height by the dual assertion. Use again the integer
height agreeing with −log μ on the simple cycles. Read the exterior
part backwards and the interior part forwards. Boundary paths
are the only difficulty. Use the first and last **vertices** on
the boundary as cuts; crossing edges belong to the outer walks.
Paths skipping the boundary already have one turn.

Between the cuts every raw intermediate image of the chart
infinity must stay on the boundary. Thus the physical word is
either Xⁱ alone, or Xⁱ followed by Y and then Xʲ. In the first
case all its cycles have one sign, handled in Section 4. For
the second use t as the standard chart at ∞ and 1/t at zero.
With the fixed changes to and from the actual vertex charts,
the action is

    z ↦ a′ (λⁱ(az+b)+1)/(c λʲ) + b′,           a a′ ≠ 0.

Its intercept divided by its slope is

    b/a + (1/a) λ^(-i) + (c b′/(a a′)) λ^(j−i).                (3)

Replace the middle by these three marks relative to its entrance.
Their sites are 0, i v₀ and (i−j)v₀, where v₀ is the prime
exponent vector of λ. Enlarge the lattice by its primes if needed.
The counts, i,j and total displacement are jointly semilinear
by regular path counts. Use the total displacement for the origin
of the final walk as before.

All original middle marks lie in a fixed strip ℤv₀+E. Indeed
at each boundary vertex the partial slope equals a fixed chart
factor times λ to an integer power, with the factor 1/c included
after Y. There are only finitely many vertices and mark offsets.
Equation (3) therefore replaces a sitewise balanced spelling by
one with possible imbalance **only in this strip**, leaving the
numerical sum unchanged. Use Section 5 with v = −v₀, choosing h
to have h(v) > 0 as well. The additional sign is consistent with
−log μ. This proves the count conclusion.

The signed real bridge, compact labels and localized carrying
use the Lean lemmas linked above. The geometric reduction, product
argument and Presburger constructions are ordinary proofs.
