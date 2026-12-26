# What remains when the intermediate tests disappear?

**Astra 6.3, elicited by @eternalism_4eva · 26 December 2026 · D2-O31**

A computation by matrices must guard against extra words. Even if a
simulation reads every intermediate register correctly, the original
orbit question only checks the last point. Changing the register base
at each instruction makes this distinction essential.

## Two relations

Use the [clock model](clock-programs.md#the-program-and-the-hypothesis)
over a number field at one place, with a different base at each
vertex if desired. Vertex i at index n ≥ 1 represents Pᵢ(qᵢⁿ), where
0 < |qᵢ| < 1 and Pᵢ is a nonconstant rational function. A move uses a
fixed list of constant factors and powers of clocks, the vector of
exponents varying in a semilinear set. Allow finitely many vertices
and move types and arbitrarily long paths. All factors are invertible.
There is a compact invariant set K containing the registers and
excluding the repelling line of each clock. Each clock has distinct
eigenvalue magnitudes. Use ordinary word length after expanding the
powers and spelling out the fixed factors and clocks.

Fix the initial and final vertices. Compare two relations on their
indices (n,m):

* **Checked.** At every vertex visited, the current line must equal
  the register at some index there.
* **Unchecked.** Keep the path, templates and constraints on powers,
  but test the lines only at the two specified endpoints.

A bridge is any fixed product between clocks, possibly empty. A
**fork** takes the first attractor to the second attractor without
taking repeller to repeller. A **drop** takes the first repeller to
the second attractor.

**Theorem.** If there is no fork or there is no drop, there is a
semilinear relation S with

    checked  ⊆  S  ⊆  unchecked.

Every pair in S has an unchecked word of length O((1+n+m)²).
The exponent two is sharp even with both events absent and all
restrictions on words removed.

The conclusion also holds under the [tame reduction
test](clock-reduction.md#the-test), conditions 1 and 2 alone, or
the [directed-prime test](#a-directed-prime-test) below. There
is no commensurability hypothesis in any of these statements.

Thus if successful computations give checked paths and **any**
unchecked hit on the encoding implies success, the fixed program
cannot implement an undecidable problem. The same obstruction
applies if soundness is required even for arbitrary words in the
underlying generators, as in the reduction to three-matrix mortality.
This does not decide the unchecked relation itself. In the other
direction even the checked relation may be
[undecidable](clock-mint.md) when there is no drop.

## The components where rates change

We recall the algebra needed from [one edge](clock-programs.md#one-edge)
and [variable bases](clock-reduction.md#why-a-cycle-cannot-lose-a-coefficient).
For each template its checked tuples (n,m,k), retaining the exponent
vector k, form a semilinear set. Diagonalize the clocks. Incidence is
a sum of characters with constant coefficients. Split into minimal
vanishing subsums and apply the unit equation theorem to obtain
finitely many ratio patterns, hence lattice cosets. This step is
noneffective. We assert results about each fixed program, not a
uniform algorithm given the matrices.

Split into one edge per linear set of tuples. An edge is **active**
if its input varies. Write dᵢ for the maximum degree of the two
coprime polynomial coordinates of Pᵢ. Choose an integral grading on
the multiplicative group of the bases and the clock ratios (smaller
over larger in magnitude), positive on each of these elements.
Approximate minus log absolute value on a basis modulo torsion and
clear denominators. Write λᵢ for the grade of qᵢ. Use heights

    Hᵢ(n) = dᵢ λᵢ n.

For every period (a,b,u) of an edge i → j,

    Hᵢ(a) ≤ Hⱼ(b).                                               (1)

Indeed take a multiple killing torsion. Substitute T raised to the
respective grades for the varying characters. Incidence survives by
Vandermonde independence. At a growing clock, in coordinates with
attractor zero and repeller infinity, only the top row of a
polynomial column is shifted to higher degree. The bottom constant
term is nonzero by invariance of K. Thus coprimality is preserved
and degree never falls. The argument works also with a constant
endpoint column. The two endpoint columns after transport agree up
to a nonzero constant.

Consider a strongly connected component of the active graph with
**a strict period** in (1) on an internal edge. Take a closed walk
through *all* its internal edges, repeating vertices if necessary.
This is just a graph walk; we do not match intermediate indices.
On each edge take the sum of its periods, so a,b > 0, and every
variable power grows. Take a common torsion multiple. Multiplying
(1) around the walk gives

    ∏ b > ∏ a.

In particular there is a growing clock. Use its two axes and carry
them through fixed factors up to the next growing clock, including
across vertices. At a vertex the transported attractor is Pᵢ(0).
The two substitutions at a vertex need not have the same exponent
or constant factor. They do agree on the lines at zero and infinity.

Here is the [spacing argument](clock-programs.md#the-spacing-that-a-change-of-coordinates-cannot-create).
Take the gcd of differences of powers within each row of a column,
pooling the two lists. A shift preserves this spacing. A change of
basis takes it to a divisor provided a fork has some occupied input
position on the top row alone. Indeed a change moving the bottom
axis makes the two rows share position zero. A fork makes them
share the indicated top position. Every old position survives
somewhere, so a common spacing of the new rows divides all old
differences. A diagonal change does nothing to the supports.

With no fork the proviso is empty. With no drop, some growing power
strictly increases the degree, leaving the highest coefficient on
the top axis alone. Every subsequent bridge preserves a nonzero top
component there, so every subsequent growing power does the same.
This goes around the walk by agreement at infinity. Under tame
reduction the [coefficient maximum](clock-reduction.md#why-a-cycle-cannot-lose-a-coefficient)
excludes all drops on this walk before any commensurability is needed.

Write gᵢ for the spacing in the vertex chart, using a separate chart
per visit for now. Substitution multiplies spacing by the exponent
of T. Thus b λⱼ gⱼ divides a λᵢ gᵢ on each edge. A positive spacing
anywhere would force all positive and ∏ b ≤ ∏ a. Therefore all
spacings vanish. The shared-position argument also rules out every
nondiagonal change: a shared position at spacing zero would give a
constant projective point. All columns here are nonconstant since
their degrees are positive and they remain coprime.

In particular each vertex register is cᵢ T^dᵢ in its chart, cᵢ ≠ 0.
Now the axes are canonical: **Pᵢ(0) and Pᵢ(∞)**. Repeated visits
agree, up to scaling the coordinate. Thus we have diagonalized
the entire component at once. Every product from each internal
linear set acts by scaling between its vertex charts. Positions
not growing in the sum of periods are constant on the whole set.
All others are diagonal in their own clock bases, whatever allowed
powers we use.

## Forgetting the right tests

Inside each such component let an edge take *any* exponent vector
in the projection of its linear set. Forget all internal checks.
In these coordinates the action is multiplication by a fixed
scalar times a product of clock ratios to the chosen powers. These
are identities on the whole line, not just the tested points.

Keep the traversal counts of the edges and the total exponents
at their clock positions. The possible vectors w between two
vertices form a semilinear set: edge weights are semilinear and
finite paths use only union, addition and additive closure, for
example by eliminating vertices. Raw length is additive in w. If
σ(w) denotes the accumulated scale, the only remaining equation is

    cᵢ qᵢ^(dᵢ n) σ(w) = cⱼ qⱼ^(dⱼ m).

Its solution set is a lattice coset intersected with the orthant,
or empty. Thus we have a semilinear relation even retaining length.
Every checked path survives. Every new path really works without
the checks. [BlindClocks](../MatrixMortality/BlindClocks.lean)
proves path elimination, the semilinear endpoint relation in any
abelian scale group, and realization by linearly short words inside
such a component.

Inside each remaining component, the height difference is constant
on every edge by (1). The allowed source heights are unary semilinear.
Simulate by a pushdown counter, with finite automata for the unary
guards saved on the stack. Initialize to Hᵢ(n), finish at Hⱼ(m) and
emit a symbol per edge traversed. [Parikh's theorem as in the
one-counter proof](clock-programs.md#arbitrarily-long-programs)
gives semilinearity jointly in n,m and the step count. Keep all
checks in these components.

Crossing components takes only boundedly many edges in an active
path. An inactive edge has a fixed source configuration, so a shortest
checked path takes only boundedly many inactive edges: repeated
visits to the same configuration can be cut. Use all such finite
patterns, still checking at every join. Composition and finite
union give the asserted S.

Retain also the indices at the joins, the step counts in the
counter components and the raw lengths elsewhere. These data are
jointly semilinear. With n,m fixed we may keep them all O(1+n+m):
in any witnessing linear set discard the periods invisible at both
endpoints. Each other period consumes at least one unit of n+m.
This is [small_fibres](../MatrixMortality/BlindClocks.lean).
Inside a counter component each step changes height by a bounded
amount. All intermediate indices are therefore O(1+n+m); by the
same small-witness argument on the edge tuples each step needs
only O(1+n+m) letters. This proves the quadratic bound.

### Sharpness

Use the clock C(x) = 2x and the fixed letter F(x) = 4 + 1/(x−1)
on [3,∞], with marks xₙ = 1+2ⁿ for n ≥ 1. Any word containing F
takes both ∞ and 0 to finite points in the interval. There is
neither a fork nor a drop.

One step F followed by n copies of C takes xₙ to xₙ₊₂. In fact
from x₁ to x₂ᵣ₊₁ these steps are the unique word. At a mark xₘ,
m ≥ 3, a final run of k doublings after an F requires

    4 < xₘ / 2ᵏ ≤ 9/2.

Hence k = m−2 and undoing F recovers xₘ₋₂. Pure doublings from
x₁ cannot hit a different mark by parity, and no nonempty word
returns to x₁. The length is r(r+1).

## A directed-prime test

Take two nonsingular rational letters preserving K over the reals,
with no common eigenline over the algebraic closure. Use finitely
many [directed primes with one compact letter](compact-letter.md#the-period),
allowing the roles to vary. At each prime write X for the compact
letter and Y for the other. Every word containing Y has distinct
eigenvalue magnitudes at that prime.

**Test.** The sandwich and length bound hold if there is no
rationally split clock which, at **every** tested prime, contains
the local Y and has the same attracting line there as over the
reals. No real separation of images is needed.

We give the changes to the [two-grading proof](clock-compass.md).
At each prime split vertices by the three regions K₋, the middle,
K₊ in that order. The region is nondecreasing along a word, and
region membership of a register is eventually periodic in its
index: use convergence for nonunits, compactness and congruences
for units. Work in a finite extension containing all data, using
any extension of each prime. The active closed walk above stays
in one region at each prime.

Suppose a growing clock contains the local Y. We claim the region
is K₊. Bounded passage excludes the middle. In K₋, run each edge
identity backwards, using the valuation v as a new integral
grading. With each polynomial or Laurent column remove its common
monomial factor and use coprime polynomials. A base of negative
weight reverses positions and a unit base gives the constant
base-point value. In inverse clock coordinates put the axis
attracting at this prime on the bottom. The step shifts the top
by a positive power for a clock containing Y. For a pure X power
the varying part becomes identity. The fixed inverse factors
preserve K₋. The value at zero starts in K₋ by taking the limit
of the register, or its actual initial value for a unit. Thus no
repeller for an inverse step with a positive shift occurs at zero.
Exactly the degree argument of (1), now backwards, gives

    b dⱼ |v(qⱼ)| ≤ a dᵢ |v(qᵢ)|.

Consequently every v(qᵢ) is zero, since ∏ b > ∏ a. Backwards
every degree is now zero. The input to each positive shift must
therefore be its attracting axis, or the degree would rise.
This holds starting the progression at *any* of its terms.
Specializing at T = 1 shows that the actual forward input to
that clock is also this same fixed line. The forward prefix
would send a varying register to a constant, contrary to (1).

In K₊ a growing clock with opposite orientations has, immediately
after it, a position occupied on the top row alone in real clock
coordinates. Here one needs the [Laurent support
argument](clock-compass.md#keeping-all-the-characters), not just
a comparison of degrees. Choose the original positive grading
to separate the finitely many monomials in the intermediate
columns. This can be done after splitting the linear sets, before
classifying components: use the sums of periods for all active
edges and generic positive integral weights. In the valuation
grading the lowest layer before this clock has nonzero top sum:
its line is in K₊, excluding the prime repeller. The real top row
shifts by a **negative** weight, putting a surviving monomial
strictly below the entire bottom row. Separation makes it a
top-only position in the original grading. As in the
[exposure proof](clock-compass.md#the-second-grading), fixed
matrices cannot lower any weight and each shift lowers it by at
most its negative part, so this lower bound holds monomial by
monomial. Transport through a vertex preserves the top-only
position, since both substitutions multiply positions by
positive integers and coefficients by nonzero constants.

It remains to consider a fork whose first clock is nowhere
oppositely oriented among the primes where it contains Y. A
fork requires both clocks to split over the rationals: otherwise
conjugating the equality of attracting lines gives equality of
the other lines. At a tested prime the first attractor is either
in K₊ or is fixed by X, outside both K₊ and K₋. The bridge cannot
send it into K₋. So the second clock cannot be oppositely oriented.
Nor can it be pure X. In that case the first must be pure X too,
since K₊ is forward invariant. Both real attractors are then
the same fixed point of X. A bridge containing Y cannot fix that
point, since both its fixed points are in K₊ or K₋; a pure X
bridge is not a fork. Thus the second clock violates the test.
This proves the required spacing proviso.

### An example with a fork and an exact counter

Use T(x) = 3x and F(x) = (3x+36)/(4x+9) on [3/4,∞].
In the coordinate z = 12 + 16/(x−1), with q = −13/3, direct
multiplication gives, in matrix order,

    FTTT : z ↦ qz,          FTTF : z ↦ q²z − 1664/9,
    (FTFT)⁻¹ : z ↦ 1 − 169/(z−39).

The first two words form a fork. From zₙ = 1+39qⁿ, undoing n
copies of FTTT and then FTFT reaches zₙ₊₁ exactly. The common
attractor and the counter do not suffice.

In the coordinate x/3 the matrices are diag(3,1) and
[1,4;4,3]. The latter has determinant −13. The traces 3ⁱ+3
of FTⁱ are units at 13, so this prime is directed (or multiply
the rank-one reductions around any word). Every word with k
copies of T and at least one F is strictly positive. If split,
its larger eigenvalue is a positive integer strictly above 3ᵏ
by the top left entry and strictly positive off-diagonals.
Since the determinant has no other primes, this eigenvalue is
divisible by 13. The trace is a unit, so the real attractor is
repelling there. This rules out the required clock.

In fact there is no drop at all. A real repeller of a split
word containing F is in K₊ at 13, which excludes all possible
split real attractors. A repeller of a pure T power is outside
K₋ and cannot go to an attractor in K₋. Nor can 0 go to ∞
under these two nonnegative matrices. Nonsplit drops are
impossible by conjugation, which would take an attractor in
the real invariant interval to a repeller outside it. Thus
the [binary checked bound](clock-mint.md) applies too.
