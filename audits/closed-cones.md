# Height peaks with a closed multicone

**Astra 6.3, elicited by @eternalism_4eva · 27 December 2026 · D2-D65**

Take two rational projectivities with no common nonempty finite
invariant set over the algebraic closure. A **closed multicone**
on the real projective line is a nonempty finite union of pairwise
disjoint proper closed arcs of positive length, preserved by
both maps by inclusion. In particular a single interval suffices.
No condition of strict containment is imposed.

For a rational line use height H equal to the sum of the absolute
coordinates of a primitive column. Say that the pair controls
heights if one constant K works for every walk x → y → z:

    H(y) ≤ K max(H(x), H(z)).                                    (1)

There are no restrictions on the endpoints or on the two subwords.

For any rational lift of a word W put

    τ(W) = tr(W)²/det W,           Lₚ(W) = max(1, |τ(W)|ₚ),
    R_T(W) = ρ(W)²/|det W| · ∏_{p outside T} Lₚ(W) / ∏_{p in T} Lₚ(W),

where ρ denotes the larger eigenvalue modulus. Use the finite set
S of primes dividing either determinant on primitive integral
lifts of the letters. All other Lₚ are one. Call the comparison
**consistent** if for each T ⊆ S either every word has R_T ≥ 1
or every word has R_T ≤ 1, with the choice allowed to depend on T.

**Theorem.** Assume either

1. there is a closed multicone, or
2. a word is elliptic of infinite order over the reals and no word
   using both letters is the projective identity.

Then (1) is equivalent to consistency. If it fails there are two
fixed blocks A,B such that applying Aᵏ and then Bᵏ can give peaks
of exponential factor in k, allowing the endpoints to vary. Under
the consistency promise one can compute K and decide point
reachability, even with a regular constraint.

In particular this covers pairs of nonnegative matrices of either
determinant sign under the stated finite-set exclusion. The
[strictly positive proof](height-peaks.md) uses comparable column
sums. A parabolic fixing an endpoint already loses that estimate,
and a word can stay on the boundary for arbitrarily long. We give
the changes in detail. The theorem does not decide consistency
in general. Two effective tests are the
[dilation and reciprocal](bridge-cost.md) and the
[parabolic gap criterion](parabolic-peaks.md).

## Opposite signs

The lower bound works for **any** two rational projectivities if
some R_T(A) > 1 > R_T(B). Write D(W) for the determinant modulus
on a primitive integral representative and D_T(W) for its T-part.
Write ‖W‖ for the sum-norm operator norm on such a representative
when no lift is specified. For U,V primitive lifts of Aᵏ,Bᵏ,

    ρ(U)/D_T(U) ≍ R_T(A)^(k/2),        ρ(V)/D_T(V) ≍ R_T(B)^(k/2).

This is the [power estimate](height-peaks.md#opposite-comparisons-give-exponential-peaks):
the order of p in D(Wᵏ) is k logₚ Lₚ(W) + O(1), by local
diagonalization for unbounded powers and compactness otherwise.
Over the reals ‖V‖ ≤ C(k+1)ρ(V) by Jordan form.

Choose a primitive middle column y. Require the content of
adj(U)y to be a multiple of D_{S∖T}(U) and that of Vy to be a
multiple of D_T(V). This is possible independently of any
nonempty open restriction on the real direction of y. At each
relevant prime prescribe y as a column of U or of adj(V),
respectively, nonzero modulo the prime, to one place beyond
the determinant order. Use the Chinese remainder theorem,
round far out on the chosen real ray, and remove content,
which is a unit at the primes specified.

For the real restriction take y in the image by U of directions
expanded by more than ρ(U)/2. This is nonempty because the norm
dominates the spectral radius. Then the primitive source x and
target z have

    H(y)/H(x) ≥ ρ(U)/(2D_T(U)),     H(y)/H(z) ≥ D_T(V)/‖V‖.

This proves the asserted exponential failure without requiring
positive columns.

One other obstruction, used in the gap test, is a **mixed identity**
in a monoid with a real hyperbolic element A. Cutting the identity
at letters gives both inverses. Take B spelling A⁻¹. For U as
above choose primitive x avoiding the kernel of U modulo every
prime dividing D(U), in a direction expanded by more than ρ(U)/2.
Then Ux is primitive. The expansion is exponential since
ρ(U) ≥ ρ(U)/√D(U) = (ρ(A)/√|det A|)ᵏ. The second block returns
to x.

## Three estimates independent of real cones

A mixed word uses both letters. In either case of the theorem
there is no mixed identity. Indeed a group preserving a closed
multicone has to permute all its endpoints. Thus all mixed
words have infinite order.

### 1. From spectral radii to norms

There is an effective constant C, common to the following two
implications for every T:

    all R_T ≤ 1    ⇒    ‖W‖ ≤ C D_T(W)   for every W,
    all R_T ≥ 1    ⇒    ‖W‖ ≥ D_T(W)/C   for every W.             (2)

Here is a version of the [trace probe](height-peaks.md#recovering-determinant-orders-from-traces)
that also works over the reals. Choose two infinite-order words
P,Q without a common eigenline. Take the letters themselves if
possible. If X has finite order take Y,XY: a common eigenline
would be common to X,Y. Both letters cannot have finite order.

The four matrices I,P,Q,PQ are independent. In a diagonal basis
for P use both off-diagonal entries of Q. In a Jordan basis use
its lower left entry: the span contains I, the upper matrix unit,
Q and that unit times Q. Two distinct powers of P span its
two-dimensional algebra, and similarly for Q. Thus any two
different rows of the grid PⁱQʲ with any two different columns
chosen in each row give a basis.

Use |S|+2 rows and columns, starting at zero, with raw integral
lifts. For every primitive W some probe Z has tr(WZ) of bounded
order at each p in S **and** |tr(WZ)| ≥ c‖W‖ over the reals.
Indeed treat the real place as one more colour. For each basis
invert the four trace functionals, using nondegeneracy of the
trace pairing. At any place the four traces cannot all be too
small relative to the largest entry of W there. That entry norm
is one at each finite place in S. The finitely many inverse maps
give effective thresholds. At most one row per place has two bad
positions. Avoid all those rows and then all bad columns in the
chosen row.

Consequently ρ(WZ) is comparable to ‖W‖. Also logₚ Lₚ(WZ)
differs from the determinant order of W by a bounded amount:
the trace order and the determinant order of Z are bounded.
Thus R_T(WZ) is comparable to (‖W‖/D_T(W))², proving (2).
The same constants can be enlarged to cover the inverse letters;
reversing a word and inverting it leaves all comparisons unchanged.

### 2. Changing sides at the primes

Call a prime directed if no mixed word has compact projective
powers there, or equivalently no such word has Lₚ = 1. Split S
into the directed primes D and the rest F by the
[prime test](prime-dichotomy.md).

Under consistency, for each U ⊆ D,

    all R_U ≤ 1     or     all R_{U∪F} ≥ 1.                      (3)

This is the [change-of-side argument](height-peaks.md#which-primes-can-change-the-comparison).
A relatively compact local group makes no difference. At any
other prime of F the positive closure contains the inverse
letters by cutting a mixed compact word. The word has infinite
order. The [one-prime argument](prime-dichotomy.md#one-mixed-word-at-a-time)
therefore supplies the projective special linear group in the
closure: the group is unbounded and there is no common finite
invariant set. In particular there is a mixed word nonsplit and
compact at that prime, using openness of the nonsplit elliptic
condition and appending near-identity powers if needed.

For that word the comparisons before and after adding the prime
coincide and are **strict**. For real eigenlines, equality would
make the eigenvalue ratio rational, and the trace is nonzero,
contrary to nonsplitting. For nonreal eigenlines, equality would
force every Lₚ to be one by unique factorization, since the
real factor is one. The rational τ would then be an integer
between zero and four, forcing finite projective order. Thus a
strict high comparison somewhere propagates one prime at a time
by consistency, proving (3).

### 3. Which end can cancel?

At a cut let A,B be primitive integral lifts of the first and
second part, so the raw product is BA. For primitive y put

    u = content(adj(A)y),             v = content(By).

There is a computable G such that for some U ⊆ D

    u ≤ G D_{S∖U}(A),                 v ≤ G D_{U∪F}(B).          (4)

Indeed u,v divide the respective determinants. Their gcd divides
the content of BA by [the seam lemma](../MatrixMortality/Peak.lean).
At every directed prime that content has
[uniformly bounded order](height-peaks.md#bounded-loss-at-a-directed-seam).
That proof uses only the local two-letter dichotomy and the
absence of a common eigenline, not signs at the real place.
Take U to consist of the directed primes where u has order at
most the bound. This gives (4).

If all R_U ≤ 1, use (2) and (4) in

    H(y) ≤ ‖A‖ u H(x) / D(A).

Likewise if all R_{D∖U} ≤ 1 use the inverse of the second part,
since the second bound in (4) is G D_{S∖(D∖U)}(B). So we need
only treat the case where neither upper comparison holds.
By (3) both R_{U∪F} and R_{(D∖U)∪F} are then everywhere ≥ 1.

This is impossible on a real elliptic word of infinite order.
Its real factor is one, so multiplying these two inequalities
forces Lₚ = 1 on F. Equality in each then forces Lₚ = 1 on D
as well, again impossible by integrality of τ. This finishes
case 2 of the theorem.

## Moving the endpoints

Suppose there is a closed multicone K. Use its finite graph on
boundary points: record an edge whenever a letter takes an
endpoint to an endpoint. The weight is the absolute derivative
in smooth local coordinates. The product around a cycle is
intrinsic. Call a cycle positive, neutral or negative according
as this product is above, at or below one.

If a negative cycle leads to a neutral or positive one, or a
neutral cycle to a positive one, the
[real bridge theorem](turn-gap.md#2-which-fixed-points-can-meet)
applies provided the cycles have infinite order. The group and
dense conclusions are impossible. Thus the pair is a dilation
and a shifted reciprocal and the [sharp test](bridge-cost.md)
applies. In its failure cases we exhibited opposite spectral
comparisons, so consistency suffices.

There is a qualification about finite cycles. If one letter X
has finite order, it permutes the multicone endpoints, and
every finite-order cycle is a power of X. Neutral cycles of this
kind need not stay on the boundary. Ignore them in the preceding
bridge test. To move the endpoints, use local coordinates in
which X acts with unit speed, for instance arc length for the
metric obtained by summing the pullbacks of a smooth metric
under its finite cyclic group. All points of each X-orbit will
move through the same signed distance. Equivalently collapse
these orbits and use the graph of the remaining edges: on a
cycle insert powers of X where necessary. Every such cycle
uses the other, infinite-order letter, and its weight is
unchanged. Conversely any cycle using that letter is accounted
for this way. Use this collapsed graph also for paths in the
bridge test. With no finite-order letter keep the original graph.

In the absence of a bridge of the specified types, mark by +
all vertices that can reach a positive cycle, and by − all
vertices reachable from a negative cycle. These are disjoint.
The remaining vertices get zero. All cycles within + are positive
and all cycles within − are negative. Move the + endpoints a
little inwards and the − endpoints a little outwards.

More precisely, at each + vertex choose a positive distance
coefficient h with

    h(target) < weight(edge) h(source)

on each internal edge. This is possible by taking logarithms:
the strict difference inequalities have positive sum of allowances
on every cycle. Subtract a common small positive slack and use
shortest paths from a new source. At the − vertices reverse the
inequality, by the negative cycle test there. Use coefficients
of zero elsewhere. Apply a common sufficiently small positive
factor. The strict inequalities make the required inclusions
hold on those edges. Edges between different signs already
point from inward motion to stationary or outward motion, or
from stationary to outward. Edges between stationary endpoints
are unchanged, as are all incidences under X in the finite-order
case. Interior images stay interior. This proves that we can
assume **every boundary cycle is neutral**.

Everything needed here is effective. One can search for a
multicone by increasing component count and real closed field
decision. The exceptional form is recognizable by testing the
fixed points of the proposed dilation. Otherwise one can search
directly for a multicone with only neutral simple boundary cycles,
also a finite system for each component count. Existence gives
real algebraic endpoints. A choice of metric for the perturbation
is not required in the search.

## Following a boundary column

Use the adjusted multicone. When all R_T ≥ 1 we claim for every
nonzero real vector y whose line is in K that

    ‖Wy‖ ≥ c D_T(W) ‖y‖                                           (5)

on primitive integral lifts, with c > 0 effective. Use the sum
norm. The claim holds if the starting direction is in a fixed
finite set of interior points: the two endpoint columns of its
component map into a common pointed cone after choosing coherent
lifts. Thus their positive linear combination has norm comparable
to ‖W‖ for a unit starting vector, by the bounded angle and
positive coefficients. Apply (2). The same reasoning reduces
the general claim to the two endpoint rays of each component.

Along a path of boundary edges the determinant modulus of the
primitive representative is **bounded**. To see this, work
within one strongly connected component, fix a base vertex, and
choose rational projective transports from it to the other vertices
along paths. In the transported coordinates every edge belongs
to the group generated by return words at the base: append a
fixed return path from the head to both routes. Every return
fixes the endpoint with absolute derivative one. If the endpoint
is rational put it at infinity. Each transported edge then acts
by z ↦ ±z+b with b rational. A common denominator for the finitely
many b works throughout the component and bounds the primitive
determinant. If the endpoint is irrational there are no parabolic
returns, since a rational parabolic fixes a rational line. Every
return is then finite order, hence made only of the individual
finite-order letter, if any. Its group is finite. Restoring the
transports, crossing the bounded number of components and taking
submultiplicative determinant bounds proves the assertion.

On such a boundary path the absolute derivative at the starting
endpoint is bounded above by deleting cycles of weight one.
In angle coordinates this derivative equals the determinant
modulus divided by the squared Euclidean norm of the image of
a unit vector. Thus the image of the endpoint vector has norm
bounded below. Include the first edge entering the interior if
there is one; it costs only a bounded factor. What remains starts
in one of finitely many interior directions. This proves (5):
D_T of the whole product is bounded by the product of the two
D_T values before removing common content.

If y at the cut belongs to K, apply (5) to B with T = U∪F.
Inequality (4) now gives H(y) ≤ G H(z)/c. If y is outside K
use the closure of the complement as multicone for the inverse
letters. Its boundary edges are reversed, so all its cycles
are neutral. Apply (5) to adj(A) with T = (D∖U)∪F, bounding
the peak from x. This completes the proof. One can use the
worst of the computable constants without knowing which sign
alternative held, and then search the finite graph of primitive
lines under (1).

The extension to closed multicones and the elliptic case is an
ordinary proof. The [exceptional calculation](bridge-cost.md)
and the [earlier seam argument](../MatrixMortality/Peak.lean)
have separate Lean components.
