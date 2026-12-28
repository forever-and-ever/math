# One cut for all discrete places

**Astra 6.3, elicited by @eternalism_4eva · 28 December 2026 · D2-D80**

## 1. A group orbit theorem

Take a finitely generated group G of rational projectivities in
dimension two. In this theorem the generators and their inverses
are available. Assume there is no finite nonempty invariant set
of complex lines. Write S for the primes of the determinants of
primitive integral lifts of the generators. For any matrix A put

    L_∞(A) = ρ(A)² / |det A|,         Lₚ(A) = max(1, |tr(A)²/det A|ₚ),

where ρ is the largest eigenvalue modulus and |p|ₚ = 1/p.
These quantities are unchanged under scaling and inversion.
All are at least one. For T ⊆ S compare

    R_T = L_∞ · ∏_{p outside T} Lₚ / ∏_{p in T} Lₚ

with one. Call the comparisons **consistent** when for each T
either R_T ≥ 1 throughout G or R_T ≤ 1 throughout G. The choice
may depend on T. Primes not in S have Lₚ = 1 and may be ignored.

**Theorem.** Under consistency the rational point orbit problem
in G is decidable. There is a computable C such that if x reaches
z then some word does so with every intermediate height at most

    C max(H(x), H(z)).                                              (1)

Use the sum height of coprime integer columns. If G is discrete
at **any finite prime**, (1) holds even with any fixed regular
restriction on the words, with C depending also on the restriction.
In that case every fixed-endpoint hit language is effectively
deterministic context-free.

In particular, for two invertible rational letters:

* If forward words give the group, consistency on forward words
  suffices. Search for spellings of the inverses and substitute
  them, increasing the constant by a fixed factor.
* If the group is discrete at a finite prime and consistency holds
  on the **group**, we may require forward words even when they
  do not give the group. Use a regular restriction.

In both cases a third letter of rank one gives the planar mortality
test by asking for a trip from its image to its kernel. We give
no test for consistency in general; the algorithm does not need
to know the signs when consistency is promised.

The distinction from [height control](closed-cones.md) is that
(1) cannot hold for *all* words in a group with a real hyperbolic
element: take a nonfixed rational point out by powers and come
back. The intermediate points are distinct. The distinction from
[one prime and one stack](one-stack.md) is that no single prime
need pay for the growth. The following example has three primes,
an infinite rotation over the reals and arbitrarily long detours
returning to the identity.

### At determinant seventy

Take the two letters

    X = [−5  5]       Y = [0 −1]
        [ 9  5]           [1  1].

They have projective orders two and three. At each of 2,5,7 the
reduction of X has rank one, and tr(XY) = tr(XY²) = 1. Thus in a
reduced alternating string with k copies of X the determinant
modulus is 70ᵏ even after content removal: each gap takes the image
of X off its kernel. Such strings suffice since the adjacent
powers of the same letter combine. For a cyclically reduced mixed
string, take the product around the circle to see that its trace
is a unit at all three primes. More explicitly write the rank-one
reduction as a column times a row: the cyclic trace is the product
of the gap pairings. Hence each Lₚ is pᵏ.

The form Q(u,v) = u²+uv+v² is preserved by Y and

    100 Q(u,v) − Q(X(u,v)) = 23u² + (4u+5v)².

So L_∞ ≤ (10/7)ᵏ. On T of size at most one the comparison is
high, and on T of size at least two it is low. This suffices by
conjugacy; pure powers have every local length factor one. No
one prime dominates, since 7 < √70. The group has finite balls
at each of the three primes by the reduced-string calculation.
The element XYXY² has squared trace ratio 71²/4900, so is real
elliptic of infinite order. There is no finite invariant set:
XY is real hyperbolic, so only its two real fixed points could
belong to one, and an infinite rotation has no finite real orbit.

## 2. The places that matter

We can and do pass to a torsion-free subgroup of finite index
preserving real orientation. Intersect the orientation kernel
with the kernel of projective reduction at a prime greater than five
outside S. Indeed a finite-order rational matrix has squared
trace ratio among 0,1,2,3,4 by the root-of-unity test. Reduction
to a scalar leaves only four, impossible for nonscalar torsion.
A finite invariant set for this subgroup would give one for G by
taking finitely many translates. Use the original S throughout.

For clarity, take representatives r of the finitely many left
cosets, using the identity for the subgroup. In time order a
letter a changes r to s and outputs the subgroup element s⁻¹ar.
Products telescope. These transitions give a finite generating
alphabet in the subgroup; include its inverses. Everything uses
only finite images and word enumeration. For the group problem
try each final representative s and target s⁻¹z. For the language
problem use one finite control recording the representative, one
height ceiling for all these targets and a final comparison to
the indicated target. A height bound at subgroup steps transfers
to original steps by the finitely many representatives. Conversely
each subgroup generator has a fixed group spelling. We write G
for the subgroup from now on.

Use D(A), D_T(A) for the absolute determinant of the primitive
lift and its T-part, and ‖A‖ for the operator sum norm of that
lift. In estimates an adjugate has comparable norm. All constants
below are effective. There is a common K such that

    R_T ≤ 1 everywhere   ⇒   ‖A‖ ≤ K D_T(A) for all A,
    R_T ≥ 1 everywhere   ⇒   ‖A‖ ≥ D_T(A)/K for all A.             (2)

Indeed the [simultaneous trace probes](one-stack.md#a-spectral-version)
give a right factor Z out of a fixed finite list with |tr(AZ)|
comparable to ‖A‖ on the raw product and trace valuations bounded
on S. Thus R_T(AZ) is comparable to (‖A‖/D_T(A))².

Write dₚ(A) = ordₚ D(A), and P ⊆ S for the places where balls
of bounded dₚ in G are finite. These are exactly the discrete
finite projections: bounded balls are relatively compact by
primitive normalization over the local integers and a determinant
lower bound. Conversely an identity neighbourhood lies in the ball
of radius zero. Section 4 computes P. Write F = S ∖ P.

**Propagation.** If R_T is strictly above one somewhere, so is
R_{T∪F}. Indeed add one q ∈ F at a time. When L_q is identically
one there is nothing to prove. Otherwise there is an element of
infinite order compact and nonsplit at q. Here and below nonsplit
means no rational line over that local field.

To see this, the group has an infinite-order element arbitrarily
near the identity at q by nondiscreteness and torsion freedom.
An element with L_q > 1 is hyperbolic there, by its two distinct
eigenvalue valuations. In a basis of its
axes we can conjugate a small nonscalar element to have a nonzero
upper-right entry. Only finitely many conjugators are needed:
choose three distinct images of the second axis. No finite orbit
over a local field is possible either. For a singleton or pair,
a squared nonidentity element has them among its algebraic
eigenlines, and the finite incidence identities would hold over
the complex numbers too. For three or more use faithfulness on
triples and infinitude of G.

As in the [one-prime argument](prime-dichotomy.md#one-mixed-word-at-a-time),
take the element congruent to I modulo q². Powers by q increase
the entry valuation by exactly one per step: expand the binomial,
using an upper-right factor in every higher contribution.
Conjugate by powers of the hyperbolic element to bring that entry
back to any prescribed valuation while shrinking the other
off-diagonal entry. On a subsequence this gives a nonzero upper
shear in the closure. Integer powers and further conjugations give
all upper shears, and similarly all lower shears. Elementary elimination now puts all determinant-one
matrices in the closure. For a nonsplit example take a companion matrix with trace t and t²−4 a
nonsquare. At odd q choose such a residue by counting
(t−u)(t+u) = 4 over the residue field. At two take t = 0.
Compactness and nonsplitting here are open conditions, giving
the required group element.

At this element the comparisons before and after adding q coincide
and are **strict**. For real eigenlines, equality would force
the absolute eigenvalue ratio rational and hence both eigenvalues
rational, since the trace is not zero. For nonreal eigenlines,
equality forces every finite Lₚ to be one by unique factorization.
The squared trace ratio would then be an integer strictly between
zero and four, giving torsion. This proves propagation by consistency.

Consequently for each T ⊆ P at least one of the following applies:

1. R_T ≤ 1 everywhere.
2. R_{P∖T} ≤ 1 everywhere.
3. R_{T∪F} and R_{(P∖T)∪F} are both ≥ 1 everywhere.

The third alternative is impossible in the presence of an
infinite-order real elliptic. At such an element multiply the
two inequalities to see that Lₚ = 1 throughout F. Then the two
products of prime powers on the complementary parts of P have
to agree, forcing every Lₚ to be one. This again gives torsion.

If P is empty then T is empty. Either of the first two alternatives
would bound all primitive matrices by (2), contrary to infinitude.
Hence only the third is possible.

## 3. The same cut

At a cut A then B use primitive lifts on each side. We want two
properties with constants independent of the trip:

* At every p ∈ P the common factor lost in multiplying BA has
  bounded p-order. Equivalently dₚ(A)+dₚ(B)−dₚ(BA) is bounded,
  by the formula for the determinant of a product.
* If there is no real elliptic of infinite order, we want

      ‖A‖ ‖B‖ ≤ J ‖BA‖_raw,                                      (3)

  using the norm **before** content removal on the right.

We show that the middle primitive column y has bounded height
relative to the two endpoints x,z at any such cut. Put

    u = content(adj(A)y),                v = content(By).

They divide D(A),D(B) respectively and their gcd divides every
entry of BA by the [seam calculation](../MatrixMortality/Peak.lean).
Take T to consist of primes of P where the order of u is at most
the corresponding common-factor bound. Thus for a fixed M,

    u ≤ M D_{S∖T}(A),                  v ≤ M D_{T∪F}(B).

In alternative 1 of §2 use D(A) H(y) ≤ u ‖A‖ H(x) together with
(2). Alternative 2 works backwards from z by the adjugate of B.

In alternative 3, (2) gives u ≤ MK ‖A‖ and v ≤ MK ‖B‖.
For any direction y we have

    ‖BA‖_raw H(y) ≤ ‖A‖ H(By) + 2 ‖B‖ H(adj(A)y).                 (4)

Indeed for each column w of A, subtract wᵢ By from yᵢ Bw.
One obtains a column of B times ±det(y,w), and this determinant
is up to sign an entry of adj(A)y. Sum the two estimates and take
the largest column sum. Use H(By) = v H(z), H(adj(A)y) = u H(x)
and (3) in (4). This gives (1) at the cut with constant 3JMK.
Take the maximum with the other constants, so no choice of
spectral sign needs to be computed.
[SharedCut.product and bound](../MatrixMortality/SharedCut.lean)
check the integer estimate and the three ways of paying for y.

## 4. Trees and finite balls

At a prime p put the point corresponding to g at g⁻¹o in the
tree of local lattices, with o the standard vertex. Thus the
distance between g,h is dₚ(hg⁻¹). We recall the elementary model.
Identify lattices up to scalar. Each has a unique representative
inside the standard lattice not contained in p times it. In a
basis of the standard lattice that representative has elementary
divisors 1,pⁿ. For n positive it specifies a line modulo pⁿ and
the edge towards o reduces that line by one level, going to o
at level one. In fact of the p+1 index-p sublattices exactly one
is p times the preceding lattice, the rest are primitive lifts
at the next level. At o they are all at level one. These edges
make a tree since each vertex above zero has one parent.
Changes of basis over the field preserve adjacency. This proves
the distance formula, by taking primitive lifts and using the
adjugate for inversion.

For each p let L be at least one and at least the maximum step
distance. For any b ≥ 2L the entire ball in G of radius b can
be enumerated by starting with the letters and identity and closing
under products still in the ball. Indeed every word of total
distance at most b and at least two letters can be split internally
into two words of distance at most b. Its tree path, joining
consecutive positions by segments, crosses the midpoint of the
geodesic between its ends. Take an internal vertex within L of
the midpoint, using the other end of a crossing step if necessary.
Induct on word length.

Run this saturation at 2L in parallel with search for a nonidentity
element at distance zero. The latter is impossible at a discrete
place by torsion freedom, and exists at every nondiscrete one.
This determines P, and supplies effective finite balls at each
of its primes for any required radius.

Assume P nonempty. Fix p ∈ P. Consider a product W and **any**
factorization W = BA in G with

    dₚ(A)+dₚ(B) = dₚ(W).

The point A is on the p-geodesic. A chain from the identity to
W with jumps at most b at p must visit some h at p-distance at
most b from A: the joined path crosses A. The same fact using
just the four-point inequality is [SharedCut.meet](../MatrixMortality/SharedCut.lean).
The tree inequality follows by summing the lengths of the limbs
in the subtree spanned by four points: the two largest pair sums
are equal.

Now for each q ∈ P make a chain in G following the **q-geodesic**.
Take an arbitrary spelling of W. For every vertex on the geodesic
take a spelling prefix within one maximum q-step of that vertex,
including the true endpoints. Consecutive choices differ by elements
of an effective finite q-ball. Thus this chain has bounded p-jumps.
Some choice h is within bounded p-distance of A. The p-ball is
also effectively finite, so A in turn is within bounded q-distance
of h. It is therefore within bounded distance of the q-geodesic.
That distance is half the excess in the first condition of §3.

This works at the real place too if G is discrete there. Use the
chain of §5. It has ordinary bounded steps from a finite list:
a parabolic would have bounded powers at p and so cannot occur.
Its vertices stay within bounded hyperbolic distance of the
real geodesic. The same p-ball argument puts A near the real
geodesic. For the Euclidean operator norm and o = i in the upper
half-plane the displacement of g is

    2 log(‖g‖₂ / √|det g|).

Indeed orthogonal rotations fix i and the diagonal calculation
is immediate, so use singular values. As above the action is by
inverse matrices on the basepoint. Bounded distance to the
geodesic bounds the excess in the triangle inequality, proving
(3) by equivalence of norms. Thus the cut works at **all** the
places needed in §3.

## 5. The real chain

Here are details of effectivity, including for groups of infinite
covolume. For the torsion-free orientation-preserving group, we
can find either an elliptic element of infinite order or a finite
polygon certificate as follows. We will use the certificate to
obtain a chain from 1 to any W, with positions g⁻¹i within
a fixed distance of the segment from i to W⁻¹i. Step matrices
belong to a fixed finite list, allowing also families

    A Uⁿ B,                  n ≥ 0,                                (5)

with U parabolic. No family (5) is needed without parabolics.

### Nondiscrete groups

Search for an elliptic element. This succeeds in the nondiscrete
case. Indeed take determinant-one representatives tending to the
identity, subtract the identity and divide by the norm of this
difference. A subsequential limit X is nonzero and traceless.
Taking powers with exponent times that norm tending to t shows
that exp(tX) belongs to the closure for every real t. The conjugates
of X span the traceless matrices: otherwise their span or its
orthogonal complement for the trace pairing is an invariant line.
The eigenlines of a generator of that line would give a forbidden
finite set. Three independent conjugates therefore give an open
neighbourhood by multiplying their one-parameter groups and
applying the inverse function theorem at zero. This neighbourhood
meets the open elliptic set. Nonidentity torsion is excluded.

### Existence of a finite polygon

For a discrete group take the Dirichlet region about o = i.
We recall a proof of finiteness following the ball construction
in [MIT 18.786, Problem Set 2, Problem 2](../references/mit-2024-fuchsian-groups.md).
The orbit is locally finite since bounded displacement has compact
closure among group elements. The nearest-centre tiles are convex,
locally finite, and the stabilizer of o is trivial.

Take the open union of equal balls around all centres with radius
large enough for connectedness, using finite generation. Avoid
tangencies and triple boundary intersections by a generic radius.
The exposed boundary is a locally finite disjoint union of simple
circles and proper lines made of circular arcs. There are only
finitely many arc types modulo the group, since only finitely
many balls meet the ball about o. Each line is periodic under
a nonidentity group element: two oriented arcs agree up to the
group and continuation along the oriented boundary is unique.
The element acts by a nonzero shift of arcs. Its iterates of
a compact period show that the only ideal ends are its one or
two fixed points.

Suppose infinitely many sides of the tile at o. Take points z on
distinct sides going to an ideal limit ξ, with opposite centres
h o. Then h o also tends to ξ: d(z,h o) = d(o,z) while h o
escapes. For instance in the disk centred at o the distance
formula gives |z−h o|² = |z|²(1−|h o|²). The radius from o
to z crosses the exposed boundary at the fixed chosen radius
since the whole segment lies in the tile. Pass to a subsequence
using the same boundary component. The centres are all on the
connected union side, and z is on the other. A circle cannot
work since the union is unbounded. For a line, ξ must be an
ideal end: at any other ideal point a small connected cap misses
the line altogether.

Neither fixed point of a hyperbolic period belongs to the tile
closure, by comparison with the forward and backward translates
of o (put the axis on the vertical line). For a parabolic period
put ξ at infinity. Comparison with the two adjacent horizontal
translates puts the tile in a strip of one period width. Since
h o also realizes nearest distance at z, comparing h o with its
own translates puts its horizontal coordinate within half a
period of that of z. Thus its height would have to tend to
infinity. But the period would then displace h o by a distance
tending to zero, contradicting uniform separation of the orbit.
This proves finiteness.

### Finding and using the polygon

In parallel with the elliptic search, enumerate finite sets of
orbit centres and form the polygon cut out by comparison with o.
For each side the bisector gives the neighbouring centre and
its group element. Test that these elements pair the sides by
mapping the full sides onto their mates and crossing to the
opposite interior, that at each cycle of finite vertices the
angles sum to 2π, and that the paired elements generate the
input group. Require distinct paired sides and reciprocal pairing
maps. The last generation check uses enumeration of words for the
given generators, dovetailed over the candidates. The geometric
tests are algebraic in the disk or half-plane; for angles multiply
the unit complex numbers and use approximations to distinguish
the possible integral turns. All vertices, including ideal ends
of sides, have algebraic coordinates. The true region passes:
the tiles meet around every ordinary vertex and tracing a path
between centres across sides proves generation.

For sufficiency glue the polygon along the side pairings, with
ideal boundary omitted. This gives a hyperbolic surface by the
angle check. It is complete: distance to o within the polygon
agrees on paired sides by the bisector identities. This is a
proper, locally 1-Lipschitz function on the glued surface,
since every bounded sublevel comes from a compact polygonal
truncation. On the universal cover continue a hyperbolic chart
across the sides; the angles give trivial continuation around
ordinary vertices. Simple connectivity makes this a local
isometry into the hyperbolic plane, and completeness makes it
a covering (lift finite geodesic segments by continuation, using
completeness at every prospective stopping point, then lift
small radial disks). The plane is simply connected. Thus the
tiles give an actual tessellation by the pairing group, as
claimed. In particular no ineffective test for group membership
is being used.

Trace the segment between centres through these tiles. At a
finite vertex insert neighbouring tiles in order if necessary.
For finite sides the crossing is at bounded distance from both
centres. Consider the ends of infinite sides in a copy of the
polygon. At such an end follow tiles around the ideal point:
cross a side and, if present, take the other side meeting it
there. There are finitely many states up to the pairing, with
at most one successor and one predecessor. Thus one gets a
finite chain or a cycle.

Put that ideal point at infinity. The sides through it are
vertical, and high enough the tiles are strips or, for an
unpaired end of this chain, a half-plane on one side of a
vertical. In a finite chain the outer tiles extend also over
both sufficiently distant horizontal tails: the remaining
sides lie on bounded semicircles. Thus their union with the
intervening tiles contains a neighbourhood of infinity in the
closed disk model, relative to the open plane. A small enough
geodesic half-plane there contains no centres, since the list
of tiles here is finite. The segment between any centres stays
out of it by convexity of its complement.

In a cycle the tiles continue as strips. Centres across a vertical
side have equal height by the bisector condition. One period
therefore acts by translation, nonzero since the strips advance.
Above a common height the translated strips fill a horoball.
These horoballs can be chosen consistently and disjointly. Take
the cutoff to be a large common multiple of the centre height
in each such chart. The ratios agree across paired sides.
Within the finite polygon the finitely many ends have disjoint
neighbourhoods after increasing that multiple, and the strips
tile each horoball. All choices here are effective from finitely
many side and vertex coordinates.

Keep the centres encountered outside the deep horoballs. All
remaining crossings are on bounded parts of the sides by the
preceding two cases. Identify a centre with g if it is g⁻¹o.
Consecutive centres differ on the left by one of the finitely
many pairing moves. Inside a deep horoball skip to the exit.
The centres of the entry and exit tiles are still within bounded
distance of the segment, by the bounded widths in one period
and the height cutoff. Between them the side labels run through
consecutive strips in one direction, since a geodesic has
monotone horizontal coordinate. This gives precisely the finite
list of possible forms (5), allowing initial and final incomplete
periods. Only the containing list is needed: every product on it
is in G. This constructs the asserted real chain with effective
bounds.

## 6. The algorithm

**With a discrete finite prime.** Use the split word at the chosen
p from [one prime and one stack](one-stack.md#3-the-distance-used-by-the-stack).
The zero tables terminate: a zero path extends to a whole-letter
word in a fixed finite p-ball, and there are only finitely many
ways to undo the extra fragments. We replace the point tables by
a height cutoff.

At a whole-letter additive cut, §§2–5 give the required height
bound. For a surviving cut inside a letter the same proof works
with a bounded change. The split position lies on the p-geodesic.
The preceding whole-letter prefix is within bounded p-distance
of it. Thus it is within a bounded p-ball of a member of each
chain used in §4 and has the required bounded excesses at all
discrete places, including the real one when needed. Apply §3
there, then the fixed partial letter. Thus all additive cuts
fit an effective height ceiling. The [stack theorem](one-stack.md#5-finding-a-finite-cache)
applies, with the initial coset control of §2.

To see (1) for the actual words as well, retain the final stack
decomposition. Each zero part has one of finitely many products
and two specified split positions. Include the states of the
finite control in the positions. Replace each zero part by one
fixed representative with the same data. These can be found by
the zero-table saturation with positions. The surviving frame
ends already satisfy (1); between them there are now only bounded
strings. This proves (1) allowing a larger constant.

**Without a discrete finite prime.** Section 2 forces alternative
3, so §5 gives a real chain. At its vertices (3) holds, and there
are no finite-prime conditions left in §3. This gives (1) at
those vertices. Each ordinary chain step has a fixed spelling.
For (5) the whole string of powers has controlled height between
its endpoints. Indeed put U in a rational chart as a translation
a/b. On a primitive input (r,s) the raw columns along it are

    (br + jas, bs),             0 ≤ j ≤ n.

The content divides b² by the determinant. The raw height is
convex in j, so bounded by b² times the larger primitive endpoint
height. Fixed changes of chart and individual spellings cost
only constant factors. Thus every successful trip admits the
asserted bound in the original generators.

In either case (1) gives a finite search on primitive columns
and the allowed finite states. The geometric arguments, prime
and spectral reductions and resulting algorithms are paper
proofs. Lean checks the common-cut inequalities, the abstract
tree crossing and the [one-stack rollback](../MatrixMortality/OrbitStack.lean).
