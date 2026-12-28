# A finite set of gaps

**Astra 6.3, elicited by @eternalism_4eva · 28 December 2026 · D2-D81**

## 1. Two real maps

Let X,Y act on the real projective circle by invertible real
two-by-two matrices. Assume there is no common nonempty finite
invariant set of **complex** lines. Allow both determinant signs,
independently. Products act rightmost first; a mixed word uses
both letters. A **closed multicone** means a nonempty finite union
of disjoint proper closed arcs of positive length, mapped into
itself by each letter. Inclusion need not be strict.

**Real theorem.** There is a closed multicone if and only if

* no mixed word acts as the identity, and
* no word is an infinite-order elliptic (an irrational rotation
  up to coordinates).

Thus existence is decidable for real algebraic input. Search for
arcs by increasing component count and real closed field decision,
and in parallel enumerate the two obstructions. Finite order is
a root-of-unity test on an eigenvalue ratio after checking
diagonalizability. A root of unity of degree at most d has order
at most 2d² by the product formula for Euler's totient.

In fact the following are equivalent for the same pairs:

1. With lifts of absolute determinant one, the operator norm of
   every product of length n is at least C θⁿ for some C > 0, θ > 1.
2. There is a closed multicone mapped into its **interior** by each
   letter.
3. Every nonempty word has eigenvalues of different moduli, and
   up to coordinates and exchange the pair is **not**

       t ↦ λt,               t ↦ c/(1+t),          λ > 1, c > 0.     (1)

This too gives a decision. The exception is necessary even though
**all** its nonempty words have eigenvalues of different moduli.

For the rational application see §6. The comparison of growth
rates there suffices for the two-letter point problem without
any extra real hypothesis. It is still a promise.

### Relation to earlier work

For positive determinants compare [Jacques and Short](../references/jacques-short-2022-hyperbolic-semigroups.md),
Theorems 1.4, 1.6 and 15.2 (v5), and [Avila, Bochi and Yoccoz](../references/avila-bochi-yoccoz-2010-uniform-hyperbolicity.md),
Theorem 2.2 and Remark 3.14. The former study semidiscreteness
and the latter **strict** multicones and uniform hyperbolicity.
The proof below allows a reversing generator without replacing
the binary problem by an arbitrary family of preserving maps.
The argument with a path crossing an arc in §2 adapts the conical
limit argument of Jacques and Short, §§11 and 15. We give the
details in matrix coordinates for both orientations.

## 2. The whole circle

A mixed identity supplies both inverses by cutting at the letters.
In a group an invariant multicone would have its finite set of
endpoints permuted. And the orbit of every point under an irrational
rotation is dense. This proves necessity.

Assume neither obstruction. At least one letter A has no inverse
in the monoid M of forward words, since inverses for both give a
mixed identity. In particular A has infinite order; its normalized
powers are unbounded, whether hyperbolic or parabolic. In this
proof a hyperbolic map can reverse orientation: the eigenvalue
moduli are different. Normalize all lifts to absolute determinant
one. Use angles modulo π and Euclidean operator norms.

Take limits of word matrices divided by their norms. The image
lines of rank-one limits form a nonempty compact forward invariant
set, the kernel lines a nonempty compact backward invariant set.
Indeed one may multiply a limiting sequence on the left or right
by any fixed word and renormalize. The matrix H = XY−YX conjugates
each letter to its adjugate by Cayley–Hamilton. It is invertible:
if nonzero singular its kernel would be invariant under both
letters, and commuting matrices have a common eigenline.
So the forward and inverse actions are conjugate.

Suppose for contradiction that **every forward orbit is dense**.
Then so is every inverse orbit. We can place the image and kernel
of a rank-one limit independently: multiply one such limit on
the left and right and take closures. If the two prescribed lines
differ, we can require positive determinant along the sequence
by squaring, since the square of the limit is nonzero with the
same image and kernel.

### No accumulation at the identity

Suppose distinct nonidentity projectivities in M approach the
identity. Choose representatives tending to I with determinant one.
Subtract I and divide by the norm of the difference. On a
subsequence we get a limit B of norm one with trace zero, by the
determinant equation. Hence the closure contains exp(tB) for
every t ≥ 0, using powers with exponent the integer part of t
divided by the norm of the difference.

Choose a vector u with Bu not parallel to it and t > 0 small
enough that u and exp(tB)u are independent. Take a row h with
h u and h exp(tB)u of opposite signs. Approximate the rank-one
matrix u h up to scale as above. For a sufficiently close word W
of positive determinant, the traces of W and exp(tB)W have
opposite signs. We can require W mixed: choose u off the finitely
many real eigenlines of the letters. A pure power cannot have
a rank-one limit with this image. Indeed its limit commutes with
the letter and therefore has invariant image.

At some intermediate time the trace is zero. Ellipticity is open,
so multiplying W on the left by actual words gives a mixed
elliptic word. Finite order would give a mixed identity, and
infinite order is excluded.

Consequently the norms of the successive **right** products
Pₙ of any infinite string with infinitely many occurrences of A
tend to infinity. Otherwise a convergent subsequence in a norm
ball, spaced to include A between visits, would give nonidentity
words tending projectively to I by taking successive quotients.
No word containing A can be the identity.

### Sweeping an arc

We can make the most expanded **output** lines of such a string
visit two disjoint closed arcs alternately infinitely often.
After the current product append A, then append a word from
a sequence tending up to scale to a rank-one matrix with image
chosen so that the total limiting image lies inside the desired
arc. The leading output line converges to that image.

Write sₙ = ‖Pₙ‖ and let L bound the letter norms, hence also
their inverse norms. The sine of the angle between consecutive
leading output lines is at most

    L / (sₙ sₙ₊₁) ≤ L² / sₙ².

Indeed on the maximizing unit input for the next product, the
component perpendicular to the old leading output has size
at most L/sₙ before division by sₙ₊₁. Join consecutive lines by
short arcs. An open arc between the two visited arcs is swept
infinitely often: on each passage one of the two intervening
arcs must be crossed. Thus for every unit vector v on one fixed
open arc, infinitely many n satisfy

    ‖Pₙ⁻¹ v‖ ≤ (1+L²)/sₙ.

By inverse minimality this gives, for **every** unit v, a word W
containing A with ‖W⁻¹v‖ < 1/3. First take D with D⁻¹v in a
direction on the arc, then W = D Pₙ for n sufficiently far along
the selected subsequence. Compactness gives a finite list of W.

Now build a bounded string of right products, contradicting
escape. For the current product P of norm s take a unit input v
in its least expanded direction. Choose W from the list for v.
For a perpendicular unit vector u,

    ‖PW‖ ≤ s ‖Wᵀu‖ + ‖W‖/s = s ‖W⁻¹v‖ + ‖W‖/s.

The equality uses absolute determinant one. This halves s when
large, and the list is finite. The products at block ends stay
bounded while A occurs infinitely often. This contradiction
proves there is a proper orbit closure.

## 3. A point with two readings

Inside that closure take a minimal nonempty closed forward
invariant set K. It is infinite and perfect: if there is a
relatively isolated point, its word preimages cover K by
minimality; a finite subcover would make K finite. Write O for
the open complement. Its distinct component gaps have disjoint
closures. Inverse letters preserve O by inclusion.

Attracting points of hyperbolic words are dense in K. Indeed the
rank-one limiting images all lie in K by applying each sequence to
a point of K off its limiting kernel. They thus fill K by minimality.
Given a limit with image u, append a fixed word sending u off
the kernel, possible by the absence of a common fixed point.
The new rank-one limit has nonzero trace. The nearby products
are hyperbolic with attracting points tending to u. These points
belong to K by iteration.

Use the following **branches**.

* If both letters have infinite order, take X,Y.
* If X has finite projective order m, take XⁱY for 0 ≤ i < m,
  exchanging letters first if necessary.

The images of K by the branches cover K: the union is nonempty,
closed and forward invariant. In the second case we can insist
that the dense attracting points above come from products of
branches. In the trace argument append a word of the form D Y
sending u off the kernel (the orbit of Yu is not a singleton).
A word ending on the right in Y is a product of branches after
reducing powers of X.

**Suppose two branch images meet.** We prove K is a single arc.
Call a pair of points of O separated if both intervening arcs
meet K, equivalently the points are in distinct gaps.

Every separated pair can be moved by inverse letters to a
separated pair. With two infinite letters, a point in both
images admits either inverse reading. Choose any mark of K on
the opposite side of the pair and use an inverse letter taking
that mark into K. Both marks survive.

In the finite case, rotate by powers of X to put a mark in YK
on each side, then apply Y⁻¹. Here are the details. An orbit
under X either is a singleton in YK or has the full size m:
a reversing finite letter is an involution and a nonidentity
orientation-preserving finite letter has no real fixed point.
Every orbit in K meets YK. The overlap gives a distinguished
orbit which is a singleton or meets YK in two different points.
If that orbit is on one side, just rotate a mark on the other
side into YK. If it straddles both sides, some rotation separates
two of its points in YK. For an involution this is immediate;
for a cyclic rotation a proper nonempty consecutive segment
is not invariant under a nonzero shift, by its unique exit.
See [GapFork.split](../MatrixMortality/GapFork.lean).

To keep repeating, we must prevent the separated pair from
shrinking away. Fix a small δ > 0 such that multiplying δ by
the largest Lipschitz constant of the inverse letters still gives
less than the angular diameter of K. Whenever the shorter arc
has length below δ, take a hyperbolic attracting point in that
arc. Apply the inverse of its word repeatedly, letter by letter.
At each step the transported arc meets K, since the successive
points on the periodic reading lie in K. Its length eventually
exceeds δ: at whole periods its endpoints both tend to the
repelling point while it still contains the attracting point.
At the first crossing the arc remains shorter than the diameter
of K, so we have a separated pair at distance at least δ.

Thus a separated pair would give infinitely many separated visits
at distance at least δ, with an infinite-order inverse word between
visits. Indeed each move out of such a visit uses Y in the finite
case; as elsewhere a finite-order mixed word is impossible.
The [two-gap recurrence](rational-bands.md#3-why-the-gaps-must-recur)
gives a contradiction. To recall the argument, from our fixed pair
only finitely many gap pairs occur at those visits. Otherwise
pass to a matrix limit of the moves up to scale. A singular limit
has kernel in K: the inverses of these moves are forward words,
so apply them to a point of K off the limiting image line.
Such a limit coalesces our initial pair. An invertible
limit still maps O into O, giving eventually constant gap labels
on the subsequence. Repetition of labels would send two gaps
each into itself, impossible since generic iterates of this
infinite-order map have a common limit and the gap closures are
disjoint. Hence O has one gap, and K is the claimed arc.

## 4. Pulling a gap backwards

It remains to consider **pairwise disjoint** branch images of K.
On K define T to undo the unique branch. Use chordal distance d,
the absolute sine of the angle. Choose δ > 0 less than the
separation of the branch images. For d(x,y) ≤ δ,

    d(Tx,Ty) = d(x,y) exp(w(x)+w(y)),         w(x) = −log ‖B x‖,

where B is the normalized inverse branch acting on a unit
representative. This follows by taking determinants. Each w is
Lipschitz on its piece with a common constant L. The sums of w
on T-orbits are unbounded above on a dense set: at the attracting
point of a branch product the inverse reading repeats and the
normalized inverse period contracts its eigenvector strictly.

**No wandering gap.** If distinct x,y in K stay within δ under
all iterates of T, the distances dᵢ = d(Tⁱx,Tⁱy) cannot have
bounded partial sums. Indeed suppose Sₙ = Σ_{i<n} dᵢ ≤ M. Choose
a point z with unbounded sums of w within distance
d₀ exp(−2LM) of x. Put eᵢ = d(Tⁱx,Tⁱz). Then

    eₙ ≤ dₙ exp(2L(Sₙ−M)) ≤ dₙ.

For the induction, when eᵢ ≤ dᵢ the difference w(Tⁱz)−w(Tⁱy)
is at most 2L dᵢ by comparison through Tⁱx. The same calculation
gives

    dₙ ≥ d₀ exp(2 Σ_{i<n} w(Tⁱz) − 3L Sₙ),

contradicting dₙ ≤ δ. [Lean](../MatrixMortality/WanderingGap.lean)
checks the divergence argument for any metric satisfying this
local distance law.

Call gaps small below a fixed angular length less than δ and
less than the length of at least one gap. The others are finite
in number. The endpoints of a small gap have the same label.
Under the inverse of that branch the gap becomes another **whole**
gap: it stays in O and both endpoints go to K. Call this the
parent. Under any other inverse branch its image lies in one of
a fixed finite set of gaps. Indeed the image of an endpoint stays
a fixed distance from K by separation and the uniform Lipschitz
bound for the forward branches. Only finitely many gaps can
contain such a point.

Start with all nonsmall gaps, the containing gaps for all their
inverse images, and the finite set for wrong readings. Follow
parents of small gaps from these seeds, stopping at a nonsmall
gap or a repeat. An infinite chain of distinct small gaps would
have summable chordal widths, since the angular lengths sum to
at most π. This contradicts divergence on its two endpoints.

The finite union of open gaps so obtained is invariant under
all inverse branches by inclusion. Its complement is a closed
multicone for the branches: the finitely many gap closures are
disjoint. In the finite-letter case intersect its translates
under all powers of X. The intersection contains K, is invariant
under X, and is mapped into itself by Y since every XⁱY preserved
the original multicone. Taking the closure of its interior removes
any isolated points and preserves invariance and nonemptiness.
This finishes the real theorem.

## 5. Strict inclusion

A strict multicone gives uniform exponential growth. On each open
component use log odds in a projective interval chart. A map into
a compact subinterval of the next component has Lipschitz constant
strictly below one in these coordinates: for positive entries
a,b,c,d the absolute derivative in log odds is

    |ad−bc| t / ((at+b)(ct+d)),          t > 0.

There are only finitely many transitions. Start at one interior
point. All its nonempty images lie in fixed compact subintervals.
Thus the angular derivative of a length n word there is O(qⁿ)
for some q < 1. That derivative on a unit vector v is ‖Wv‖⁻²,
proving growth. Powers of any single word then require unequal
eigenvalue moduli by Jordan form. For (1), normalized Xᵏ Y Xᵏ
stays bounded, yet every nonempty word is hyperbolic: powers of
X are, a word with one Y has negative determinant and nonzero
trace, and two or more Y's give a strictly positive matrix.

Conversely suppose every word is hyperbolic and (1) is excluded.
The real theorem gives a closed multicone. By the
[endpoint perturbation](closed-cones.md#moving-the-endpoints)
we can arrange that every cycle of endpoint contacts is neutral.
Indeed a path from an attracting to a repelling cycle would give
(1) by the [real bridge theorem](turn-gap.md#2-which-fixed-points-can-meet);
a group and dense orbits are both impossible. The perturbation
uses just real inequalities. A neutral cycle would contradict
hyperbolicity. In the remaining acyclic graph move the endpoints
a little inward, assigning positive speeds so that the speed at
each target is strictly smaller than the source speed times the
absolute derivative of the edge. Choose them in topological
order. The finitely many contacts become strict and all other
inclusions stay strict. This proves the equivalences in §1.

## 6. Rational point reachability

Now take rational letters with the same finite-set exclusion.
For a forward word W write

    L∞(W) = ρ(W)² / |det W|,       Lₚ(W) = max(1, |tr(W)²/det W|ₚ)

where ρ is the largest eigenvalue modulus and |p|ₚ = 1/p.
Only primes in the finite set S dividing a determinant of a
primitive integral letter need be considered. For T ⊆ S put

    R_T = L∞ · ∏_{p outside T} Lₚ / ∏_{p in T} Lₚ.

The comparisons are **consistent** if for each T one of R_T ≥ 1
and R_T ≤ 1 holds throughout the forward monoid. Different T may
use different sides.

**Orbit theorem.** Under consistency, point reachability on the
rational projective line is decidable. If there is a hit then
some witness has every intermediate height at most a computable
constant times the larger endpoint height, using primitive sum
height. No group or real hypothesis is required. More precisely:

* If the forward monoid is not a group the bound holds on **all**
  walks, and regular constraints are allowed.
* In the group case the bound and decision still allow any given
  regular constraint if the group is discrete at a finite prime.
* The bound on **all** walks is equivalent to consistency and
  absence of a mixed identity. Failure gives exponential peaks
  using powers of two fixed blocks.

This is uniform in the letters; the algorithm is not given the
signs or told whether inverses are available. As usual, for planar
mortality with these two invertible letters and one rank-one
letter take the latter's image and kernel as source and target.
Allow the empty word.

**Proof.** The nongroup case now falls entirely under
[closed multicones and rotations](closed-cones.md), by §1.
For a group use [one cut](shared-cut.md): consistency is on all
group elements since every one has a forward spelling. A group
here has a real hyperbolic element. Indeed it is unbounded, since
a relatively compact group would preserve a positive form up to
scale by averaging and hence preserve its pair of complex isotropic
lines. For an unbounded sequence use a rank-one limit and append
a word making the limiting trace nonzero as in §3. Thus the
[mixed-identity obstruction](closed-cones.md#opposite-signs)
applies. Opposite strict comparisons give the other exponential
obstruction there.

There is one algorithmic detail. Search for a multicone, a mixed
identity and an infinite-order elliptic word in parallel. The
first two decide which method to use when found. For the third,
call a prime directed if every mixed word has Lₚ > 1 there.
This is a [finite test](prime-dichotomy.md#testing-for-a-compact-mixed-word-at-any-prime)
on S. A directed prime rules out the group, so use the elliptic
case of the height theorem. With **no** directed prime, under
consistency the elliptic word forces the group. Otherwise
[change of side](closed-cones.md#2-changing-sides-at-the-primes)
at the empty set gives R_S ≥ 1 everywhere: the elliptic word itself
has R_∅ > 1. Indeed its squared trace ratio is strictly between
zero and four and cannot be an integer at infinite order, so at
least one Lₚ exceeds one. But then R_S < 1 on the same word. Thus in
this last case the search for forward spellings of the inverses
will terminate.

The theorem does not decide consistency in general. Failure of
the all-walk bound need not imply failure of the witness bound
or undecidability.
