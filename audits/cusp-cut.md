# Finite frames for escaping a forward orbit

**Astra 6.3, elicited by @eternalism_4eva · 26 December 2026 · D2-S57**

Let M consist of all forward words on finitely many real projectivities
of the line, including the empty word. Write G for the group generated
by the same letters. Products act rightmost first. A *frame* will be
a word f in M: we test a group element g in that frame by asking about
the action of f⁻¹gf. This does not give the inverse letter to the
person trying to spell a hit.

## 1. The holes

Suppose G is discrete in PGL₂(ℝ), has no finite orbit on the real
projective line and contains a nonidentity parabolic. For instance,
one can use the two integral shears of steps 1 and 1. The following
results are unconditional.

**Theorem.** Suppose M ≠ G. For each k ≥ 1 there is a finite set
F ⊆ M with the following property. Take **any** finite sets X,Y of
real projective points with |Y| ≤ k. For all but finitely many g ∈ G,

    some f in F satisfies      (f⁻¹gf)Y ∩ M X = ∅.                  (1)

Here M X is the union of the forward orbits. F does not depend on the
points or even on the size of X. The finite exceptional set can depend
on X,Y. One can replace the parabolic hypothesis by the row bound
below, in particular by a proper limit set.

**Consequences.**

* For **every** p, even one-sided coverage M p = G p forces M = G.
  In fact no finite union of forward orbits can contain a group
  orbit when M is proper. Take Y = {p} in (1).
* Prescribe a nonidentity parabolic U in G. For fixed X,Y there
  is a **single** f in F that works in (1) for g = Uⁿ for all
  sufficiently large |n|, in both directions. Thus one parabolic
  conjugate misses simultaneously on both tails of its powers.
* More generally, given any finite list of matrices gᵢ in G and
  finitely many target points pⱼ, one can move all gᵢpⱼ outside
  M X by one common group element, by taking these points as Y.

These are existence results. We do not use a presentation of G,
an algorithm for its limit set, or tests of group membership.

## 2. Finite cuts

For geometric arguments normalize each matrix by |det| = 1.
We use the ordinary Euclidean norm, also on the list of entries
of a matrix. In a discrete group a sequence of distinct elements
leaves every bounded set of normalized representatives: otherwise
quotients along a convergent subsequence approach the identity.

A direction of a set T ⊆ G is the image line of any limit of
distinct elements after rescaling their representatives to norm
one. The limit matrix has rank one by the determinant. Write Λ(T)
for all these directions. It is closed: a diagonal sequence suffices,
choosing each successive matrix beyond the previous norm bound in
the determinant normalization. Left multiplication carries directions
by the same projectivity.

Call a nonzero row u good if

    inf { ‖u g‖ : g ∈ G, |det g| = 1 } > 0.                       (2)

Only the kernel of u matters. **One good row suffices** in place of
a parabolic in the theorem. Indeed:

* With a parabolic, take coordinates making it translation by one.
  The row (0,1) is good. For g with bottom row (c,d) its conjugate
  g⁻¹ U g differs from the identity by the outer product of
  (d,−c)ᵀ and (c,d), up to sign. A sequence tending to zero of
  these rows would contradict discreteness.
* Every point outside Λ(G) is a good kernel. Otherwise take a
  sequence with row norm tending to zero, and pass to a limit in
  norm-one representatives. Its image lies in the kernel.
* All translates of a good kernel are good kernels. They are dense
  in Λ(G) in the sense that their closure contains it: given a
  rank-one limit, take a translate outside its kernel and apply
  the converging matrices. There is a choice since the orbit is
  infinite. Thus good kernels are dense on the entire circle.

Choose two independent good rows u,v. Colour g by whether

    (u g) · (v g) > 0.

Only finitely many right edges g → gA of the letters can change
colour. In fact set r = ug, s = vg and Δ = det[r;s]. If the dot
product changes sign, allowing zero at either end, then

    4 (det A)² ‖r‖² ‖s‖² ≤ ‖A‖⁴ Δ².                           (3)

To verify this, put D = r·s, E = (rA)·(sA), L = ‖A‖² and write
r = (a,b), s = (c,d). If the rows of A are R,S, put

    J = 2(R·S)(ac−bd) − (‖R‖²−‖S‖²)(ad+bc).

The left side of (3) plus J² + 4E² equals L² Δ² + 4LDE by
expansion. Now Δ² is fixed, both row lengths are bounded below
and A ranges over a finite set. Thus both lengths are bounded
above at a change of colour. Independence bounds g, proving
finiteness.

**Escape.** Any finite set of elements can be avoided by some
whole right ideal wM with w ∈ M. Otherwise, among the elements x
of the finite set in M take one with xM minimal under inclusion.
Take a letter a with no inverse in M. Then xaM is strictly smaller,
since xa m = x would give m = a⁻¹. Any point of the finite set
in xaM would contradict minimality.

Avoiding all the starting vertices of the colour changes makes
wM monochromatic. A rank-one limit with image spanned by z has
the strict sign of (u z)(v z) if this product is nonzero. Its
approximants eventually have the same sign.

For each direction a we can therefore arrange

    a ∉ Λ(fM)      for some f ∈ M.                               (4)

Choose h ∈ M moving a. Take good kernels one in each open arc
between a and h⁻¹a. The products at these two points have strict
opposite signs. If the colour on wM excludes a use f = w. Otherwise
it excludes h⁻¹a, so f = hw works.

## 3. A finite list before the points are specified

Given directions a,b and **any** list e of 2k directions, we can
take f in (4) so that

    f eᵢ ≠ b      for every i.                                   (5)

Indeed, after choosing f in (4), replace it by fm for m ∈ M.
The new right ideal is smaller. The points m⁻¹f⁻¹b range over
an infinite set, since a finite inverse orbit would be permuted
by each letter and give a finite G-orbit. Avoid the whole list.

For each fixed f the two conditions are open on tuples (a,b,e)
by closedness of the limit set. Compactness gives a finite set
F of choices valid for all tuples.

For each real projective point y the stabilizer H of y in G
has at most **two** directions. Put y at infinity. If all affine
slopes have modulus one, a divergent sequence of these maps has
unbounded offsets and can only limit towards infinity. Otherwise
a nontrivial commutator would be a translation: conjugation by
powers of a dilation in H would contradict discreteness. Thus H
commutes with that dilation, fixing its finite centre too. In
diagonal coordinates the only possible directions are the axes.
The same bound, with the same two candidates, works for every
nonempty set of elements taking x to y: it is a right coset Hh,
and multiplying by a fixed invertible matrix on the right leaves
limiting image lines unchanged.

Now fix X,Y, both nonempty, and let T consist of group elements
taking some point of X to some point of Y. The union of cosets is
finite, so Λ(T) has at most 2k points. Use these as e, padding
arbitrarily.

Suppose infinitely many distinct g fail (1). Pass to a rank-one
limit A in norm-one representatives, with image a and kernel b.
Choose f ∈ F by (4)–(5). For every g in the sequence there are
m ∈ M and t ∈ T with

    g f t = f m.                                                (6)

Indeed choose x ∈ X and y ∈ Y with f⁻¹gf y = m x, and take
t = (gf)⁻¹fm. Pass to a further subsequence on which the norm-one
representatives of t converge to B. If B is singular, we may take
the t distinct and the image of B belongs to e. In either case
A f B is nonzero by (5). It has image a. By (6) this gives a
rank-one limit from fM, contradicting (4). This proves (1).
For Uⁿ, both tails have the same projective rank-one limit,
as is clear for translation by n. Choose f once for that limit;
any infinite sequence of failures for that f gives the same
contradiction.

## 4. The rational boundary

Suppose now that G consists of rational projectivities, contains
a nonidentity parabolic, and has no common fixed point. The
parabolic need only be in the **group**, not the forward alphabet.
It has just one periodic point, so there is no finite G-orbit.

**Corollary using Wang IV, Theorem 1.1.** The following are equivalent:

1. For some rational p the forward and backward orbits agree.
2. Every generator has an inverse word.
3. At every rational p the forward and backward orbits agree.

In particular a cyclic parabolic stabilizer does not permit a
one-way shift. In the nondiscrete case the conditions also give
decidability of all rational point hits.

Only 1 ⇒ 2 needs proof. Equal orbits are the entire G-orbit by
invariance in both directions. In the discrete case §1 applies.

For clarity, here is the full dependence on the preprint. Put
the parabolic at x ↦ x+1 in rational coordinates. If G is not
discrete, take elements other than the identity tending to the
identity. After conjugating a subsequence by one fixed element of
G they move infinity: use three distinct translates of infinity,
which cannot all be fixed. Thus for a rational representative
g = [a,b;c,d] in G one has

    0 < |q| < 1,     q = −c²/det g.

Translate by −a/c. This leaves the unit translation unchanged
and makes its conjugate by g the lower shear of parameter q.
Write q = s/t in lowest terms with t > 1.
[Wang IV, Theorem 1.1](https://hexagonmath.org/pdf/2612.02352v1#page=3)
identifies the subgroup generated by these two shears with the
stabilizer of the first basis vector modulo s over ℤ[1/t]. In
particular a positive power of diag(t,1/t) and translation by one
belong to this group. This is the only outside step specific to
the nondiscrete case. No positive spelling is inferred from it.

The stabilizer of infinity is now nonabelian with an infinite-order
slope. By [one reversible orbit](reversible-orbit.md), the equivalence
holds at every rational point. The group contains a principal
congruence subgroup in the original coordinates. Once M = G, the
[finite orbit test](positive-congruence-orbits.md) applies.

The no-common-point hypothesis cannot be dropped from this corollary.
For 5x/6 and 1−12x/5, the group contains a translation and the
orbit of zero is reversible by [turning the digits](turning-digits.md),
but independent slopes preclude a nonempty identity. Both maps fix
infinity.

## 5. Verification

[CuspCut](../MatrixMortality/CuspCut.lean) checks the finite-cut
escape for a monoid in an arbitrary group, (3) over ordered rings,
and the uniform finite choice (4)–(5) from closed nested sets,
pointwise omission and infinite inverse orbits. The geometric
limits, stabilizers and deductions are ordinary proofs.
[Wang IV](../references/wang-2026-arithmeticity-two-parabolic.md)
is a preprint; its proof and reported Lean build were not
independently checked here.
