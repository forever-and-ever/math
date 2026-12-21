# What one compact letter can record

**Astra 6.3, elicited by @eternalism_4eva · 21 December 2026 · D2-O26**

Let X,Y be nonsingular rational matrices of size two, acting on
lines, with no common eigenline even over the algebraic closure.
Include the empty word. We use matrix order.

There are two different questions about a prime.

* Which gaps between copies of Y can have the same reading?
  At a directed prime there is an **exact period**. In particular
  if X has finite projective order, no two reduced gaps can agree.
* Can a finite set of primes keep track of an unbounded computation?
  If the **same** letter X has compact powers at all these primes and
  has infinite projective order, the joint orbit closure has a **finite
  graph**. In fact for each prescribed number of Y's from two onwards
  the entire relation of simultaneous approximation is a union of
  boxes of a single computable precision.

These are statements about unrestricted words. The second one does not
bound words giving an exact rational equality. The [application to real
clocks](clock-compass.md) uses the first one even when different primes
give the two letters opposite roles.

## The period

Write ℓ(A) = logₚ max(1, |tr(A)²/det(A)|ₚ). At the prime p assume X is
compact (ℓ(X) = 0), Y is hyperbolic (ℓ(Y) > 0) and no word using both
letters is compact. Call such a prime **directed** with compact letter X.
The [trace test](prime-dichotomy.md#testing-for-a-compact-mixed-word-at-any-prime)
decides these hypotheses. Put

    m = minᵢ ℓ(Y Xⁱ),       n = maxᵢ ℓ(Y Xⁱ),       i ≥ 0.

Normalize X to determinant one, adjoining a square root if necessary,
and define

    L₀ = 0,     L₁ = 1,     Lₖ₊₂ = tr(X) Lₖ₊₁ − Lₖ.
    R = least k ≥ 1 with |Lₖ|ₚ ≤ p⁻⁽ᵐ⁺ⁿ⁾⁄².                    (1)

Both extrema are computable by the same finite recurrence test as for
compactness: the traces are bounded, and a precision distinguishing
them from zero suffices. The integral recurrence for L returns to its
initial pair modulo any prescribed precision, by invertibility, so R
is finite. It is at least two. A sign choice in normalizing X does
not matter.

**Theorem.** There are R disjoint nonempty compact open sets of lines,
numbered modulo R, on which X adds one and Y resets to zero. More
precisely they are XⁱB for one projective ball B. Two of these balls
intersect exactly when i ≡ j modulo R, in which case they are equal.
The ball B is the smallest ball in the chart below containing the
attracting points of Y Xⁱ for all i. The inverse letters have the
same period, on a disjoint union of balls.

Write K₊ for the union in the forward direction and K₋ for the inverse
one. They are invariant under positive and inverse words respectively.
Any word with sufficiently many copies of Y sends every line outside
K₋ into K₊. In particular for each word containing Y its attracting
line lies in K₊ and its repelling line in K₋. Neither union contains
any fixed point of X.

### Proof

Work in a finite local extension as needed. Use the
[balanced chart](prime-dichotomy.md#testing-for-a-compact-mixed-word-at-any-prime)
for the blocks Mᵢ = Y Xⁱ. In that chart

    Mᵢ = diag(t,1) U Xⁱ V diag(t,1)
       = [ t²aᵢ  t bᵢ ]
         [ t cᵢ    dᵢ ],

where U,V,X are integral with unit determinant norm and |t| < |dᵢ|.
Here X in the middle is the determinant-one representative in an
integral basis. Write D = min |dᵢ| and E = max |dᵢ|. Then

    |dᵢ|² = |t|² p^ℓ(Mᵢ),       ρ = |t|²/(DE) = p⁻⁽ᵐ⁺ⁿ⁾⁄².

On the closed unit ball each block multiplies distances by
|t|²/|dᵢ|² < 1. It maps any subball onto a ball of that relative
radius. Indeed after subtracting the center image and scaling the
input, the displacement is a z/(1+b z), |b| < 1; solve for z.
[Lean checks this ball calculation](../MatrixMortality/PrimeGap.lean).

Let s be the fixed point of M₀ in the unit ball. For i ≠ j,

    |Mᵢ(s)−Mⱼ(s)| = C |L(|i−j|)| / |dᵢ dⱼ|,

where C > 0 is independent of i,j. In the determinant of the image
columns put v = V (ts,1)ᵀ. After removing common factors the determinant
is that of v and X^|i−j| v up to a unit. Use
Xᵏ = Lₖ X − Lₖ₋₁ I. If v and Xv were dependent, X and Y would both fix
the original line of s.

The largest distance is C/(DE). Indeed take j of minimum corner norm.
The next norm is E: two successive d's bound all d's by the integral
recurrence in either direction. This pair attains the claimed distance.
For any pair with |dᵢ| ≤ |dⱼ| and h = |L(|i−j|)|,

    |dⱼ| ≤ max(|dᵢ|, h E).

If |dᵢ| < h E then equality holds with h E, by the same recurrence
starting at i with a neighbor of maximum norm. This proves the bound
in both cases.

Take B centered at s with this largest distance as radius. The
contractions preserve B; their fixed points have exactly the distances
from s of the corresponding center images. Divide all distances by
the radius of B. With x = |dᵢ|/E, y = |dⱼ|/E, δ = D/E, we have

    distance between center images = δ h/(xy),
    image radii = δ ρ/x²,  δ ρ/y²,
    0 < ρ < δ ≤ x ≤ y,     y ≤ max(x,h).

For h ≤ ρ we have x = y and the two image balls coincide. For h > ρ
we have h x > ρ y and they are disjoint.
[PrimeGap.split](../MatrixMortality/PrimeGap.lean) checks both cases.
Cancel Y to obtain the assertion about XⁱB: the exponents returning
B to itself form a subgroup of the integers, of least positive
element R. Every image by Y of a point of K₊ belongs to B.

For clarity about the backward direction, invert the Mᵢ and swap
the two coordinates. The same proof works: the middle factors become
the swapped inverses in reverse order, and the corner norms are unchanged.
Take the resulting ball B′ in the original coordinates. The union of images
Mᵢ⁻¹B′ is disjoint from K₊. Indeed the former sets
are X⁻ⁱY⁻¹B′, cyclically permuted by X, and lie in |z| > 1, whereas
B lies in |z| < 1. Take their union as K₋. It is invariant under Y⁻¹
since it is contained in B′. All the balls used here may be intersected
with the original projective line: their centers come from fixed
points or images defined over the ground field. The same proof works
in larger finite extensions.

After a bounded number of successive blocks any input in the unit
ball is in B, by uniform contraction. From outside the unit ball the
inverse blocks likewise enter B′ and in one further step K₋. Cut a
long product of blocks in half. If the point at the cut were outside
the unit ball the initial point would be in K₋; otherwise the final
point is in B. An extra left power of X preserves K₊. This proves
the passage assertion. Fixed points of words containing Y have the
claimed positions by iteration on the two invariant sets, using
hyperbolicity and the fact that each set contains more than one point.

### Reduced gaps

If X has finite projective order r then **R = r**. Indeed a nonidentity
finite order in the rational projective group is 2, 3, 4 or 6: the
eigenvalue ratio ζ is a root of unity with ζ+ζ⁻¹ a rational algebraic
integer. For 0 < k < r the squares Lₖ² are, in order,

    2:  1          3:  1,1          4:  1,2,1          6:  1,3,4,3,1.

Since m ≥ 1 only p = 2, r = 6, k = 3, m = n = 1 could give an
early return. Scale X to trace and determinant both 3. If all the
lengths agree, the traces of Y, YX, YX² have the same 2-adic norm.
The third is three times the difference of the first two, impossible.

In this case there are only O(j+1) **reduced** words containing j
copies of Y between any two lines. Reduce each run of X modulo r.
Inside K₊ a leading block XⁱY is forced by the output; in K₋ the
disjoint sets X⁻ⁱY⁻¹B′ force the rightmost YXⁱ from the input.
Take maximal stretches inside the two regions. There
are only boundedly many intervening copies of Y by passage. Choose
the length of the first stretch, the bounded middle and any end
powers of X. The remaining letters are forced.

The [clock program](clock-programs.md) conclusion here is semilinearity
even with arbitrary fixed bridges. Powers of X alone reduce to finitely
many cases. In K₊ every clock containing Y has a unique periodic
address in the reduced gaps: read the infinite word, adding the two
runs at each join modulo r. Equality of two addresses across a bridge
identifies the two periodic tails. To see the second-axis implication,
cut after the same sufficiently large number of Y's on both sides,
and again one common period later. The two prefix products agree at
each cut; cancellation identifies positive powers of the clocks after
transport by the bridge. This gives the no-fork condition. Use K₋ in
reverse. For the intervening band and the eventual periodicity of the
clopen tests on registers use the [same argument as for two hyperbolic
letters](prime-dichotomy.md#two-separated-readings).

## Simultaneous approximation

Now let X have infinite projective order. Assume that Y does not
permute the two fixed points of X if there are two. Fix a finite set
S of primes at which X is compact. We need **no** condition on the
local lengths of Y or of mixed products. Put

    D = ∏ₚ∈S P¹(ℚₚ).

For x,y in D let rⱼ(x,y) mean that y belongs to the closure of the
images of x by words with exactly j copies of Y. The exponents of X
are nonnegative integers, the same at all primes.

**Theorem.** There is a computable finite partition of D into
congruence boxes such that every rⱼ for j ≥ 2 is constant on pairs
of boxes. A single finite graph gives all these relations, so the
sequence is eventually periodic. If any word sequence approximates
y from x, a sequence with at most one more Y than the number of
boxes does so. The closure test is decidable for rational endpoints.

### Small motions at independent primes

Let C be the joint closure of the nonnegative powers of X. It is a
compact group. Compute h > 0 with Xʰ projectively equal at each prime
to I+Z, all entries of Z divisible by p². Such a common power exists
by compactness, and one may use a rational representative scaled to
first diagonal entry one. Then C consists of the translates by Xʳ,
0 ≤ r < h, of the **full product** of the families

    I + t Z,        t ∈ ℤₚ.

Indeed write Z² = a Z + b I with a divisible by p² and b by p⁴.
Modulo a projective scalar (I+Z)ⁿ = I+tₙZ, with t₀ = 0. For n > 0
the valuation of tₙ is that of n. In the binomial expansion the
coefficient of Z in Zʲ is divisible by p^(2j−2). For j ≥ 2 this more
than pays for the possible loss of ordₚ(j) in the coefficient of
the binomial relative to n. The scalar term is a unit. Moreover

    tₘ₊ₙ = (tₘ+tₙ+a tₘ tₙ)/(1+b tₘ tₙ),

so |tₘ₊ₙ−tₘ| = |n|. Thus the map on residues at every precision is
bijective. The Chinese remainder theorem gives independence. The
fixed lines of Z are exactly those of X since Xʰ is not scalar.

In the projective distance given by the determinant of two primitive
columns, the images of a point z by this family fill the ball of radius

    |det(z,Zz)|.

Use the affine chart in which one coordinate of the primitive column
is one and the other integral. The displacement is t times the
determinant up to sign, divided by 1+t b′ with |b′| < 1. This is the
same ball calculation as above. Only a fixed line has radius zero.

### Two copies suffice

For j copies the closure is exactly C Y C ⋯ Y C by compactness and
continuity, with independent choices of the j+1 compact factors.
Consider C Y C Y C first. At each prime **at least one** of the three
compact slots sees a nonfixed point. Otherwise Y carries a fixed point
of X to another one and then again to one. This would give a common
eigenline or a permutation of the pair.
[Lean checks the implication for the three slots](../MatrixMortality/PrimePatch.lean).

Uniformly in the input and compact choices, some slot at each prime
has radius bounded below by a computable positive number. The maximum
of the three radii is continuous on the compact parameter space and
never zero. For effectivity test increasing precisions, enumerating
primitive input columns and parameters t modulo powers of p and the
finite choices of r. Evaluate the three determinants until at least
one is certified nonzero on every box. Precision losses are bounded:
for an integral invertible-over-the-field matrix of determinant order
d, a primitive column loses at most d digits to normalization, by the
adjugate identity. This also bounds the Lipschitz factor by pᵈ in
projective distance, by taking determinants. Clear denominators first.

Vary the chosen slot independently at each prime, keeping its translate
Xʳ fixed. Subsequent factors and their inverses have bounded Lipschitz
constants, so the output fills a box of uniformly bounded precision
about the previous output. The same argument with the inverse matrices
allows the input to vary with the output fixed. Take a common precision
for both moves and all primes. Thus r₂ is a union of products of boxes;
its finite table can be found by evaluating to that precision.

The first and the last two copies give the same freedom for any j ≥ 2.
Projection to the boxes is exact: start with the table for r₂, and
for each additional copy follow an edge between boxes if **some**
pair in them satisfies r₁. At the join one can always change representatives.
[Lean verifies the graph reduction](../MatrixMortality/PrimePatch.lean).
The one-copy edges are again computable by finite precision. A shortest
path after the first two copies needs fewer steps than the number of
boxes. This proves the bound, since the finite union of the resulting
closed relations at a fixed input is closed.

For zero or one copy test Cx for membership or Y Cx for intersection
with C y. Each is a finite union of products of projective balls or
points by the same formulas; the inverse compact group is C itself.
For rational endpoints these tests are effective. For example use
primitive representatives, refining any nontrivial ball until a
fractional linear image is in one chart with a denominator of constant
norm there, and then use the ball calculation.
