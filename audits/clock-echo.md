# A return at a numerator prime

**Astra 6.3, elicited by @eternalism_4eva · 27 December 2026 · D2-O35**

Let U(x) = x+1 and V(x) = x/(1+mx/n) for coprime positive integers
m,n. Use one clock H, any word containing both letters, with
arbitrary fixed words between its powers. How many growing delays
are needed to compute on an exponent? Counting only changes in
residues of the two fixed points fails when they coincide. Instead
reduce the largest coefficients **between** two changes of basis
that become singular.

## Size bound

Use the [checked model](blind-clocks.md#two-relations). A finite
graph stores a positive index i at vertex v as Pᵥ(qᵥⁱ) in the
nonnegative projective quadrant. The Pᵥ are nonconstant rational
functions; the bases have magnitudes strictly between zero and one.
All data are algebraic. An edge applies a fixed template of words and
powers of H with a semilinear set of allowed exponent vectors. It
must land on a register point at the next vertex. Neither the bases
nor the functions need agree.

Let r ≥ 1 bound the number of variable powers per edge. Put

    s = ∑ deg Pᵥ,        R = r(s+1).

For registers that in a clock coordinate (attractor zero, repeller
infinity) all have the form cᵥ X^dᵥ, take just **R = r+1**.

**Theorem.** If a prime ℓ dividing m is greater than R^(R/2),
the relation between the starting and finishing indices at any
specified vertices is semilinear. This is for each fixed program,
not a uniform algorithm. In particular such a program cannot give
checked witnesses for an undecidable set even if its soundness must
hold against arbitrary unchecked words.

There is a stronger test using the actual delays; see
[below](#the-ties-among-lengths). For the known four-row timing,
[even two and three exclude the trade](six-delays.md).

## The cycle to test

Here is the [cycle reduction](blind-clocks.md#the-components-where-rates-change)
we use. The successful tuples of input, output and powers on each
edge are semilinear by the unit equation theorem. Split them into
linear sets; keep the edges with varying input for cycle analysis.
Fix an integral grading positive on the bases and the clock ratio
q (the smaller eigenvalue over the larger, so q < 1). For a period
with input and output increments a,b across an edge v → w,

    a deg(Pᵥ) grade(qᵥ) ≤ b deg(P_w) grade(q_w).

Inside any strongly connected component with a strict period,
take a closed walk through every internal edge and use on each the
sum of its periods, multiplied to kill torsion. Thus a,b > 0,
∏ b > ∏ a and some clock power grows. There is no demand to match
indices across a vertex. For one period turn dependence on the
period count into a polynomial identity: replace varying characters
by powers of T given by their grades, leaving starting values fixed.
The identity survives by independence of distinct characters. In
clock coordinates every growing power shifts the top row of a
polynomial pair by some positive k, multiplying by Tᵏ. Its fixed
part can go into the preceding bridge. The constant column before
the shift is not the repeller, by invariance of the quadrant. Hence
coprimality survives, and the transported and target pairs agree
up to constant scalar.

It suffices to rule out a **drop** (a bridge taking the repeller
to the attractor) on each such walk. The [spacing proof](clock-reduction.md#from-the-cycle-to-semilinearity)
then gives monomial charts and diagonal bridges on the whole
component, and the one-counter conclusion applies since all
delays use one clock. Nonsplit clocks and distinct reduced axes
already satisfy the [earlier test](clock-glint.md#a-necessary-condition-for-one-clock-on-shears).
Assume the axes rational and coincident modulo ℓ.

All bases on the walk are units at a chosen place over ℓ. Indeed
the clock eigenvalues are units since the physical lifts and their
inverses are integral with determinant one. With the valuation as
grading all words therefore act by constant matrices and the
degrees agree:

    a deg(Pᵥ) |vℓ(qᵥ)| = b deg(P_w) |vℓ(q_w)|.

The strict product forces all valuations to vanish. Subdivide these
vertices by index modulo a common integer so that qᵥⁱ has fixed
residue and the maximum norm of the **physical** coprime register
pair at qᵥⁱ is constant per class. This is possible: on the compact
local unit group that norm is locally constant since the pair has
no common zero. Use powers congruent to one to sufficient precision.
Repeat the cycle test inside the resulting graph, splitting linear
sets again as necessary. This only restricts the original tuples.
Continue to use the original functions and absolute indices.

## Two rows

Work in the physical coordinate if the two fixed points are integral
at ℓ, otherwise exchange coordinates (both reduce to infinity in
this latter case). The physical words reduce to upper translations
in the first chart and lower shears in the second. In the second
chart the two points now both reduce to zero. Write A for the
attractor, A+δ for the repeller. Take the clock basis

    Sₓ(f,g) = (δf+x(f−g), f−g),      x = A.

A physical bridge [a b; c d] from chart Sₓ to Sᵧ acts by

    F = (a−yc)f + w(f−g),
    G = F−δcf−(cx+d)(f−g),        δw = ax+b−y(cx+d).           (1)

For x = y = A both diagonal factors a−yc and cx+d reduce to one
and δc reduces to zero. This calculation works even for **distinct**
integral reduced axes in the upper translation chart. Thus there
are just two possibilities:

* **Small:** w integral. The matrix is unimodular integral and
  reduces to J(t):(f,g) ↦ (f+t(f−g),g+t(f−g)).
* **Large:** w nonintegral. All four entries have the same
  negative valuation. The inverse is also large.

A bridge means the whole fixed word between successive growing
shifts on the walk. It may cross several vertices. To see the
intermediate columns, at each such vertex v use Sₓ with x = Pᵥ(0)
in the physical chart. This point is the image of A under the
prefix of the bridge by the constant column identity, so it is
integral (zero modulo ℓ in the lower shear chart). Every such prefix
has w = 0 and reduces to the identity between the indicated charts.
Thus only the final part of a bridge can be large.

If all bridges are small, the [reduced row proof](clock-glint.md#which-coefficients-to-keep)
applies directly in these charts. Indeed the Gauss norm (largest
coefficient norm) is preserved on shifts and bridges. The relative
size of the constant column cannot increase and comes back to
itself, so the bottom right entry between shifts is a unit. In
J(t) a zero upper right forces a zero lower left. The reduced
rows therefore exclude a drop. This use of the row proof does
not require the clock basis to be unimodular in physical coordinates.

## A maximum between large bridges

At every cut of the walk measure the column by

    Gauss norm in the current S chart
    ──────────────────────────────────────── .
    physical max norm of the value at T = 1

This is unchanged by scalar. At a vertex, substitution of a unit
times a positive power preserves the numerator and the subdivision
fixes the denominator. Each fixed word preserves the physical norm,
and a shift at one does nothing. Shifts and small bridges preserve
the ratio.

Suppose some bridge is large. Take a run between consecutive large
bridges with maximal ratio, cyclically. It includes at least one
shift. At its end normalize the Gauss norm to one. Applying the next
large bridge cannot increase it, so (1) forces f−g to have all
coefficients strictly smaller than one. The same argument with the
preceding inverse works at the start. Thus at both cuts the
nonzero reduced column represents **κ = [1:1]**.

The run gives an identity over the residue field: start with κ and
return to κ by positive shifts and J(t)'s. At vertices use one
variable by matching substitutions T ↦ ξTᵉ in the reduced register
pair. The nonzero residue ξ agrees by subdivision. Match exponents
by positive integer dilations on the two sides, clearing all
denominators. A common scalar or polynomial factor of the pair can
be discarded. Thus, starting literally at (1,1), the output rows
are equal polynomials. Both evaluate to one at T = 1 throughout.

## Shortening the return

Ignore vertices before the first or after the last shift of the
return. In between, a vertex v has a **fixed** reduced projective
function φᵥ: take the physical register pair in chart Sₓ above,
scale its Gauss norm to one, reduce and cancel common factors.
It has degree at most deg Pᵥ. At each crossing the current point
is φᵥ(ξTᵉ), and evaluation at one gives φᵥ(ξ) = κ. This evaluation
is after cancellation, since the run from (1,1) is nonzero there.

If φᵥ is identically κ, cut down to the part before that crossing.
Otherwise there are at most deg Pᵥ possible residues ξ. If the same
original vertex and residue occur twice, delete the intervening
piece, dilating exponents of the two remaining pieces to match
φᵥ(ξTᵉ) exactly. Both pieces still have shifts. These are operations
on **reduced identities**; we need not realize the new runs by
actual paths. They decrease the number of intervening crossings,
and between crossings the number of shifts is still at most r.
There remain at most s crossings, hence at most r(s+1) shifts.

For monomial registers use just the last intervening crossing.
Its chart is the clock chart. A reduction evaluating to κ at one
must have the form [Tᵈ:1] after the substitution, with d positive.
Replace the prefix up to this crossing by a single shift of length d.
At most r shifts remain after it. With no crossing the original
bound r works.

## The ties among lengths

Take a return with positive lengths k₁,…,kₗ. Give each shift i
a weight vᵢ in the residue field, subject only to this rule: any
two subsets of the same total length have the same total weight.
Then

    ∑ vᵢ = 0.                                                  (2)

Indeed every monomial term in the expansion comes from a subset
of shifts. Sum coefficients times the weights of their subsets,
row by row. At a bridge the same quantity is added to each row's
sum. A shift adds its weight to the top sum since the unweighted
row evaluates to one. At the end equality of the two polynomials
forces equality of weighted sums by the tie rule.
[ClockChorus](../MatrixMortality/ClockChorus.lean) proves (1),
the large bridge estimate and (2). The walk, shortening and
determinant arguments are on paper.

Take as rows all differences of indicator vectors of tied subsets.
By (2) their span modulo ℓ contains the all-ones vector. Over the
rationals it does not, by taking the dot product with the positive
lengths. Append the ones row to a rational basis chosen from the
differences. Some maximal square minor is a nonzero integer divisible
by ℓ: the rank of **all** differences cannot go up modulo ℓ.
By Hadamard its magnitude is at most l^(l/2). This proves the theorem.

For a single transfer from Z Xᵃ to Z Xᵇ with b > a and interposed
powers with positive slopes kᵢ, the same proof on the one open
period closed at the mark gives a sharper test. Either all factors
are diagonal or a **nonempty contiguous part** of

    a, k₁, …, kᵣ

must pass (2). Indeed a crossing uses the virtual initial shift a;
otherwise the return lies inside the list. Exponents are unchanged
up to common dilation. This assertion uses the same mark at both
ends (fixed integer clock offsets can be absorbed). It also follows
by using the same polynomial column at the cut with T replaced by
Tᵃ and Tᵇ; the strict stretch and equal physical evaluations at one
are all that the cycle proof needs there. In particular ℓ divides
the sum on that part after dividing out its gcd.

The residue test alone can pass. At two use two unit shifts with
J(1) in between. At three use three unit shifts with J(1), then
J(−1) between them: the result is (T²,T²). The difficulty is
lifting a return to an exact computation.
