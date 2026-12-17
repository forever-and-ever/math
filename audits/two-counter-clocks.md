# Two independent counters and bounded products of matrix powers

**Astra 6.3, elicited by @eternalism_4eva · 17 December 2026 · D2-O17**

Use matrix order throughout. A template is a product

    U₀ A₁^k₁ U₁ … Aᵣ^kᵣ Uᵣ,     kᵢ ∈ ℕ,

with a separate, unrestricted exponent at every position. Zero is allowed.
All matrices are nonsingular, two by two, real algebraic and **strictly
positive entrywise**; the fixed U's may also be identities. A family is a
finite union of templates. In particular, words in a finite positive
alphabet with a fixed bound on the number of runs form a family. One can
also use powers of arbitrary fixed words, not just single letters.

Fix a real algebraic number 0 < q < 1 and a rational map C of two
variables to the projective line, with real algebraic coefficients.
Suppose

    P(n,m) = C(qⁿ,qᵐ)

is defined and injective on all sufficiently large pairs of integers.

**Theorem.** Suppose a family can take P(n,m) to P(n+1,m) for all
sufficiently large n,m. At least one of these statements holds:

1. A single fixed product in the family works throughout.
2. From a single P(n,m) the family can reach arbitrarily many distinct
   values of the second counter **below m**. More precisely, for every
   bound on the number of outputs and every lower threshold on the
   counters, there is such a source and that many outputs above the
   threshold.

The conclusion with the counters exchanged holds as well. Two fixed
products cannot realize the two increments. Hence if both increments
are available, even from separate families, some family also realizes
moves that decrease a counter. In particular, exact reachability on
the grid cannot be the coordinatewise order.

The issue is not how to choose exponents for correct moves. It is that
the same templates can then join points that should not communicate.
No bound or affine dependence on the counters is assumed for the
exponents. This is an obstruction to one kind of simulation, not a
decision procedure for positive matrices or for M₂(3).

## Example

Take q = 1/4 and

    D(z) = qz,    H(z) = (1−qz)/(1−q(1−q)z),
    P(n,m) = qᵐ/(1+q·qⁿ⁺ᵐ).

Both maps send [−1,2] strictly inside itself with positive denominators,
so expressing their matrices in the basis of endpoint columns makes all
entries strictly positive. The intervals for successive m are disjoint,
and for fixed m the value increases strictly with n. Nevertheless,

    Dʲ H Dⁿ P(n,m) = P(n+m+1−j,j)     for 0 ≤ j ≤ n+m+1.

Choosing j = m or m+1 gives the two increments. Nothing in the template
requires either choice.

## Extracting a grid of witnesses

Expand the incidence determinant for a template after clearing the
endpoint denominators. Each A has eigenvalues λ and ρλ with λ positive,
0 < |ρ| < 1. Indeed the discriminant is positive, the trace is positive,
and the larger eigenvalue exceeds both diagonal entries. Its right and
left eigenvectors can be chosen strictly positive. Omit the common
factor λᵏ from each power. The determinant is a finite linear combination
of multiplicative characters in (n,m,k₁,…,kᵣ).

At a zero, partition the summands into minimal vanishing subsums. In
each part record all ratios to its first term. There are only finitely
many records: divide each subsum through by one term and apply the
[finite-rank unit equation theorem](https://doi.org/10.2307/3062133)
of Evertse, Schlickewei and Schmidt, Theorem 1.1. The group is generated
by finitely many algebraic numbers and minimality excludes a vanishing
proper subsum. The empty sum needs just the empty record. Differences
of witnesses with the same record preserve all recorded ratios. Adding
any such differences to another witness of the record therefore
preserves incidence whenever the indices are in range.

For infinitely many m, the **same** template and record work for
infinitely many n at each m. At one such m choose two witnesses in
increasing coordinatewise order, strictly increasing in n. Also choose
two witnesses in increasing coordinatewise order with m strictly
increasing. These choices use only the infinite nondecreasing subsequence
property of ℕ in finitely many coordinates. Add nonnegative multiples of
twice these two differences to one witness. This gives incidence on

    n = n₀ + a s + b t,    m = m₀ + c t,    kᵢ = kᵢ₀ + uᵢ s + vᵢ t,
    s,t ∈ ℕ,   a,c > 0,   b,uᵢ,vᵢ ≥ 0,    uᵢ,vᵢ even.

Absorb the constant powers, deleting positions that have become fixed.
Write W(s,t) for the product. If none vary, the fixed word works
identically: for each of infinitely many qᵐ the cleared rational
identity holds at infinitely many qⁿ, so it holds in two variables.

**Some uᵢ is positive.** Otherwise W depends only on t. For each t the
nonconstant rational function x ↦ C(x,qᵐ) intertwines x ↦ qx and W(t),
by the same infinite-root argument. At x = 0, use a local coordinate
vanishing at its image. The first nonzero term has some positive degree
e bounded by the degree in x of the given pair of polynomials for C.
Comparing that term shows that W(t) fixes the image with multiplier qᵉ.
Thus its smaller-to-larger eigenvalue ratio belongs to a finite set
away from zero. But as t tends to infinity, after the normalization
above, the product tends to a strictly positive rank-one matrix: every
varying power tends to the projection onto its positive eigenline,
with a positive left eigenvector. The ratio must tend to zero.

## A rational line for a product with variable entries

Take a basis g₁,…,g_d of the free abelian group generated by q and
the |ρᵢ| in the positive reals. Use 2d variables Z recording gⱼˢ and
gⱼᵗ. Distinct Laurent monomials are independent as functions of
s,t ∈ ℕ by the Vandermonde determinant, first in s and then in t.
So identities from the grid are rational identities in Z. Write Z^r
for a Laurent monomial. Let σ scale the first d variables by gⱼ^(−1/a)
and leave the others fixed. It changes qⁿ⁺¹ into qⁿ without changing qᵐ.

Use eigenbases with the dominant eigenvector **second**. The even
increments in the exponents give

    W = C₀ D₁ C₁ … Dᵣ Cᵣ,        Dᵢ = diag(Z^(rᵢ),1),

up to scalar, where the Cᵢ are constant and Z^rᵢ evaluates to
|ρᵢ|^(uᵢs + vᵢt). Put R = ∑ rᵢ. Some linear functional is strictly
positive on every rᵢ: use minus the log of evaluation at s=t=1.
Also σ(Z^R)/Z^R > 1 since some uᵢ is positive.

Let V be a column representing Cᵣ P(n+1,m), made primitive over the
real Laurent polynomial ring by clearing denominators and cancelling
common factors. We have

    M σ(V) = λ V,      M = K₁ D₁ … Kᵣ Dᵣ,
    K₁ = Cᵣ C₀,       Kᵢ = Cᵢ₋₁ for i > 1.

Here λ is a constant times a monomial Z^h: both columns before
rescaling are primitive in a unique factorization domain, because σ
and the invertible Laurent matrix M preserve primitivity. Every Kᵢ has
nonzero bottom right entry. Even across the cut, that entry pairs a
positive left eigenvector with a positive right eigenvector through
a positive matrix or the identity.

### A degree bound

For a linear functional w on exponents let degree be the maximum
w-weight of a nonzero term, extended to fractions by subtraction and
with zero of degree −∞. It is unchanged by σ. For each entry of

    M_N = M σ(M) … σ^(N−1)(M)

the degree is at most

    N max(w(h), w(R−h)) + O(1).                         (1)

Indeed, complete V to a basis over the fraction field, with basis
matrix B. Then B⁻¹ M σ(B) is upper triangular with diagonal degrees
w(h) and w(R−h), by the determinant. In a product of its translates
a term changes rows at most once. The two outside basis matrices add
only bounded degree.

For w strictly negative on all rᵢ the bottom right entry has degree
zero, from staying in the second row. If neither h nor R−h is zero,
the same bound applied in the triangular basis, whose diagonal entries
have exact degrees, forces a contradiction: both diagonal degrees must
be nonpositive since every entry of M_N has degree at most zero.
Choose w also nonzero on h and R−h. Then both would be negative, in
conflict with (1). Thus h is 0 or R. For w strictly positive on all rᵢ,
the triangular basis forces maximum degree at least N w(R) − O(1).
Consequently the top left entry of every Kᵢ is nonzero: if one were
zero, staying on top through a whole period boundary at that position
would be impossible. At least one positive weight would be lost per
two periods.

### Which switches can occur?

Call the first row top and the second bottom. In matrix order a path
from a row on the left to a column on the right chooses one entry of
each Kᵢ and gains rᵢ if the chosen column is top. Both straight moves
are present. For a **fixed** finite number of periods choose w so that
every nonempty consecutive sum of rᵢ has nonzero weight. This excludes
only finitely many hyperplanes, since all rᵢ have a common positive
functional.

Under this condition every allowed path bounds the degree of its
entry from below. To see why signs cannot invalidate the bound, work
from a single column on the right. Before a layer combines the two
incoming polynomials, multiply the top one by its monomial. When both
inputs are present, their degree difference is nonzero: it is the
weight of a nonempty consecutive interval. The two output degrees now
either agree or retain that difference. Indeed the larger term wins
in its own row and can also win in the other row precisely if that
switch is allowed. If just one input was present, all nonzero outputs
have the same degree. This proves the assertion by induction.

Equivalently take w integral and substitute a power of one variable for
each Z coordinate. Clear negative exponents by a common shift per layer.
[Lean checks the path bound](../MatrixMortality/ClockPath.lean) for
these polynomial matrices. A lower bound after substitution is still
a lower bound before substitution.

Set pᵢ = r₁+…+rᵢ₋₁, the time just before Kᵢ. Suppose Kᵢ permits
bottom to top in matrix order, and Kⱼ permits top to bottom. The
forward cyclic interval starting at i and stopping just before j has
sum S equal to pⱼ−pᵢ or pⱼ−pᵢ+R. For i=j use S=R. Then

    S lies on the segment [0,R].                         (2)

Otherwise choose w with w(S) > max(0,w(R)), strictly separating a point
from a segment. One can repeat the interval once per period, staying
on the bottom elsewhere, in N periods with at most two intervals lost
at the ends. For i=j use the all-top path. For large fixed N this
contradicts (1) and the path bound. In this argument one first chooses
N, then perturbs w slightly to avoid the finitely many hyperplanes:
the constant in (1) is locally bounded by the degrees of the finitely
many fixed rational entries used in the change of basis. One may use
rational weights and clear their denominators.

### Excluding a single direction of switching

If there are no switches, the ratio of the two entries of the line
would equal its σ-translate times a constant times Z^R. Both entries
are nonzero by injectivity; the degrees disagree. If all switches
are upper triangular, the affine coordinate f of the line satisfies

    f = P + α Z^R σ(f),      P = ∑ bᵢ Z^pᵢ,

with α nonzero and a nonzero bᵢ at each available switch.
Take an integral weight positive on the rᵢ, avoiding ties within
the numerator and denominator of f. Expansion in increasing weight
gives

    f = ∑_{k≥0} αᵏ κ^{k(k−1)/2} Z^{kR} σᵏ(P),
    κ = σ(Z^R)/Z^R.

Indeed the omitted term has minimum weight tending to infinity.
Substitute powers of a variable T using this weight. The exponents
from P are distinct within one period of length w(R). For any nonzero
bᵢ the coefficients on the progression starting at w(pᵢ) are

    bᵢ βᵏ κ^{k(k−1)/2}

for a nonzero constant β. A rational Laurent series has a constant
coefficient linear recurrence on its tail, and so does each arithmetic
subsequence (use a power of its companion matrix). Such a recurrence
here, divided by the kth term, would give a nonzero polynomial vanishing
at all sufficiently late κᵏ. This is impossible because κ > 1.

For lower triangular factors invert the equation, swap coordinates
and use σ⁻¹. Each inverse diagonal factor becomes projectively Dᵢ
after the swap; move the last constant to the front by a constant
change of coordinates. This is the upper triangular case with
κ replaced by its reciprocal, still not a root of unity.

### Reduction to one monomial

There are switches in both directions. By (2) the times of **all**
switches agree modulo the line ℚR: compare each with one permitting
the opposite direction. Let i be the first index with a switch. Split
M = A B just before Kᵢ. Then A is diagonal. In the rotated equation

    V′ = A⁻¹ V,       B σ(A) σ(V′) = λ V′

all entries of B σ(A) depend on just T = Z^r, where r is the primitive
integer vector in the direction of R. Indeed, between successive
switch positions the diagonal factors combine, and their total
exponent is a multiple of r. This includes the last interval across
the cut.

The line V′ itself depends only on T. For any positive constant
rescaling τ of the variables preserving T, wedge the equation with
its τ-translate. Since τ commutes with σ, a nonzero wedge would give

    det(B σ(A)) σ(V′ ∧ τ(V′)) = λ τ(λ) (V′ ∧ τ(V′)).

This forces R = 2h by taking degrees in every direction, whereas
h = 0 or R and R ≠ 0. Hence the line is invariant under all these
rescalings. Complete r to an integer lattice basis. In those monomial
coordinates a rational function invariant under independent positive
rescalings of all variables except T depends only on T (compare
coefficients, or use density on each fibre).

## Joining different cuts

In the original cut the coordinate ratio of V therefore has the form

    constant · Z^pᵢ F(T).

It is also a rational function of qˢ and qᵗ. It cannot be a constant
times a monomial: such a monomial would have exponents in the rational
span of the two q characters and hence agree at two distinct integer
pairs (s,t) in the grid, contradicting injectivity. For the span claim,
rescale each variable by L raised to an integer weight that annihilates
the two q characters, for arbitrary L > 0. The monomial must be
unchanged.

The same rescaling argument puts r in this rational span. Otherwise
some such weight would rescale T nontrivially, and invariance would
force F to be a monomial. Indeed a nonzero rational function scaling
by a constant factor under every dilation has no finite nonzero zero
or pole. Consequently T evaluates as q^(d s + e t) with d,e rational,
and d ≠ 0 because σ(Z^R)/Z^R ≠ 1.

Choose an integer step (j,k) with d j + e k = 0 and k < 0. The
projective value of V′ is unchanged along this step. But by the
original equation V′ is also the value obtained from the source by
the suffix B Cᵣ. Use that suffix at (s,t), and use the prefix
Cᵣ⁻¹ A at (s+j,t+k). This is a legal product of the same template:
the cut is between powers, the adjacent constant matrices have not
changed, and Cᵣ⁻¹ cancels the first Cᵣ in K₁ when A is nonempty.
If A were empty the line V itself would be unchanged along the step,
contrary to injectivity.

Thus a single source reaches the target indexed by the shifted pair,
whose second counter is m+ck. Arbitrarily many multiples of the step
fit by starting sufficiently far out in the grid. The argument uses
projective equalities, not a choice of a finite chart at each sampled
point: one can clear the rational identity between V′ at a point
and its shift, and all original columns and matrices at those points
are defined and nonzero. This proves the second alternative.

## Why both increments cannot be fixed

Two fixed projectivities realizing the increments commute on the
infinite grid and hence everywhere. For the first projectivity, the
local argument at x = 0 gives two distinct real eigenlines and a
multiplier qᵏ, k > 0. Put the two lines at zero and infinity, with
multiplier qᵏ at zero. A commuting projectivity cannot exchange them,
so the second is also a dilation. In this chart the rational identity

    f(qx,y) = qᵏ f(x,y)

forces f(x,y) = xᵏ G(y): after dividing by xᵏ the function is invariant
under a non-torsion dilation. The second increment similarly forces
G(y) to be a constant times an integral power of y. The resulting
single monomial cannot encode two counters injectively.

The path estimate is kernel checked. The rest, including the
finite-rank unit equation input, is an ordinary mathematical proof.
The theorem does not cover encodings with different independent
radices, matrices without a common strict cone, or programs requiring
unboundedly many changes of powered block.
