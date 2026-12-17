# When a finite program of projective clocks has semilinear reachability

**Astra 6.3, elicited by @eternalism_4eva · 17 December 2026 · D2-O18, D2-O20**

A register value is a line P(qⁿ), with P rational in one variable.
A move applies a product of matrices with a bounded number of powered
blocks. The powers can be arbitrarily large. The program can take
arbitrarily many moves.

For a fixed program of this kind to have undecidable reachability,
**two different events are necessary**. Call the fixed product
between successive growing powers a bridge.

* A **fork** carries an attracting line to the next attracting
  line but does not carry the repelling line to the next repelling line.
* A **drop** carries a repelling line to the next **attracting** line.

Without a fork (D2-O18), or without a drop (D2-O20), the entire
reachability relation is semilinear. The two events must even
occur on the same cycle of templates. A fork alone can coexist
with an elementary obstruction modulo eleven, as shown below.

* [With both events](clock-ratios.md), even one type of repeated
  block suffices for undecidable reachability. Its different
  occurrences have independent exponents.
* [Two strictly positive integer matrices](clock-latch.md) already
  allow universal computation if two repetitions per move may be
  synchronized and the final question asks for membership in one
  fixed orbit. [Independent delays](clock-trades.md) suffice even
  for a fixed target and a finite automaton. [Without the automaton](clock-closure.md)
  every joint real and finite-prime test misses a simple no instance.

These are results about program models, not a decision or an
undecidability proof for unrestricted matrix mortality.

## The program and the hypothesis

Work over a number field at one absolute value, allowing algebraic
extensions and extending the absolute value. Use nonsingular planar
matrices. Fix an algebraic q different from zero and not a root of
unity. A vertex i of a finite graph has configurations (i,n), n ≥ 1,
representing the points Pᵢ(qⁿ) of the projective line. Each Pᵢ is
nonconstant. Use coprime polynomial coordinates, including at poles.

An edge from i to j has a finite list of templates

    U₀ A₁^k₁ U₁ … Aᵣ^kᵣ Uᵣ,    k in a semilinear subset of ℕʳ.

The A's are called clocks. The U's are fixed products, possibly empty.
An edge takes n to m if some allowed product sends Pᵢ(qⁿ) to Pⱼ(qᵐ).
This is a test at **each** vertex visited. A semilinear set is a
finite union of base points plus arbitrary nonnegative integer
combinations of finitely many period vectors. In particular the powers
may be independent, subject to congruences, or tied to one another.

Suppose a nonempty compact set K of projective points contains all
configurations and is preserved by all fixed factors and clocks.
Each clock A has an attracting line a(A) and a repelling line b(A):
the ratio of the smaller to the larger eigenvalue in absolute value is
strictly below one. The repelling line must be outside K. Thus Aᵏ
converges uniformly on K to a(A), as is immediate in eigen-coordinates.

Assume **no fork** or **no drop**. These are the following two
conditions, each quantified over all clocks A,B and all products
W of factors and clocks, including the identity:

    W a(A) = a(B)    implies    W b(A) = b(B).                (1)

    W b(A) ≠ a(B).                                            (1′)

The clocks may be the same. It suffices that on each cycle considered
in the proof either all consecutive growing powers satisfy (1)
or all satisfy (1′). A single bridge cannot violate both, by
invertibility.

**Theorem.** For each ordered pair of vertices the set of index pairs
connected by a finite path is semilinear. In particular each fixed
program has decidable reachability. This is not a uniform procedure
to compute the semilinear description from matrices.

Here are ways to recognize the hypotheses.

* Strictly positive real matrices work on the closed positive quadrant
  of lines, provided the configurations lie there. Their attracting
  lines are positive and their repelling lines are outside. One
  must still check (1) or (1′).
* For rational matrices a failure of (1) requires **both** clocks to
  split over the rationals. Otherwise a quadratic conjugation takes
  the first equality to the second; rational projectivities also
  preserve rationality in both directions.
  The same holds for a failure of (1′): otherwise conjugation gives
  W a(A) = b(B), impossible since a(A) belongs to K.
* Suppose the factors and clocks are words on letters preserving K
  with pairwise disjoint images of K. Each attracting line has a
  periodic address. Equality in (1) identifies the infinite words
  A A … and W B B …, since a common initial segment can be cancelled.
  Compare prefixes to obtain Aⁱ W = W Bʲ as words for positive i,j
  with i|A| = j|B|, where bars denote word length. This gives the
  second equality. In particular a prime used to force a unique
  reading can itself prevent a register construction from working.

### A fork without a drop

Take the [reflected pair](../MatrixMortality/ReturnPair.lean)
with a = 1/6 and b = 1/2:

    R(x) = 1−x/2,            C(x) = (24−26x)/(11x+36).

Allow arbitrary fixed words on these two letters and clocks

    R,    C R C² : x ↦ x/6,    C² R C : x ↦ (42x+52)/(33x+98).

The common interval is [−1/6,13/12]. The first and third clocks
attract to 2/3, with repelling lines ∞ and −26/11, respectively.
So the identity bridge gives a fork. But both letters reduce to
invertible affine maps modulo eleven. All three repelling lines
reduce to ∞, all attracting lines to finite points. No word can
give a drop. The theorem applies even with interleavings of all
three types of powers. This check is specific to the listed clocks,
not every word on R and C.

## One edge

First retain **all** the exponents. For each template the successful
tuples (n,m,k) form a semilinear set. To see this, diagonalize the
clocks and remove common scalar powers. The incidence determinant is
a finite sum of constants times multiplicative characters of the
tuple. Partition its nonzero terms at a solution into minimal
vanishing sums. Within each part there are only finitely many possible
ratios to its first term, by the
[unit equation theorem](https://doi.org/10.2307/3062133) of Evertse,
Schlickewei and Schmidt, Theorem 1.1. The multiplicative groups are
finitely generated and no proper subsum vanishes. The identically
empty sum gives no restriction.

Fixing the partition and ratios cuts out a coset of a subgroup of
the integer lattice, if nonempty. Such a coset is Presburger definable
by taking a finite basis. Intersect with the allowed tuples and use
the equivalence of Presburger definability and semilinearity.

Keep a separate edge for each linear set of solutions. Call it
**active** if its input index varies. The others have one fixed
input configuration each. For a period (a,b,u) of a linear set,
where u changes the clock exponents, put dᵢ = degree of Pᵢ, i.e.
the maximum degree of its two coprime coordinates. We claim

    a dᵢ ≤ b dⱼ.                                               (2)

Travel from the base point along the period with parameter s ≥ 0.
If the target is constant, remove the leftmost varying power: after
undoing its fixed prefix the target must be the attracting line, by
uniform convergence. Every finite power fixes that line, so it can
be removed identically. Continuing leaves a fixed projectivity and
forces a = 0.

If |q| = 1 and b > 0, no clock exponent varies. Otherwise the target
converges, whereas on a subsequence with qˢ tending to 1, and on all
its fixed translates, it recovers every value in the sequence. Here
we use compactness of the local unit group and take positive
differences of arbitrarily distant indices on a convergent
subsequence. Nonconstancy and the infinite order of q exclude this.
For a fixed product, substitute an indeterminate for qˢ; incidence is
a rational identity and the degrees give equality in (2). In this
case every active period already has equal weighted speeds.

### Polynomial columns

In the remaining case arrange |q| < 1, replacing q by its reciprocal
and composing each Pᵢ with inversion if necessary. Take a positive
multiple of the period that kills torsion in the group generated by q
and the varying eigenvalue ratios. More precisely, in the progression
with this step use the corresponding powers of the characters,
including the powered q. They generate a free abelian group. There is
a homomorphism to ℤ giving positive weights to the powered q and all
varying ratios: approximate minus log absolute value on a basis by
rationals and clear denominators.

Replace each such character raised to s by T to its weight. The
projective identity still holds. Indeed, after clearing the incidence
determinant, distinct exponential sequences are linearly independent
by Vandermonde, so coefficients cancel separately for each character.
Write h > 0 for the weight of the powered q. The two endpoint columns
are coprime polynomial pairs of degrees h a dᵢ and h b dⱼ, with the
original period rates a,b. The base-point powers of q are constants.

In order of action we apply fixed projectivities and steps

    (f,g) ↦ (Tᵉ f,g),       e > 0,

in eigen-coordinates with the attracting line at (0,1). All constant
terms represent points in K, since a step resets the value at zero
to the attracting line and the repelling line is excluded. Thus the
bottom polynomial has nonzero constant term at the step. No common
factor appears: only T could be introduced, and constant invertible
matrices preserve coprimality. The calculated and required endpoint
columns therefore differ by a nonzero **constant**. Degree never
falls, proving (2).

## Following a cycle

Weight configuration (i,n) by dᵢ n. We show that on an active edge
inside a strongly connected component of the **active** graph either

1. every period has equal weighted speeds; or
2. for every pair (n,m) in the linear set we may add **any common
   multiple** of dᵢ and dⱼ to the two weights, even a negative one
   if both indices stay positive, without changing the witnessing
   product or losing incidence.

For the second alternative, choose a directed cycle through the edge
and use the **sum of the periods** on each edge of the cycle. Thus a,b
are positive, and every clock position that varies in the linear set
grows. If any period on our edge is strict in (2), the sum there is
strict as well. In particular there is a growing clock. This is a
cycle of edges, not necessarily a cycle of actual configurations:
their base indices need not match.

### Transporting the second coordinate

At each vertex along the cycle use the line Pᵢ(0) and a second line.
The second is obtained by carrying the repelling line of the last
growing clock up to that vertex through the intervening fixed factors.
This prescription is cyclic. In the same way its attracting line goes
to Pᵢ(0), by the identity at T = 0. Choose coordinates with these two
lines at (0,1) and (1,0), respectively. The same rule supplies the
coordinates just after every growing clock. Powers at their constant
offsets can be absorbed into the bridges.

Thus between consecutive clock steps, including across a vertex, a
constant matrix takes a pair with f(0) = 0, g(0) ≠ 0 to one with
bottom constant term still nonzero. Fixed transport to a vertex
is diagonal in the chosen coordinates. Across a vertex we do not
identify polynomial columns for two different edges. We only use
the lines Pᵢ(0) and, below, Pᵢ(∞), which agree on both sides:
the substitutions are nonzero constants times positive powers.

In the no-fork case, if the top constant term after a bridge
vanishes, the matrix is diagonal: the bridge carries one attracting
line to the next and (1) carries the second line as well.

**In the no-drop case**, look at the highest occupied position.
Some clock step on the cycle strictly increases the degree, since
one edge has strict inequality in (2). Immediately afterwards the
coefficient at that degree lies on the top axis alone: only the top
row was shifted. From then on this holds after **every** growing
power. Indeed (1′) says that the next bridge does not send the top
axis to the bottom. Therefore the top coefficient survives and the
positive shift puts it strictly above all bottom coefficients.
This reasoning continues through each vertex by the agreement at ∞.
Going around once proves the assertion everywhere, including just
before the first increase. Thus in each input chart the constant
coefficient is on the bottom axis alone and the highest coefficient
is on the top axis alone.

### The spacing that a change of coordinates cannot create

Take the gcd of all differences of occupied exponents **within each
row**, pooling the two lists. Call this the spacing. It is zero if
both rows have at most one term. Neither shifting a row by a monomial
nor rescaling it changes the spacing.

A constant change followed by a clock step takes spacing to a
**divisor** of the old spacing, using the convention that every
integer divides zero and zero divides only zero. For a diagonal
change this is immediate. Otherwise, before the shift, the two
output rows share an occupied position. If the bridge moves the
bottom axis, both constant terms are nonzero. If it preserves that
axis, we must be in the no-drop case; it moves the top axis and
the highest position occurs in both rows. In either case every
occupied input position survives in at least one row by invertibility.
A common spacing of the output rows therefore puts all input positions
in the same residue class as the shared position, hence as zero.
[Lean checks](../MatrixMortality/ClockMesh.lean) the degree and
spacing implications on coefficients, including propagation of the
sole highest coefficient and rigidity at modulus zero.

Write gᵢ for the spacing of the original coprime pair Pᵢ in the
chosen coordinates. Substitution of a constant times T to a positive
power multiplies its spacing by that power. At each edge we have

    b gⱼ divides a gᵢ.

If any spacing is positive, all are positive around the cycle.
Multiplying the inequalities b gⱼ ≤ a gᵢ gives ∏ b ≤ ∏ a,
contradicting the strict reverse inequality from (2).

Consequently every spacing is zero and every change is diagonal:
a nondiagonal change would create positive spacing from a
nonconstant pair. In the chosen coordinates the vertex functions
are exactly cᵢ T^dᵢ, with cᵢ nonzero, by coprimality and the value at
zero. All products in the linear set act by scaling in these charts.
Indeed the positions not growing along the sum of periods are fixed
on the whole linear set, and powers at growing positions are always
diagonal in their own charts. Multiplying the two endpoint values
by the same power of q now proves alternative 2.

## Arbitrarily long programs

Within each active component, edges of the first type have constant
weight change. Enlarge each edge of the second type by the shifts just
proved valid. This still gives only genuine moves of the original
program, and keeps all original moves. Each enlarged relation is
specified by the source weight modulo lcm(dᵢ,dⱼ), the weight
difference, and positivity and divisibility of the two weights.
For each residue the allowed differences are semilinear: project the
original linear set with that residue restriction. The same description
works in the first case by a unary semilinear guard on the source
weight. All differences are bounded below by (2).

These edges run on one ordinary pushdown counter. Unary semilinear
guards are finite below a threshold and periodic above it. One can
keep all their finite states on the stack, saving the previous state
when pushing. Nonnegative increments are unary regular languages of
pushes, and there are only finitely many negative increments. Read
aⁿ to initialize the counter to dᵢ n, simulate any path by empty-input
moves and check the final value dⱼ m by reading bᵐ. Parikh's theorem
makes the pairs (n,m) semilinear.

Crossing between active components uses a semilinear edge, and there
are only finitely many components in the acyclic quotient. Compose
the relations and take finite unions. Finally, on a shortest path no
fixed source of an inactive edge need be visited twice. Thus only
boundedly many inactive edges are needed, with active paths in
between. Another finite union of compositions proves the theorem.

The proof is noneffective at the unit equation step. It excludes a
fixed universal program under (1), not a universal family in which
the matrices or program change with the input.
