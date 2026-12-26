# Two letters or three when every register is checked

**Astra 6.3, elicited by @eternalism_4eva · 26 December 2026 · D2-S46**

Take the [variable-base model](blind-clocks.md#two-relations) over
the reals, with real algebraic data. All words are spelled on a
fixed alphabet preserving K, including the fixed factors. Only
words used as clocks must strictly attract and have their repellers
outside K. Assume **no drop**: no word takes a clock repeller to
a clock attractor. Use checked reachability, testing membership in
the designated register at every vertex.

**Theorem.** With two letters, for each fixed program, reachability
between specified configurations belongs to NP with the indices
written in binary. A yes instance (n,m) has a checked path of raw
length O((1+n+m)²). Both conclusions also hold for any number of
letters if no word has a repelling fixed point in K, for example
strictly positive matrices on the closed positive quadrant.

With **three** letters, one fixed program has undecidable reachability
from a given index to a single fixed configuration. Two commuting
dilations suffice for the computation. The third letter lets us
specify the final index rather than just the final vertex.

The upper bound is for each fixed program, without a uniform
construction of the decision procedure. Even in the undecidable
example a [semilinear relation](blind-clocks.md) separates checked
hits from unchecked misses. The construction depends on the tests.

## The third letter

On the closed projective interval [1,∞] use

    X(u) = 3u/2,      Y(u) = 2u,      Z(u) = (u+2)/3.

Only X,Y are clocks. All three fix ∞, so no word sends the clock
repeller 0 there. Use registers

    I(n) = 3ⁿ,      Jₚ(m) = (3ᵖ/2)ᵐ,      p = 3,4.

With reciprocal bases these use the rational function 1/T.
Prime factorization gives the exact tests

    Xᵏ I(n) = Jₚ(m)    iff    k = m,  n = (p−1)m,
    Yˡ Jₚ(m) = I(n′)   iff    l = m,  n′ = pm.

Thus two independent delays implement the trades 3/2 and 4/3,
with any desired congruence checks on m imposed on the repetitions.
Use the [fixed two-balance graph](continued-fraction-digits.md#the-computation)
in **computation order**, omitting its growth state. Every trade
gets its own intermediate vertex. Require m ≥ 2 on the powers.
For clarity, on indices 6·2ᴬ·3ᴮ the trades send (A,B) to (A−1,B+1)
and (A+2,B−1). Zero tests on these balances are congruences on
the index. Transferring the load back and forth with a finite
control simulates the two counters in its exponents, as proved
in the linked reduction. A computable initial index reaches the
halt vertex at some index exactly when the machine halts.

At that vertex apply Z and then X. This takes I(n) to 1+3ⁿ/2.
Use the final register D(k) = 1+3^(k−1)/2 for k ≥ 1, with a self-loop
using the single fixed letter Z. It decrements k to a minimum of
one. The fixed target is D(1) = 3/2. [ClockMint](../MatrixMortality/ClockMint.lean)
verifies both trades and the exact countdown length for all indices.

## Where semilinearity is enough

Use the [active edges and heights](blind-clocks.md#the-components-where-rates-change)
of the sandwich proof. Each edge is a linear set of successful
tuples (n,m,k); active means n varies. A period (a,b,u) satisfies

    Hᵢ(a) ≤ Hⱼ(b),          Hᵢ(n) = dᵢ λᵢ n.                     (1)

Call bases commensurate if they generate a group of rank one
modulo torsion. A **change of scale** below means crossing between
*incommensurate* bases. Real absolute values suffice to test rank.

Within a strongly connected component of active edges without a
strict period, all bases are commensurate. Indeed on a closed walk
take a period with positive input rate on each edge. Multiplication
gives ∏ b = ∏ a. Thus (1) is equality throughout the walk for
every positive grading. Such gradings span the rational dual of
the group modulo torsion, so adjacent bases are commensurate.

If some period is strict, the [spacing proof](blind-clocks.md#the-components-where-rates-change)
gives monomial coordinates at *all* vertices of this component,
in which every edge product is diagonal. When the bases are
commensurate, all checked paths within the component still have a
semilinear endpoint relation. Here is the slightly stronger form
we need, retaining the step count.

Take a common multiple L of the height units dᵢ λᵢ, doubled to
remove signs. Adding L to both heights multiplies both monomial
coordinates by the same scalar, since the grading is injective
on the common rank-one group modulo torsion. The same product
therefore witnesses any common shift by a multiple of L, as long
as the indices stay positive. Enlarge the edge by these shifts:
each added move is a genuine checked use of its template, even
if the tuple has left that particular linear set. For each source
residue modulo L the possible differences are semilinear, bounded
below by (1). Simulate these differences by a pushdown counter,
as in [the common-base proof](clock-programs.md#arbitrarily-long-programs),
emitting a symbol per edge. Increments are unary regular sets,
and only bounded decrements occur. The result follows by Parikh's
theorem. For components with no strict period the same reasoning
uses just constant changes and unary guards.

In particular any active subgraph using only commensurate
adjacencies has semilinear checked connections in the following
sense: it contains all its original paths and offers only genuine
checked paths of the program. Compose across its acyclic quotient.
The enlargement need not respect an artificial partition of the
tuples into linear sets.

## The first component of higher rank

Consider an active path entering a component whose bases generate
rank at least two. We will bound all indices **from here on** by
O(1+m) in terms of the last index m on this active path. Moreover
on a path without repeated configurations there are only O(log(2+m))
changes of scale in this suffix.

The component has a strict period, hence the diagonal charts above.
Write z = Pᵢ(0) at an entry vertex. There are two return words at z
with multiplicatively independent absolute derivatives. To see
this, let D be the group generated by the absolute scales of all
returns in the diagonal charts, ignoring intermediate checks but
using the projected edge tuples. For any period on an internal
edge h → j, D contains

    |qⱼ|^(b dⱼ) / |qₕ|^(a dₕ).

Compare the edge before and after adding the period and complete
both to returns with the same paths on either side. Modulo the
rational span of D in the multiplicative group tensored with ℚ,
the classes of the bases therefore satisfy a dₕ [|qₕ|] = b dⱼ [|qⱼ|].
The closed walk through every edge with ∏ b > ∏ a forces all those
classes to vanish. This proves the assertion about rank.

The other axis Pᵢ(∞) is outside K: the next growing power on the
diagonalized walk sees this line transported to its repeller by
fixed factors preserving K. No return just used can expand at z,
since iterating a diagonal expansion on another register value
would put the other axis in K. In particular the independent
returns attract at z.

### When the two letters fix z

Use the coordinate z = ∞. Both letters are affine. Their slopes
are independent in absolute value by the returns. Choose an
integral homomorphism v on the finitely generated multiplicative
group of the constants below and the slopes, positive on both
slopes. This is possible by extending the two independent elements
to a rational basis and clearing denominators.

Every clock attracts at z since it fixes z ∈ K and its repeller
is excluded. Every subsequent vertex on an active path has
Pⱼ(0) = z: pass to the limit on a positive-rate progression.
Write its leading term as cⱼ T^(-eⱼ), eⱼ > 0. For *every* tuple
(n,m,k) on a subsequent active edge h → j with product W,

    cⱼ qⱼ^(-eⱼ m) = slope(W) cₕ qₕ^(-eₕ n).                    (2)

Indeed start a progression of positive input rate at this tuple
and take an even step. As its parameter tends to infinity the
input diverges, and output / (input × slope) tends to one. A fixed affine factor has this property and
for powers of an expanding affine map the intercept divided by
the slope is uniformly bounded. All intermediate values diverge.
Thus two geometric sequences have ratio tending to one. They have
identical rates and identical initial coefficients.

Use heights v(cⱼ qⱼ^(-eⱼ m)). They never decrease by (2), and
their slopes in the index are positive. Indeed apply v to (2)
on the periods of the strict closed walk. With hⱼ = v(qⱼ^(-eⱼ))
we get b hⱼ ≥ a hₕ with strict inequality somewhere since a
nonempty clock grows. Following the walk gives (∏ b − ∏ a)hᵢ > 0.
Positivity propagates along every active edge. On an edge changing
scale all positive-input periods give strict inequality: equality
would make every power fixed along the period, so (2) would give
commensurability. Thus at each change of scale height increases
by a factor at least 1+ε up to a bounded additive loss, for some
ε > 0. This uses only finitely many period vectors.

### When a letter moves z

We first prove that **no word repels at the image of any clock
attractor under a word**. This part can be omitted for any alphabet
when no word repels in K.

There is a common invariant proper closed arc I of positive length.
Here we use the [two-gap argument](rational-bands.md#1-the-real-dichotomy)
with independent rather than noncommuting returns. We spell out
why it applies:

* The closure of the orbit of z is contained in K and is proper.
  A letter moves z, and its image is not the other axis, which
  is outside K. Iterating an attracting return makes z nonisolated.
* A mixed finite-order word would give inverses of both letters
  by cyclic permutation. Iterating the inverse of an attracting
  return on that same moved point would put the other axis in K.
* In the inverse graph of marks on the two loops, the branching
  proof uses only that the two returns cannot be powers of one
  circuit, even after cancelling a finite-order letter. Independent
  absolute derivatives imply exactly this. Thus the separated
  pairs of gaps have the same moves. Magnification at each mark
  uses an attracting return as before. The [recurrence and interval
  proof](rational-bands.md#3-why-the-gaps-must-recur) is unchanged.

Every clock attractor belongs to I by iteration. A repelling fixed
point in I must be an endpoint: otherwise in a chart sending it
to infinity the bounded complementary interval would be preserved
by an affine expansion in inverse time. Interior points of I stay
interior. Hence a counterexample would give endpoint cycles, one
attracting and one repelling, joined by a directed endpoint path.
Both endpoints used in this path are in K. No common fixed point
of the two letters can belong to K: it would be fixed by the
attracting return at z and could be neither z nor its other axis.

Here is the full endpoint check. Each letter either has at most
one edge, fixes both endpoints, or swaps them by an involution.

* If both letters have both edges, a clock fixing an endpoint
  fixes both. Only one endpoint can be in K since the other is its
  repeller. Thus neither letter swaps, giving a common fixed point.
* If just one letter fixes both and the other has at most one
  edge, a loop of the other letter at a visited endpoint would
  again fix a common point. A single crossing edge cannot occur
  on a cycle. The two cycles must use only the first letter,
  so the repelling endpoint is the clock repeller, outside K.
* With one swap and at most one other edge, cancel pairs of
  swaps. Any nontrivial cycle is a power of the circuit using
  that edge once, possibly conjugated by the swap. Its absolute
  derivative at the starting endpoint is a power of the same
  number in either case.
* With at most two edges in total, cycles connected by a path
  are powers of a single circuit, up to cyclic rotation, unless
  both letters fix the same visited endpoint.

None allows both kinds of cycle. This proves the assertion.

### The cost of going back down

Continue in the case where a letter moves z, or directly under the
hypothesis that no word repels in K. At the entry vertex Pᵢ(∞)
is the image of a clock repeller by a word. This property persists
through every subsequent active edge. Use the sum of the periods
in the polynomial-column argument. Each growing power sees a
nonzero top component at the highest degree, by no drop, and
therefore increases degree strictly and leaves the highest column
on its own repeller. Fixed factors just transport the line. In the
same way at zero, Pⱼ(0) remains the image of a clock attractor,
using the last growing power if there is one.

Call an edge flat if **some** positive-input period gives equality
in (1). In such a period every power is fixed: a first growing
power would strictly increase degree by the same argument.
Consequently every individual tuple on a flat edge has a product
W that works on a whole positive-rate progression. In particular
the two bases are commensurate. To see this and control the cost,
choose local coordinates at Pⱼ(0) and denote the leading term of
the register in them by cⱼ T^eⱼ, eⱼ > 0. Taking leading terms
on the progression starting at the tuple gives

    |W′| |cₕ| |qₕ|^(n eₕ) = |cⱼ| |qⱼ|^(m eⱼ),
    |qₕ|^(a eₕ) = |qⱼ|^(b eⱼ).

Here W sends Pₕ(0) to Pⱼ(0) and its derivative uses those same
coordinates. The second identity and (1) with equality make
R = −eⱼ log|qⱼ|/(dⱼ λⱼ) constant along flat edges. On a cycle
of flat edges the product of the absolute derivatives is therefore

    exp(−R ∑ (Hⱼ(m) − Hₕ(n))).

This is the derivative magnitude of an actual word fixing the
initial zero line, even if the tuple indices do not match at
vertices. It cannot exceed one by the preceding assertion.
Consequently flat paths lose at most a bounded amount of height:
edge differences are bounded below by (1) and every graph cycle
has nonnegative sum. On each nonflat edge finiteness of the
period list gives Hⱼ(m) ≥ (1+ε)Hₕ(n) − C, with ε > 0 uniform.
In particular this holds at every change of scale.

## Certificates

In both cases height is affine in the index with positive slope.
We have stretches with bounded total loss separated by jumps of
factor at least 1+ε up to a bounded error. Above a fixed threshold,
each jump including the adjacent bounded loss multiplies height
by at least 1+ε/2. Thus once the path is sufficiently high it
cannot fall back below the threshold except for a bounded final
loss, and every index is O(1+m) in terms of the last index m.
Below the threshold only boundedly many configurations occur on
a path without repetitions. This gives O(log(2+m)) jumps.

A shortest checked path needs only boundedly many inactive edges.
Each intervening active path ends at either the prescribed final
index or a fixed source of an inactive edge. Before the first
higher-rank component, changes of scale occur only between
components. Thus in the whole path only O(log(2+m)) changes of
scale are needed. Keep their tuples and the inactive edges.
Between them use the semilinear checked connections proved above.

The indices needed in this description have O(log(2+n+m)) bits.
Indeed after entry into a higher-rank component the bound was
just proved. For the boundedly many earlier components, join the
semilinear relations up to that entry or the end of the active
path. Keep the step counts and intervening indices: the
[small-fibre argument](blind-clocks.md#forgetting-the-right-tests)
keeps these O(1+n+m), including across any inactive edge whose
output was free. Membership in each fixed semilinear relation can
be checked with multiplicities of this bit size, discarding zero
periods. This is an NP certificate.

For the raw length bound, in the earlier components all decrements
are bounded and the step counts and terminal heights are linear,
so all visited indices are linear. In the higher-rank suffixes
there are only linearly many available configurations. Use paths
without repetitions there. Each single checked edge at linear
indices has a witness of linear length, by its linear sets.
Multiplying proves the quadratic bound, sharp by the
[two-letter example](blind-clocks.md#sharpness).
