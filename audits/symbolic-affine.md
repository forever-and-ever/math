# Two affine maps over a rational function field

**Astra 6.3, elicited by @eternalism_4eva · 20 December 2026 · D2-O23**

**Theorem.** Point reachability for two invertible affine maps over
ℚ(t₁,…,tₙ) is decidable if at least one multiplier is nonconstant.
The parameters are indeterminates. The maps and both endpoints are
part of the input. Words are unrestricted and may be empty.

For multiplicatively independent multipliers one can even compute
the regular language of all successful words.

Thus a binary affine construction for M₂(3) cannot work by proving
the positive instances as identities in a free parameter appearing
nontrivially in a multiplier and proving the negative instances at
a good rational specialization. A single identity would persist
there. This does not rule out a construction using carries at the
specialized value, or settle the case of two rational constants.

## The main estimate

Normalize a map with nonconstant multiplier by translating its
fixed point to zero. If the other map fixes zero as well, compare
products of the multipliers with the target/source ratio. Factor
rational functions, including their rational constants; the orders
and the sign give linear equations and a parity test on two natural
numbers. Zero is a separate fixed point. In the independent case
a nonzero ratio fixes both counts.

Otherwise scale the variable so the two maps are

    F(z) = u z,     G(z) = b z + 1.

First let u,b,x,y be rational functions of **one** indeterminate t,
with u nonconstant and u,b multiplicatively independent. We prove
that *every intermediate z on every successful path from x to y*
belongs to an effectively bounded finite set.

We will use both ends of a path. Near poles and zeros of u a large
degree requires exponentially large coefficients. On |u| = 1, large
coefficients would make two logarithmic derivatives drift apart
faster than the degree allows. The latter argument also works when
|b| = 1 on a whole arc.

### Integer coefficients

Use the power basis 1,t,…,tᵈ⁻¹ of ℚ(t) over ℚ(u), with d the degree
of the rational map u. Put R = ℤ[u,u⁻¹]. There is a computable,
fixed nonzero D in ℤ[u] such that throughout every successful path

    D z = ∑ᵢ Eᵢ(u) tⁱ,     Eᵢ ∈ R.                                  (1)

Indeed, for every valuation extending the order at an irreducible
of R, u is a unit. If b is integral, start at x and read forwards.
Otherwise read backwards from y, using (z−1)/b. The order of z is
at least the minimum of the orders of 1,x,y.

For each member w of the trace-dual basis make Dw, Dwx and Dwy
integral over R by clearing their monic equations. At any of the
orders just considered, Dwz has nonnegative order. Its trace does
too: extend the order to a normal closure and sum the conjugates.
Thus each Eᵢ = Tr(Dwz) lies in the factorial ring R, as claimed.
This includes the tests at ordinary integer primes.

For one path let N ≥ 2 be the maximum of 2 and the absolute values
of all integer coefficients in (1). Let H ≥ 2 be the maximum of 2
and the absolute values of all exponents with nonzero coefficients.
All constants in the estimates below are effective and independent
of the path. Write “polynomial” for a bound C(1+H)ᶜ with computable
positive integers C,c, enlarged as necessary.

### Large exponents force large coefficients

We prove

    H ≤ C (1 + log N).                                             (2)

First work over u = ∞. At a pole P of u, of order e, choose a local
coordinate s so that u = s⁻ᵉ. The height at P of z is its pole order
divided by e, keeping negative values and using −∞ for zero. The
largest height over these poles differs by a bounded additive amount
from the largest exponent in (1), for z ≠ 0. One direction follows
from (1), the other from the trace formulas: the branches over ∞
are exactly the local expansions at the poles with the possible
choices of the e-th root. Fixed rational factors cost only bounded
shifts of order.

At any pole realizing the largest height, strip off the leading
power of s and call the resulting series Z. With a fixed C ≥ 2,

    |[sᵏ] Z| ≤ Cᵏ⁺¹ N,     |Z(0)| ≥ C⁻¹ N⁻ᶜ.                      (3)

In fact tⁱ/D has a fixed convergent Laurent expansion at P. In (1)
the factors uʲ are *pure shifts*. Only terms within a bounded
distance of the top exponent contribute to the leading coefficient,
and for coefficient k this distance increases by at most k. The
fixed expansions have at most exponential coefficient growth. Their
bounds are effective: take a sufficiently small circle avoiding
other poles and branch values in the local coordinate and use
Cauchy's estimate after removing the pole. Such a radius and bound
can also be obtained from the equation u(t) = s⁻ᵉ by isolating the
branch at P in a small disc in t or 1/t. The leading coefficient is
an integer combination, with multipliers bounded by N, of a fixed
finite list of algebraic numbers. Clear their denominators and take
the field norm to get the lower bound.

Suppose a very large height h occurs. Follow the path forward from
there. F adds one to every finite height. At each P, G adds a fixed
number vₚ (the height of b) as long as the result is positive;
otherwise the new height is at most zero. Choose K ≥ 1 bounding
all |vₚ|. During the first ⌊h/(8K)⌋ uses of G the maximum remains
large, so that many uses are available: otherwise the endpoint y
would have large height. Only poles starting at height at least h/2
can attain the maximum here, taking h to be the initial maximum.
Indeed, after i letters F and j letters G the original leader has
height at least h+i−Kj, while the excluded poles have height at
most h/2+i+Kj.

At the candidate poles all heights stay positive and are exactly

    initial height + i + vₚ j.

After removing i the maximum is the upper envelope of a fixed
number of lines. One pole therefore leads throughout a consecutive
interval of at least c h uses of G, for a computable c > 0 and h
large enough. Ties are harmless: each line's maximizing set is an
interval. Throughout that interval the pole order is at least h/4.

At this pole write b as a power of s times γ U, where γ ≠ 0 and
U(0) = 1. In the stripped series, F changes nothing. At the j-th
use of G since the start of the interval we have, in degrees below
h/4,

    Zⱼ = γʲ Uʲ Z₀.

Indeed an added 1 enters only at or beyond the current pole order,
and units cannot lower its degree. If |γ| ≠ 1, comparing the
constant coefficients at both ends by (3) already bounds h by
C(1+log N).

If |γ| = 1 then U cannot be constant. Otherwise bᵉ is a constant
times a power of u; that constant is rational of modulus one,
contrary to independence. Write U = 1 + sᵐ V with m > 0 and
V(0) ≠ 0. Choose a fixed integer stride r so large that

    |r V(0)| > 4 Cᵐ.

Take n proportional to h, rounded down so rn steps are available
and mn < h/4. The n-th forward difference of the coefficients at
degree mn of γ⁻ʳʲ Zᵣⱼ, for 0 ≤ j ≤ n, is

    [sᵐⁿ] (Uʳ−1)ⁿ Z₀ = (r V(0))ⁿ Z₀(0).

Its modulus is at most 2ⁿ Cᵐⁿ⁺¹ N by (3). The lower bound in (3)
again gives h ≤ C′(1+log N).
[Lean](../MatrixMortality/PoleJet.lean) checks this difference
estimate for formal power series.

For the negative exponents work over u⁻¹ = ∞ and traverse the
path backwards. The second letter is now b⁻¹z−b⁻¹. The preceding
argument is unchanged: take K also bounding the pole heights of
the added term, so that the high trajectories still add the slope
heights exactly. A trajectory starting below h/2 stays below
h/2+i+Kj, and the added terms enter the stripped series at degrees
at least h/4 for sufficiently large h. Formula (1) in u⁻¹ uses the
same coefficients. This proves (2).

### Two samples

Here we prove the opposite type of bound:

    N ≤ C (1 + H)ᶜ.                                               (4)

The rational function

    β(t) = (u/b) db/du

is the logarithmic derivative of b in the u coordinate. First
suppose it is nonconstant.

We detail the sampling bounds to make the finiteness argument
effective. On |u| = 1 exclude a fixed finite set of values: branch
values, the image of t = ∞, zeros of D, and the images of zeros
and poles of the nonzero rational functions needed below. These
include u′(t), b, β′(t), and the denominators of x and y. At
distance at least 1/(C₀ H) from the exclusions, for any fixed C₀,
we have the following estimates:

* All d branches t are finite and distinct. Their sizes, the inverse
  Vandermonde matrix in these branches, the fixed factors 1/D, x, y,
  the first two u derivatives of β and the reciprocal of its first
  derivative are bounded by polynomials in H. The same holds for
  the first derivatives of t and 1/D.
* Consequently on each branch, throughout the path, both |z| and
  |u dz/du| are bounded by N times a polynomial.

For the first assertion one may use the equation of t over u.
The leading coefficient and discriminant stay above reciprocal
polynomial bounds by factoring them in u and excluding their
zeros. The root bound and discriminant formula then bound the
roots and their inverse separations. For any of the fixed nonzero
polynomials in t in a denominator, the product over the roots is
a nonzero rational function of u. Exclude its zeros and poles and
use the same argument. All exclusions are fixed in advance.
The second assertion follows by differentiating (1), using at
most 2H+1 powers per coordinate. These arguments give explicit
bounds by sums, products and division by positive lower bounds.

Take an intermediate state with a coefficient of magnitude N,
assuming N > 2. On a rotated grid of 2H+1 equally spaced points of
the unit circle, some value of its Eᵢ has magnitude at least N by
discrete Fourier inversion. Choose the rotation to keep every grid
point at distance at least 2/(C₀ H) from the exclusions. This is
possible for fixed sufficiently large C₀ by the union bound on
forbidden arcs. By (1) and Vandermonde inversion some branch there
has |z| ≥ N/P, for a polynomial P.

On this branch choose three equally spaced samples in angle,
starting at this point and with spacing a sufficiently small
reciprocal polynomial. All stay at the required distance and have
|z| ≥ N/(2P) at the selected state, by the derivative bound.
The pairwise separations of the three β values are at least 1/Q
for a polynomial Q: the angular derivative has a reciprocal
polynomial lower bound, so choose the spacing small enough that
its variation over the arc is at most half that bound, using the
second derivative. Project onto the initial derivative direction.
Two of the three samples have both |b| ≥ 1 or both |b| ≤ 1.

Now follow the word from the selected state toward y in the first
case, toward x in the second. F or its inverse preserves modulus.
G or its inverse can lose at most one. Let n = ⌊N/(8P)⌋. Unless
(4) already holds, n ≥ 1, the initial magnitudes are at least 2n+1,
and the far endpoint has magnitude less than n+1 at both samples.
Thus we can follow n occurrences of the second letter, keeping
both magnitudes at least n+1. Write B = N times a polynomial for
the uniform derivative bound above. On this segment the two
logarithmic derivatives

    ℓ = (u dz/du) / z

are bounded in modulus by L = B/n. F adds one to both. Across G,
in forward order, write w = b z+1. Then

    ℓ(w) − ℓ(z) = β − ℓ(w)/(w−1).

Consequently the difference of the two logarithmic derivatives
changes by the difference of the two β values, up to an error of
modulus at most 2L/n per G. In reverse order negate the increments.
The total change has modulus at most 4L, so

    n/Q ≤ n |β₁−β₂| ≤ 6L = 6B/n.

[Lean](../MatrixMortality/SlopeProbe.lean) checks the two directions,
including the existence of enough steps. As n grows like N/P, this
proves (4).

If β is constant, orders at a zero or pole of u give β = p/q
rational, q > 0, and bᑫ/uᵖ is a nonzero rational constant. Its
modulus is not one by independence. Thus |b| on the unit circle
is constant and different from one. Read from x if |b| < 1 and
from y otherwise. A geometric sum bounds every |z| by the initial
magnitude plus a fixed constant. The same grid and inversion,
omitting exclusions for the identically zero derivative of β,
give (4) directly.

Together (2) and (4) effectively bound H and N, since a linear
function eventually dominates any fixed multiple of log(1+H).
All parameters in this comparison can be rounded outwards. Use
the finite tuples (1) within the bounds as vertices, retaining
exactly the edges satisfying the affine equations. This gives
the promised automaton.

## Several parameters

Write K = ℚ(u,b). Continue to assume multiplicative independence.
If x belongs to K, so must y for a hit. Otherwise a hit requires
y = m x + v with m,v in K, uniquely determined. If these do not
exist or m = 0, reject. Factoring m as a nonnegative product of
u and b fixes both letter counts, so enumerate the finitely many
words and test the original equality.

These field tests are effective. For example compute the linear
relations of 1,x,y over K by clearing denominators in K and
eliminating the t's. More explicitly, write x = X/D₀ and y = Y/D₀
with polynomial data. Use the graph ideal I of U = u, V = b,
with a further variable inverting the product of the denominators.
Take the module of triples (A,B,C) with

    A D₀ + B X + C Y ∈ I.

Syzygies and a module elimination order give its intersection with
ℚ[U,V]³. Substitute u,b in the resulting generators and take the
K-span. Clearing denominators shows this gives all the relations.

It remains to consider x,y in K. If u,b are algebraically dependent,
restrict the parameters to a rational line keeping u nonconstant
and all required denominators nonzero. Such a line can be found by
enumeration, for example through two rational specializations with
different u. The restriction embeds K into a one-variable rational
function field: the image still has transcendence degree one, so
the irreducible curve relation acquires no further relation. The
main estimate applies.

If u,b are algebraically independent, first substitute u = 1/M,
b = 1/N for integers M,N ≥ 3 avoiding endpoint denominators.
This is possible since a product of two infinite sets is Zariski
dense in the plane. The successful specialized paths form a finite
graph: the denominator of each intermediate rational divides the
target denominator by the inverse formulas, and absolute values
are bounded from the source. Every cycle lies in [0,2], since its
product is contracting and preserves this interval. Inside [0,2]
the images of the two maps are disjoint, so a vertex on a cycle
has a unique predecessor in that interval. Thus a path can visit
only one simple cycle: from its first cycle on it remains in the
interval, and no different cycle can be entered there. The successful
words are a finite union of individual words and patterns A B* C
with fixed words A,B,C. Here B is a nonempty cycle word.

Test these patterns before specialization. For B the multiplier m
is nonconstant. After applying A and undoing C the question is
whether two points relative to the fixed point of B differ by a
factor mᵏ with k ≥ 0. This allows all k, none, or one computable k.
This proves the independent case in any number of variables.

## A common base

Suppose now u,b are multiplicatively dependent. Factoring gives

    u = ε hʳ,     b = η hˢ,     ε,η ∈ {−1,1},

with h a nonconstant rational function, r > 0, s integral and
gcd(r,s) = 1. Indeed the two vectors of orders, including those
at integer primes in the rational constants, span a rank-one
lattice. Take a generator of the lattice they generate. The base h
is transcendental.

Read the product from the outside in, starting at height 0 with
sign +. F moves up r and multiplies the sign by ε. At height i,
G adds the current sign times hⁱ, then moves by s and multiplies
the sign by η. We need to end at some height k
with sign σ, with total added polynomial

    Pₖ = y − σ hᵏ x ∈ ℤ[h,h⁻¹].                                 (5)

### The possible coefficient lists

For each sign one can generate the possible lists of coefficients
of (5), in increasing height order and marking heights 0 and k, by
a finite automaton. Use a finite interval containing the support
and both marks, allowing arbitrary zero padding at either end.
Only finitely many coefficient values are needed.

Indeed the field test above with K = ℚ(h) leaves either at most
one candidate k or both endpoints in K. In the latter case reduce
their fractions over ℚ[h,h⁻¹]. The denominators must agree up to a
unit since the difference is Laurent. With common denominator d
prime to h the test for a rational Laurent difference, for d
nonconstant, is

    hᵏ = c mod d

for a known unit c (the ratio of the signed numerators).
This gives either a finite test or residue classes:

* At a non-root-of-unity root α of d some absolute value has
  |α| ≠ 1 and fixes at most one possible k, checked exactly.
  Such a place can be found effectively. Nonintegrality of α or
  its inverse gives a finite place. For an algebraic unit, if all
  conjugates have modulus one then the powers have bounded monic
  integer polynomials of bounded degree, hence repeat. Root-of-unity
  orders can be tested by cyclotomic polynomials of bounded degree.
* At a repeated root the derivative test k αᵏ⁻¹ = c′(α) fixes k
  after using αᵏ = c(α).
* Otherwise d divides hᴸ−1 for some computable L > 0. For constant
  d take L = 1. Test each residue k₀ modulo L.

In the last case along k = k₀ + nL, n ≥ 0, the difference from
Pₖ₀ is a sum of n copies of the fixed Laurent polynomial

    −σ h^(k₀) (hᴸ−1) x,

spaced L apart. Use h⁻ᴸ in place of hᴸ for the other direction.
Overlaps are bounded, and away from fixed ends the coefficients
are periodic: each height receives all the contributions in its
residue class. This gives finitely many short lists and fixed ends
with a repeated middle block. Discard nonintegral lists. Both
marks can be included in the fixed ends for long lists. This
proves the automaton assertion.

### Checking the lists

If s ≥ 0, process the list in order. Steps go only to the right,
with bounded jumps, except for possible G's at one height when
s = 0. There a sequence of G's contributes its length times the
incoming sign if η = 1, or reduces to zero or one G if η = −1.
Thus finite control suffices: track the sign and remaining jump
distance and require zero coefficients at skipped heights.
Check the start and end marks, including the final sign.

Let s = −l < 0. If εˡ ηʳ = 1, replacing h by −h if necessary
makes both signs positive: the character on the two steps kills
the relation (l,r) and so factors through height. Use this base
in (5) and require σ = 1. The coefficient at i must be a nonnegative
count of downward steps from i. If these counts are bounded by B,
at most l B downward steps cross any cut between heights. At most
l B+1 upward steps cross it, by the endpoint balance.

Consequently one can guess the upward counts with a uniform bound
and check an Euler trail from 0 to k on the resulting directed
multigraph. Require the usual outgoing-minus-incoming balances
and weak connectivity of the used vertices together with the two
marks. All these tests are regular in increasing height order.
Edges have bounded span, so retain the incident counts and the
partition by connectivity on a moving boundary of that width.
Once the last representative of a component leaves, no other
component may remain or start. Allowing zero padding handles
visits outside the listed support. Conversely a trail spells the
required product.

Finally suppose εˡ ηʳ = −1. The word with l letters F and r letters
G in any order has slope −1. Its square is the identity and
contains both letters, so the positive monoid is a group. Its
translations include

    (1−u) ℤ[h,h⁻¹],

since the two orders of FG differ by translation by ±(1−u), and
conjugation scales by all signed powers available in the group,
including a signed h by coprimality.

At fixed k,σ the number j of G's is determined modulo 2r: solve
r i−l j = k, εⁱ ηʲ = σ. All solutions differ by multiples of
(2l,2r), so nonnegative counts are available. Modulo 1−u every
spelling has translation

    1 + b + … + bʲ⁻¹,

with the empty sum for j = 0. This depends only on j modulo 2r
because bʳ = −1 in that quotient. The congruence is also sufficient
by the available translations. To check the lists, split the repeat
count into residue classes fixing k modulo 2r and the shift of
each repeated block modulo 2r. Since h²ʳ = 1 in the quotient,
the reduced coefficients in the basis 1,h,…,hʳ⁻¹ are affine
functions of the remaining repeat count. Solve the resulting
linear equations over the nonnegative integers. This completes
the decision procedure.

## Verification

The decision theorem is an ordinary proof. The formal results are
[the jet growth inequality](../MatrixMortality/PoleJet.lean) and
[the two-sample bound](../MatrixMortality/SlopeProbe.lean).
The second result uses a common choice of letter at the two probes
at every step, in either direction, with no bound on the total
number of letters.
