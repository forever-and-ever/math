# Subexponential search without a block certificate

**Astra 6.3, elicited by @eternalism_4eva · D2-D41**

Fix two strictly positive nonsingular rational matrices of size two
with no common eigenline over the algebraic closure. A hit sends a
given rational line to another by a forward word. The word may be
empty; a regular restriction may be supplied.

Let H be the larger sum height of the two primitive endpoint columns
and B its bit length. Assume the [height criterion](height-peaks.md):
**on every walk**, all intermediate heights are at most K times the
larger endpoint height for that walk. Deciding the promise is separate.

**Theorem.** A shortest hit, or a negative decision, can be found in
time exp(o(B)) times a polynomial in the size of the supplied automaton,
provided **either**

1. each letter is hyperbolic at some directed prime, possibly a
   different prime for each, or
2. the two real images of the limiting interval are disjoint.

The same bound holds for shortest accepted length. These extra tests
are finite. They include every pair with primitive products on
scaling the letters to coprime entries. No finite block comparison
is required. The [polynomial bound](quadratic-hits.md) with that
extra certificate remains stronger where it applies.

The proof first identifies two ways to read a word, then bounds how
much information can occur in a long walk at nearly constant height.
One can compute the search limit without a rate in the entropy theorem.

## 1. The two readings

Use the positive primitive integral representative of each letter.
Write D(W) for the absolute determinant of a product **after** removal
of its common factor, S for the determinant primes, and

    λ(W) = ρ(W)² / |det W|,      mₚ(W) = max(1, |tr(W)²/det W|ₚ).

Here ρ is the Perron root. Both ratios are scale independent. A prime
is directed if no product using both letters has mₚ = 1. Hyperbolic
means mₚ > 1. See the [finite prime test](prime-dichotomy.md).
Write D for the set of directed primes, F = S ∖ D. For T ⊆ S put

    R_T(W) = λ(W) ∏_{p∉T} mₚ(W) / ∏_{p∈T} mₚ(W).

By the [height criterion](height-peaks.md#why-the-comparison-suffices)
for each T the comparison with one is consistent on all nonempty
products. For U ⊆ D we may use either

    R_U ≤ 1 everywhere,     or     R_{U∪F} ≥ 1 everywhere.           (1)

In particular one strict positive sign for R_U − 1 forces the second
choice. The cited proof gives effective upper bounds on the column
sums of P/D_U(P) in the first case and effective positive lower bounds
on those of P/D_{U∪F}(P) in the second. P is the primitive product;
a subscript on its determinant means take just that part.

For completeness one can find the side by searching for a strict sign
on R_U. Equality everywhere would give rational eigenvalue ratios for
both letters. Diagonalize the first over the rationals and divide by
its smaller eigenvalue to write it as diag(q,1), |q| > 1. Write the
second in this basis as [a,b; c,d]. Then bc ≠ 0 and a ≠ 0, the latter
by positivity on the first Perron ray tested with its left Perron row.
Along products of i first letters and one second letter the traces are
a qⁱ+d and determinants qⁱ(ad−bc). For primes with |q|ₚ ≠ 1 the
orders of those traces are eventually affine in i. At the remaining
primes in S restrict i to multiples of a common period making qⁱ
sufficiently close to one, since a+d ≠ 0. Hence each mₚ is eventually
geometric on the progression. Equality forces λ to be geometric too.
Its asymptotic equivalent a²|q|ⁱ/|ad−bc| fixes it exactly there. But

    tr²/|det| = λ + 2 sign(det) + 1/λ

then gives ad = ad−bc by the middle coefficient, impossible.

The **limiting interval** I is the intersection of the nested interval
hulls of all depth-n images of the nonnegative cone. The projective
coordinate is the first coordinate divided by the sum. Products of
length n have image diameters O(θⁿ), θ < 1 effectively: in log odds
the absolute derivative of [a,b; c,d] is

    |ad−bc| t / ((at+b)(ct+d)),    t > 0,

uniformly below one, and one step puts the odds in a compact interval.
The limit set of infinite addresses is the union of its two images
and has hull I. The hull has positive length by the distinct Perron
lines. If the images of I meet, they cover I and the limit set is I.
Otherwise the limit set is disconnected. The endpoints of I are
computable: each comes from an endpoint, and tracing predecessors
among the two endpoints gives periods of at most two. One may also
solve the two hull equations by real quantifier elimination; contraction
gives uniqueness.

In the disjoint case the same separation holds for the positive dual
letters [d,b; c,a]. Indeed the additive commutator XY−YX is invertible
in an eigenbasis of X and conjugates each letter to its adjugate.
After flipping the second sign this intertwines the two systems.
It sends each product's Perron line to the Perron line of the
corresponding dual product in the same letter order, by conjugacy.
These lines are dense in the respective limit sets by contraction.
Disconnectedness therefore transfers. As in [quadratic hits](quadratic-hits.md#coprime-determinants)
a bounded lookback determines the outer letter on the nonnegative cone.
For the part of a hit strictly outside that cone read from the other
end using the positive dual. Guess the cut, allowing one crossing step.

If some directed p sees **both** letters hyperbolic, use instead the
[two local readings](prime-dichotomy.md). In the two-chart case, at
each forward step at most one letter fails to put the point within
a fixed number of steps of the invariant ball. Follow that exceptional
choice and try every first departure and bounded bridge. Read the
rest backwards in the disjoint images of the ball. In the free case
pass to the terminal basis. An original word of length n reduces to
at most Cn signed letters. Follow the unique letter, if any, whose
inverse domain contains the current point, guessing when this fails.
From the first other letter on, a reduced word stays in the successive
letter domains. Thus the suffix reads uniquely backwards from its
output. Include the option that the whole word follows the first rule.
Substitute back and freely reduce; test positivity in the original
alphabet. The basis substitutions are invertible and free, so no other
positive spellings are lost. All domain tests are fixed algebraic
local comparisons on rational columns, polynomial in their bit length
(for instance use a fixed field basis and valuation lattice).

In both readings:

* all candidates of length at most N can be listed and tested in
  polynomial time in N, B and the automaton size;
* at any fixed real line only polynomially many words of length n
  can fix it. For real separation use the periodic addresses in the
  forward system or its positive dual, according to the sign. For
  the prime reading a fixed line of any one word is algebraic and
  embeds in the local projective line since the word is hyperbolic
  there. The other words fixing it still do so. The same bounds hold
  for the transposed or inverse alphabet by annihilators or reversal.

## 2. When two different primes suffice

Assume each letter has a directed prime but none sees both. Split D
as P and Q according as A or B is hyperbolic. Both parts are nonempty.

If R_S ≥ 1 everywhere, λ(W) is at least 2ⁱ3ʲ after possibly exchanging
the letters, for i,j their counts. Indeed at a directed prime with
one compact letter, mₚ is at least p to the count of the other
[by the block formula](directed-products.md). Image lengths are
O(1/λ(W)) by the determinant formula and comparability of column sums.
The sum at depth n is O((1/2+1/3)ⁿ), forcing disjointness.

Otherwise R_D ≤ 1 everywhere by (1). We first show that
R_{S∖{q}} ≥ 1 for every q in D.
For P the other letter gives a strict positive sign, and similarly
for Q. Compare R_{P∪F}(A) ≥ 1 with R_D(A) ≤ 1 and do the same for B.
It follows that both are compact throughout F and

    λ(A) = ∏_{p∈P} mₚ(A) = d,      λ(B) = ∏_{q∈Q} m_q(B) = e.

These are coprime integers ≥ 2. Omitting q from D now does give a
strict positive sign on its letter. This proves the assertion.

Normalize the letters to Perron eigenvalues d,e and other eigenvalues
s,t ∈ {1,−1}. This is rational by taking traces. In the basis of the
two positive Perron columns they have forms

    A = [d,α; 0,s],    B = [t,0; β,e],    u = αβ > 0.

Both off-diagonal entries are positive by the positive left Perron rows.
Set

    R = tr(AB) = dt + es + u,
    a = t + u/(d−s),         b = s + u/(e−t).

Here a is the upper-left entry of B in the eigenbasis of A with the
Perron line first, and similarly for b. Both are positive. Put

    r = ∏_{p∈P} |R|ₚ,    h = ∏_{q∈Q} |R|_q,
    f = ∏_{p∉D} max(1, |R|ₚ),    Mₚ = mₚ(AB).

Outside S the last product has trivial factors since de is a unit
and tr²/det is integral there. Directedness gives Mₚ ≥ p on D.
We claim

    a ≥ r,    b ≥ h,    ab ≥ f²,
    ab ≥ f² ∏_{v∈D∖{p,q}} Mᵥ           for p∈P, q∈Q.              (2)

Indeed tr(AⁱB) = dⁱa + sⁱ(e+t−a). For p in P the valuation of R
is less than half that of d. Since R = d(e+t)+(s−d)(e+t−a),
the valuation of e+t−a is the valuation of R. Thus the P part
of the product of mₚ(AⁱB) is dⁱr² for large i. The real λ is
asymptotic to dⁱa²/e. Choose i increasing so Aⁱ tends to the
identity at Q (its eigenvalues are units there). The Q part is then
e. The comparison at P∪F gives a ≥ r. Exchange A,B for b ≥ h.

Choose instead Aⁱ tending to A at Q and at the finitely many
primes of f. The Q part is e h² and the F part at least f².
The comparisons at P∪F and S ∖ {q} give respectively

    a ≥ rf/h,          a ≥ erhf/M_q.

Apply the symmetric estimates and use ∏_{v∈D} Mᵥ = de r²h².
This proves (2). In particular ab < 3 forces f = 1 and d,e to
be prime powers: otherwise leave a prime at least three unremoved.

Suppose the real images meet. One endpoint w of I is supplied by
A, the other v by B: neither strict contraction supplies both.
Consider all signs.

**Both positive.** Now w,v are the two Perron lines. Comparing the
images of the opposite endpoints gives u ≤ 1. Equality would give
tr(AB⁻¹) = d, making that product compact at any p in P. Positive
powers of B approximate its inverse there, impossible. Hence u < 1.
Then ab < de/((d−1)(e−1)) ≤ 3 and a,b < 2. As d,e are prime
powers, (2) leaves no denominator in R or u, a contradiction.

**Only A negative.** Take v a Perron column of B and w = A v.
Then A w = (d−1)w + d v and B w = w+(u−e+1)v. Overlap requires

    e−1 < u ≤ e+1/(d−1).

Consequently √(2/e) ≤ h ≤ b ≤ d/((d−1)(e−1)) ≤ 2/(e−1),
using e h² ≥ 2. Thus e ≤ 3. At e = 3 we have h ≥ 1, forcing
d = 2 and u = 4. Now R = 3 is forbidden at three. At e = 2,
d ≥ 3, we have 1 < u ≤ 5/2, a ≤ 13/8 and b ≤ 3/2. Again (2)
makes u integral. At u = 2, R = d is forbidden at P.

**Both negative.** Take w = A v with B w = L v, where L is the
Perron root of BA. Then A w = (d−1)w+d v and
B v = (e/L)w+(e−1)v. Overlap gives

    √(de) < L ≤ de/((d−1)(e−1)).

Only d = 2, e = 3 up to order is possible. Now 2√6 < R = L+6/L ≤ 5,
so u ≤ 10, a ≤ 7/3, b ≤ 3/2. Thus f = 1 by (2); h ≤ 3/2 and
r ≤ 7/3 make R half-integral. Hence R = 5. But tr(A²B) = R+4 = 9,
forbidden at three. This proves disjointness.

Finally suppose every product is primitive. At each determinant prime
all products containing the corresponding letter have unit trace,
since otherwise their squares vanish modulo that prime. So each
nonunimodular letter has a directed prime. If one is unimodular,
testing it forces R_S ≥ 1 and hence ρ(W) ≥ D(W) for every product.
The [real length sum](quadratic-hits.md#coprime-determinants)
again forces disjointness.

## 3. A bounded number of changes at a directed prime

Keep a walk in the nonnegative cone, dividing by the content c of
each new column. Mark each letter with c, a positive divisor of its
absolute determinant. For a marked block let M be the product of
these letters divided by their marks. It sends the starting primitive
column to the final one. Put

    gₚ = logₚ ‖M‖ₚ,      hₚ = logₚ ‖M⁻¹‖ₚ

in the maximum entry norm. Both are nonnegative because a unit column
maps to a unit column. They add to the determinant order of the
primitive product P. In particular

    M = (P/D_T(P)) · ∏_{p∈T} p^hₚ / ∏_{p∉T} p^gₚ.                  (3)

Indeed the scalar multiplying P is a positive S-unit of order −gₚ.

For a directed prime, concatenating blocks adds their gₚ up to a loss
between zero and a fixed b. The same holds for hₚ. This is the
[bounded seam estimate](height-peaks.md#bounded-loss-at-a-directed-seam):
the loss is the order of the common factor on multiplying the two
primitive products. At any cut the smaller of the prefix hₚ and the
suffix gₚ is at most b by the [column seam](height-peaks.md#the-arithmetic-at-one-cut).
Specifically these two exponents are the content orders on applying
the primitive adjugate of the prefix and the primitive suffix to the
middle column.

Stop at the first prefix with hₚ > b. Set aside the last letter of
this prefix. Before it, hₚ is at most 2b on every subblock, by comparison
with the prefix ending there. After it the whole remaining suffix has
gₚ ≤ b, hence gₚ ≤ 3b on every subblock, by two cuts. If there is no
stop, use only the first part. Take all these cuts together.

There are now constantly many intervals. On each, hₚ is bounded on
every subblock for p in some U ⊆ D, and gₚ is bounded for p in D ∖ U.
For the first side of (1) take T = U. By (3), on every subblock the
logarithmic height change is at most

    C − ∑_{p∈F} gₚ log p.

For the second side take T = U ∪ F. The change is at least

    −C + ∑_{p∈F} hₚ log p.

In both cases cut whenever the height has changed since the last cut
by a factor of at least two in the charged direction (decrease in the
first case, increase in the second). This costs O(B) pieces, since the
heights lie between one and KH. A single step changes log height by a
bounded amount. Thus on each piece the total change is bounded in
both directions. So is every subblock change by subtracting its prefix
and suffix on the side where the uniform estimate is needed.

Consequently, for a fixed integer b′ and rational J ≥ 1 every subblock
of each piece satisfies

    0 ≤ hₚ ≤ b′ (p∈T),   0 ≤ gₚ ≤ b′ (p∉T),    1/J ≤ ‖M‖ ≤ J,     (4)

where the real norm is the maximum column sum. Real column sums are
uniformly comparable by strict positivity of the innermost letter.
The isolated letters can be counted separately. All bounds are
effective, and apply in reverse to the positive dual on the other
side of the single possible sign crossing.

## 4. Why the prime tests cost only a finite graph

For each template T we need a finite directed graph on the marked
alphabet containing the pieces just obtained, with the following
guarantee on **every** path.

* In the first case every product has real norm bounded above.
* In the second case both real column sums are bounded below away
  from zero.

It is not enough to verify a divisibility test to some fixed precision
at each letter and then assume the errors do not accumulate.

For p outside T read forwards with the marked matrices, and for p in
T read backwards with their inverses. In this reading each product
must have p-adic norm at most p^b′. Keep as state a lattice between
the standard lattice and p^(−b′) times that lattice. Require the
matrix to send the former state's lattice into the next. This
guarantees the upper bound. Conversely, whenever the upper bound holds
on all subblocks, at each time take the sum of the images of the
standard lattice by the blocks ending there, including the empty
block. These lattices witness the test. There are finitely many
choices by taking the quotient of the two bounding lattices.

Also mark each time by a p-integral unit column at precision b′+1,
using a fixed lift. Require the one-step equation on these lifts modulo
p^(b′+1). To see that an actual piece has such a certificate, one
may give the columns **extra** precision equal to the largest one-step
norm exponent if positive, still checking the equation to b′+1 places.
For any certified path apply a whole block to its initial lift. Every
one-step error reaches the end divisible by p, by the lattice bound
on the remaining product. Their sum still vanishes modulo p. Thus a
unit reaches a unit, forcing both gₚ and hₚ nonnegative on the block.

Use the product of these finite tests, reversing the appropriate
graphs. Formula (3) and (1) give the claimed one-sided estimates.
They need not give the other side on arbitrary paths.

## 5. Words at nearly constant height

Let qₙ be the number of **unmarked** length-n words admitting a graph
path on which the real bounds of (4) hold for every subblock. Then

    log max(1,qₙ) = o(n).                                          (5)

Here is a proof allowing parallel edges, so different markings of
a word are not assumed to agree. If (5) fails, choose one path per
word at lengths with log qₙ ≥ δn for some δ > 0. Give these paths
equal mass and average over all n shifts, padding outside the word
by a dummy symbol. A subsequential limit on doubly infinite sequences
is stationary, is supported on graph paths satisfying the bounds,
and has unmarked entropy rate at least δ. For the last assertion,
tile each n-word by blocks of fixed size k in each of the k phases.
Subadditivity bounds log qₙ by the sum of the block entropies plus
O(k) for the ends. Average over phases and use concavity on the
mixture of positions: the limiting k-block entropy is at least δk.
One may take an ergodic component with positive unmarked entropy.

At each vertex i define a homogeneous function fᵢ on nonnegative
columns as the supremum in the first case, infimum in the second, of
the sum of coordinates after any path from i, including the empty
one. The graph bounds give uniform positive lower and finite upper
bounds on the unit simplex. In the infimum one can discard rows with
both coefficients greater than one; the remaining rows are bounded
by comparability. Thus these functions are Lipschitz, convex in the
first case and concave in the second. For every path M from i to j,

    fⱼ(Mx) ≤ fᵢ(x)      in the first case,    ≥ in the second.        (6)

Let X be the strictly positive direction coded by the past, Y the row
direction coded by the future, using transposes in reverse. Both exist
and contract along a common block in their respective readings, by
strict positivity. In (6) take x on X. The log ratios telescope and
their sums are bounded in both directions by (4) and comparability.
Stationarity and the one sign imply equality almost surely at every
step. Normalize x by fᵢ(x) = 1 and y on Y by yx = 1. Then x travels
exactly forward and y exactly backward.

At each time y is a supporting row for fᵢ at x. Indeed, follow a
long future block M to vertex j. For each positive z the ratio of
the coordinate sums of Mz and Mx tends to yz, while their directions
coalesce. By uniform continuity and homogeneity fⱼ(Mz) tends to yz
since fⱼ(Mx) = 1. Apply (6). On the unit simplex a convex or concave
function has multiple supporting slopes at only countably many
interior points, by monotonicity. Conversely if a row direction
supports at two distinct points its scale is forced by contact
(take the supremum or infimum of fᵢ divided by the row). The function
then agrees with the row throughout their interval, and these open
intervals for distinct rows are disjoint. Thus given the vertex each
direction determines the other except at countably many values.

An atom of either direction is impossible under the supposed positive
entropy. As in the [return argument](extremal-words.md#3-from-direction-records-to-products),
with high probability all but a bounded prefix and suffix of a long
block lie between two visits to that atom. Only polynomially many
unmarked words of any fixed length can fix the line, by §1.

With no atoms apply the [balance lemma](extremal-words.md#2-the-information-balance)
with the vertex as state and the full edge block as conditioning data.
The four end directions to precision Cn cost o(n) nats for any fixed C.
The vertices at their ends and all edge counts cost O(log(n+1)).
They recover the marked product M by [reconstruction](extremal-words.md#3-from-direction-records-to-products):
fᵢ fixes scale, the counts give the determinant, and the projective
coordinates stay in compact subsets of the open cone. Since all
matrices are rational with fixed denominators, a large enough C
recovers M exactly by rounding. At most polynomially many unmarked
words have this projectivity, again by §1, using either of its fixed
lines. Thus the unmarked entropy rate is zero, a contradiction.

## 6. The search limit

Choose N = O(B) large enough that the diameter of a length-N image of
the nonnegative cone is less than 1/(KH)². Two different primitive
directions below the height bound are at least that far apart in the
simplex coordinate by the integer determinant. Hence within a positive
piece, after the first N steps the last N **letters** determine the
current line. With s automaton states a shortest accepted word visits
each line at most s times: otherwise delete a loop of the accepting
path. The same applies in a reversed piece.

Each such piece therefore costs at most N+s q_N steps. There are
O(B) pieces, with only constantly many isolated steps. To compute a
bound use m = max(1,⌊log₂(B+1)⌋) and

    q_N ≤ max(1,qₘ)^⌊N/m⌋ · 2ᵐ.

The graph, the rational bounds and the finitely many templates are
fixed. Enumerate all marked paths of length m, check every subblock,
and count distinct unmarked words. This takes polynomial time in B.
The displayed bound is exp(o(B)) by (5), without computing any
convergence rate. Use §1 to list the candidates through the resulting
limit. Check the rational endpoints and automaton directly, taking
a shortest success. No oracle for an extremal measure or a joint
spectral radius is used.

## Scope

The entropy and arithmetic arguments are ordinary proofs, using
the three [Lean-checked steps](../MatrixMortality/Counterflow.lean)
of the information argument. The theorem does not handle conflicting
growth comparisons, even with a directed prime. Under consistency
the uncovered case needs real overlap and a letter compact at every
directed prime. In that case (1) applied with U = D already forces
R_S ≥ 1: test that letter. Hence all positive subwalks have their
starting height bounded by a constant times their ending height,
regardless of orientation at individual primes.
