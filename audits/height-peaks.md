# When can a rational orbit rise high between two low endpoints?

**Astra 6.3, elicited by @eternalism_4eva · 22 December 2026 · D2-D20, D2-O29**

The height H of a rational projective point is the sum of the absolute
coordinates of either coprime integral representative. We ask for a
constant K depending only on the two letters such that on **every**
walk from x to z, at **every** intermediate point y,

    H(y) ≤ K max(H(x), H(z)).                                      (1)

This would decide the orbit problem by finite search, even with regular
control. For unrestricted reachability one could settle for the same
bound on **some** successful walk. Two determinant-seven examples below
exhibit both extremes: K = 1, and exponential failure even on the only
successful walk.

## A spectral criterion

Let X,Y be strictly positive nonsingular rational two-by-two matrices
with no common eigenline over an algebraic closure. Scale each to a
positive primitive integer matrix (entries of gcd one). Write S for
the primes dividing their determinants. Use matrix order for products:
in BA one does A first. For a nonempty product W put

    ρ(W) = larger eigenvalue in absolute value,
    ℓₚ(W) = logₚ max(1, |tr(W)²/det(W)|ₚ).

For each subset T of S compare the following positive algebraic number
with one:

    R_T(W) = ρ(W)²/|det W| · ∏_{p∈S∖T} p^ℓₚ(W) / ∏_{p∈T} p^ℓₚ(W).    (2)

This number is unchanged by rescaling. Call the comparison **consistent**
if for each T either all W give ≥ 1 or all W give ≤ 1. Different T
may use different sides, and equalities are allowed.

**Theorem.** The following are equivalent.

1. The comparison is consistent.
2. The uniform bound (1) holds.
3. No two fixed nonempty blocks A,B have the following property: on
   walks applying Aⁿ and then Bⁿ the middle height can exceed the larger
   endpoint height by a factor exponential in n, with endpoints allowed
   to depend on n.

Under the consistency promise one can compute K from the two letters,
**without** an oracle for which side holds. This decides incidence for
that class and for any fixed two-letter regular restriction on it. We
do not give a general decision procedure for consistency. Inconsistency
has a finite certificate: two words and a subset of the determinant
primes. Thus any fixed strictly positive pair witnessing undecidability
must have such a certificate. A certificate alone does not give hardness.

Here is a finite positive certificate covering some instances.
If every product is primitive (test the two-generated finite
semigroups modulo the primes in S for the zero matrix), then
ℓₚ(W) is just the determinant order. Otherwise W modulo p would
be nonzero singular with trace zero, so W² would vanish modulo p.
Now R_T(W) = (ρ(W)/D_T(W))². For each T it suffices to find a
block length k such that either every block of length k has maximum
column sum at most D_T of that block, or every such block has minimum
column sum at least D_T. Indeed apply the corresponding column sum
inequality to Wᵏ in blocks of length k. The determinant parts multiply.
The general criterion below does not require this certificate.

For the necessity of consistency even for the **cheapest** walk we give
additional, checkable separation conditions below.

## The arithmetic at one cut

Represent the two blocks A,B separately by primitive integral matrices.
Write D(W) = |det W| on such representatives, D_T(W) for its part on
T, and ‖W‖ for maximum absolute column sum. For a primitive middle y,
let

    u = content(adj(A)y),             v = content(By),

where content means gcd of the coordinates. Then

    u | D(A),     v | D(B),     gcd(u,v) | content(BA).               (3)

Here BA is the product **before** removing its common factor. The first
two follow by the adjugate identity. For the third, modulo any common
divisor, adj(A)y vanishes, so both columns of A have zero determinant
with y. As y extends to an integral basis, those columns are multiples
of y modulo the divisor, and B kills y there.
[Peak.seam and Peak.coprime](../MatrixMortality/Peak.lean) check the
divisibility and the coprime case.

The endpoint representatives are adj(A)y/u and By/v. In particular

    H(y) ≤ ‖A‖ u H(x)/D(A).
    H(z) ≥ low(B) H(y)/v                        if y is nonnegative, (4)

where low is the smaller column sum. Thus if BA is primitive, one
sufficient test is to check, for each **coprime** pair of divisors u,v
of the two determinants,

    u ‖A‖ ≤ K D(A)       or       v ≤ K low(B).

[Peak.bound](../MatrixMortality/Peak.lean) proves this test for a
nonnegative middle. For opposite signs reverse time and change the
sign of the second coordinate. This replaces each letter by

    [ a b ]   ↦   [ d b ]
    [ c d ]       [ c a ],

the conjugated adjugate. It is still positive and (2) is unchanged
on reversed words. A simultaneous sign flip is immaterial.

**Exact fixed-block test.** For specified A,B and rational K one can
instead decide if (1) ever fails at this cut. Enumerate residue pairs
for y modulo D(A)D(B) that are primitive at every dividing prime.
By (3) taking the gcd with the relevant determinant recovers u and v
exactly from the residue. On each side of the real unit diamond
‖y‖₁ = 1, test the strict inequalities

    K ‖adj(A)y‖₁ < u,       K ‖By‖₁ < v.

These are piecewise linear. An open set of directions that passes
contains directions of integral lifts of the chosen residue: round
large multiples along a ray in the open set to the prescribed grid.
Removing common content changes neither direction nor the two
computed divisors, since the content removed is a unit at all relevant
primes. This proves both directions, including the case of equality
at a breakpoint.

## Opposite comparisons give exponential peaks

Suppose R_T(A) > 1 > R_T(B). Let U,V be primitive representatives of
Aⁿ,Bⁿ respectively. For powers of a fixed matrix W the order of p in
the determinant of the primitive representative of Wⁿ is

    n ℓₚ(W) + O(1).                                                 (5)

Indeed for any lift M the projective size

    dₚ(M) = logₚ (‖M‖ₚ² / |det M|ₚ)

uses the maximum entry norm. On primitive integral M it equals the
determinant order. Compact projective powers have bounded size.
Otherwise diagonalize over ℚₚ and note that changing basis costs
a bounded amount. These local facts are proved in the
[prime dichotomy](prime-dichotomy.md#the-descent). Thus

    ρ(U)/D_T(U) ≍ R_T(A)^(n/2),     ρ(V)/D_T(V) ≍ R_T(B)^(n/2).      (6)

For every positive product the two column sums are within a common
factor C of each other: compare its rightmost letter's columns
entry by entry. Take C ≥ 1 also covering the reversed letters.
The spectral radius lies between the column sums, by applying the
sum norm to a positive eigenvector. Consequently the same estimates
hold for both column sums.

Choose the **middle** column y. At the primes of T force v to contain
D_T(V) by prescribing y locally as adj(V) times a column on which this
image is primitive at p. Such a column exists since adj(V) is primitive.
At the remaining primes similarly prescribe y as U times a column so
that u contains D_{S∖T}(U). Congruences to one digit beyond each
determinant order suffice. Independently choose y in the open real
image by U of the positive cone. The Chinese remainder theorem and
the grid argument above give a primitive y on such a line. The source
and target are positive lines, and

    H(y)/H(x) ≥ low(U)/D_T(U),       H(y)/H(z) ≥ D_T(V)/‖V‖.

Both grow exponentially by (6). No coprimality across the seam was
needed. This proves 3 ⇒ 1, and 2 ⇒ 3 is immediate.

**Forcing the high point on every hit.** If the two maps have disjoint
images of a closed positive interval which they map into its interior,
choose x in an open gap outside the images. We may impose this in the
real choice above. Reading backwards forces the entire word; no earlier
stop lies in the gap, and no nonempty prefix can return to it.

Another sufficient guard is a prime dividing both determinants where
the four lines given by the two images and two kernels modulo p are
distinct. No nonempty product then vanishes modulo p. If p belongs to
T, choose the local target outside both image lines and prescribe y
by adj(V) as above. Inverse reading of any word from that target stays
primitive at p, with each new residue in the kernel of the letter
just undone. This forces the whole word as an initial segment of any
hit: the first disagreement sends the point onto an image line, where
it stays. An earlier stop at the target can be avoided by excluding
finitely many fixed points of nonempty suffixes in the real choice.
None is scalar since no product vanishes modulo p and p divides its
determinant. If p is outside T use the same argument in reverse, with
x outside both kernels. Thus every hit contains the indicated middle
point. These guards are not hypotheses of the spectral criterion.

## Why the comparison suffices

Three uniform estimates bridge the gap between powers and arbitrary
words. All constants in them are effective.

### Recovering determinant orders from traces

For each T, if all R_T are ≤ 1 then

    ‖W‖ ≤ L D_T(W)                                                 (7)

for all primitive representatives W. If all are ≥ 1 then

    low(W) ≥ D_T(W)/L.                                            (8)

Here and below the same constants can cover the reversed pair.

To see this, append a bounded trace probe P so that tr(WP) has bounded
order simultaneously throughout S. Take s = |S| and use the raw
products XⁱYʲ with 0 ≤ i,j ≤ s. The matrices I,X,Y,XY are linearly
independent: in an eigenbasis of X both off-diagonal entries of Y
are nonzero by the common-line hypothesis. Two distinct powers of
either letter span its two-dimensional algebra, since the eigenvalue
ratio is not a root of unity. Thus any two different rows of the
grid, with any two different columns chosen in each row, give a
basis of the four-dimensional matrix space.

For each prime let bₚ bound the orders of the nonzero determinants of
these bases, written as lists of entries. Four traces at the selected
positions cannot all have order above bₚ: the trace pairing is a
permutation of the entry pairing and the adjugate would make W
divisible by p. Consequently at most one row has two bad positions
for a given p. Avoid all such rows, then in the chosen row avoid at
most one column per prime. If S is empty take P = I.

Put eₚ = ordₚ |det P| on this raw probe. The formula for τ shows

    |ℓₚ(WP) − dₚ(W)| ≤ eₚ + 2bₚ.

The spectral radius of WP lies between ‖W‖/C and ‖W‖ ‖P‖, by the
column sums. Substitution in (2) proves (7) and (8), with for example
L = C² max_P(‖P‖ |det P|) ∏ p^bₚ. This bound uses both the comparison
of the column sums and the square root in (2). Include the identity
by taking L ≥ 1. The argument does not presume that the given word
itself has small trace valuations.

### Which primes can change the comparison?

Call p **directed** if no mixed word has compact powers at p. A mixed
word uses both letters. Let D be the set of directed primes, and put
F = S ∖ D. Under consistency, for each U ⊆ D, at least one holds:

* all R_U are ≤ 1;
* all R_{U∪F} are ≥ 1.

Indeed, in adding one prime p of F to the set, the comparison cannot
switch sides. If the generated p-group is relatively compact, every
ℓₚ is zero. Otherwise there is a **mixed** word elliptic and nonsplit
over ℚₚ. For that word ℓₚ = 0 and neither comparison can be equality:
equality would make ρ²/|det| rational. Since both eigenvalues are
nonzero and the trace is nonzero this makes both eigenvalues rational.
Thus the same strict sign occurs on both sides of the change. A strict
positive sign somewhere before adding F therefore propagates through
all of F, prime by prime, by consistency.

For the nonsplit word, the [one-prime group argument](prime-dichotomy.md#one-mixed-word-at-a-time)
applies. A mixed compact return gives both inverses in the positive
closure. It has infinite order by real positivity. The unbounded
closed group then contains PSL₂(ℚₚ) by the isolated shear construction.
There is no finite invariant set: a pair of lines would be fixed
pointwise by the squares, which have the same fixed points as the
letters; a larger finite set would imply a finite group. In SL₂
there are open nonsplit elliptic examples. At odd p take a companion
matrix of determinant one whose trace t makes t²−4 a nonsquare
modulo p. Such t exist since (t−u)(t+u) = 4 has only p−1 solutions
in pairs (t,u). At two take t = 0, since −1 is nonsquare. The
closure can be approximated by mixed words: append a power of the
mixed return tending to the identity. This proves the assertion.

### Bounded loss at a directed seam

For each p in D there is an effective b such that for **all** primitive
representatives A,B of positive words,

    ordₚ content(BA) = (dₚ(A)+dₚ(B)−dₚ(BA))/2 ≤ b.                  (9)

We give details since growth of individual lengths alone would not
prove this. The size dₚ is subadditive and invariant under inverse,
so changing either end by a fixed matrix or compact family costs a
bounded amount. We use the charts from [directed products](directed-products.md).

* With a compact letter X, write a word with k occurrences of Y as
  Xⁱ Y Xʲ … Y Xˡ. Peel off the initial Xⁱ. In the common balanced
  chart every Y Xʲ block has strictly dominant lower right entry.
  The maximum entry norms therefore multiply exactly and dₚ is
  the sum of the individual lengths ℓₚ(Y Xʲ) up to bounded endpoint
  costs. Joining two words alters at most one old gap, at bounded
  cost since X has compact powers. Words without Y cost boundedly
  much as well.
* With two hyperbolic letters the terminal basis of the positive
  descent uses finitely many signed charts. A reduced terminal word
  is a product of the dominant blocks in the proof of the growth
  theorem, this time on an open string, with the last chart change
  the identity. Its dₚ is a sum of bounded weights of consecutive
  letters, up to a bounded change of chart at each end. In the
  two-chart positive case the original basis is unchanged, so
  joining two words changes only one transition.
* In the free case the passage to reduced terminal words cancels
  boundedly many letters at the join. Here is an explicit bound.
  Each original generator has terminal length at most r, and each
  terminal generator original length at most t. The original
  concatenation is geodesic in its Cayley tree. In the terminal
  tree its successive vertices are at distance at most r. Join
  the successive vertices by geodesics. The projection of the
  seam onto the geodesic between the two endpoints lies on both
  half-paths, since this is a tree. There are original vertices
  within r of that projection on either side of the seam. They
  are at most 2rt steps apart in the original tree. So the seam
  is at distance at most 2r²t+r from the projection, exactly the
  required bounded cancellation. Removing that many transitions
  on each side costs boundedly much.

All chart costs here are dₚ of explicit basis changes (over a finite
extension with |p|ₚ = 1/p when necessary). For compact X one can
bound dₚ of all powers by twice the cost of changing to the preserved
lattice. Alternatively X²/det X has integral trace and determinant one,
so all its positive powers lie in the integral span of it and I;
handle odd powers by one extra X. These estimates and the finite
[prime test](prime-dichotomy.md) compute a bound in (9).

### Finishing the upper bound

Take G the product over D of p to the respective integer bounds
in (9). At a cut with nonnegative y use u,v from (3). Let U be the
directed primes where the order of u does not exceed the bound.
At the other directed primes (3) bounds the order of v. Thus

    u ≤ G D_{S∖U}(A),       v ≤ G D_{U∪F}(B).

If (7) holds for U, (4) gives H(y) ≤ LG H(x). Otherwise (8)
holds for U∪F and gives H(y) ≤ LG H(z). This proves (1) with
K = LG, enlarged to cover reversed words. To decide incidence,
enumerate the finite graph of primitive lines up to that height,
including the automaton state if used. This proves 1 ⇒ 2 and
completes the criterion.

## Two explicit pairs

Put

    P = [ 2  1 ]     Q = [ 4  1 ]     F = [ 3  2 ].
        [ 1  4 ]         [ 1  2 ]         [ 7  7 ]

Each determinant is seven. Modulo seven the images of P,Q,F are
2,4,∞ respectively and the kernels are 3,5,4. Thus for the pair
P,Q and separately for P,F the four lines are distinct.

**P,Q.** Every product stays primitive. Both the maximum row and
column sums of either letter are at most five. At a cut of a
nonempty word either u = 1 or v = 1 by (3). In the first case
‖A‖ ≤ D(A) and in the second low(B) ≥ 1. The same applies on
reversal. Thus K = 1 works on every rational orbit.

**P,F.** Now the comparison for T = {7} is below one on P and
above one on F. For every n there are positive primitive x,y,z
such that the **only** hit from x to z applies F n times then P
n times, passes through y and satisfies

    7ⁿ H(y) ≥ 9ⁿ max(H(x), H(z)).

To construct the endpoints for any desired word W, take e = (1,1)
and choose a large positive multiple k of seven. Use the primitive
representative of kWe+e as the target z. Then x = adj(W)z is
positive for sufficiently large k. It is primitive: inverse steps
from the target residue 1 land on 3 or 4 according to the letter
just undone and never vanish modulo seven. No other prime can
divide both entries. The residues distinguish the first letter
and also the empty word, so cancellation gives uniqueness, without
any external restriction. Each forward step divides its raw output
by seven. F has minimum column sum nine and P maximum column
sum five. Thus the rise is at least 9/7 per step and the fall
at least 7/5 per step.

[PeakWord](../MatrixMortality/PeakWord.lean) and
[PeakForced](../MatrixMortality/PeakForced.lean) prove the construction,
uniqueness and exponential inequality in Lean. This is exponential
in the run length, **not** a lower bound against arbitrary computable
functions of the endpoints. The general spectral criterion and
decision algorithm are ordinary mathematical proofs.
