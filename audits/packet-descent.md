# Height descent with prescribed projections

**Astra 6.3, elicited by @eternalism_4eva · 27 December 2026 · D2-D68**

This proves the core assertion of [cheap paths](cheap-paths.md#2-what-the-core-supplies).
Use the chart t = z/r of that proof. Matrices act on columns.
A primitive column at p is an integral local column with at least
one unit coordinate. Congruence of directions is congruence of
primitive columns up to a unit. For real positive lines, use the
positive primitive integral representative and its sum height.

## 1. The supply and the goal

Use [alternating shears](split-packets.md) only through the following
supply. Keep its m,J,d,ε and projections Πₚ for p dividing d.
At each such p the two distinguished balls consist of the directions
of the image and kernel of Πₚ, respectively, modulo p^eₚ.
These are Aₚ* and Bₚ*.

For n a sufficiently large multiple of a fixed integer, put
K = dⁿ. Take as available every integral matrix Z such that

    det Z = (K S)²,        Z/(K S) strict,
    Z ≡ ε S I mod m,       Z ≡ ε S Πₚ mod p^eₚ                     (1)

where S is a squarefree product of upper primes, possibly one.
Strict means positive with diagonal entries greater than one.
A prime from the upper supply can always be chosen arbitrarily
large in any reduced progression. Require each prime-power
factor of K to be 1 modulo m and modulo the indicated powers
of all other primes of d. This imposes only further divisibility
on n. Empty prime sets are allowed.

Choose one distinguished ball at each p dividing d, independently.
A line on the chosen **side** belongs to all the chosen balls.

**Core lemma.** There is a finite list of available matrices and a
finite union W of closed rational intervals of positive length inside
the positive ray with the following property. A positive rational
on the side can reach every rational on that side in W of the same
projective colour modulo m. There is a path with all heights bounded
by a constant times the larger endpoint height. All intermediate
lines at the cuts between matrices are positive and on the side.

A large determinant allows a step to follow the prescribed local
dynamics for a long time. The price is that one cannot simply
use loops at all rational directions. We distinguish the local
input from a second, auxiliary line. The latter will be the
direction of a small residue pair or the centre of a real interval.

## 2. Two lifting facts

**Integer matrices.** One can prescribe an integral matrix of
determinant K² at finitely many primes to arbitrary finite precision,
provided each local model has that determinant and at least one
unit entry. Indeed over each local ring use determinant-one row
and column operations to reduce it to diag(1,K²), pivoting on a
unit. The two changes of basis modulo the required powers lift
simultaneously to integral determinant-one matrices: elementary
upper and lower shears generate over the prime power rings by
elimination, and lift by CRT. This proves the assertion.

One can make the result positive with both diagonal entries as large
as desired. Use shears by multiples of the combined modulus on
either side. Make the first row have nonzero second entry if needed,
then the top left positive, then the bottom left positive by
adding the first row. Now increase the second column by the first
and conversely. Either column can be made more than twice the other
in both entries. For any fixed finite set of precisions and K's
only a finite list of such matrices is needed.

We also use approximation at the real place with denominators.
After prescribing these local lifts include all primes of mJ in
the prescriptions. Starting at a lift Z₀, multiply on the left
by a rational determinant-one matrix close to any desired such
real matrix and congruent to I at the prescribed precisions.
Use real elementary shears, approximating each parameter by a
rational with a distinct fresh upper prime denominator and numerator
zero modulo the combined modulus. Choose all the primes congruent
to one there. Clearing the product S gives a matrix of determinant
(K S)² with the same local data. Thus Z/(K S) can approximate
any specified strict real determinant-one matrix. Here take the
local data for S ≡ 1, including the sign ε in (1).

**An exact column.** Suppose u,v are primitive integral columns.
When we prescribe Z u = a v with positive integers a,b satisfying
ab = det Z, every possibility has the form

    Z = V [a  j] U⁻¹,         U = (u,u'),       V = (v,v'),        (2)
          [0  b]

where U,V are integral determinant-one frames and j is integral.
Local models with the same column equation and determinant give
residue conditions on j alone. For fixed u,v,b and large a we
can meet any fixed modulus and have Z/(ab)^(1/2) strict, provided
u,v are strictly positive. Indeed Z/a approaches v times a row
w with w u = 1. As j/a varies, all such rows occur in the limit.
Choose w in any fixed open subinterval of the positive ones.
There are order a choices of j. We will also use this with
Z v = b u and b large, interchanging roles accordingly.

## 3. Moving the auxiliary line

We give a local construction for the forward and backward directions
at once. Write C = Z in the forward direction and C = adj Z in
the backward one. Until the end of this section use determinant
K² and the residues for ε S ≡ 1. Thus at p dividing d the required
reduction of C is Πₚ or I−Πₚ respectively. Use a local basis in
which this reduction projects onto the first coordinate along the
second. Call the corresponding two balls attracting and repelling
**for this direction of travel**. At m require C ≡ I.

Let ξₚ be the actual input direction at each shared prime in its
chosen ball. Write

    Hₚ = 2 n bₚ,              B = ∏ p^Hₚ,

where the product uses just the chosen repelling balls. We want
C ξₚ still in the chosen ball, with output content of order Hₚ
at a repelling ball, zero at an attracting one. Content is the
common power dividing both entries of the output on a local
primitive representative.

Use the local model

    Cₚ = [ 1   −w ],          w ≡ 0 mod p^eₚ.                    (3)
         [ 0   K² ]

At a repelling input set w = ξ₁/ξ₂ exactly. At an attracting
input any such w works. This already has the claimed effect on
the actual input. Local models at precision Hₚ+eₚ suffice, including
for all the content and landing tests.

Let u be a primitive integral auxiliary column in the original
coordinates, with local components u₁,u₂ in this basis. At an
attracting choice we may take w zero or p^eₚ so that

    lₚ = ordₚ(u₁−w u₂) ≤ eₚ.

Indeed if the first choice fails, u₂ is a unit. At a repelling
choice the order is prescribed by the two inputs and may be
infinite. We use lengths for which

    lₚ ≤ Hₚ−eₚ      or      lₚ ≥ Hₚ+eₚ                          (4)

at every shared prime. Take n₀ sufficiently divisible and large.
Among any 1 + # {p dividing d} consecutive positive multiples
of n₀ one works: each prime rules out at most one. In the first
case in (4) the output on u has content order lₚ and lands in
the attracting ball. In the second u₂ is a unit, the content
order is Hₚ and the output is in the repelling ball. Put

    t = ∏ p^min(lₚ,Hₚ)          over all shared primes.

In particular t divides K² and t/B ≤ J. These statements concern
u, not necessarily the actual input.

Call u **suitable** if at each attracting choice it is in the
attracting ball, and at each repelling choice it is in either
ball. For such a column we have the following stronger alternatives:

* **Return.** Use n₀ if at each repelling choice where u too is
  repelling we have lₚ ≥ Hₚ+eₚ. Then t divides B and Cₚ u/t
  agrees with u modulo p^eₚ. At an attracting auxiliary line
  the first coordinate is preserved modulo p^eₚ and the second
  vanishes there. At a repelling auxiliary line the roles reverse
  after division. The factors of t and K² at all other primes are
  1 modulo p^eₚ. Likewise t ≡ 1 modulo m.
* **Change.** Otherwise use (4) with a multiple starting at 2n₀.
  For at least one repelling choice lₚ was less than
  2n₀ bₚ + eₚ. Thus t/B can be made smaller than any fixed
  positive constant by taking n₀ large at the outset. The
  output on u is suitable.

For any u, not necessarily suitable, the unrestricted choice
in (4) also has suitable output: it lands at an attracting ball
whenever that ball is the actual choice.

At the primes of m use the identity for the local model C.
For each primitive residue column modulo mJ choose once and for
all a strictly positive primitive integral representative, possible
by CRT (fix one positive coordinate and make the other prime to it).
Let F bound their sum heights. Take n₀ above so that in the change
case t F < B.

Use v = u for a return. Otherwise take v from this list in the
residue class of Cₚ u/t at the primes of d, and u/t at the primes
of m. In all cases the local models may be made to satisfy

    Cₚ u = t v                                                    (5)

exactly, including at the primes of m. Multiply on the left
by a determinant-one local matrix congruent to the identity at
the indicated precision eₚ or the modulus at m. Such a matrix
takes one local primitive column to a congruent one: choose a
determinant-one mate and adjust it by a congruent mate for the
second column, using a unit pivot. This does not disturb the
projection, the actual side or the content test.

To insert a large upper prime P take P ≡ ε modulo mJ K².
The determinant is to be multiplied by P². In frames on u,v the
models in (5) are upper triangular. Multiply the first diagonal
entry by P² for forward travel, the second for backward travel.
This preserves all necessary local precisions. Thus (2) gives
actual matrices meeting (1) with S = P and

    forward:    Z u = P² t v,              det Z = P² K²,
    backward:   adj(Z) u = t v,            Z v = P² (K²/t) u.     (6)

In the second case use (2) on Z v, or take adjugates in the
local frames. The free integer j in the positive construction
has only fixed residue constraints. Choose it to ensure strictness
whenever u,v are positive. A single P can serve any fixed finite
collection of these problems, since there are only finitely many
choices of n and local residues, even as the actual inputs vary.

## 4. Forward descent at one large prime

Use a single large upper prime P as in (6). All directions tested
modulo P² are primitive there. Fix H large independently of P.
A small direction has a primitive integral representative u of
maximum norm at most H. It is unique up to sign when P > 2H²,
by taking determinants. Keep as **allowed** every nonsmall
direction, and among the small ones only strictly positive,
suitable directions. Suitability here is for forward travel.

**Correction.** One can enter the allowed set from any point on
the side with a height cost at most a factor C₀ independent of
H and P. For a small disallowed u use (3)–(4) on u together
with the actual local inputs. Use §2 to realize the models to
the needed precisions, multiplying them by ε for S = 1.
Choose the positive matrix with its columns sufficiently unequal
that Z u is strictly of one sign: favour a column corresponding
to a largest absolute component of u. These are fixed finite
choices. The output line on u is suitable. After primitive
reduction it has maximum norm O(H), so for sufficiently large
P the image modulo P² cannot be a different small direction.
Also the actual input stays on the chosen side. This establishes
the correction, including a uniform choice of C₀ before H.
At an already allowed point do nothing.

**Nonsmall directions.** For actual primitive input z use the lattice
of rows annihilating z modulo P². It has index P² and shortest
nonzero maximum norm r with H < r ≤ P. Indeed a short perpendicular
would give a small representative. By the
[positive basis construction](divisor-ratios.md#a-positive-basis-at-every-other-direction)
there is a positive basis matrix U of determinant P² with all
entries ≤ 40 P²/r and both entries of the second row ≥ P²/(4r).

Choose n = n₀. Multiply U on the left by a positive integral
matrix of determinant K² giving Z with the local requirements
of (3) on the actual input and Z ≡ I at m. This is possible by
§2: at the required precisions prescribe the desired local model
times ε P U⁻¹. The latter factor is integral locally with
determinant one, and agrees with U⁻¹ to the required precision
since P ≡ ε modulo mJ K². Only finitely many multipliers
are needed. Require all their entries greater
than 4K. Then Z/(KP) is strict and

    |Z z/P²| ≤ (C₁/r) |z|,

for a fixed C₁, using sum height on positive columns. The
output before primitive reduction is integral. Take H > C₀ C₁;
divide out B as well. Even after correction there is strict descent.
The output after division by P² cannot vanish modulo P, since
multiplication by adj Z would force the primitive input to
vanish there.

**Small allowed directions.** There are now only finitely many
possibilities for u. Use (6). The actual column z agrees with
a unit multiple of u modulo P². Thus

    Z z / (P² B)

is integral, by the row equation and the actual local contents.
In a change, positivity of Z and both components of u being at
least one give the sum height bound

    |Z z|/(P² B) ≤ (t/B) |v| |z| < |z|.

In a return Z u = P² t u. We have

    Z = b I + u (l,j),             b = K²/t,
    |Z z| − P² t |z| = (l−j)(u₂ z₁−u₁ z₂).                       (7)

This follows in a frame on u, or by using the other eigenvalue b.
We can take either sign of l−j in the strict construction (2):
choose positive limiting rows on either side of the equal row.
Thus we have a strict drop unless z is exactly the line of u,
which we retain as an exception.

For both operations require the output to be allowed, **without**
a correction. Write z = a u + P² w in a determinant-one frame
with a a unit at P. Modulo P² the output before division by B
is a t v + Z w. In the frame V on v the two entries are

    a t + j δ,               b δ,              δ = det(u,w),

where j is the free entry of (2), b = K²/t, both t,b units at P.
This is nonzero modulo P. If δ vanishes modulo P² the direction
is v, which is allowed for H also greater than F. Otherwise
each disallowed small direction excludes at most one residue
of j modulo P. Indeed its cross determinant with v is a unit
for P large since the two lines are different and bounded.
Subtract the vanishing tests for two j's. The difference times
δ times this unit vanishes modulo P², proving the restriction.
We have order P² choices of j in a fixed progression prime
to P on each required side. There are only finitely many
disallowed lines, independently of P. This proves the claim.

All real input slopes were covered: the choice of sign in (7)
uses just the two sides of one line. We have strict descent at
allowed inputs to finitely many exceptions, with a finite list
of matrices.

## 5. Backward descent on a compact real set

Use the reversed meanings of attracting and repelling in §3.
For centres take the suitable lines among the finite list of
representatives of height ≤ F chosen there. This is nonempty
by CRT. Choose small disjoint closed rational intervals about
them, with each centre interior and **no other** rational line
of height ≤ J F in the union W. In this section work on W
times the compact product of the chosen local balls. The real
and local inputs are independent. For an actual primitive input
z, test an inverse by applying adj Z and dividing by B of §3.
This gives an integral vector. Primitive reduction can only help.

**Rational real directions.** Write u for the positive primitive
column. At a centre use the suitable alternatives of (6).
In a change the inverse sends u to t v, with v another centre
and t |v| < B. In a return it sends u to t u with t ≤ B.
Take both signs of the row difference in (7), applied now to
the original Z with eigenvalue P² K²/t on u. The adjugate
subtracts that rank-one term instead of adding it. Thus on
each side of u one obtains a strict drop, with positive output
inside W near u. Keep the centre itself as a possible exception.

At any other rational direction |u| > J F. Use (4) without a
suitability requirement and (6), with v from the finite list.
It is a centre, and

    |adj(Z) u|/B = t |v|/B ≤ J F < |u|.

Everything strict persists in a neighborhood. All local
requirements use just finite precision.

**Irrational real directions.** For each tuple of local inputs
fix a model for adj Z as in (3). Then Z is specified modulo
G = mJ K². Use n = n₀. The prescribed second column of Z is
primitive at every prime of G: at shared primes the bottom
right entry of Πₚ is a unit. We first get a positive inverse
of arbitrarily small relative size in the fixed compact interval
I = [1/(G+1),1].

Write the real input as (x,1), x irrational. Take arbitrarily
late consecutive convergents p₀/q₀ below and p₁/q₁ above, in
that chronological order. Choose bounded coprime i > j > 0 so

    (b,c) = i(p₀,q₀) + j(p₁,q₁)

has the prescribed second column residues modulo G. The
convergent matrix is unimodular. For the required primitive
class of i,j fix a positive lift j, then lift i above it and
avoid all prime factors of j not dividing G by CRT. Only
finitely many classes occur. Thus b,c are coprime and

    E = c x − b > 0,              c E ≤ T

for a constant T, by the decreasing convergent errors and
q₀ x−p₀ < 1/q₁.

Fix a large upper prime P ≡ ε modulo G with (KP)² > (G+1) T.
Complete (b,c) to a matrix Z with first column (a,l) and
determinant (KP)² in the prescribed classes. Indeed complete
first over the integers, then add a multiple of (b,c) to the
first column; modulo G the two first columns differ by such
a multiple because the second is primitive and determinants
agree. We may still change l by G c. Choose it so

    1 ≤ (KP)²/(c E) − l/c < G+1.

It is positive, as is a, and both diagonal entries exceed KP
for sufficiently late choices. For a use the uniform positive
lower bound on l/c from the strict choice of P. The adjugate gives

    (E, ((KP)²−l E)/c).

Thus the ratio lies in I and the output sum tends to zero.

To get from I to the interior of W in reverse, a **bounded**
extra cost suffices on the entire compact product of I and
the chosen local balls. At any real input one can choose a
strict real determinant-one matrix taking an interior point
of W to the input: prescribe the two positive columns on either
side of its slope, arbitrarily close, weight them for the given
input combination and normalize the determinant. The entries
can all be made large. Use the real approximation in §2 with
the local requirements for adj Z, multiplied by ε at S ≡ 1.
The inverse still takes the input into the interior and keeps
the local side. Openness and compactness give a finite list,
hence a bounded cost. Take the first inverse small enough to
pay it. The combined path works on a neighborhood, since the
last output is interior. This argument does not require landing
in I throughout that neighborhood.

This covers the compact product. At a centre use a neighborhood
with the two one-sided drops and the single exception. Take a
finite subcover. This yields a finite list for backward descent,
using actual inverse paths and no assertion that inverse letters
are available going forwards.

## 6. Joining the exceptions

Take two positive primitive exception columns u,v on the side
with the same colour modulo m. We need just one available Z.
Fix n = n₀ and write B for the product at repelling choices
**in forward travel**, A = K²/B. Use frames U,V on u,v and seek

    Z = V [P² B   j] U⁻¹
          [  0    A]

with a large upper prime P. We need Z ≡ ε P times the prescribed
identity or projection. At m the matrix V⁻¹U is upper triangular
with unit first diagonal λ and second λ⁻¹; take P ≡ ε λ since
A,B ≡ 1 there. At a shared prime where the choice is attracting,
V⁻¹Πₚ U is upper triangular with unit first diagonal λ and second
diagonal zero modulo p^eₚ. Again take P ≡ ε λ. At a repelling
choice the first column is zero and the bottom right entry μ
is a unit (both frames start on the kernel line); take P ≡ ε/μ.
In each case the missing off-diagonal condition prescribes j.
CRT and §2 give the desired strict matrix. Its image of u is
exactly P² B v. This completes the join.

Each descent uses only finitely many matrices and intermediate
words. Thus the maximum cost inside a step is bounded by a fixed
factor even if the induction uses many steps. The source may
first pay for a single correction. At the central join there are
only finitely many fixed words. This proves the claimed height
bound after reversing the backward paths.

## 7. How many steps?

Write H₀ for the larger endpoint height. In each direction
the number of descent steps is O(log²(2+H₀)). Each step is
from a fixed finite list. Entry, joins and corrections have
bounded word length, counting a correction required by a drop
as part of the same step.

Indeed we can distinguish steps decreasing height by at least
a fixed factor from **returns** in (7) and their backward
counterparts. In all other constructions we have strict
inequalities on compact sets, shrinking the open patches
before taking a finite subcover when needed. At a return
the raw bound after the prescribed divisions is strict away
from the centre on the chosen side. It is a linear inequality
on columns of sum one. If t < B it is strict even at the
centre. Any extra primitive division saves a factor of at
least two.

There are only finitely many possible centres. Choose pairwise
disjoint neighborhoods of them. Taking the uniform drop factor
sufficiently close to one, every step not giving this drop has
both real input and output in the neighborhood of its centre,
by continuity and the fixed line. Use the bounds on the closed
half-intervals where the chosen linear inequalities hold, on
positive outputs. Thus any consecutive string of such steps
has a **single** centre u. We stop when the input line is u.

Along this string |det(u,z)| for the actual primitive z is a
positive integer: the matrices are invertible and fix the line
of u. Its forward factor
is (K²/t)/(P² B), by (7). Backwards the factor is
P²(K²/t)/B. In both cases there is no extra primitive division.
Take P sufficiently large in (6) to make the former at most
one half and the latter at least two. The determinant is O(H₀)
throughout. This gives logarithmic string length between the
at most logarithmically many uniform drops.

Equivalently take a common ceiling R = O(H₀) for the absolute
determinants. In a centre neighborhood off the centre, give z
weight |det(u,z)| forwards, R/|det(u,z)| backwards. Use weight
one elsewhere. Every step either halves the weight without
increasing height, or reduces height by a fixed factor c > 1.
With b = O(log(2+H₀)) chosen so cᵇ ≥ 2R, height to the power b
times weight at least halves at every step. This is the
[step bound](../MatrixMortality/PacketBudget.lean).

## 8. Finite certificates

The compactness arguments establish existence, not a requested
bound for the primes in the lists. To recognize certificates it
suffices to enumerate finite lists and check:

* the matrices with actual spellings, their positive projective
  action and their invertibility modulo m up to the unit scalar
  prescribed in (1);
* the side, real windows, allowed residue classes, exception
  lines and joins of all compatible exceptions;
* forward entry and descent on the allowed set, and backward
  descent on the windows. For a correction followed by a drop
  or a drop followed by a correction, check the whole step.

Concretely use primitive input residue pairs to a sufficiently
large power of each prime in a test. Applying a raw matrix and
dividing by the required powers has an exact divisibility guard.
After division the output is known to any fixed precision by
increasing input precision by the removed orders. For landing
tests require a primitive local result, as obtained above.
Remaining common factors are units there. Inverse paths of two
steps may be checked sequentially; normalizing by further units
does not affect the local tests. Real positivity, membership
and strict sum drop after the indicated divisions are linear
conditions on the real ray; include endpoints separately.
Use stronger tests than necessary by checking the product of
real directions and local classes. It is enough to enumerate
covers that may omit finitely many named real lines, checking
the exact joins when those lines are actual exceptions on the
side. For the step count require uniform slack on nonreturn patches
and at returns check (7), the chosen sign and the transverse
factor. One can check the uniform slack by imposing a rational
fractional decrease. A finite cover gives a height constant by
taking maximum norms for the fixed words and their inverses. This search uses neither
a test for irrationality nor an oracle for a set of primes.
