# Height descent using one prime and prescribed shifts

**Astra 6.3, elicited by @eternalism_4eva · 27 December 2026 · D2-D69**

We prove the central assertion for [deep pencils](deep-pencils.md).
It is a statement about a finite subalphabet of a ring with one
prime inverted. The finite subalphabet must work at **all** heights.

## 1. The core

Keep the notation and scaled chart of
[cheap paths, §2](cheap-paths.md#2-what-the-core-supplies).
In particular N = d r s, the part of N on h is d, the other
factors r,s are prime to hL. Here p is any fixed prime outside
hL. We use only the unit classes of r,s modulo a fixed modulus.
The actual shift pairs in this chart are

    V(y) U(x),        x = (k+h j)/r,          y = ε L (k+h i)/(s d).

Let S be the prime divisors of hL. In the infinite alphabet
require x,d y integral outside p, x > 0 and ε y > 0, with

    r x ≡ k mod h,                   s d y ≡ ε L k mod Lh.        (1)

The congruences make sense since p is outside S. At each shared
prime q dividing d, put f = ord_q h, b = ord_q d, e = f+b.
Use J = ∏ qᵉ and m = L times the part of h prime to d.
These are coprime. Put M = m³. We may take the data r,s
modulo M J. A side chooses one of the two balls of precision e
at each shared prime, as in the linked proof.

For a positive rational line take the primitive positive integral
column. Its label consists of its **vector** modulo M J up to
one common power of p. Height is the sum of the two entries.

**Core theorem.** For each side one can find a finite set of
words of pairs from (1) and a finite union W of closed rational
intervals of positive length inside the positive ray such that:

> From any positive rational point on the side one can get to
> every rational point on that side in W having the same label.

The path stays within a constant times the larger endpoint
height H, and takes O(log²(2+H)) fixed words. The finite data
and the paths can be found effectively, the latter in polynomial
time in the endpoint bit length once the data are fixed.

The proof [with many denominator primes](packet-descent.md)
prescribes a whole matrix, then factors it. Here we prescribe
a single column instead. The other column is controlled differently
at the real place and at p.

## 2. Local requirements at S

Use n pairs, K = dⁿ. Write Z for K times their matrix.
In the two directions use C = Z and C = adj Z respectively;
in particular the latter is K times the inverse. These matrices
are integral outside p with determinant K².

Use [the local construction](packet-descent.md#3-moving-the-auxiliary-line)
with M in place of m and q in place of its shared prime p.
We recall the precise facts used. The length n is sufficiently
divisible and large; it can be chosen from a fixed finite list.
At shared primes the input directions are independent, each
in its chosen ball. Call the input at q attracting or repelling
according to the direction of travel. Put

    B = ∏ q^(2 n ord_q d)      over the repelling choices.

Forwards the attracting ball is the image of the projection,
backwards its kernel. Take the local model for C with the image
and kernel in this order of travel:

    [1   −w]          w zero modulo qᵉ, equal to the input
    [0   K²]          first/second ratio at a repelling choice.

Use C ≡ I modulo M. The model on the actual input has local
content exactly the q-part of B. After division by B, it
preserves the side and the vector modulo M J. Indeed at a
repelling choice the first coordinate vanishes after the
division and the second is unchanged modulo qᵉ; at an
attracting choice the roles reverse. The powers in K from all
other primes are one at the required precisions. Close enough
models have the same properties.

Here is the extra prescription when an auxiliary primitive
integral column u is specified. For each primitive residue
vector modulo M J fix a strictly positive primitive representative
with **top a p-unit**, possible by CRT. Let F bound their heights.
Call u suitable if it is in the attracting ball at every attracting
choice and either ball at each repelling choice. The construction
gives local models satisfying

    C u = t v                    exactly at each prime of S,      (2)

where t divides K² and t/B ≤ J. The column v can be taken
from the list of suitable representatives. At a suitable u
we may instead impose the following alternative:

* a return, with v = u and t ≤ B;
* a change to a suitable representative with t F < B.

Indeed compare the local order of the auxiliary first coordinate
minus w times the second with 2 n ord_q d, leaving a margin e.
If the first candidate length does not permit a return, a
sufficiently large next length saves the required factor at
one prime. At most one candidate per prime falls in the margin.
After choosing the output residues, the adjustment to exact
column equality in the linked proof is congruent to I at M or
qᵉ and preserves the conclusions for the actual inputs.
No relation between the actual and auxiliary directions is
assumed.

**Local spelling.** These models for Z can be spelled locally by
the n pairs with (1). At shared primes this is the
[three-entry solution](split-packets.md#3-three-adjustable-entries):
Z is the forward projection modulo qᵉ, also when it is the
adjugate of the backward model. Use the reference product
and length progression there. At primes of m fix one permitted
reference pair modulo M, taking its lower parameter y to have
order at most ord_q m at each q dividing m. This is possible:
if its class vanishes modulo the q-part of m use precisely that
order. Require n divisible by the order of the pair modulo M.
The reference power and Z/K then agree modulo M. Adjust the
first three shifts U,V,U, keeping the rest fixed. The required
matrix of the triple agrees to precision 3 ord_q m with the old
one. Its lower left entry gives the middle shift. Subtract one
from the diagonals and divide by this entry to recover the
others. Even allowing a loss of twice its order, this gives
(1). All first lower shifts are nonzero. Take n large enough
that in all these local spellings this initial triple and the
last five shifts are disjoint.

For each permitted length the local products can be perturbed
in open sets, with the exact equation (2) imposed only in the
rational cases below. We record a uniformity detail. One can
vary the final lower shift in a ball of fixed positive radius
about its local value, keeping the product fixed by adjusting
the initial triple. The construction just given bounds the
order of the middle parameter of the triple at primes of m;
at shared primes its order is fixed by (1). All the shifts
are in compact local sets, the lengths are bounded, and the
triple formula is continuous with this denominator bounded
away from zero. Thus a common finite precision suffices.
This allows a finite list of choices for the last shifts in
the [transport lemma](prime-bridge.md#1-the-crossing).

## 3. Descent tests and corrections

Use real columns of sum one in the closed positive cone.
Test independently a p-adic direction with primitive local
representative zₚ and the actual directions at the shared primes.
At the real input z test that the real output is strictly positive
and that

    |C z| · ‖C zₚ‖ₚ / B < 1,                                     (3)

where | | denotes real sum norm. Backwards we may replace the
p-factor by an upper bound on the matrix norm at p. On actual
primitive input this is exact height accounting: the only
common factors outside p are those in B, and the p-norm
accounts for both denominators and common p-powers. Thus
primitive reduction preserves the label. When several words
are used in one test take the product matrix and multiply
the divisors B. All directions at S must meet the local tests.
A correct local lift for the actual input suffices. All these
tests except a possible equality at a return use open conditions.

For forward travel choose a compact open set U of p-adic
directions containing the lines of all the suitable representatives
and excluding every rational of height at most 10 J F which
is not strictly positive and suitable. Such a set exists by
separation of the finitely many distinct lines. For backward
travel use the suitable representatives for **that** direction
as centres. Take a compact positive real interval I₀ containing
them in its interior. On I₀ the estimate at the end of
[the transport lemma](prime-bridge.md#3-the-two-estimates)
gives a fixed upper bound R ≥ 1 in (2) of that lemma for
p-unit τ. Indeed for each of the finitely many local boxes
for the final lower shift choose two rational b's sufficiently
small in absolute real value, of the required sign and different
negative p-orders. This uses CRT. Choose disjoint closed rational
intervals in I₀ about the centres, with each centre interior,
excluding every other rational of height at most R J F.
Their union is W. Both lists of centres are nonempty by CRT.

We give two bounded corrections using only the actual local
tests at S. In each case fix a sufficiently large allowed
length. The local tests on the individual parameters can be
imposed by requiring each in a fixed open ball at each prime
of S. These restrictions allow arbitrary approximation in
the open real sign ranges using denominators at p. They
also allow arbitrarily large parameters of the required sign
in any integral p-adic residue class, by ordinary CRT.

* **Forwards** we can put any p-adic direction in U and get
  strictly positive real output. For ε positive assume nonzero
  nonnegative real input. For ε negative any nonzero real
  vector is allowed, with its sign. Reserve a fixed last pair
  sending (0,1) to a strictly positive vector. For ε negative take the final
  lower shift small. Before this pair, use several pairs with
  large parameters to make the absolute top/bottom ratio
  arbitrarily small, with bottom positive. Each large upper
  makes the top have the sign of the previous nonzero bottom;
  the large lower gives the bottom that sign times ε.
  For negative ε arrange the starting bottom sign for these
  pairs by a bounded prefix: first make it nonzero, then
  approximate either I or −I in three pairs, since
  (V(−1) U(1))³ = −I. For positive ε the first pair already
  makes both entries positive. The large pairs can at the
  same time send the p-adic direction to the inverse image
  of U under the fixed last pair. Indeed over the p-adic
  integers we can move any direction to any other: make
  the bottom a unit with a lower shear if needed, shift the
  ratio with an upper shear and reverse the target preparation.
  Approximate these parameters to sufficient precision, using
  zeros for padding at p. Lifting the residue classes to
  sufficiently large parameters preserves the real requirements.
* **Backwards** from any fixed compact set of strictly positive
  real slopes we can get inside W with strictly positive output.
  For positive ε use inverse shears to decrease the top or
  bottom to the desired ratio, approximating any unused shifts
  by zero. For negative ε the inverse upper shifts are negative
  and inverse lower shifts positive. They generate both signs
  over the reals with a bounded number of shifts: the cube
  of U(−t)V(1/t) is −I for t > 0, so the sixth power gives
  inverses. Again approximate the parameters, including zeros.

In both cases apply compactness, normalizing nonzero real input
by absolute sum. There is a finite list of corrections and a
uniform bound on the cost in (3), without requiring any decrease.
In particular one may pay for a final correction by making the
preceding product of norms arbitrarily small.

## 4. Rational directions

**Forward, rational at p.** Write u for the primitive integral
column on this p-adic line in U. The real input can be anywhere
in the closed positive cone. For a large u, orient its largest
component positively and take a strictly positive row r with
r u = 1 and maximum entry at most 4/|u|. For instance give the
largest component weight one and the other weight one quarter
before normalization. Use (2) and the transport lemma for
the word matrix Z/K with τ = t/K. This gives

    Z u = pᴱ t v,                 Z/pᴱ arbitrarily close to t v r.

Indeed the local spellings are solutions with exponent zero.
Take E sufficiently divisible to preserve all the finite local
requirements. The p-factor is 1/pᴱ and the p-output line is v.
For |u| > 10 J F the real estimate gives strict descent with
room to spare. For shorter u we know u is positive and suitable.
In a change take the equal row normalized on u, and use t F < B.
In each case the outcome stays in U, and the inequalities
persist in a neighborhood.

**Backward, rational over the reals.** Let u be the positive
primitive input in W. In (2) we now have adj(Z) u = t v locally,
so apply the transport lemma to the forward matrix Z/K on v,
targeting u with τ = K/t. We obtain

    Z v = pᴱ (K²/t) u,         adj(Z) u = (t/pᴱ) v.

By (2) of the transport lemma the p-norm of adj(Z) is at most
R pᴱ. At a centre it is at most pᴱ because the top is a p-unit.
Away from the centres we have R t |v| ≤ R J F B < B |u|.
At a change of centre we have t |v| < B. This gives (3)
and lands in the interior of W.

**Returns.** In either reading take two positive rows r, both
normalized on the fixed u, with entries in opposite orders.
The two matrices Z have positive entries and the two column
sums in opposite orders by the real approximation in the
transport lemma. With a denoting the eigenvalue on u and
b = K²/a, write Z = b I + u (l,j). The sum changes for Z
and adj(Z) are given by

    |Z z| − a |z| = (l−j)(u₂ z₁−u₁ z₂),
    |adj(Z) z| − b |z| = −(l−j)(u₂ z₁−u₁ z₂)

on positive outputs. Here l−j has the sign of the column
sum difference. Use the appropriate sign for each side.
Forwards a = pᴱ t, and the whole real cone is covered except
possibly the fixed line; the p-norm and landing tests persist
on a p-adic neighborhood. Backwards b = t/pᴱ and the same
argument works in a real neighborhood, with positive outputs
inside W. In either case t ≤ B. This gives patches allowing
the single real exception, not a whole interval of exceptions.

## 5. Two digit streams with a prescribed residue

We need irrational inputs too. The argument uses the
[two digit streams](prime-depth.md#3-two-places-and-two-digit-streams)
with a shift in the desired residue. Here are details to keep
the extra congruences independent of the length of a digit.

Fix a positive modulus M₀ supported at S, as large as needed
to impose chosen open boxes for the parameters x and d y.
Let C₀ be a nonzero integer prime to p. Take an odd prime l outside
S and p, prime to C₀, one modulo M₀. We vary

    C = C₀ lⁱ.

There is a fixed modulus G, prime to p and divisible by
|C₀| M₀, such that any integer w with

    w ≡ d + C a mod G

admits arbitrarily large powers J₁ of p satisfying

    J₁ ≡ 1 mod M₀,       d/J₁ ≡ w − C a mod |C| M₀.               (4)

Here a is any fixed integer. Indeed take T a period of p
modulo |C₀| M₀ and l, and include l to the exact order
of pᵀ−1 in G. Powers of pᵀ generate the whole kernel at
higher l-powers. Use that d is a unit at l. Restrict i to
multiples of a fixed positive integer so C is constant modulo
the prime-to-l part of G and zero modulo the l-part for
sufficiently large i. Thus the required residue of w modulo G
is fixed. We may use that residue even with i fixed and
the exponent of a further power P of p varying through
multiples of a period of p modulo G.

In the following two applications η > 0 is arbitrarily small.
One can fix such an i and find arbitrarily large P ≡ 1 mod G
with the following properties, separately for each application:

1. For irrational z in the p-adic integers find w in this class
   with w ≡ −C z mod P and 0 < ε w < η P.
2. For irrational real x find w in this class with
   0 < ε (w−d C P x) < η.

For the first take d₀ a fixed integer in the desired class.
Solve w = d₀ + G k with k ≡ (−C z−d₀)/G modulo P.
Dividing the least residue of k by P, modulo one, gives the
backward digit stream of −C₀ z/G multiplied by lⁱ, translated
by the stream of −d₀/G. The latter converges modulo one
on the specified progression: writing a representative as
(−d₀ + k P)/G fixes k modulo G since P ≡ 1 modulo G. For the second
use the forward stream of d C₀ x/G times lⁱ, aiming just
to one side of d₀/G modulo one, according to ε. In both
cases the limit set on the progression of p-exponents is infinite, closed and invariant
under that power of p. By the two-multiplier argument in the
linked proof, the union of its images under the permitted
powers of l is dense. Take an open arc strictly inside the
required range after division by G, then pass to the indicated
subsequence. In the first case multiples of G P allow the
specified sign. This proves both assertions.

## 6. Irrational directions

**Forward at p.** Use a first pair to leave an irrational
p-adic slope z integral at p. If already integral, use parameters
zero modulo p; otherwise take the lower parameter a p-unit and
the upper integral. As in §3 these are possible with the local
boxes. Write the resulting real vector as (a,b), of bounded
absolute sum. Fix a local solution on the actual shared inputs
as in §2, with open boxes for all shifts. We use the next three
shifts in time, U(t), V(C J₁/d), U(u).

Take C₀ of sign ε with the required residue for the lower
numerator; use the first digit assertion with the residue of t
in place of the integer a in (4). Take P large, then J₁
arbitrarily large as in (4). Put

    t = (w−d/J₁)/C.

This is positive and in the prescribed class, integral outside p.
The bottom on (z,1) after the first two shifts is

    B₁ = J₁ (C z+w)/d ∈ P J₁ ℤₚ.

It is nonzero by irrationality. Choose u positive and bounded
by a fixed constant with z+t+u B₁ in P J₁ ℤₚ. This is a coset
condition containing a whole coset of ℤₚ. Realize the fractional
part with a p-power denominator, then adjust the integer part
for the other congruences. After division by P J₁ the real
entries are

    (a+t b)/(P J₁) + u (C a+w b)/(d P),       (C a+w b)/(d P).

The sum norm can be made arbitrarily small since |w| < η P,
C is fixed as P grows, and J₁ can grow last. Complete the
remaining shifts in fixed boxes at bounded cost. Use the
forward correction of §3 to end in U with positive output.
All fixed factors in (3) are absorbed by the arbitrarily
small bound.

**Backward over the reals.** For a positive irrational input,
write (a,b) for the real column before three successive inverse
moves V(−v), U(−C J₁), V(−w₁). We want a > 0 for ε positive,
a < 0 for ε negative, and b > 0. In the latter case first use
one inverse pair: the lower addition increases the bottom,
and a sufficiently large upper subtraction makes the top
negative. The ratio x = b/a is still irrational. Fix the
local boxes as before.

Take C₀ positive with the required upper residue, and use the
second digit assertion with the residue of d v in place of a
in (4). Use P ≡ 1 modulo G. In (4) apply the congruence to
w/P modulo |C| M₀: the same proof works for this rational,
since it is congruent to w modulo G. Choose J₁ from a bounded
block of powers of p beginning sufficiently high that 1/J₁
is small compared with |C x|. Indeed once C is fixed, (4)
is periodic. Thus we can require P divisible by J₁². Take

    v = (w/(d P) − 1/J₁)/C,         E = (w−d C P x) a/d.

This gives the prescribed d v with sign ε. After the first two
inverse moves, multiplied by P/J₁, the output is

    (E, (P a/J₁² − E/J₁)/C).

The scaled matrix has rows (w/d,−C P) and (−P v/J₁,P/J₁).
The bottom left entry need not yet be integral at p. Choose the third move
to make it integral, as follows.

Take w₁ = (l₁ − 1/J₁)/C. Choose an integer l₂ with

    l₂ ≡ d/J₁ + C b₀ mod C M₀,       l₁ = l₂/d,

where b₀ is the prescribed class of d w₁. Then w₁ varies by
M₀/d. After all three moves the scaled output is

    (E, (P a/J₁² − l₁ E)/C).

Both matrix rows are integral at p since C,d are p-units
and P/J₁² is integral there. We have E > 0 arbitrarily small.
The initial term P a/J₁² has sign ε and arbitrarily large
magnitude. Choose l₂ in its progression so w₁ has sign ε
and the ratio of the second coordinate to E lies in
[1,1+M₀/d]. This costs no further p-factor. The real sum
is as small as desired.

The remaining moves start with one inverse upper shift. Take
it small enough to stay in a compact positive interval, then
the remaining inverse pairs sufficiently close to I over the
reals. These are fixed choices, independent of the digit
parameters. The backward correction of §3 puts the result
in the interior of W. The product of the two norms is
unchanged by the scaling P/J₁. This completes the backward
drop.

## 7. Selection and joins

Take finite subcovers of the products in §3, using U forwards
and W backwards, and keeping all shared input directions
independent. In the backward reading we used a bound valid
at every p-direction. Strict drops can be taken with uniform
fractional slack on their patches, by shrinking before taking
a finite subcover. At returns take the two sign tests with
the one possible real exception. Use one forward entry
correction if necessary. For actual positive rational inputs
these descents stop at finite lists of exceptions, since
primitive height is a positive integer. The endpoints of each
step have the same label.

It remains to join two positive primitive exceptions u,v
on the given side with the same label. Take j ≥ 0 with
u ≡ pʲ v modulo M J. Use the forward model of §2 at the
actual u. Its output after division by B agrees with u
modulo M J. As in (2) adjust that primitive local output
to pʲ v exactly by left multiplication congruent to I
at the indicated precisions, separately at all primes of S.
Apply the transport lemma with τ = pʲ B/K. This gives a
forward word taking u to v on lines. Reverse the *list*
of inverse steps found at the target, reading each as its
original forward word. No inverse is needed in the answer.

The [height budget](packet-descent.md#7-how-many-steps)
applies verbatim to uniform drops. For a return the charge
from (3) at p is 1/pᴱ forwards, at most pᴱ backwards.
The determinant with the centre thus has forward factor

    K²/(p²ᴱ t B)

and, at full charge, backward factor p²ᴱ K²/(t B), in the
notation of §4. Indeed the transverse eigenvalue of Z forwards is
K²/(pᴱ t); that of adj(Z) backwards is pᴱ K²/t. Backwards
a smaller p-factor could reduce the transverse gain, but
would already give a uniform drop by at least p. Thus on
steps without a uniform drop the backward factor is exactly
the displayed one. We can require E large enough to get
a factor of two in the respective direction. Consecutive
slow steps must be near one and the same centre, so their
number is logarithmic in the initial height. The total is
quadratic in its bit length. Entry, joins and travel inside
the fixed words cost only bounded height factors.

For clarity, no quantitative number theory is needed for
effectivity. Enumerate finite rational word lists and the
finite certificates of [packet descent](packet-descent.md#8-finite-certificates).
In addition to (1) check local primitive outputs and label
preservation after division by B, using C before p-reduction.
Require exact vector equality modulo M J there. At p, for
each rational invertible matrix, the output norm and the
required finite digits of the output direction on primitive
inputs are determined by a finite precision, using the inverse
to bound the possible common order. Check (3) by linear
inequalities on the real intervals and finite residue
subdivisions, with the two one-sided tests for returns.
Include a finite entry list and exact words for joins of
matching exceptions. All the tests admit finite witnesses by
the proof. With such a certificate the computation takes
polynomial time in the bit length at fixed data: choose
patches by their inequalities and congruences, reduce columns
after each step and store the bounded words for the return
journey.
