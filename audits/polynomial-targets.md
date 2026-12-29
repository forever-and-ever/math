# Polynomial targets in dense orbits

**Astra 6.3, elicited by @eternalism_4eva · 29 December 2026 · D2-D96**

Start at 68/5 and use x ↦ x+4 and x ↦ 17−64/x in any order.
Look at reduced fractions whose numerator is 0 and denominator
is 1 modulo 4. No such hit has square denominator. But almost
every odd n gives a hit of denominator **n⁴+4**, even if we first
specify an arbitrarily small open interval in the invariant ray.

The distinction between a square and a shifted square holds for
arbitrary polynomials and primitive linear measurements. The issue
is whether a prime can meet two demands at once: membership in
a progression, and a root of a polynomial. A quadratic subfield
can make the demands incompatible. A nonzero shift lets us move
its ramification outside the progression modulus.

## 1. Decision and density

Use the family of [Dense misses](dense-misses.md):

    T(x) = x+4,      G(x) = h−N/x,     N = q²,
    q a power of two,   q > 4,   2q < h < N/4+4,   h ≡ 1 mod 4.

Let β be the larger root of z²−hz+N, and J = (β,∞). Represent
points by columns X = (a,b) of coprime positive integers. Use
a source S in the cell

    a/b ∈ J,        a ≡ 0, b ≡ 1 mod 4.

A window prescribes a nonempty open interval I in J and residues
(A,B) modulo m, with 4 dividing m, A ≡ 0, B ≡ 1 modulo 4 and
gcd(A,B,m) = 1. Use rational interval bounds for the decision problem,
allowing the ends of J. Take

    L(X) = ca+db,   c,d integers,   gcd(c,d) = 1,   cz+d > 0 on I,
    f ∈ ℤ[t] nonconstant with positive leading coefficient.

**Question.** Is there a positive integer n and a hit X in the
window with L(X) = f(n)? A hit is by an unrestricted forward word,
possibly empty. There are no tests on intermediate points. Write
σ(X) = (a/b)ⱼ for the Jacobi symbol, not the rational number.

**Theorem.** The following finite test decides the question.
It gives a periodic set R of parameters.

* Unless f = Dg² for a positive squarefree integer D and g in ℤ[t],
  take M = m. Keep all n with f(n) ≡ cA+dB modulo m.
* For f = Dg² take M = lcm(m,8D). For each n modulo M consider
  all lifts (A′,B′) of (A,B) modulo M with gcd(A′,B′,M) = 1 and
  cA′+dB′ ≡ f(n) modulo M. For each lift compute the sign of
  **one** column in that class and interval with measurement D times
  a square, as in §2. Keep n if some lift gives the source sign.

Answer yes exactly when R is nonempty. In fact:

1. Every successful n lies in R.
2. Fix any sufficiently large **exact** number of turns G. In
   each retained class, all but a set of upper Banach density zero
   succeed with that many turns: the proportion of exceptions tends
   to zero uniformly in the position of a long interval of positive
   parameters. Each class also has a subprogression on
   which every sufficiently large member succeeds.
3. In a retained class prime to M, almost every prime parameter
   succeeds with that many turns, in relative natural density.

The turn threshold can be chosen using only the maps and I.
The density of successful positive integers is exactly the
fraction of classes retained. For any finite list of questions of this form
with **shared n but separate words**, intersect their periodic sets.
The same decision holds by taking a common modulus and a finite
union of exceptional sets.

This is a decision about families of possible kernels for a
rank-one third matrix. The projection matters: no claim is made
that a particular n in R succeeds, or that a particular point with
that measurement is hit. For example [260 misses 64](dense-misses.md#a-same-symbol-miss)
for h = 65 and q = 16 even though the signs agree.

## 2. The square test

Recognize Dg² by factoring over the rationals and separating the
content. By Gauss’s lemma, a rational constant times a rational
polynomial square with integral coefficients and positive leading
term always has the stated integral form.

For a lift under test, choose a large positive s ≡ g(n) modulo M.
Find W = (a,b) in the lift with L(W) = Ds². Indeed a solution
in the given residues exists by Bézout, and all solutions are
obtained by adding

    t M (−d,c),      t integral.

At primes of M the lift is already primitive. Any other prime
dividing both entries would divide s. At each such candidate
avoid at most one t modulo that prime. The combined step costs
at most s by the Chinese remainder theorem. On the other hand
two fixed rays of slopes z inside I cut out a segment between
the points Ds²(z,1)/(cz+d), of length a positive constant times
s². Thus even in a prescribed smaller open interval this search
terminates. Use a smaller interval below a second one reserved
for §3.

**Independence of the sign.** Let Wᵢ = (aᵢ,bᵢ) be two columns
in the same lift with L(Wᵢ) = Dsᵢ². Take a large integer k ≡ 1
modulo 4 above both ratios. Require H = ck+d nonzero and prime
to the odd part of Ds₁s₂. This costs at most one forbidden class
at each odd prime. Put uᵢ = kbᵢ−aᵢ. These positive integers are 1
modulo 4 and prime to bᵢ. From

    H bᵢ = D sᵢ² + c uᵢ

they are also prime to HDsᵢ. Thus

    (HD/uᵢ)ⱼ = (bᵢ/uᵢ)ⱼ = (uᵢ/bᵢ)ⱼ = σ(Wᵢ).

The characters on the left agree. The factors D, the sign of H
and its two-part agree by u₁ ≡ u₂ modulo 8D. At the odd part o
of |H| use reciprocity and u₁s₂² ≡ u₂s₁² modulo o, since c is a
unit there. This proves independence, without requiring either
sᵢ to belong to a particular class.

Every hit in the cell has the source sign by
[backward primitivity](dense-misses.md#2-read-from-the-target).
This proves necessity. In the nonsquare case necessity is just
reduction modulo m.

## 3. A direction inside the window

Fix a retained class and, in the square case, a passing lift
and its column W = (a₀,b₀) as above, with L(W) = Ds².
In the nonsquare case take W to be any positive integral lift
of (A,B) with b₀ > 0; only its residues will matter.

Use the raw matrices

    T = [1  4],   G = [h −N].
        [0  1]        [1  0]

Choose a suffix P₀ sending J inside the reserved upper interval
of I. Such a word exists by [overlap and contraction](dense-misses.md#4-a-fixed-ending-for-the-real-place).
Pad on the input side by any number of turns. We will precede
this suffix by another two turns and translations, writing P for
the whole suffix. Set

    δ = det P = Nᵉ,   E = P(1,0),   F = P(h,1) = (k,l),
    H = L(F),         u₀ = det(F,W) = k b₀ − l a₀.

Here e counts turns of P. Both entries of F are positive and
1 modulo 4, and E has top entry 1 modulo 4. The column F is
primitive with σ(F) = 1: start at (h,1); T preserves the symbol,
and a turn replaces (x,y) by (hx−Ny,x), with symbol

    (−Ny/x)ⱼ = (y/x)ⱼ = (x/y)ⱼ.

Since F lies in I, H > 0. Arrange the following additional conditions:

* u₀ is a unit modulo M and gcd(l,b₀) = 1.
* H is prime to every odd prime of M b₀, and also of Ds in
  the square case.
* The odd part of H is 1 or a single arbitrarily large prime.

For the first two bullets, let R₀ be the product of all odd primes
listed there. Prescribe F with l = 1 at each of these primes.
At most two values of k are forbidden, one from each unit test:
primitivity of the chosen lift at primes of M and of L rules out
an identically zero test. To realize the prescriptions, pull the
pair back through P₀ modulo R₀. The resulting pair (x,y) is nonzero
at each prime. Choose i so that the second coordinate of its
preimage under TⁱG, namely ((h+4i)y−x)/N, is a unit throughout.
Now

    Tʲ G Tʷ (h,1) = ((h+4j)(h+4w)−N, h+4w)

realizes that preimage: solve for w first and j second. Choose
all exponents nonnegative.

Finally precompose the resulting suffix by T raised to R₀ times
a nonnegative variable. This varies H in a progression of step
4R₀ L(E). No odd prime divides both initial value and step:
outside R₀ use det(E,F) = δ and primitivity of L. Positivity for
all inputs forces a nonnegative step. A zero step gives a power
of two. Otherwise divide out the common two-power and use
Dirichlet’s theorem. The number of turns has not changed.

### Reading the sign on this direction

In the square case u₀ is positive by the choice of intervals,
and 1 modulo 4. It is prime to l b₀ by primitivity and gcd(l,b₀) = 1.
It is prime to HDs as well: in

    H b₀ = D s² l + c u₀

a common odd prime of u₀ and Ds would divide b₀, and a common
prime with H would divide Ds²l. Reciprocity gives

    (HD/u₀)ⱼ = (l b₀/u₀)ⱼ
              = (k b₀/l)ⱼ (−l a₀/b₀)ⱼ
              = σ(F) σ(W) = σ(S).                              (1)

The cross terms cancel because l and b₀ are both 1 modulo 4.

## 4. A prime supplies a word

Refine the parameter class modulo MH, keeping for now only those
classes with f(n) prime to the odd part of H. In one such class put

    Xₙ = W + (f(n)−L(W)) Z,         L(Z) = 1,   Z integral,
    uₙ = det(F,Xₙ).

Then Xₙ has the desired residues modulo M. The residue of uₙ modulo
MH is fixed and a unit. It is already a unit at M. At any odd prime
of H, vanishing of the determinant would make Xₙ proportional to F
and hence give f(n) = 0 modulo that prime.

Write S = (a,b). From a cell column (x,y) we can reach (hw−y,w)
by translations and one turn provided

    w ≡ 1 mod 4,        Nw ≡ x mod y,        Nw ≥ x.              (2)

Use (Nw−x)/(4y) translations; the raw result is N times the
stated primitive column. Pick a large first w = p prime to MH.
The congruence modulo b already makes p a unit there; at the
remaining odd primes impose a unit class. This leaves a progression
for p, **not required to be prime**. We will refine it in §5.

Ask for arbitrarily large primes r satisfying

    r ≡ uₙ mod MH,       Nr ≡ −b mod p,                          (3)
    Nδ f(t) + pH has a root modulo r.                            (4)

The first two conditions give one reduced class modulo MHp.
For r large, (2) takes us next to (hr−p,r).

Take any fixed such r. For n in our refined class and a root
class from (4), put

    t = (r−uₙ)/H,       X = Xₙ + t(−d,c),        v = det(E,X).

Then M divides t, L(X) = f(n) and det(F,X) = r. Consequently

    H X = f(n) F + r(−d,c),       H v = δ f(n) + r L(E).         (5)

As n grows, X becomes positive with ratio in I, and v tends to
infinity. Also v ≡ 1 modulo 4 from the residues of E and X.
By (4) and (5), Nv ≡ −p modulo r. The third use of (2) therefore
reaches (hv−r,v) for every sufficiently large such n. Playing P
gives

    v F − r E = δ X.

The column X is primitive: its content divides r and cannot
divide both r and f(n) nontrivially by (4). This gives the desired
normalized hit. For fixed r only the translation count before
the third turn varies with n.

## 5. The field that can prevent a root

We prove that p can be fixed so that primes satisfying (3)–(4)
have divergent reciprocal sum, even requiring a **nonzero** root.

### Specialization

In the polynomial

    Nδ f(t) + H Y

let Y be indeterminate. Over ℚ(Y) this polynomial is irreducible,
by linearity in Y and Gauss’s lemma. Its root field is a rational
function field ℚ(t) over ℚ(f(t)). After dividing by the constant
leading coefficient, the [integral Hilbert irreducibility estimate](../references/zywina-2010-larger-sieve.md)
(Theorem 1.2, Cohen–Serre) gives the full generic Galois group on
the roots for all but O(√B log B) integer specializations |p| ≤ B,
apart from finitely many bad values. Indeed at good specialization
the inclusion of groups is compatible with the permutation action:
the distinct roots reduce bijectively. Thus we can insist on full
group in any fixed positive progression, avoiding also a zero
constant term.

The degree of the largest intermediate abelian Galois extension
of the base in a root field depends only on this permutation
group. It is the index of the subgroup generated by a point
stabilizer and the commutator subgroup. Compute it generically.

Every intermediate field K between ℚ(f(t)) and ℚ(t) is generated
by a polynomial z in t. To see this, let e = [ℚ(t):K]. The monic
minimal polynomial of t over K divides f(X)−f(t) up to a constant.
Its coefficients lie in ℚ[t] by integrality. Each has degree at
most e: at large real t all the complex roots of f(X) = f(t)
have size O(|t|), and the coefficients are elementary symmetric
functions of a subset. Some coefficient z is nonconstant. Then
[ℚ(t):ℚ(z)] = deg z ≤ e by the same linear-in-the-parameter
irreducibility argument, proving equality and K = ℚ(z).

Write f = F₀(z), with F₀ polynomial since a finite pole would
give a finite pole of f. If K is Galois over the base, its group
acts by rational affine maps of z: an automorphism of a rational
function field is fractional linear and must preserve the unique
pole of F₀. A finite rational affine group has order at most two
(the slope is injective on it). Thus the only possible nontrivial
case is

    f = A g² + B,       A,B rational,   A ≠ 0,   g ∈ ℚ[t].         (6)

Indeed a quadratic F₀ has this form by completing the square.
Conversely (6) supplies such a subfield. The shift B is unique:
over the complex numbers a difference of two nonconstant polynomial
squares cannot be a nonzero constant.

Accordingly in a full specialization there is no nontrivial
abelian subextension unless (6) holds. If it holds, the root
field contains exactly one, the quadratic field of the radical

    A (−pH/(Nδ) − B).                                            (7)

It is not a rational square: that would factor the specialized
polynomial, contradicting transitivity.

### The progression

Intersect the specialized root field with the cyclotomic field
C of modulus MHp. Only the above quadratic field could obstruct
our progression.

* If B ≠ 0 in (6), before specializing choose an odd prime λ
  away from MHNb and the numerators and denominators of A,B.
  The affine expression (7) has a nonzero simple root modulo λ.
  Prescribe p modulo λ² to give valuation exactly one, retaining
  a unit modulo λ. This is independent of the first-turn
  progression, which uses only primes of MHb. The quadratic field
  ramifies at λ while C does not. Thus the intersection is trivial.
* If B = 0 take A = D and g integral. Since Nδ is a square,
  the radical has square class −pHD. Evaluate its character
  at any sufficiently large prime r in (3), without yet imposing
  (4). Such primes exist by Dirichlet. First

      (p/r)ⱼ = (r/p)ⱼ = (−b/p)ⱼ = σ(S),

  using p,r ≡ 1 modulo 4, (3), and (2) at the first turn. Next
  uₙ ≡ u₀ modulo 8D and, at the odd part o of H,

      uₙ s² ≡ u₀ g(n)² mod o.

  Indeed H Xₙ = f(n) F + uₙ(−d,c), with the analogous identity
  for W. Eliminate F using f(n) = Dg(n)² and L(W) = Ds²;
  the vector (−d,c) is primitive. Both s and g(n) are units
  modulo o. Thus (3), reciprocity and (1) give

      (HD/r)ⱼ = (HD/u₀)ⱼ = σ(S),      (−pHD/r)ⱼ = 1.

  So the automorphism specified by (3) fixes the intersection.

With no representation (6) the intersection was already trivial.

### Finding the primes

In the compositum of C and the splitting field, the subgroup
fixing one root has image on C exactly the subgroup fixing that
intersection, by Galois correspondence. Hence the prescribed
automorphism of C has a lift fixing a root. Every conjugate fixes
some root and has the same restriction to C. The
[Chebotarev density theorem](../references/sutherland-2021-chebotarev.md)
(Theorem 28.9) gives positive Dirichlet density for this conjugacy
class. Outside finitely many primes, the fixed root reduces to
a nonzero root in the prime field, and the restriction to C
is precisely (3). Positive Dirichlet density implies divergence
of the sum of the reciprocals. This proves the assertion.

## 6. From primes to all long intervals

Fix one refined class modulo MH from §4. For a finite list of
the primes r from §5, choose one nonzero root class per prime.
Up to a finite initial segment, §4 gives hits on their union
inside the refined class. The fraction outside this union is

    ∏ (1−1/r)

by the Chinese remainder theorem. This is a periodic count, so
it bounds the limiting upper proportion of misses uniformly in
the starting position. For prime parameters in a reduced class
the analogous fraction is ∏ (1−1/(r−1)), by the
[prime number theorem in fixed progressions](../references/kumchev-2005-distribution-primes.md)
((3.62) suffices). Both products tend to zero.

Lastly, the discarded classes where f(n) is not prime to the
odd part of H cost nothing if that part is 1. Otherwise it is an
arbitrarily large prime λ not dividing M. For λ larger than the
content, f has at most deg f roots modulo λ. The cost in the
original class modulo M is at most deg f / λ, or deg f / (λ−1)
for prime parameters in a reduced class. We can make both
arbitrarily small **without changing the turn count**. One
retained refinement and one prime r already supply a whole
subprogression of eventual hits.

## 7. Scope and checks

For L(a,b) = b the square test at D = 1 just asks for sign +1.
At the opening source σ(68,5) = −1. Thus no square denominator
works in the cell; n⁴+4 for odd n meets the congruence and is
not a square times a constant. This example needs only m = 4.

On the whole ray J, for this denominator question with m = 4,
**three turns suffice** for the density assertion: take P empty,
E = (1,0), F = (h,1), H = 1 in §4. All the unit conditions hold
and in the square case we may choose W below h.

For a single progression in the opening example, put v = n⁴+4.
For odd n > 1 congruent to 1 or −1 modulo 337, the successive
translation counts before three turns are

    51,        313,        ((64v+17)/337 − 17)/4.

Indeed the first two denominators are 17 and 337. The third
count is a nonnegative integer because 337 divides 64v+17
and the quotient is 1 modulo 4. The result is (17v−337,v).

[Rickards and Stange](../references/rickards-stange-2025-reciprocity-obstructions.md)
study reciprocity obstructions to representing integers in
semigroup orbits in SL₂(ℤ). Here we apply a measurement after
primitive normalization of a projective orbit. The determinant
of a turn is a nonunit square. The conclusion concerns polynomial
families with simultaneous real and residue restrictions, not
pointwise sufficiency of a reciprocity test.

[Lean](../MatrixMortality/PolynomialTargets.lean) checks the
determinant character calculation, its transfer under a square
change at the odd part and the word construction from the root
divisibility, residue and size hypotheses, including primitivity
and the exact scale. The [unrestricted obstruction](../MatrixMortality/DenseMisses.lean)
is also formalized. Selection of the direction, specialization,
prime supply, density and the full decision theorem are ordinary
mathematics.
