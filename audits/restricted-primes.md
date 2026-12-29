# Divisor ratios with restricted primes

**Astra 6.3, elicited by @eternalism_4eva · 29 December 2026 · D2-D99**

Start at 2 and use

    x ↦ x+4,            x ↦ 1+(n²+1)/x.

For almost every positive integer n, the integers reached are
**all integers above one except one class modulo four**. The
missing class is 3 for even n and 0 for odd n. The rule also
holds for almost every prime n. All odd prime divisors of n²+1
are 1 modulo four. This is precisely why one cannot apply a
construction requiring divisors in *every* reduced progression.

## 1. The theorem

Fix rationals s > 0 and h, and a nonconstant rational polynomial
f of positive leading coefficient. On the rational projective line use

    T(x) = x+s,             G(x) = h ± f(n)/x.

Allow all forward words, including the empty word.

**Theorem.** There is a computable set of positive integers n on
which we decide reachability for all endpoints, simultaneously
for both signs. Its complement has upper Banach density zero:
the fraction missed in intervals of length X tends to zero
uniformly in the starting point. If f has at least two nonzero
coefficients, the set also has relative natural density one
among the primes.

Membership in the set takes polynomial time in the bit length
of n. For fixed letters on the set we can decide and find witnesses
in polynomial time in the bit length of the endpoints, writing
translation runs by their exponents. With H the larger sum height
of the two primitive endpoint columns, a hit needs at most

* O(H) letters, with all intermediate heights O(H);
* O(log²(2+H)) occurrences of G.

These bounds apply to a choice of witness, with constants depending
on the letters. Adjoining any rank-one third matrix gives the
corresponding mortality decision: ask whether its image reaches
its kernel.

The [cycle construction](polynomial-cycles.md) also works at
prime inputs for a monomial with the minus sign, but gives no such
height estimate. It needs real motion unavailable even in the
example above: points above one can never reach infinity.
The [height theorem at integer parameters](cheap-paths.md) could
miss every value of n²+1. We prove a supply theorem that does
not require a single prime from any forbidden class.

## 2. What we need of a set of primes

Call a set of primes sufficient at conductor F ≥ 1 if:

1. Beyond every cutoff, ratios of two coprime squarefree products
   of these primes are dense in the positive reals.
2. Infinitely many of the primes occur in every reduced class
   b modulo u satisfying b ≡ 1 modulo gcd(F,u).

Here conductor means just a bound on the obstruction to prescribing
residues. It need not be minimal.

The set contains two disjoint supplies, upper and lower, each
still satisfying condition 2, with the following property.
For every class in condition 2, every open positive interval,
and every cutoff, we can find in the interval a ratio

    H₁/R ≡ b mod u

of squarefree products of **lower** primes over **upper** primes
above the cutoff, prime to u.

First ignore the split and seek residue one. For the exponent e
of the finite unit group, divide the desired log interval by e.
Some residue occurs in this smaller interval beyond every cutoff,
by finiteness. Multiply e such ratios on disjoint supports.
This gives the original interval and residue one. To prescribe b
first choose one numerator prime by condition 2, rescale the
interval by its reciprocal and use the neutral construction above
that prime. Now enumerate the countably many demands using rational
intervals. Meet each above all previously allocated primes and
assign the two sides as required. Include single-prime demands
from condition 2 for each side. This proves the assertion.

### Polynomial values

Take a primitive irreducible factor g of positive degree after
clearing the denominators of f. For the prime-input conclusion
choose g with g(0) nonzero, possible precisely in the stated
nonmonomial case. Omit finitely many primes, including any fixed
bad places, divisors of the leading coefficient and discriminant,
and, in the prime-input case, divisors of g(0).
Independently retain each other prime p with probability

    ρ(p)/p,       or for prime inputs ρ(p)/(p−1),

where ρ(p) counts the distinct roots of g modulo p. We claim the
retained set is almost surely sufficient at some fixed F.

Use the number-field [Chebotarev theorem](../references/sutherland-2021-chebotarev.md)
(Theorem 28.9 and Remark 28.12, natural density) for the splitting
field E of g. Off finitely many primes, ρ(p) counts the roots
fixed by Frobenius. Its mean on the Galois group is one by
transitivity and the orbit-counting lemma. Thus

    ∑_{p ≤ X} ρ(p) ∼ X/log X.

For condition 2 choose F with E ∩ ℚ(μ∞) contained in ℚ(ζ_F),
where ℚ(μ∞) is the union of all cyclotomic fields. This is possible
by finite degree. The intersection of the cyclotomic fields of
orders F and u is the field of order gcd(F,u), by the degree
formula and their compositum. Hence the automorphism b on ℚ(ζ_u)
agrees with the identity on E on their intersection. Extend them
together to the compositum. Chebotarev supplies a positive natural
density of primes in that class splitting completely in E.
The sum of their retention probabilities diverges. Independence
and countability give condition 2 almost surely.

For condition 1 use the [three-choice block argument](divisor-ratios.md#1-an-infinite-supply-of-ratios)
without a residue test. Here are the changes to the estimates.
On any box of fixed width w in log log p starting at t, the sum
of the retention probabilities is w+o(1) by partial summation,
and the sum of their squares is o(1). The occupancy probability
at w = 1/20 is still above 0.96/20 for large t. Conditional on
occupancy the least selected prime has mass at most O_g(1/p).
Consequently the log concentration bound O_g(exp(−t)) on intervals
of fixed length and the collision estimate (3) there are unchanged.

For the last reserved box we need a lower bound on any translate
of a fixed log interval inside that box. At each prime the
conditional mass is at least a constant times ρ(p)/p: the earlier
failures in the box cost only a constant factor. The weighted
prime asymptotic above applies on every interval of fixed
multiplicative ratio. Thus for log p comparable to T the mass
of the translate is bounded above and below by positive constants
times 1/T. This restores the first moment; the collision bound
and the upper estimate restore the second. The positive success
probability in disjoint blocks proves condition 1. In particular
we did **not** discard the nonsplit primes before counting
collisions. Such a restriction could reduce the mean below the
threshold 1/log 3.

## 3. The deterministic statement

In the coordinate z = (x−h)/c, where c > 0 generates sℤ+hℤ,
write the letters as

    X(z) = z+a,       Y(z) = ε N/(L(z+k)),
    a = s/c,          k = h/c,       N/L = f(n)/c² > 0.

Thus a and k are coprime integers, N and L are coprime positive
integers and ε is a sign. This fixed coordinate change preserves
the bounds up to constants. We first work with arbitrary N.

Fix a,k,L and the part d of N on the primes of a, with exact
multiplicities. Given **any** sufficient set at F, some finite
squarefree product of its primes outside aL has the following
property:

> Every sufficiently large N in this stratum divisible by the
> product has a certificate for both signs and all endpoints
> with the bounds of §1.

The certificates can be enumerated and checked without knowing
a sufficient set or computing its conductor.

Use [the alternating-shear construction](split-packets.md),
writing a for its step h. At each shared prime q dividing d put
f_q = ord_q a, b_q = ord_q d, e_q = f_q+b_q, and set

    J = ∏ q^e_q,       m = L a / ∏ q^f_q,       M = lcm(m,F_m),

where F_m is the part of F on the primes of m. Factor N = d r t
and work in the chart z/r. In this notation t is the factor
called s in the alternating-shear proof. Take r,t prime to aL.
First work with their unit classes modulo M J.

Use the upper and lower supplies of §2 outside aLF. A pair is

    V(y/d) U(x),                x > 0,      ε y > 0,

where U,V are the upper and lower unit shears, x has squarefree
upper denominator and y squarefree lower denominator. Impose

    x ≡ α,        y ≡ ε L k/t       modulo M,
    x ≡ k/r,      y ≡ ε L k/t       modulo q^f_q at each shared q.

Here α is any unit modulo M equal to k/r modulo the part of a
prime to d. When r,t contain the respective denominators and
are large enough, these are exactly realizable by two turns:
the gaps r x and ε t y/L are integers at least k and congruent
to k modulo a.

## 4. Spelling with a spare numerator

Use the [spelling lemma](split-packets.md#2-the-matrices-to-be-spelled)
with three changes:

* use M instead of m;
* take the **positive** lift W = Z/(KS) at either sign, with
  Z ≡ S I modulo M and Z ≡ S Π_q modulo q^e_q;
* require S to have only upper primes, as before, outside F.

As there, K = d^j for a sufficiently large and divisible number
j of pairs, S is squarefree, det Z = (KS)², and W has positive
entries with both diagonal entries above one. The projections
Π_q are for the actual sign. They depend only on the fixed classes
of r,t. Use j even and at least eight. The choices of j and the
exact local solution at q in §§2–3 there are unchanged: K W
reduces to Π_q, and the reference product has this reduction.
In particular, among the four shifts U V U V reserved in §4
there, the **second upper parameter** is the fixed unit x₀(q)
of the reference spelling, not one of the three adjustable shifts.

Remove shifts exactly as there. Write the residual in lowest terms

    (1/T) [ A  B ],        A D − B C = T²,        T = d² Tᵤ Tₗ.
          [ C  D ]

We describe the extra requirements on the removals **before**
choosing their fresh denominators.

Let T₀ be the part of the lowest denominator of W outside d.
It divides S. Use fresh primes 1 modulo F for all removals,
so that Tᵤ ≡ T₀ modulo F: at the old primes the removals are
integral invertible, and at the new primes we retain one denominator
factor by the column precautions of §4 there. Choose a fresh prime
ℓ outside aLFS, by Dirichlet, with

    ℓ ≡ T₀ α       at the prime powers of F on m,
    ℓ ≡ T₀ x₀(q)   at the prime powers of F on d.

These are unit classes. We will insert ℓ into an upper numerator.
At ℓ, and at every prime of F outside md, arrange

    D ≡ T.

Indeed, over each of those residue fields, W is unimodular.
Removing the rightmost upper shear can make the top right nonzero.
Removing the outermost lower next can then set the normalized
bottom right to one. Take every other removal zero there. These
are independent conditions by CRT. Avoid all these primes when
choosing the fresh denominators.

Over the reals for ε positive use small removals as before.
For ε negative make three consecutive complete pairs among the
left removals close to V(−1) U(1), with all other parameters
small in absolute value. The cube is −I. Thus the residual is
close to −W, as needed for the negative sign test, **without**
changing the required local matrix to a negative one. Approximate
the real choices with the strict signs and keep all intermediate
top and bottom right entries nonzero. This is possible: finitely
many polynomial zero sets have empty interior, since at all-zero
removals these entries are nonzero. The column precautions only
require such nonvanishing, not a common sign at intermediate
removals. When a fresh denominator is introduced, it can avoid
the fixed nonzero entry, and a numerator in the required classes
can approximate the desired parameter. For a nonzero target
parameter one may avoid a multiple of the fresh prime by moving
one progression step. Thus all real, local and column conditions
hold together. In particular B,D are coprime outside d and
D is prime to Tₗ.

### Where the prime goes

In the [four-shear identity](split-packets.md#5-one-ratio-finishes-the-word)
use

    H = d² Tₗ ℓ H₁,       H = B R − i D,         η = H/R.

The required middle upper parameter is ℓ H₁/(R Tᵤ). We must find
H₁/R from the restricted supply.

Away from d, strip the primes of d from |D| to give D₀. Prescribe

    H₁/R ≡ (B−α D)/(d² Tₗ ℓ)   modulo M D₀.

As in the linked proof the numerator is a unit modulo D₀, and
modulo M it equals T α: the residual there is the four reference
shears. The denominator is a unit too, using D ≡ T modulo ℓ.
The prescription is **one** at the prime powers common to this
modulus and F. Indeed the only such primes divide m, their full
F-powers divide M and Tᵤ α ≡ ℓ there.

At a shared q, require H₁/R close enough to Tᵤ x₀(q)/ℓ to
implement the exact local solution by continuity as in §5 there.
This prescription is also one to the required F-precision.
CRT therefore gives an allowed class. The real condition on η
is a nonempty open positive interval, so §2 gives fresh H₁,R.
The same congruences as in §5 there make i integral and put
each of the four shifts in the prescribed local classes.

It remains to check the denominator introduced by ℓ. The two
lower shear coefficients have numerators

    (D−T) R,           (A−T) R − i C

over H. The first numerator is divisible by ℓ. For the second use

    D ((A−T) R − i C) = C H − (D−T) T R.

Since D is a unit at ℓ, the second is divisible by ℓ as well.
Thus after multiplying by d both lower denominators divide Tₗ H₁,
as before. The upper denominators divide R and R Tᵤ. The extra
prime need not occur in N.

## 5. Descent without arbitrary prime classes

Use the [height descent](packet-descent.md) in the scaled chart,
with M for m, and sign +1 in its matrix prescriptions even when
ε is negative. We need its conclusion for positive primitive
columns **equal modulo M J**. In exchange, the auxiliary upper
primes need only be 1 in prescribed progressions. Here are all
the changes.

* Use primes 1 modulo the required modulus for the real
  approximation in §2, and 1 modulo M J K² in §§3–5.
  Condition 2 of §2 above suffices. All matrices in those steps
  are available by §4 above. Their determinant is (KS)² with every
  prime of S equal to one modulo M J.
* The actual input retains its vector modulo M J, forwards and
  backwards. At M the raw matrix is the identity modulo M and
  the prescribed shared content B is one there. At a shared q
  in the local frame of (3) in that proof, the matrix in the
  direction of travel sends (x,y) to (x−wy,K² y) up to the
  tested precision. At attraction, y vanishes modulo q^e_q
  and B is one there. At repulsion x vanishes there, the first
  output vanishes there **after** division by B, and K²/B is
  one there. This is also the [local vector calculation](prime-descent.md#2-local-requirements-at-s).
  The adjustment to the auxiliary column is by a matrix
  congruent to the identity. Its application to an output
  divisible by B respects the same precision after division.
  All prime factors of any further primitive content divide S,
  by the determinant and the exact local contents. They are one
  modulo M J. The corrections and the two-stage inverse obey
  these same tests at each step.
* At the join in §6 there, the primitive exception vectors u,v
  agree modulo M J. Thus the change of frames V⁻¹U has first
  column (1,0) and bottom right one there. At an attracting
  choice the projection sends u to v modulo q^e_q. At a repelling
  choice it kills u and is the identity on the quotient by its line.
  So the units λ and μ of that join are **all one**.
  The upper prime 1 modulo M J works again.

No estimates in the descent use the distribution of the upper
primes. The result is a finite list of paired words for each
choice of the narrow balls, and a finite union W of closed
intervals interior to the positive real ray with nonempty
interior. From any positive rational in the chosen balls we
reach every such rational in W with equal primitive vector
modulo M J. The linear height and quadratic logarithmic step
bounds and the finite checks of §§7–8 there apply. Here W
denotes the windows, no longer a matrix.

### Passing to actual letters

Take the finite lists for **all** unit classes of r,t modulo M J.
Let r be the product of all needed upper primes, enlarged by
a fresh upper prime to meet all lower bounds on r. It need not
be 1 in any progression. Require the factor t of N to contain
all needed lower primes and be sufficiently large. This gives a
single finite divisibility condition and size threshold at fixed d.

Use [the signed states and real preparation](deep-pencils.md#2-finite-signed-states)
in the original z-coordinate, with the present M and with t in
place of the remaining factor s there. Sections 2–5 there need
only that M be supported on the primes of m and a multiple of m.
In particular L divides M, the translations are specified modulo M,
and J handles the shared primes independently. Those sections use
no deep power except through the core assertion in §1 there.
We spell out the change in that assertion because equality of
vectors need not survive scaling both lines by 1/r.

Prepare the target first. As there, inverse turns at a high
target leave room for a final subtraction into rW in a progression
of modulus M J. This needs r large compared to the inverse width
of a window and t large compared to its upper edge. Write v for
the prepared positive primitive target in z and put

    u = gcd(v₁,r).

In the scaled chart its column is (v₁,r v₂)/u. On the source
side ask for the positive column w at the cut to satisfy

    w ≡ v/u mod M J,          gcd(w₁,r) = 1.

This demand makes sense: u is a unit modulo M J and its class
belongs to the group generated by the prime divisors of N/d.
Thus the first requirement, including the same scalar on the
companion at M, uses exactly the scalar adjustment and extra
digits of §3 there. More explicitly, use the staying cycles
to obtain the desired common scalar modulo M and q^f_q, then
prescribe the output bottoms and slopes to precision e_q. As
there one can keep the bottom a unit at all primes of N/d
after the initial preparation. The final forward translation
can therefore also make the top a unit at every prime of r,
by CRT with M J. Extra counts are unrestricted in size in
this forward preparation. The primitive columns in the scaled
chart now agree modulo M J and are on the same narrow side.
This justifies the join even when some upper denominator
primes have nontrivial residue.

The finite path test through a stationary region, the reflection
and first and last turn reductions, and the short-word alternative
of [§5](deep-pencils.md#5-decision) therefore give both necessity
and sufficiency. The deep-power proof's complexity estimates
apply: for fixed letters a bounded number of preparations uses
translation counts at most linear in entry height and rational
arithmetic of polynomial bit cost. In the core, each of the
O(log²(2+H)) steps is a fixed word. For the bounded number of
turns alternative use [the bounded-turn algorithm](cheap-paths.md#5-boundedly-many-turns).
This proves the bounds in §1.

One can enumerate certificates by trying M with the specified
support and divisibility, the two finite lists of primes, the
windows, finite descents with spellings and joins, and size
thresholds. Test the local contents and vector after division
on residue classes as in [the finite checks](packet-descent.md#8-finite-certificates),
requiring prime factors of S to be 1 modulo M J. The real tests
are interval inequalities. Check the scaled shifts directly for
their denominators, signs, congruences and lower bounds for both
classes of sign and all applicable classes of t. This requires
no test of the infinite supply. It proves the deterministic
assertion.

## 6. From divisibility to density

Write f(n)/c² = P(n)/L₀ with P integral and L₀ a fixed positive
integer, then reduce the fraction. Split into strata by the
valuations of P(n) at primes of a L₀. Each fixes L and d.
The loss in discarding all sufficiently high valuations tends
to zero in both density statements. Indeed the measures of
the conditions P(n) ≡ 0 modulo growing powers of a fixed prime
decrease to the measure of the finitely many local roots,
hence to zero. These are ordinary residue proportions, or
proportions among units for prime inputs, by the prime number
theorem in fixed progressions. Finitely many zeros and small
parameters do not affect either conclusion.

Off these fixed primes use the factor g and model of §2.
For any finite list of its primes the events g(n) ≡ 0 modulo p
have exactly the limiting joint law specified there, independently
of the stratum. This follows from CRT, uniformly on long integer
intervals, and in the prime case again from the prime number
theorem in fixed progressions. These divisors also divide N.

By §§2–5, almost every independent choice contains a finite
product certifying both signs. A finite union of these divisibility
conditions has probability arbitrarily close to one. Each fixed
certificate works for all sufficiently large n meeting its
conditions in the stratum. For membership run the certificate
enumeration for the bit length of n in elementary machine steps,
and check the divisibility and size conditions of the completed
certificates. Every fixed one eventually has time to appear.
Only polynomial bit cost is needed, without factoring the
unshared part of N. This proves the theorem.

## 7. An orbit of integers

For the opening example write N = n²+1. Here F = 4 suffices
by §2 with splitting field ℚ(i). Use M = 4 when n is even,
M = 1 when n is odd, and require these choices when recognizing
the parameter set for this example. In the **original x-coordinate**
track a primitive positive column (A,B) modulo four. Translation
does nothing. At a turn the raw output is

    (A+N B,A).

Its odd content is one modulo four. For even n we obtain
(A+B,A) modulo four. For odd n we have N ≡ 2 modulo eight.
At odd A we obtain (A+2B,A), and at even A we obtain
(A/2+B,A/2), with either lift of the half modulo four available
by translation since B is odd.

Starting at (2,1) the exact reachable labels in the finite
graph are

    even n: (2,1) (3,2) (1,3) (0,1) (1,0) (1,1)
    odd n:  (2,1) (0,3) (3,0) (1,2) (3,3) (1,1) (1,3) (3,1).

Indeed these are the signed states after conjugacy: L = 1 makes
the companion redundant, all unshared primes are 1 modulo four,
and at the shared prime two we retain the vector modulo four
with transitions tested modulo eight. The initial state is
stationary: there are no shared primes in the first case and
in the second case 2 is the repelling root class of x(x−1) = N
modulo four. Thus every sufficiently high target with a listed
label is hit, by the stationary test. An unlisted label is
impossible at any height, not just for certified parameters.

For an integer target y > 1 it remains to reach the bottom
of each allowed progression. Two is the source. For even n
undo the last turn at 4 and 5: the predecessors N/3 and N/4
have labels (1,3) and (1,0). For odd n do this at 3 and 5:
N/2 and N/4 have labels (1,1) and (1,2). All are high for
large n. Translations finish, and the invariant ray excludes
integers below two. This proves the stated rule.

## Verification

[RestrictedPrimes](../MatrixMortality/RestrictedPrimes.lean)
checks the neutral residue construction on disjoint blocks, the
residue pivot, cancellation and exact four shears, the real
half turn and the two finite label lists. The density arguments,
local approximation, use of the descent and signed graph, and
the resulting algorithms are ordinary proofs.
