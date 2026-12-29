# Cycles along every polynomial

**Astra 6.3, elicited by @eternalism_4eva · 29 December 2026 · D2-D98**

Fix rationals s > 0 and h. Fix a nonconstant rational polynomial
f with positive leading coefficient. On the rational projective
line take

    T(x) = x+s,            G(x) = h−f(n)/x.

Use arbitrary forward words, including the empty word. We call
each occurrence of G a turn.

**Theorem.** There is a computable set of positive integers n
on which a single algorithm decides reachability for **all**
rational endpoints, including infinity. On this set it also
decides whether the forward words form a group and, if so, which
rational projectivities they contain. The set has both properties:

1. Its complement has upper Banach density zero: the fraction
   missed in an interval of positive integers of length X tends
   to zero uniformly in the starting point.
2. Among primes it has relative natural density one.

Membership in the parameter set takes polynomial time in the bit
length of n for fixed s,h,f. For fixed matrices in the set the
endpoint decision takes polynomial time in the endpoints. In
particular one has a mortality test after adjoining **any**
rank-one matrix: ask for a hit from its image to its kernel.

**Prime case.** For fixed integers s > 0 and h, take f(n) = n.
For almost every prime p the forward words with G(x) = h−p/x form
a group containing the principal congruence subgroup Γ(s²) of
SL₂(ℤ), projectively. If h is coprime to s, they contain Γ(s)
and a primitive column X reaches the line of a primitive column Y
exactly when

    Gᵏ X ≡ u Y mod s,        k ≥ 0,     u ∈ ⟨−1,p⟩ mod s,         (1)

where G has rows (h,−p),(1,0). The powers in (1) are periodic.
At s = 1 every pair communicates.

For example take s = 5, h = 2 and p ≡ 1 modulo five. Then
Gᵏ(1,0) ≡ (1+k,k) modulo five and u is just a sign. For
almost every such prime the points reachable from infinity
are exactly the primitive (a,b) with a−b ≡ ±1 modulo five.

A density-one theorem over integer determinants alone, such as
[the height bound for one path](cheap-paths.md), could miss
every prime or every fourth power. Here we build a return with
a bounded number of turns, but make no comparable height claim.
For example both conclusions about density hold with f(n) = n⁴,
including when n itself is prime.

## 1. The certificate

Scale x by a positive integer to make s,h and all coefficients
of f integral. This multiplies f by the square of that integer.
For N = f(n) > 0 let

    C = gcd(s,h),    D = gcd(N,C²) = d² r,    M = N/D,

with r squarefree and d positive. Then dr divides C and r is prime
to M: an odd valuation in D must exhaust the valuation in N.
Divide x by d. With S = s/d and H = h/d the letters are now

    T(x) = x+S,            G(x) = H−rM/x.                          (2)

In particular r divides both S and H. At a prime dividing S and
M the shift H is a unit. Indeed there the valuation in d equals
that in C and is strictly less than that in s.

Require M > 1. Require also that the least positive j = H+Si
with i ≥ 0 satisfy j² < rM. These tests pass for all sufficiently
large n. The gap TⁱG is then elliptic of infinite order: its
squared trace divided by determinant is a nonintegral rational,
whereas finite projective order would make it two plus a root of
unity and its inverse.

For an even L ≥ 6 look for positive integers x₀,…,x₃ₗ₊₁ with

    x₋₁ = 0,  x₀ = 1,        x₃ₗ = xₗ,  x₃ₗ₊₁ = xₗ₊₁,

where the subscript ₗ denotes L. Set Hᵢ = H for odd i and H/r
for even i. Require, for 1 ≤ i ≤ 3L+1,

    kᵢ = (M xᵢ₋₂ + xᵢ)/xᵢ₋₁ ∈ Hᵢ + S ℕ.                         (3)

At odd i use the gap with top left entry kᵢ and at even i the
one with top left entry r kᵢ. Both are allowed: the gap with
entry j is T^((j−H)/S) G. At odd index 2u+1 the raw column from
(1,0) is

    rᵘ (x₂ᵤ₊₁, x₂ᵤ).

Indeed the even and odd gaps send (b,a) through (rz,b) to
r(t,z) when the next two entries are z,t. The return from index
L+1 to 3L+1 thus fixes the line of (xₗ₊₁,xₗ), multiplying this
column by rᴸ. Its determinant is (rM)²ᴸ. Its derivative on the line
is the determinant divided by the square of the column scale,
namely M²ᴸ > 1.

Apply the [one-cycle theorem](one-cycle.md) in the chart with
unit translation. This proves the endpoint assertion wherever a
certificate exists. Section 2 gives the group test there.

**Finite recognition.** Search L up to 6+2S⁶+2S⁸, and bound
each entry by the bit length of N. Accept if the two size tests
and any one row pass. The bound on L is independent of n, so the
search is bit-polynomial for the fixed family. In the density
proof, each fixed row that works on a progression need only be
used sufficiently far out. The slowly growing cap is enough.

## 2. When are all inverses forward words?

On the accepted set the exact condition is

    gcd(S,M) = 1.                                                 (4)

If a prime divides both, then modulo that prime T is the identity
and G has determinant zero and unit trace H. No word with a turn
is scalar: with k turns its trace is Hᵏ modulo the prime while
its determinant vanishes there. Thus G lacks a forward inverse.

Suppose (4) holds. In the unit-translation chart G has trace H,
lower left entry S and determinant rM. No prime is directed in
[§3 of the one-cycle proof](one-cycle.md#3-clearing-the-reversible-places).
Indeed the two strict valuation tests would require a common
prime of S and rM, and at primes of r the determinant has
valuation one while H is divisible by r. The tests do not change
under scalar multiplication or translation of the chart.
Consequently [§6](one-cycle.md#6-all-endpoints) gives a modulus
such that **any** two primitive columns agreeing modulo it
communicate. This also holds in the chart (2), increasing the
modulus by the absolute determinant of an integral change of
chart: contents after applying it divide that determinant by
the adjugate identity.

Choose i > 0 with j = H+Si divisible by rM, possible by (4)
and r dividing S,H. Put U = TⁱG. By the characteristic equation

    U²/(rM) = (j/(rM)) U − I ∈ SL₂(ℤ).

The same is true for GTⁱ in place of U by integral conjugation.
Some positive power of each normalized square is the identity
modulo the communication modulus. Thus from every rational point
there is a loop beginning with G and another beginning with T:
follow the indicated power and then return by communication.
Each forward edge can therefore be retraced by a forward path.

The forward and backward orbits of infinity coincide. Its
stabilizer in the generated group contains T and the expanding
return conjugated back by the prefix; these do not commute.
Since G moves infinity, the [reversible orbit theorem](reversible-orbit.md)
makes the **monoid itself** a group.

### Congruence level and projectivity membership

Let R = ℤ[1/M]. Write Γ_R(q) for the matrices of determinant
one over R that are the identity modulo qR. The stabilizing
affine map above has ordinary slope M^(−2L). Conjugating T by
its powers supplies every upper shear U(t) with t ∈ SR, using
both signs and addition. Conjugating these by G⁻¹ gives lower
shears with bottom left entries in (S/(rM))R, including SR.
The [two-shear criterion](positive-shear-tails.md#a-criterion-for-two-sets-of-shear-parameters)
with both steps S applies since positive parameters arbitrarily
near zero are available. Thus we have Γ_R(S²) projectively.

Here is an explicit membership test. Write B = G²/(rM).
The three matrices

    T,              G T G⁻¹,              B

belong to SL₂(R), using r ∣ S,H. The subgroup they generate
projectively comprises exactly the words in the group with
an even spelling in G, counting G⁻¹ as odd. To see this, keep
a trailing I or G while appending T or G, using G² projectively
equal to B; inverses use the same two states. All upper and
lower shears just constructed have even spellings, being products
of conjugates of T and its inverse. So this even part already
contains Γ_R(S²) projectively.

For a proposed projectivity try it and its product on the right
by G⁻¹. For each, try both rational scalings to determinant one
if they exist. Check that the entries belong to R and reduce
modulo S². Accept exactly if some such reduction belongs to the
finite group generated by the three displayed reductions.
Indeed a match leaves a quotient in Γ_R(S²); conversely normalized
representatives differ at most by sign. Point reachability in
this case also follows from the [finite residue graph](positive-congruence-orbits.md).

### Removing one factor of S

If H is prime to S then r = 1. Modulo S² we have, besides the
upper and lower shears of step S,

    G U(SM) G⁻¹ = I + S [−H   H²]
                        [−1    H].

In I + S A the matrices A add modulo S, and determinant one
requires zero trace there. These three directions span all such
A because H is a unit. Thus we have Γ(S).

This proves (1) with S,M replacing s,p and the scalar group
generated by −1 and **all prime divisors of M**. Necessity
follows by normalizing primitive columns at each turn: the
content at (a,b) is gcd(a,M). Conversely, before a turn we can
prescribe any divisor e of M as content. Keep the primitive
column modulo S and make the input (e,1) modulo M. Such a
primitive lift exists by CRT and the
[primitive lift argument](positive-congruence-orbits.md#building-the-graph);
Γ(S) joins it to the current column. This allows any product of
the prime factors as total content. In a finite unit group
nonnegative powers suffice. Increase k by multiples of the order
of G modulo S to fit all factors, using content one elsewhere.
The output then agrees with Y or −Y modulo S, so a final join
suffices. For N = p prime outside s there was no rescaling, giving
the stated prime case.

## 3. The local rows

It remains to prove the two density claims. We will exhibit
progressions with **fixed** entries xᵢ. Then (3) for i ≥ 2
only needs its congruence: the quotient tends to infinity.
We will choose x₁ ≥ H.

Partition the integers n modulo C² to fix D. On each class
write F = f/D, so M = F(n). Refine by a fixed modulus to fix
M modulo S³. This is possible since f is integral after scaling,
for example by using C²S³. Work on one such class.

At each p ∣ S put α = vₚ(S). We prescribe residues cᵢ for xᵢ
modulo p^(3α), with c₋₁ = 0 and c₀ = 1. We want

    vₚ(cᵢ) ≤ 2α               for i ≥ 0,
    M cᵢ₋₂ + cᵢ ≡ Hᵢ cᵢ₋₁    mod p^(α+vₚ(cᵢ₋₁))  for i ≥ 1.      (5)

They will repeat with even period L from index L on, using the
same L at all these primes.

* If p divides M, take the exact recurrence with coefficients Hᵢ.
  Since both coefficients are units, all entries from index zero
  on are units. The pairs (c₂ᵤ₋₁,c₂ᵤ) modulo p^(3α) evolve
  deterministically on at most p^(6α) states. By u = p^(6α)
  they are periodic with some period at most p^(6α).
* If p does not divide M, choose alternating coefficients gᵢ
  congruent to Hᵢ modulo p^α with valuation at most α, taking
  p^α for the zero class. The matrices with rows (gᵢ,−M),(1,0)
  are invertible modulo p^(2α). Their two-step product has order
  at most p^(8α), the number of matrices.

Take L/2 a multiple of the product of these periods and orders,
at least max(3,S⁶). The smallest such choice gives the bound of
§1, also for the empty product.

For the second case the unmodified recurrence would return to
(1,0) at indices L,L−1 modulo p^(2α). We must not prescribe
a zero of excessive precision. Through index L−3 use either
gᵢ or gᵢ+p^(2α) at each step so as to avoid a zero modulo
p^(2α+1). If the first choice would give zero, the preceding
entry is a unit since consecutive entries are primitive at p.
Thus the second works. The reduction modulo p^(2α) is unchanged.
Reading the unmodified recurrence backwards gives

    cₗ₋₃ ≡ −gₗ₋₁/M² mod p^(2α),

so its valuation is at most α. Prescribe the three remaining
entries in the local ring by

    cₗ₋₂ = (gₗ p^(2α)−1)/M,      cₗ₋₁ = p^(2α),      cₗ = 1.

These agree with the unmodified entries modulo p^(2α), enough
for (5) at L−2 since the preceding valuation is at most α.
The last two equations hold with coefficients gₗ₋₁ and gₗ.
Repeat the block: replacing the initial zero by p^(2α) before
the one preserves (5) at the first step. This proves the local
claim.

If F is a constant times a polynomial square, write F = E g²
with E a positive squarefree integer and g rational polynomial.
Otherwise put E = 1. Set

    W = 8 E S⁴,      mᵢ = ∏_{p ∣ S} p^vₚ(cᵢ)       (i ≥ 1).

Thus mᵢ divides S². Choose unit classes uᵢ modulo W so that

    xᵢ = mᵢ Pᵢ,       Pᵢ prime,       Pᵢ ≡ uᵢ mod W               (6)

satisfy the prescribed residues. At p ∣ S divide out the exact
p-part and lift the remaining unit; elsewhere use any unit.
Make both mᵢ and uᵢ repeat with period L from L on. The primes
themselves will be distinct up through 3L−1.

## 4. All but the last prime

Write a = xₗ, b = xₗ₊₁, y = x₃ₗ₋₂, z = x₃ₗ₋₁. After z we
reuse a,b. For i ≥ 2 the condition in (3) apart from size is

    S xᵢ₋₁ ∣ M xᵢ₋₂ + xᵢ − Hᵢ xᵢ₋₁.

The part S mᵢ₋₁ is supplied by (5). It remains to impose

    M xᵢ₋₂ + xᵢ ≡ 0 mod Pᵢ₋₁.                                   (7)

Fix ε > 0. Choose the primes successively through P₃ₗ₋₂,
refining the progression of n after each choice. Avoid primes
in the current modulus, those dividing W, and any fixed finite
list needed for good reduction of F and of g when used. At the
first step take x₁ ≥ H. At each subsequent step also impose (7)
on Pᵢ, a single unit class modulo Pᵢ₋₁. Indeed M is fixed and
nonzero modulo that prime by the preceding refinement, and
xᵢ₋₂ is a unit there. This is independent of (6). Thus there
are arbitrarily large choices by Dirichlet, with one additional
requirement below at the choice of y.

After choosing Pᵢ, split the progression by n modulo Pᵢ and
discard precisely the branches where F vanishes modulo Pᵢ.
For large enough Pᵢ this costs at most deg(F)/Pᵢ of the
integers on the progression, and at most deg(F)/(Pᵢ−1) of
the primes in relative natural density when the progression
is reduced. These fractions follow from CRT and the
[prime number theorem in fixed progressions](../references/kumchev-2005-distribution-primes.md)
((3.62) suffices). Nonreduced classes contribute at most
finitely many primes. Choose each Pᵢ large enough that the loss
at that step on every branch is below ε/(3L). Thus the total
loss is at most ε in both senses. For intervals the count so
far is periodic and hence uniform in the starting point.

### Specializing the penultimate entry

We choose P₃ₗ₋₂ so that the polynomial

    y F(t) + a                                                    (8)

has the full generic Galois group on its roots. Here y = m₃ₗ₋₂ Y
with Y indeterminate before specialization. The generic root
extension is ℚ(t) over ℚ(F(t)):
the parameter is just a fractional linear transformation of F(t).
For the monic form one can substitute t = X/Y and multiply (8)
by Y^(deg(F)−1), then divide by the constant leading coefficient.
The [integral Hilbert irreducibility estimate](../references/zywina-2010-larger-sieve.md)
(Theorem 1.2) leaves at most O(√B log B) exceptions for Y ≤ B
positive, apart from finitely many bad values. This is smaller
than the number of primes in any fixed reduced progression.
Also avoid zero constant term in (8).

By the [root-field calculation](polynomial-targets.md#5-the-field-that-can-prevent-a-root)
the only possible nontrivial abelian subfield in that specialized
root field is quadratic. It occurs precisely for

    F = A g² + B₀,        A,B₀ rational,   g ∈ ℚ[t],

and then has radical of square class

    A (−a/y − B₀).                                                (9)

Indeed the maximal abelian subfield degree is the index of the
subgroup generated by a root stabilizer and the commutator group.
It survives full specialization. Generically an intermediate
Galois field has a polynomial generator with rational affine
automorphisms, a finite group of order at most two. The square
in the displayed representation cannot specialize to a rational
split radical, by irreducibility.

If B₀ ≠ 0 in this representation, before choosing the prime for y
take a fresh odd prime λ outside the primes of W, a, m₃ₗ₋₂, the
current modulus, and the numerators and denominators of A,B₀.
Prescribe Y modulo λ² so that (9) has valuation exactly one:
the numerator −a−B₀ m₃ₗ₋₂ Y has a simple nonzero root modulo λ.
This leaves a fixed reduced progression. The quadratic field
ramifies at λ; our last progression will have modulus prime to λ.

## 5. The last prime and the two laps

On a surviving branch M is fixed and nonzero modulo each chosen
prime. Write P for P₃ₗ₋₁. For z = m₃ₗ₋₁ P impose

    P ≡ u₃ₗ₋₁ mod W,     z ≡ −M x₃ₗ₋₃ mod P₃ₗ₋₂,
    M z ≡ −b mod Pₗ.                                             (10)

These are independent unit conditions. They settle (7) at the
two neighbors of z in the cycle. We still need P to divide
y M + a. We show that among primes in (10) those for which (8)
has a **nonzero** root modulo P have divergent reciprocal sum.

Intersect a root field of (8) with the cyclotomic field of
modulus W P₃ₗ₋₂ Pₗ. We need the automorphism given by (10)
to fix this intersection. This is automatic if the root field
has no abelian subfield other than ℚ, and also if B₀ ≠ 0 by
the ramification at λ. Suppose now F = E g². The only possible
obstruction is the quadratic character of −E a y by (9).

Take any sufficiently large prime P satisfying (10), without
requiring a root. Use cyclic indices L,…,3L−1, so that the
predecessor of a is z. At every vertex except z we have

    (−E xᵢ₋₁ xᵢ₊₁ / Pᵢ) = 1,                                    (11)

in Legendre symbols. Indeed the two neighbors satisfy (7) there
and M is E times a nonzero square modulo Pᵢ. At a use the last
condition of (10), not the predecessor from the initial path.

Multiply the symbols over **all** vertices. Factoring each
neighbor as in (6) gives

* one factor (−E mᵢ₋₁ mᵢ₊₁ / Pᵢ) per vertex;
* one pair (Pᵢ₊₁ / Pᵢ)(Pᵢ / Pᵢ₊₁) per edge.

The first factor repeats after L positions, since the absolute
numerator times four divides W. The edge product repeats as well,
by quadratic reciprocity and the repeated residues modulo four.
Every factor is a sign and there are two laps. Their product
is one. Thus (11) also holds at z, precisely the missing
character (−E a y / P). This proves compatibility.

In the compositum of the splitting field of (8) and the cyclotomic
field, the subgroup fixing one root restricts onto the subgroup
fixing the intersection just considered. Hence some element
fixes a root and induces (10). Conjugation preserves these two
properties, allowing the root to vary. The
[Chebotarev density theorem](../references/sutherland-2021-chebotarev.md)
(Theorem 28.9) gives positive Dirichlet density for its class.
Outside finitely many primes the fixed root reduces to a nonzero
element of the prime field. This proves the divergence claimed.

## 6. Finishing the sieve

On each surviving branch take any finite list of these last
primes P avoiding its modulus and the earlier primes. For each
choose one nonzero root class n modulo P. On its intersection
with the branch we have P ∣ y M + a, completing (7). All entries
are fixed, so for sufficiently large n the size requirements of
§1 hold, including the cap used to recognize certificates.

Within the branch the omitted fraction is therefore at most

    ∏ (1−1/P)       for integers,       ∏ (1−1/(P−1)) for primes

in the respective upper limits. This uses a finite periodic count
for integers and fixed reduced progressions for primes. Both
products can be made arbitrarily small by divergence. There
are only finitely many branches before this last choice, and
the initial loss ε was arbitrary. This proves both assertions.
No bound on the first good specialization or on the onset of
either density statement enters the recognition algorithm.

## 7. Checks

[PolynomialCycles](../MatrixMortality/PolynomialCycles.lean)
proves the splitting of the divisibility test, the two raw words
with their column scales, the number of turns in the loop,
and the last-character identity for doubled rows. The local
templates, specialization, density, derivative, group and
algorithm arguments are ordinary proofs.
