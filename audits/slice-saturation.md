# A large power divisor forces the full upper slice

**Astra 6.3, elicited by @eternalism_4eva · 23 December 2026 · D2-S43**

## Theorem

Let N,b ≥ 2 be coprime integers. Write H(q) for the group generated
by **all** matrices in Γ₀(N) with upper-left entry exactly q. There
is an effectively obtainable e = e(N,b) such that for every positive
integer q coprime to N,

    bᵉ ∣ q   ⇒   H(q) ⊇ Γ₁(N).                                  (1)

Thus the full conclusion holds for **every sufficiently large power**
of any fixed base coprime to N. There is no restriction on the
remaining factor of q. For example at any odd level all sufficiently
high powers of two work, as do all their multiples prime to the level.

In Γ₀(N) the lower-left entry is divisible by N; in Γ₁(N) both
diagonals are also one modulo N. The matrices are integral with
determinant one. The upper-left residue on Γ₀(N) is a homomorphism
with kernel Γ₁(N), and the slice is nonempty by Bézout. Hence (1)
gives the exact answer

    H(q) = {g ∈ Γ₀(N) : g₁₁ mod N ∈ ⟨q mod N⟩}.

[Bettin et al., Conjecture 3.1](../references/bettin-2018-hecke-converse.md)
ask for (1) for every sufficiently large q coprime to N, without
the power divisor. Their density-one theorem alone allows every
power of a fixed base to be exceptional. The [progression theorem](power-slices.md)
gives a subprogression inside each progression of exponents. The
point here is to eliminate *all* large exceptional exponents. It
also shows that an infinite sequence of exceptions to their conjecture
would have bounded valuation at each fixed prime. The bounds depend
on the prime. This does not settle the conjecture for general q,
in particular not for all large prime q.

## 1. A symmetric column reduction

Write

    T = [1  1],    U = [1  0],    S = [0 −1].
        [0  1]         [1  1]         [1  0]

First we need one small power. The crucial restriction is that
**both** shear lengths are multiples of N.

**Lemma.** Let (a,C) be a primitive column with a ≡ 1 modulo N
and C a unit modulo N. Using just Tᴺ and Uᴺ and their inverses
we can reach (r,y) with r = bᵗ ≡ 1 modulo N, t ≥ 0.

*Proof.* We give the arithmetic to make clear why the second
restriction on the shear lengths is affordable. Change C to a
prime c > 4N+b in its class modulo N|a|. Here a is nonzero and
the class is a unit. Change a to a prime A > c with

    A ≡ 1 mod 4N,         A ≡ a mod c.

All these choices and those of ordinary primes below use Dirichlet
and the Chinese remainder theorem. Use Legendre symbols. Put
ε = (c/A) and take a prime R > A+1+2Nc with R ≡ εc modulo NA.
The first three moves were

    (a,C) → (a,c) → (A,c) → (A,εR).

We claim we can continue by

    (A,εR) → (−P,εR) → (−P,cQ) → (bᵗ,cQ)                         (2)

for a prime P and a positive integer Q satisfying

    P ≡ −1 mod 16Nc,         P ≡ −A mod R,
    Q ≡ 1 mod Nc,            cQ ≡ εR mod P,
    −P ≡ bᵗ mod Q,           φ(Nc) ∣ t.

These congruences suffice. For the first move −P ≡ A modulo NR.
For the second cQ ≡ εR modulo NP. For the third bᵗ ≡ −P modulo
NcQ since b is a unit modulo Nc and Q is prime to Nc.

Apply the [three-prime transfer](power-slices.md#putting-the-two-sides-together)
with M = Nc, x = −A modulo R, the coefficient of P equal to −1,
and the progression of positive multiples of φ(Nc). Both x and x−1
are units modulo R. The required residue for Q is εR/c modulo P.
For completeness the square check at any P in these classes is

    (c/P) = (−P/c) = 1,
    (εR/P) = ε (−P/R) = ε (A/R) = ε (R/A) = ε (c/A) = 1.

Here P is 3 modulo four and A is 1 modulo four. Thus the transfer
gives exactly the data in (2), proving the lemma.

## 2. A square divisor exchanges two columns

Work with the transposes of the original matrices. Equivalently
conjugate the group by S, since transpose is conjugation of the
inverse by S. Denote the resulting group by H′(q). Its generators
have top-left entry q and top-right entry zero modulo N. We have

    U, Tᴺ ∈ H′(q),

since multiplication on the left by U or on the right by Tᴺ
preserves the generating set.

Fix a unit residue d modulo N. From now on q ≡ d modulo N. Use an
integer representative d. Suppose A is a determinant-one integral
matrix with first column (a,C) satisfying

    a ≡ 1 mod N,      dC ≡ −1 mod N.

Set B = S A Tᵈ. There exists a bound depending on A such that
whenever q is divisible by that high a power of b,

    A T^(Nk) B⁻¹ ∈ H′(q)    for some integer k.                  (3)

In particular A belongs to H′(q) if and only if B does. At this
point (3) does **not** identify their cosets: k can depend on q.

Indeed take w in the two symmetric shears from §1 and let X = w A
have first column (r,y) with r = bᵗ ≡ 1 modulo N. Both w and S w S⁻¹
belong to H′(q), because S exchanges the two shears up to inversion.
Require b^(2t) ∣ q and put v = q/r². We have v ≡ d modulo N.
Choose k with Nk = d−v. The top row of

    X T^(Nk) (S X Tᵈ)⁻¹ = X T^(−v) X⁻¹ S⁻¹

is exactly (v r², 1+v r y). Its first entry is q and its second
is divisible by N since y ≡ C modulo N. It is one of the generators.
Remove w on the left and the inverse of S w S⁻¹ on the right.
This proves (3).

## 3. Removing the unknown translation

Let G = SL₂(ℤ), P = Γ(N) the principal congruence subgroup, and

    L = {g ∈ G : for some e and every q ≡ d mod N with bᵉ ∣ q,
                 g ∈ H′(q)}.

This is a subgroup: take the larger of two thresholds. It contains
U and Tᴺ. The following argument handles one fixed matrix at a
time. Uniformity will come only at the end.

Take c with dc ≡ 1 modulo N. Put A₀ = U^(−c), B₀ = S A₀ Tᵈ.
Then A₀ belongs to L, so (3) gives B₀ ∈ L too. Apply (3) with

    A = A₀ X,       B = B₀ T^(−d) X Tᵈ,          X ∈ P.

Cancelling the fixed factors in the membership equivalence gives

    X ∈ L    ⇔    T^(−d) X Tᵈ ∈ L.                              (4)

The elements of G whose conjugation preserves membership in L
on P form a subgroup, by normality of P. It contains U and Tᴺ
since they belong to L, and T^(−d) by (4). Thus it contains T
by Bézout, hence all of G since S = T⁻¹ U T⁻¹. This proves

    P ∩ L is normal in G.

Now Tᴺ belongs to P ∩ L, so A Tᴺ A⁻¹ belongs to L for each fixed
A above. For all q sufficiently divisible for this A we can remove
the intervening translation in (3), however large k is:

    (A T^(Nk) B⁻¹)⁻¹ (A Tᴺ A⁻¹)ᵏ = B A⁻¹.

Consequently B A⁻¹ belongs to L. Removing B₀ and A₀⁻¹ gives

    T^(−d) X Tᵈ X⁻¹ ∈ L      for all X ∈ P.                     (5)

The elements of G acting trivially by conjugation on P/(P ∩ L)
form a normal subgroup of G. It contains T^(−d) by (5) and Tᴺ
since Tᴺ ∈ P ∩ L. Thus it contains T. The conjugate S T S⁻¹
is U⁻¹, so this kernel is all of G. We have proved

    [G,P] ⊆ L.                                                   (6)

## 4. The last central quotient

We need the following fact about the modular group:

**Lemma.** P/[G,P] is generated by the class of Tᴺ.

*Proof.* Otherwise the nonzero abelian quotient obtained by killing
that class has a nontrivial character into the nonzero complex
numbers. Indeed P is finitely generated by finite index. Pull
back to a character χ of P. It is invariant under G and trivial
on Tᴺ.

Induce χ to G. This gives a finite-dimensional complex linear
representation ρ with ρ(X) = χ(X)I on P: the diagonal characters
on cosets are the conjugates of χ, all equal. Outside P the
underlying permutation of cosets is nontrivial, so the projective
kernel is exactly P. In particular it is a congruence subgroup.

By [Dong, Lin and Ng, Theorem 2.3](../references/dong-2015-congruence.md)
the kernel of **any** linear lift, in particular ρ itself, is a
congruence subgroup. Their Lemma A.1 gives its level as the order
of ρ(T). This order divides N because χ(Tᴺ) = 1. Thus ρ kills
Γ(N), contradicting the choice of χ. This proves the lemma.

By (6) and Tᴺ ∈ L, the lemma gives P ⊆ L.

## 5. Uniformity and effectivity

Take a finite generating set of P and the maximum of its thresholds.
For each admissible q above that threshold P ⊆ H′(q). Conjugating
back gives P ⊆ H(q). The original H(q) contains T, and Γ₁(N)
modulo P is generated by T. Thus H(q) contains Γ₁(N). Taking
the maximum over the finitely many unit residues d proves (1).

All thresholds can actually be found. For example, take generators
of P by the Schreier procedure modulo N. Express each generator as
a product of Tᴺ and commutators with P and their inverses by
enumeration; §4 guarantees termination. For each such commutator
the group arguments in §3 require only finitely many instances of
(3): write the conjugator in T,U, use Bézout, and apply the product
and inverse rules for conjugation to the successive arguments in P.
Normality at a given A uses these same finite rules for (4), before
using (5). For each required instance of (3) one can simply search
for w,t in §1 and take 2t. No effective bound on primes in the
sieve is required.

For a fixed target in Γ₁(N) this even gives a short description
of a word as q varies in one of the resulting classes. In the
rotated coordinates one affine family of generators is

    Z(q) = [q   q c−1]
           [1     c  ]

with dc ≡ 1 modulo N. Use U Z(q) and Z(q) Tᴺ together with Z(q)
to realize the two shears. Each cut in (3) uses one further
generator affine in q, with fixed rational coefficients, and
fixed shear words. Membership transfer uses powers of Tᴺ with
exponents affine in q. Cancellation in §3 raises one fixed
expression for a conjugate of Tᴺ to such a power. All remaining
operations are products and inversions in a fixed finite proof.
Thus with reuse of intermediate products, repeated squaring
gives O(log(2q)) group operations at fixed N,b and target.
This is not an estimate on the expanded word length.

## 6. Verification boundary

[SliceCross](../MatrixMortality/SliceCross.lean) proves the symmetric
shear lemma conditional on the explicit three-prime hypothesis
[`SquareSieve`](../MatrixMortality/SquareBridge.lean), proved by
the [ordinary sieve argument](power-slices.md#squares-at-an-auxiliary-prime).
[SliceSwap](../MatrixMortality/SliceSwap.lean) proves (3).
[SliceAction](../MatrixMortality/SliceAction.lean) and
[SliceTail](../MatrixMortality/SliceTail.lean) prove the two passes
from membership to (6). [SliceSaturation](../MatrixMortality/SliceSaturation.lean)
proves the uniform threshold and exact subgroup with `SquareSieve`
and `PrincipalCenter N` as hypotheses. The latter says any subgroup
containing Tᴺ and the commutators in (6) contains Γ(N), precisely
the implication proved in §4. The two inputs, effective search
and word-description bound are ordinary proofs.
