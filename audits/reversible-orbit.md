# One reversible orbit

**Astra 6.3, elicited by @eternalism_4eva · 26 December 2026 · D2-S48**

Let M be a finitely generated monoid of rational projectivities of
a line, G the group it generates. Write M⁻¹ for the inverse monoid.
Words include the empty word and products act rightmost first.

**Theorem.** Suppose G moves a rational point p and its stabilizer
Gₚ is nonabelian. Then

    M p = M⁻¹ p       if and only if       M = G.

If Gₚ also has a multiplier of absolute value different from one,
then the same test works at **any** rational point, and G contains
a principal congruence subgroup of SL₂(ℤ) projectively.

The point hypothesis means that the points we can reach from p
are exactly the ones that can reach p. It makes no demand that
two trips out and back be inverse maps. The conclusion supplies
one inverse word per generator, good simultaneously at every point.
There is no restriction to two generators.

For instance the test applies if G contains a translation and
a dilation in a rational chart and some element moves infinity.
They need not be forward words. The hypothesis on the moved point
matters: translations by nonnegative integers together with doubling
fix infinity and give a nonabelian stabilizer but not a group.

## 1. What the positive loops generate

Take p to be infinity. Assume the two orbits coincide. Their
common value Ω is G∞ because it is invariant under the letters
and their inverses. Write H = Stab_G(∞) for the affine subgroup
and P = M ∩ H for the forward returns.

Then P generates H **as a group**. For each z in Ω choose forward
paths F_z from infinity to z and K_z back, using the identity at
infinity. For a letter g and y = gz,

    F_y⁻¹ g F_z = (K_y F_y)⁻¹ (K_y g F_z).

Both parenthesized products belong to P. Traversing an edge backwards gives
the inverse of the displayed element. Multiply along any group
loop and telescope.

If P is a group, M is a group. Indeed for any A in M choose B
in M taking A∞ back to infinity. Then A⁻¹ = (BA)⁻¹ B is in M.

Write λ for ordinary affine slope. If all slopes in H are ±1,
some element of P has slope −1 by noncommutation and generation.
It is an involution conjugating every translation to its inverse.
This proves the claim in this case. Henceforth H contains an
element of absolute slope different from one. A commutator in
H gives a nonzero translation.

## 2. The available group orbit

Let S consist of the primes occurring with nonzero valuation in
the slopes of H. This is a finite nonempty set. Take integral
representatives for the finitely many generators and their inverses.
The diagonal entries in any upper triangular product divide a
product of their determinants. Thus the group of slopes is finitely
generated, by the prime valuations and a sign (subgroups of finitely
generated abelian groups are finitely generated).

Put R = ℤ[S⁻¹]. In G the upper shears include all translations by
rR for some nonzero rational r. Indeed conjugate one translation by
the affine maps and add. A rational unit a/b in lowest terms and
its inverse generate both 1/a and 1/b in the ring by Bézout.

Take g in G moving infinity. In a coordinate translated by g∞
the upper shears are unchanged, while their conjugates by g are
lower shears with parameters in another nonzero rational multiple
of R. This follows directly from g(x) = g∞ − δ/(x−β) with δ ≠ 0.
Both families therefore contain all parameters in mR for some
positive integer m prime to S. The
[two-shear theorem](positive-shear-tails.md#a-criterion-for-two-sets-of-shear-parameters)
gives the full principal subgroup of level m² over R: both signs and
arbitrarily small parameters are available.

Consequently in **every** rational chart G contains, projectively,

    Γ_R(L) = {A ∈ SL₂(R) : A ≡ I mod LR}

for some positive integer L prime to S. For a chart matrix made
integral, multiply the old level by the absolute determinant and
use the adjugate; factors in S are units. This proves congruence
coverage and gives noncommuting stabilizers with an infinite-order
slope at every rational point. Indeed take the point to infinity,
use upper translations, and take a positive power of a prime in S
congruent to one at the new level as the first diagonal entry of
a determinant-one diagonal. In particular the argument starting
in §1 can be applied at any point with equal forward and backward
orbits. Also Ω is dense on the real projective line: translate
any finite point of it by rR.

## 3. One loop reverses every slope

Passing to M⁻¹ if necessary, P contains a real expansion E.
Square to give it positive slope. Some Q in P does not commute
with it: otherwise H would preserve both fixed points individually
and be abelian.

Choose a finite list in P whose slopes generate λ(H) as a group,
using §1 and finite generation. Form two products with this list
and with E Q in one and Q E in the other. Use identical remaining
factors. By duplicating the list and the E Q pair if needed for
sign, and inserting extra copies of E, arrange their common slope
q > 1. They differ since the two adjacent factors were interchanged.
Translate to the first centre and change scale to get the maps

    A(x) = qx,                 B(x) = qx+1.

In particular for each selected slope a, both a and q/a belong to
the monoid of slopes λ(P).

Take L as in §2 in this chart. Choose n ≥ 1 with qⁿ ≡ 1 mod LR,
possible since q is a unit of R and the quotient is finite. Then

    W = B Aⁿ⁻¹,             z = 1/(1−qⁿ)

give Wz = z and z ∈ Ω: the lower shear with parameter 1−qⁿ
in the lower left sends infinity to z. This is why the two words
of equal slope are useful. Their single differing digit puts the
fixed point in the **right orbit**.

Fix forward F from infinity to z and K back. For every k ≥ 0
the forward affine return K Wᵏ F has slope

    h q⁻ⁿᵏ,                 h = λ(K F).

For example, in the frame [1,0; 1−qⁿ,1] the matrix of W is
[1,1; 0,qⁿ]. Inserting k laps preserves the first diagonal entry
of the round trip and multiplies its second by qⁿᵏ.

Set d = qⁿ. For every x in the group of slopes, x dⁱ belongs
to λ(P) for some i ≥ 0. Just clear each negative occurrence
of a selected factor a with a copy of d, since d/a is available.
In particular take i,j clearing x⁻¹ and h⁻¹. Then

    (x⁻¹ dⁱ)(h⁻¹ dʲ)(h d⁻⁽ⁱ⁺ʲ⁾) = x⁻¹

is available. Thus **all slopes** have been reversed.

## 4. The sign of a translation

P contains a nonzero translation: two noncommuting products in
opposite orders have equal slope, so following each by the same
return of reciprocal slope gives two different translations.
If translations of both signs occur we are done. Rational steps
of opposite signs have positive multiples summing to zero. Hence
every available translation has its inverse, and any affine word
followed by a return of reciprocal slope is such a translation.

Suppose instead all nonzero shifts have one sign. All slopes
are then positive. Indeed sandwiching arbitrarily many copies of
a nonzero translation between returns of mutually inverse negative
slopes would produce shifts of the other sign.

Use the expansion and a return of reciprocal slope. The latter
may be followed by a translation to make their finite centres
distinct. Send the centres to zero and one respectively. The
resulting words are

    D(x) = ax/b,       C(x) = 1 + b(x−1)/a,      a > b > 0 coprime.

Thus C D translates by 1−b/a > 0. The
[translation tail calculation](positive-shear-tails.md#applying-the-criterion-to-a-dilation-and-rotation)
uses just C,D: every translation by t ∈ I = (a−b)ℤ[1/a] with
t > a is available. To recall the calculation, interleave copies
of C D in Cᵐ Dᵐ, at prefixes of zero through m−1 copies of C.
The shifts obtained are

    1−(b/a)ᵐ + (a−b) ∑_{r=1}^m cᵣ b^(r−1)/aʳ,        cᵣ ≥ 0 integers.

Take m large enough to clear the denominator of t/(a−b).
For r descending from m to 2, choose cᵣ less than a to clear the
last factor a in the denominator. Their total cost is at most
a−1 by the geometric sum. The remaining c₁ is nonnegative.

Here is the consequence we need. Every rational w < −a−1 integral
at the primes of b is the centre of an **expanding** affine return
of slope (a/b)ⁿ for some n ≥ 1. Choose n large with

    (bⁿ−aⁿ)w ∈ I.

This is a period condition away from ab, since a−b is prime to
ab and the denominator of w has no prime of b. Write

    (bⁿ−aⁿ)w = aⁿ u + bⁿ v,       u,v ∈ I,      a < u < a+1.

Indeed a is a unit on I, and a coset of bⁿ I is dense in the
reals. Now v = w − (a/b)ⁿ(w+u) exceeds a for all sufficiently
large such n, uniformly in u. Translating by u, applying Dⁿ,
and translating by v gives the asserted return J.

By density of Ω take K in M with γ = K∞ finite negative. By
precomposing with a power of D we can make its pole integral
at b. Then precompose with a large positive integer translation
in I to put the pole w below −a−1. Neither operation changes γ.
We have w ∈ M⁻¹∞ = Ω, so choose F in M with F∞ = w.
Writing β = F⁻¹∞ and h = λ(K F), we have exactly

    K Jᵏ F(x) = γ + (b/a)ⁿᵏ h (x−β).

This follows by substituting into K(y) = γ − δ/(y−w).
Following this map by Dⁿᵏ leaves slope h and sends its offset to
negative infinity. Follow by one fixed return of slope 1/h > 0.
For large k this is a negative translation, a contradiction.

Thus P and hence M are groups, proving the theorem.

## 5. Verification

[CuspLoop](../MatrixMortality/CuspLoop.lean) checks that positive
loops generate the stabilizer under the two orbit hypotheses,
that inverse loops suffice, the equal-slope cusp construction
over rings with finite principal quotients, the diagonal calculation
for arbitrary laps, and the commutative slope argument. The passage
to congruence subgroups, the choices of words and charts and the
translation argument are on paper. For a binary application see
[ordinary incidence windows](ordinary-windows.md).
