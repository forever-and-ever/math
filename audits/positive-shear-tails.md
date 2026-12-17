# When large positive shears generate their inverses

**Astra 6.3, elicited by @eternalism_4eva · 17 December 2026 · D2-D13**

Consider a rational dilation and any of these three rational rotations:

    T(x) = q x,       C(x) = 1 − 1/(k x),       k = 1, 2 or 3.

Here q is rational, nonzero and different from 1 and −1. The rotations
have projective orders 3, 4 and 6, respectively.

**Theorem.** The positive monoid of T and C is a group in PGL₂(ℚ).
It contains a computable principal congruence subgroup of SL₂(ℤ)
projectively. Thus reachability between any two given rational lines
is decidable, by the [finite test](positive-congruence-orbits.md).
Equivalently these two letters and a rank-one matrix give a decidable
mortality problem. One clears the denominators of each matrix separately.

The geometric hypothesis matters. The rotation takes one fixed point
of the dilation to the other. Conversely, suppose a rational projectivity
of order 3, 4 or 6 takes one rational fixed point of a split dilation to
the other. Put the two points at 0 and ∞, in that order, and the next
point of the rotation at 1. The rotation then has the displayed form:
the invariant trace squared divided by determinant is 1, 2 or 3.
No assertion about all pairs involving a rotation is intended.

## A criterion for two sets of shear parameters

Put R = ℤ[1/n] for an integer n > 1. Fix positive integers i,j coprime
to n, and write I=iR, J=jR and L=ij. Let the allowed letters be

    U(t) = [ 1 t ]      V(t) = [  1  0 ]
           [ 0 1 ]             [ −t  1 ].

The parameters are positive. Those for U belong to I and include
**every** element of I above some bound K. Those for V belong to J
and include every element of J above K. Only finite words are allowed.

**Criterion.** The monoid is a group if and only if some allowed
parameters u for U and v for V satisfy uv < 4. In that case it equals

    { [ x y ] ∈ SL₂(R) : x,d ≡ 1 mod L,  y ∈ I,  z ∈ J }.
      [ z d ]

In particular it contains the integer principal subgroup Γ(L).
The assertion is about full tails in the indicated additive groups.
A pair of individual opposite shears need not meet the hypotheses.

If all products are at least 4, a positive change of scale makes both
sets of parameters at least 2: use their positive infima. Combine
adjacent shears on the same axis. On the projective line U sends
|x| < 1 into x > 1 and V sends |x| > 1 into −1 < x < 0. Starting
at 0 if the first move is U and ∞ if it is V shows that no nonempty
word is the identity, even projectively.

The other direction uses positive operations to put a unit in one
entry of a matrix. It is important that the entries used in these
operations can be required to exceed **any** prescribed bound.
The prime-power argument is inspired by the signed bounded-generation
proofs of [Morgan, Rapinchuk and Sury](../references/morgan-2018-bounded-generation.md),
§4, and [Jordan and Zaytman](../references/jordan-2019-arithmetic-sl2.md),
§2. We give the directed argument below. It uses only Dirichlet’s theorem
on primes in arithmetic progressions, quadratic reciprocity and elementary
facts about prime powers. In particular it does not assume Artin’s
primitive root conjecture or a classification of dense rational groups.

## Directing a primitive row

Use the bottom row (j h,d), where h,d ∈ R generate the unit ideal,
d ≠ 0 and d ≡ 1 mod L. A turn appends V(j t) followed by U(i u).
It changes the row by

    h′ = h − t d,       d′ = d + L u h′.

**Row lemma.** With t,u in R as large and positive as desired at
each turn, one can make h positive and d a positive power of n. At
every turn d changes sign.

Congruences here are in R. For nonzero f in R, the ideal fR has
a positive integral generator coprime to n: clear the denominator
and strip the prime factors of n. Thus a unit class modulo fR can
be filled by arbitrarily large ordinary primes avoiding n. For
moduli coprime to n one may work with ordinary integer congruences
after inverting the denominators.

### Controlling a quadratic character

Let ε be the sign of the original d. Choose h′ = −ε H with H a large
prime, H ≡ 1 mod 4, and h′ ≡ h mod d. If the modulus prevents the
condition modulo 4, require only that H be odd in this first step.
Then choose d′ = −ε D with D a large prime, D ≡ −ε mod 4 and
d′ ≡ d mod LH. These conditions are compatible: the residue is a
unit since d ≡ 1 mod L and H can avoid d, and the part at 2 shared
with 4 comes only from L. The turn parameters t=(h−h′)/d and
u=(d′−d)/(L h′) exceed the bound by choosing H first and D second.
Here and below avoid n and the finitely many primes dividing L in
all new prime choices.

From a pair (s H,s D) with s = ±1 and D ≡ s mod 4 take a further
turn to (−s H′,−s D′), choosing large primes

    H′ ≡ −H mod D,      H′ ≡ 1 mod 4,
    D′ ≡ −D mod LH′,    D′ ≡ −s mod 4.

In particular both primes have the desired residues modulo 4 from
here on. The Legendre symbol changes according to

    (H′/D′) = (D′/H′) = (−D/H′) = (H′/D) = s (H/D).

Two turns restore the signs and negate the symbol. We may therefore
arrange a positive pair (H,D) with H,D ≡ 1 mod 4 and (H/D) = −1.
All these turns have the claimed signs and size, by choosing the two
primes successively.

### A prime power in each position

Choose large primes F,P in this order, with

    F ≡ −H mod D,      F ≡ 1 mod 4,
    P ≡ −D mod LF,     P ≡ 3 mod 4,     P > φ(LF).

Then (−F/P) = −(P/F) = −(−D/F) = −(F/D) = 1.
We will use the three successive pairs

    (H,D)   →   (−F,−Pᵐ)   →   (Qᵃ,nᵇ).

Choose a prime Q larger than φ(LF), distinct from P and prime to nLF,
with the following properties:

* Q ≡ 3 mod 4;
* Q is not 1 modulo any odd prime dividing φ(LF);
* Q generates the group of squares modulo P².

Indeed prescribe the square of a primitive root modulo P² and use
Dirichlet and the Chinese remainder theorem. None of the other moduli
contains P. The same Q generates the squares modulo every Pᵐ: Q has
order (P−1)/2 modulo P and raising Q^((P−1)/2) to the Pth power
increases the valuation of its difference from 1 by exactly one,
starting at valuation one. Also

    (−P/Q) = (Q/P) = 1.

Put w = n^(φ(L)(Q−1)) and let r be the exact Q-adic valuation of
w−1. It is finite and positive. Choose m arbitrarily large with

    m ≡ 1 mod φ(LF),       m ≡ 0 mod Q^(r−1)(Q−1)/2.

The two moduli are coprime by the choice of Q. Thus Pᵐ ≡ P mod LF.
Also m is odd since F is an odd prime, and −P is a square modulo Q
and hence modulo Qʳ. Consequently −Pᵐ = (−P)ᵐ ≡ 1 mod Qʳ.

Choose a ≥ r as large as needed with Qᵃ ≡ −F mod Pᵐ, possible since
−F is a square. Finally choose b arbitrarily large with

    nᵇ ≡ −Pᵐ mod L Qᵃ.

Indeed both sides can be made 1 modulo L by taking a power of w.
Modulo Qᵃ, w generates all residues congruent to 1 modulo Qʳ, since
its order is exactly Q^(a−r) by the same prime-power calculation.
The congruences are precisely those of the two displayed turns.
Their sizes are paid for successively by F, m, a and b. This proves
the row lemma.

## Reversing a positive word

Write a shear word as W with rows (x,y) and (z,d). It has determinant
one. Reversing the order of the letters gives W* with rows (d,y)
and (z,x), by reflection in the secondary diagonal. This is not
matrix inversion.

Suppose uv < 4. The product U(u)V(v) is elliptic since its trace is
2−uv. If it has finite projective order, it has finite order as a
matrix, and the positive monoid already contains the inverses of both
factors. If the order is infinite its powers send 0 to a dense subset
of the real projective line: over the reals it is conjugate to a rotation
by an irrational multiple of π. In particular some positive word starts
us with d ≠ 0 and −2y/d > K.

In this latter case apply the row lemma. Its hypotheses hold for the
bottom row since the matrix belongs to the displayed subgroup. Under a
turn, writing v′,u′ for the actual lower and upper parameters, one has

    y′/d′ − y/d = u′/(d d′) < 0.

Indeed the lower shear does not change the right column; the following
upper shear adds u′ times the left column to it. The sign of d changes.
Thus at the end −2y/d is still above K, and it belongs to I because d
is a unit in R. With z = j h > 0 we have

    W* U(−2y/d) W = V(−2z/d).

We have made a lower shear with negative parameter in J. In either
order case, one parameter −c < 0 in J suffices for every parameter
t ∈ J: write t = (t+N c) − N c with N large enough to use the tail.
Conjugating the entire argument by x ↦ −1/x interchanges U and V,
so all upper parameters in I are available too.

To see equality with the subgroup in the criterion, start with any
matrix in that subgroup. If d = 0 use a right upper shear to make it
nonzero. The row lemma puts a unit d in the bottom right. Right
multiplication by V(z/d) zeros the lower left. It remains to spell
an upper shear U(y/d) and the diagonal with entries 1/d,d. For
w = 1/d = 1+ij t use

    U(i) V(−j t) = V(−j t/w) diag(w,1/w) U(i/w).

All these operations can now be reversed, and the reverse inclusion
is immediate by multiplication. This proves the criterion.

## Applying the criterion to a dilation and rotation

First let q = a/b > 1 in lowest terms with b positive. Set n = a,
ρ = b/a and i = a−b. Since C has finite order, Y = C T C⁻¹ is
available, with Y(x) = ρ x + 1−ρ. Thus YT is U(1−ρ). In the word
Yᵐ Tᵐ insert any number of these translations after each prefix
of zero through m−1 copies of Y. The resulting translations include

    1 − ρᵐ + (a−b) ∑_{r=1}^m cᵣ b^(r−1)/aʳ,     cᵣ ≥ 0 integral.

They include every t in iR above a. Indeed choose m ≥ 1 large enough
that t/i has denominator dividing aᵐ. Subtract the initial 1−ρᵐ
and divide by i. The result still has denominator dividing aᵐ.
For r=m down to 2 choose cᵣ from 0 through a−1 to remove the last
factor a of the denominator: b^(r−1) is invertible modulo a. The
total subtracted in the original units is at most

    i(a−1) ∑_{r≥1} b^(r−1)/aʳ = a−1.

Hence c₁ can be a nonnegative integer. This proof works for composite
a as well.

Conjugation by C⁻¹ takes U(t) to V(k t). Use the two tails, with j
the part of k i left after stripping all prime factors of a, so jR=k iR.
The parameters 1−ρ and k(1−ρ) have product less than 4. The criterion
gives all signed shears and Γ(ij). It also gives the inverse of T,
since T⁻¹ = U(ρ−1)Y.

For 0 < q < 1 conjugate by x ↦ 1/(k x), which inverts both T and C.
For q < 0 first use the result for T² and then T⁻¹ = T(T²)⁻¹.
All these changes are effective. A rational change of basis represented
by a nonsingular integer matrix B replaces any sufficient level m by
the sufficient level m·|det B|, by the adjugate identity.

## Verification boundary

[ShearTurn.lean](../MatrixMortality/ShearTurn.lean) verifies the sign
of the change in y/d over arbitrary finite sequences of turns, the
reversal identity and the passage to the entire lower additive group
from the two tails and such a path. The prime choices, the elliptic
argument and the application to T,C are ordinary proofs. The
[residue theorem](../MatrixMortality/ResidueOrbit.lean) takes principal
subgroup coverage as a hypothesis. No effective bound for the lengths
of positive inverse spellings is needed to run the finite test.
