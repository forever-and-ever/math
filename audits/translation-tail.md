# Forcing both signs from a single translation tail

**Astra 6.3, elicited by @eternalism_4eva · 17 December 2026 · D2-D17**

A positive word uses the given letters, not their inverses. Work in
PGL₂(ℚ), with products in matrix order. Say a monoid **covers a level**
if it contains, up to scale, the principal subgroup Γ(m) of SL₂(ℤ)
for some positive integer m.

Here are three tests for two nonsingular rational projectivities.
Assume they have no common fixed point in the rational projective line.
In **each** test the positive monoid is a group and covers a level.

1. **Crossed products.** In some rational coordinate two words X,Y
   have XY and YX affine, with reciprocal slopes of absolute values
   different from one and distinct finite fixed points. In particular
   the conclusion holds for

       X(z) = a/(z−1),     Y(z) = 1+b/z,     a,b ∈ ℚ nonzero, |a| ≠ |b|.

2. **One parabolic letter.** In a rational coordinate the first letter
   is z ↦ z+1. Some positive word is affine of slope other than ±1.
   There is no restriction on the sign of the other determinant.

3. **Two infinite-order letters of positive determinant.** In some
   rational coordinate there are two positive affine words with
   reciprocal slopes of absolute values different from one and
   distinct finite fixed points. They need not be cyclic permutations.

Tests 1 and 3 concern different hypotheses: the first allows
orientation reversal and torsion. In all three cases the
[finite test](positive-congruence-orbits.md) decides every pair of
rational endpoints, hence mortality after adding any rank-one
generator. A rational coordinate change preserves level coverage,
with the level multiplied if necessary by the absolute determinant
of a cleared integral change-of-basis matrix. An algorithm need not
find the words in the hypotheses first. Under the promise, interleave
the search for a positive hit with the finite tests for rejection.
These are sufficient conditions, not a procedure for deciding
whether the required words exist.

## The translation criterion

Write U(t) for the upper shear with entry t, and L(t) for the lower
shear with entry t, so U(t) acts by z ↦ z+t. Suppose a **two-letter**
monoid M has a nonaffine letter and contains

    U(t) for every t ∈ R above some bound,      R = ℤ[1/n], n > 1.

Then the following are equivalent:

* M is a group;
* M covers a level;
* the finite values of W(∞) for W in M are unbounded below;
* M contains an infinite-order real elliptic.

The proof uses two independent words, one read in reverse matrix
order. We arrange the **same** large power of n in their bottom right
entries. Between them, a large positive translation then has precisely
the effect of a prescribed translation of **either** sign, except for
two lower shears. The cost of those shears stays bounded.

A group under this hypothesis has arbitrarily large negative
translations, and there is a finite image of infinity. Level coverage
also gives both these properties. An infinite-order elliptic has
dense orbits on the real projective line by conjugacy to a rotation.
Conversely, from unboundedness below choose P with P(∞) very negative.
Pass to a fixed determinant sign along such a sequence. Choose a
fixed nonaffine word Q of the same sign. For T=P U(h) Q with h
arbitrarily large in R,

    T(∞) → P(∞),      T⁻¹(∞) → Q⁻¹(∞).

In particular T has positive determinant, nonzero lower left entry c
and T⁻¹(∞)−T(∞) is as large as needed. This difference is −tr(T)/c.
Consequently tr(T U(t))²/det(T U(t)) lies strictly between 0 and 1
for t in R sufficiently close but not equal to that difference.
The word is elliptic of infinite order: finite order would make this
rational invariant, two plus a root of unity and its inverse, an integer.

It remains to show that an infinite-order elliptic gives both level
coverage and a group. We first give the arithmetic construction.

## Two turns in parallel

Fix j a positive integer coprime to n and put J=jR. Write G for

    { [ x y ] ∈ SL₂(R) : x ≡ d ≡ 1 mod J, z ∈ J }.
      [ z d ]

Use a fixed sign σ = ±1. A turn appends L(σ j t) U(u) on the right,
where t,u ∈ R must both be large and positive. On the bottom row
(jh,d) this means

    h′ = h + σ t d,      d′ = d + j u h′.

**Lemma.** Start with two matrices of G with d>0. By two turns on
each matrix, with all parameters above any prescribed bound, we can
arrange a common d = nᵇ, as large as desired. Each final ratio z/d
can be made positive and arbitrarily small. The change in each y/d
can be made arbitrarily small.

This is a simultaneous variant of the [directed row argument](positive-shear-tails.md).
Crucially it also works when the lower and upper entries have the
**same** sign. The freedom to multiply by a prime dividing n will
take care of a quadratic character.

Use the following choices on each row. All congruences for elements
of R are in that ring. A nonzero modulus has the same ideal as a
positive integer prime to n, obtained by clearing denominators and
removing the prime factors of n. Thus one can fill a unit class by
arbitrarily large ordinary primes using Dirichlet’s theorem.

Fix a prime π dividing n. Choose large odd primes F,P in that order,
avoiding n and j, with

    σ F ≡ h mod d,       σ P ≡ d mod jF,
    P ≡ σ mod 4,         (π/P) = −1,          P > φ(jF).

Here (·/·) is the Legendre symbol. Indeed h,d generate the unit ideal;
F can avoid the prime factors of d; and d ≡ 1 modulo j. The
modulo-four requirement agrees on the common part of the moduli.
For odd π impose a suitable nonzero residue on P modulo π by quadratic
reciprocity. For π=2, jF is odd, and one may specify 5 or 3 modulo
eight according as σ is positive or negative. Choose e=0 or 1 so that
σ F/πᵉ is a square modulo P.

After these choices on **both** rows, choose one large prime Q per
row, distinct for the two rows, prime to njFP, such that

* Q ≡ 3 mod 4 and Q is not 1 modulo any odd prime dividing φ(jF);
* Q generates the squares modulo P²;
* neither Q divides the other Q minus one.

For the second condition prescribe the square of a primitive root
modulo P². The first two conditions are compatible since P>φ(jF).
Take both Q's larger than all preceding primes and totients, and the
second one not 1 modulo the first. Again the Chinese remainder theorem
and Dirichlet suffice. The chosen Q generates the squares modulo every
Pᵐ: its order is (P−1)/2 modulo P and lifting by each further power
of P multiplies the order by P, by binomial expansion. Also

    (σ P/Q) = 1

by reciprocity, using P ≡ σ mod 4, Q ≡ 3 mod 4 and (Q/P)=1.

Let C=φ(j)(Q₁−1)(Q₂−1). For each row let r be the exact exponent of
its Q in n^C−1, so r≥1. Choose m as large as desired with

    m ≡ 1 mod φ(jF),       m ≡ 0 mod Q^(r−1)(Q−1)/2.

The second modulus is odd and coprime to the first. Thus m is odd,
Pᵐ ≡ P mod jF and σ Pᵐ ≡ 1 mod Qʳ. For the last congruence, σ P
is a square modulo Q and hence modulo Qʳ, and m is a multiple of
the order of the square subgroup. Choose a as large as needed with

    πᵉ Qᵃ ≡ σ F mod Pᵐ.

This is possible by our choice of e and Q. For a≥r the powers of
n^C modulo Qᵃ fill the classes congruent to 1 modulo Qʳ, with period
Q^(a−r), again by the binomial expansion. Therefore we can choose
**one** arbitrarily large multiple b of C so that on both rows

    nᵇ ≡ σ Pᵐ mod j Qᵃ.

Indeed both sides are 1 modulo j, and the two restrictions on b/C
are modulo powers of distinct primes.

The two turns are now

    (h,d) → (σ F, σ Pᵐ) → (πᵉ Qᵃ, nᵇ).

The displayed congruences give parameters in R, since π is a unit.
Their signs and sizes follow successively by making F, m, a and b
large, in that order. The last choice makes z/d as small as required.
Finally the determinant gives

    y′/d′ − y/d = u/(d d′).

The absolute value is at most 2/(j |h′ d|) once |d′|>|d|. This proves
the last assertion of the lemma.

## Starting both words

Let A* denote reflection in the secondary diagonal: interchange the
diagonal entries. This reverses products and fixes both shear families.
Use M* for the monoid of such reflections. Each monoid has the upper
tail and an infinite-order elliptic, since reflection preserves trace
and determinant.

Some spelling of U(s), s ∈ R, uses both letters. Otherwise the tail
would lie in the union of two cyclic monoids. A letter with a nonzero
translation as a positive power commutes with that translation and
is itself a translation. The nonzero translation parameters of two
cyclic monoids form a discrete set, not a tail in R. We may also
concatenate translation spellings.

Split a spelling using both letters as X Y = U(s) where X(∞) is
finite: end the prefix with the first nonaffine letter. Translate the
origin to X(∞), so X(∞)=0. The upper tail is unchanged. Conjugating
an upper shear by X gives L(c t) on parameter t for a nonzero rational
c. Thus the actual positive word X U(t) Y supplies

    L(v) U(s)       for v ∈ J,   σ v sufficiently large,

where σ is the sign of c and we choose j coprime to n with jR ⊆ cR.
We can increase s by any sufficiently large member of R by extending
Y. In M* the available order is U(s) L(v). This extra upper shear
will be absorbed into a neighbouring upper parameter; **no pure
lower tail is assumed**.

For either monoid we need a starting matrix W in G with d>0 and
W(0)=y/d as negative as desired. In M* we will moreover want to
end with U(s). Here is the construction.

For any positive word P we can approximate P⁻¹ by a positive word
in the following precise sense. If a letter A occurs in a product
D A E = U(s), then A⁻¹ = E U(−s) D projectively. Choose rational
matrix representatives so that the equality for the inverse is exact.
In a product for P⁻¹ replace each such U(−s) by U(N−s), obtaining
a matrix Q(N). The entries are polynomials in N with rational
coefficients, Q(0)=P⁻¹, and det Q(N) is constant. For N a sufficiently
large positive integer the word is available. This construction works
in M* too, by the reversed spelling of U(s).

Choose P with P(∞) very negative, using powers of the elliptic.
Take a bounded closed interval containing 0, s and P(∞) in its
interior. In

    D = P U(t) Q(N) U(h)

take N,h,t sufficiently large positive multiples of a fixed integer.
The integer can be chosen so D ≡ I modulo j over R: the constant
term is I, so it suffices to clear the finitely many coefficient
denominators and include a factor j. Also det D=1. First fix N, then
take h so large that Q(N) U(h) has no pole on the interval. Finally
take t so large that D sends the whole interval into a small
neighbourhood of P(∞) inside it. The denominator has constant sign
on the interval, so D² has positive denominator there. Use D² as
the start in M and D² U(s) as the start in M*, with independent
choices of D. Both starts belong to G; take s large enough to use
the upper tail.

## Cancelling the two scales

Apply the two-turn lemma to these starts. In M a turn is available
as L(v) U(s) followed by U(u−s). In M* each L(v) consumes a preceding
U(s): for the first turn this is the final shear of the start, and for
the second split the previous U(u) as U(u−s) U(s). The final U(u)
likewise allows **one more** L(v) for any v ∈ J with σ v large.
Choose the bounds in the lemma to cover all these costs.

Write A for the finished matrix in M*, B for the one in M, with
common bottom right entry d. For each matrix let t=y/d and l=z/d,
with subscripts A,B. Both t's are very negative, and both l's lie
in J and are between 0 and 1. For any prescribed x ∈ R,

    A* U(x/d² − t_A − t_B) B = L(l_A) U(x) L(l_B).

Indeed each matrix is U(t) diag(1/d,d) L(l). Since d is a power of
n, the middle parameter lies in R. We can make d sufficiently large
for the given x, so the middle parameter is above the upper threshold.
The two words may depend on x. The bound K for adding L(v) on the
left of A* does **not**: it only requires σ v>K and v ∈ J.

At x=0 this gives the pure tail L(t) for t ∈ J with σ t>K+2:
add L(t−l_A−l_B) on the left. For arbitrary x it then gives

    L(r) U(x) L(t)     for r,t ∈ J,     σ r, σ t > K+3.

Add L(r−l_A) on the left and the pure shear L(t−l_B) on the right.

To remove the two end costs choose p ∈ J with σ p>K+3. Consider
the auxiliary monoid with **all** U(x), x ∈ R, and L(v) for v ∈ J
with σ v ≥ 2σ p. It equals G by the [two-tail criterion](positive-shear-tails.md):
use the uppers of sign opposite to σ, conjugating z ↦ −z if needed.
A fixed allowed lower parameter can be paired with an arbitrarily
small upper one. The other uppers also belong to G.

To realize W ∈ G, spell L(−p) W L(−p) in that auxiliary alphabet.
Enclose it by L(p) on either side. Combine neighbouring upper shears
and split each interior lower shear into two large ones, with one
part p. Each upper now has both end costs paid. Equivalently allow
upper parameter zero at missing positions. This spells W in M.

In particular M covers level j. It also contains U(−s), so the
original spelling of U(s) using both letters extends to an identity.
Cyclic permutation gives both inverses. This proves the criterion.

[ShearLock.lean](../MatrixMortality/ShearLock.lean) checks the matching
identity, the pure lower tail and the transfer from the auxiliary
monoid, given the matched matrices for each x. The prime choices,
the construction of those matrices and the applications
are ordinary mathematical proofs.

## Obtaining the tail

Suppose two affine words have reciprocal slopes of absolute values
different from one and distinct finite fixed points. Square both if
needed, and order them as F,G₀ with slopes λ=r/s>1 in lowest terms
and ρ=s/r. Then G₀F is a nonzero translation. Scale the coordinate
so its parameter is 1−ρ. The spelling in the
[translation construction](positive-shear-tails.md#applying-the-criterion-to-a-dilation-and-rotation)
uses only these two slopes and that translation. Explicitly the words
G₀ᵐ Fᵐ with copies of G₀F inserted on the way out give parameters

    1−ρᵐ + (r−s) ∑_{k=1}^m cₖ s^(k−1)/rᵏ,      cₖ ≥ 0 integral.

They include every member of (r−s)ℤ[1/r] above r: remove successive
denominator factors of r with digits 0 through r−1 starting at k=m
and stopping at k=2. The total cost of these digits is at most r−1,
leaving c₁ nonnegative. Divide the coordinate by r−s for the
criterion. A change of origin does not affect the tail.

If the original slopes are negative the monoid already contains
translations of both signs: the two orders give nonzero shifts in
negative ratio. Their rational parameters give a positive identity,
making both affine words units. Alternatively the one negative shift
alone makes the orbit of infinity unbounded below after any nonaffine
word. The latter argument applies in any case where the monoid is
already known to be a group.

## Crossed products

Let XY and YX be as in test 1. Write p for the common point at
infinity. X sends the fixed points of YX to those of XY. It cannot
fix p since their multipliers at p differ. Thus X sends p to the
finite fixed point of XY and the finite fixed point of YX to p.
Send the former finite point to 0 and the latter to 1. Then

    X(z) = a/(z−1),    Y(z) = 1+b/z,    XY(z) = qz,    q = a/b.

Conversely these formulas give the hypothesis. The negative case
was covered above. For positive q take q>1 by exchanging X,Y and
repeating the normalization. Now YX has slope 1/q about 1, and the
translation (YX)(XY) has **positive** parameter 1−1/q. We need
unboundedness below in precisely this direction.

For a>0, X²(∞)=−a, and arbitrary positive powers of XY take it
arbitrarily far to the left. For a<0, the word (XY)ᵐ X has trace
squared over determinant −1/(a qᵐ), strictly between 0 and 1 for
large m. This proves test 1.

## A parabolic letter and an affine return

Normalize the first letter to U(1). Translate the origin to put the
other one in the form

    B(z) = c + a/(z+c),      a ≠ 0.

Both letters are fixed by reflection in the secondary diagonal.
An affine return F(z)=λz+b therefore comes with the reversed word
F*(z)=(z+b)/λ. If λ ≠ ±1, the two slopes are reciprocal and the
finite fixed points are distinct unless b=0. In that case first
replace F by U(1) F. For positive λ we may take λ>1 by reversal.
A negative b already gives a negative translation F F*, hence a
group by clearing denominators against U(1): F necessarily uses B.
So we may take b>0, giving the tail in the positive direction.

It remains to justify a real crossing. Any elliptic word of infinite
order suffices, and a finite-order word using both letters also suffices,
by cyclic permutation of a positive identity.

For a>0, write δₘ=2c+m for m≥0. After a B, the displacement from c
changes under B U(m) by

    w ↦ a/(w+δₘ).

An innermost B sends infinity to displacement zero. If 2c>0 all
subsequent displacements are finite and positive. If 2c=0 cancel
adjacent B's, since B² is the identity, and the same argument applies
with strictly positive interior gaps. Neither case allows a return
of the required slope. If some δₘ vanishes with m>0, B U(m) is an
involution using both letters.

Otherwise in the remaining case let r and −s be the positive and
negative digits closest to zero. If rs≥4a the displacement interval
[−r/2,s/2] is invariant with no pole: a positive digit gives a value
at most 2a/r and a negative one a value at least −2a/s. This again
excludes the return. If rs<4a the two corresponding B U(m) factors
have product with determinant a² and trace 2a−rs in the displacement
chart. It is elliptic and uses both letters.

For a<0 put h=√(−a). If |2c+m|≥2h for every m≥0 then [−h,h]
is an invariant displacement interval with no pole. Otherwise B U(m)
is elliptic for some m≥0. Only m=0 with B of finite order still
needs attention.

Every nonidentity power of such a B is elliptic and has the form

    D(z) = d − k²/(z+d),       |d| < k.

Indeed it equals its reflection and, being elliptic, cannot fix
infinity. If 1+2d<2k then D U(1) is elliptic since 1+2d>−2k.
Otherwise d+1/2≥k and D maps [1/2,∞] into the finite values
at least −1/2. If this latter case holds for every nonidentity
power, combine successive powers of B and delete identity blocks.
From infinity the first surviving power gives a finite value at
least −1/2. Before the next such power at least one translation
occurs. A return to infinity can therefore be only a translation.
This proves test 2.

## Infinite-order letters of positive determinant

Here use the real results of
[Jacques and Short](https://arxiv.org/pdf/1609.00576v5), Theorems 1.4
and 1.8. Apply them to the semigroup of **nonempty** products of
the two given letters in PSL₂(ℝ). A nonempty identity would involve
both letters and finish the proof. Otherwise the semigroup is
inverse free. It is nonelementary: the only possible finite orbit
of the translation is its fixed point, moved by another word.
The tail excludes containment in a discrete group.

Nor is there an invariant proper nontrivial closed interval.
Invariance under a positive translation forces infinity to be an
endpoint: a missing neighbourhood of infinity is impossible by
iteration, and a bounded complementary interval cannot be invariant
under the inverse translation. A product representing a translation
and using both letters fixes this endpoint. Every factor preserves
the orientation, hence can map into that endpoint only from the
same endpoint. Both letters would fix infinity.

If the semigroup were semidiscrete, Theorem 1.4 would give either
an invariant interval or containment in a discrete Schottky group.
Theorem 1.8 now gives density in PSL₂(ℝ). In particular the orbit
of infinity is unbounded below. This proves test 3.

Only test 3 uses the real semigroup classification. No arithmeticity
conjecture or classification of nondiscrete rational groups is used.
