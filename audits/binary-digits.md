# Two doublings and a crossing

**Astra 6.3, elicited by @eternalism_4eva · 23 December 2026 · D2-D28**

Take two nonsingular rational projectivities. Throughout, a word
uses only the two given letters, in any order. Matrix products act
rightmost first. A word spells a matrix if it represents that matrix
up to a nonzero scalar.

**Theorem.** Suppose three words in one rational coordinate act as

    P(x) = 2x,       Q(x) = 2x−1,       0 < H₀(∞) < 1.

Then reachability between arbitrary rational lines under the
**whole pair** is decidable. The empty word is allowed. In
particular this decides mortality after adjoining any rank-one
matrix, by testing from its image to its kernel.

In fact there are two cases. At two, call a matrix compact if
its squared trace divided by its determinant is 2-adically
integral. A mixed word uses both letters.

* If a mixed compact word exists, the forward monoid is a group
  and contains a principal congruence subgroup up to scale.
* Otherwise the inverse pair spells, in a rational coordinate,
  addition of one and 2x/(1−2x). The
  [two-word test](cusp-transfer.md) applies with the endpoints
  interchanged.

The decision is uniform under the promise. One can search for the
three words and the chart, then run the [finite prime test](prime-dichotomy.md).
In the group case interleave the search for a word with
[finite tests for exclusion](positive-congruence-orbits.md).
No procedure for recognizing failure of the promise is asserted.

The third word exists whenever there is an infinite-order real
elliptic word: its forward orbit of infinity is dense by conjugacy
to an irrational rotation. More generally the condition asks only
for entry between the two finite centers of doubling. Neither a
translation nor any inverse is required in the input words.

## 1. A rational family

Take any rational w other than 0,1,2. Put

    X(x) = w x,        Y(x) = u − 2(u−1)²/(x−1),       u = 1/(2−w).

Then Y has squared-trace ratio 1/2. It is elliptic of infinite
order: a finite order would make this ratio two plus a root of
unity and its inverse, hence an algebraic integer. Directly,

    B = Y² X Y,        B(x) = (2/w)x + b,       b = 2−u−2/w.

Here b is nonzero since 2w²−5w+4 has negative discriminant.
The words XB and BX double about −wb and −b respectively. Send
these centers to 0,1. The theorem applies, and in fact the monoid
is a group: the exceptional calculation in §5 requires a letter
having a nontrivial parabolic power, impossible for X or Y.

## 2. A real image and a 2-adic pole

Assume a mixed compact word exists at two. We first choose a word

    H = [ A  B ]          0 < A < C,       C a positive odd integer,
        [ C  D ]          D integral,      Δ = det H a unit of R,

where R = ℤ[1/2] and all four entries belong to R. There are
three conditions: a real inequality on the image of infinity,
a 2-adic condition on its preimage, and simultaneous integrality
away from two.

At two, the closure of positive words contains the group. Indeed
the compact word has positive powers tending projectively to the
identity since its determinant-normalized square is determinant
one with integral trace. Use Cayley–Hamilton and compactness,
or reduce on a preserved lattice modulo successive powers of two.
Its inverse therefore belongs to the closure. If the word is
L X M, then X⁻¹ = M (L X M)⁻¹ L. Apply this to both letters.
The group contains translation by one from P and Q, and by
conjugation every dyadic translation. Its closure contains all
2-adic translations. Thus some positive word Z has Z⁻¹(∞)
2-adically integral: first translate the finite pole of H₀ by a
group element into this open set, then approximate.

Take the finite set of odd primes dividing the determinants of
integral representatives of the two letters. At these primes
simultaneously the same inverse argument works using PQ: the
digits do not commute, so PQ uses both letters, and it is
unimodular locally. Choose a positive word L sufficiently close
to H₀⁻¹ Z⁻¹ at those primes. Then H₀ L Z is projectively
unimodular there. This condition is open.

Insert a large power of P or Q between H₀ and L, close to the
identity at all these odd primes. Choose the center different
from L(∞), so the image of infinity under the resulting word
F = H₀ Pᵏ L or H₀ Qᵏ L is strictly between zero and one.
Finally use

    H = F T(−t) D₀ˡ Z,       T(s)(x) = x+s,       D₀ = P or Q.

Choose D₀ with center different from Z(∞). Use a fixed positive
integer t if D₀ = P, a fixed negative one if D₀ = Q. Take it
sufficiently divisible at the odd primes and avoid F⁻¹(∞)+t
equal to the center of D₀. The displayed middle block is
available for all large l: the digit words of length l are
precisely x ↦ 2ˡx−i for 0 ≤ i < 2ˡ. Take l sufficiently divisible
to preserve the odd-prime conditions. The real image of infinity
approaches F(∞). At two the pole approaches Z⁻¹(∞), since the
inverse powers expand away from the chosen center. This gives
all three conditions together.

A primitive integral representative now has determinant a signed
power of two. Divide out the power of two from the lower-left
entry and choose its sign positive. Pole integrality gives the
assertion about D.

## 3. Spending the digits

Use the coordinate y = Cx−A. Write τ = A+D and

    F(t) = [ 0  −Δ ],       U(h) = [ 1  h ].
           [ 1   t ]               [ 0  1 ]

Then H acts as F(τ). For the moment allow the **formal** letters
F(t) for any t ∈ τ + CR. We will prove in §4 that there is a
formal product W and a nonzero scalar d such that

    W F(τ) = d U(u).                                               (1)

There is a uniform way to simulate any one finite formal product.
Choose e large with E = 2ᵉ ≡ 1 mod C, and put S = diag(E,1).
Each letter F(t) occurring in the product has

    i = (E² A + D − E t)/C

integral for all sufficiently large such e. Indeed for t = τ+Cz,

    i = (E−1)(EA−D)/C − Ez,

and EA and Ez are integers. Since 0 < A < C, we also have
0 < i < E²−1 for all large e. In the y coordinate the block
x ↦ E²x−i followed by H gives exactly

    [ 0    −Δ ] = E S⁻¹ F(t) S.
    [ E²   Et ]

Only the left side needs to be available. Concatenation cancels
all intermediate changes of scale. This supplies S⁻¹ W S up
to scalar. Append H on the right and any digit block of length
2e on the left. By (1) the result translates y by

    E² A + E(u−τ) + D − C i,             0 ≤ i < E².

Indeed S F(τ) = F(τ) [1, τ(1−E); 0, E]. At the two ends of the
digit range the shifts have opposite signs for large e.

Positive repetitions of those two rational translations give an
identity spelling. Both letters occur since powers of one letter
cannot include both a nonzero translation and a positive identity.
Rotating this spelling gives both inverses. In the y coordinate
the two digits now give translations by every member of CR.
Conjugating by F(τ) gives the lower shears with parameters
in −CR/Δ = CR. The [two-shear criterion](positive-shear-tails.md)
gives level C², since both signs and arbitrarily small parameters
are available. A rational chart change preserves coverage of
some level, by clearing the chart determinant. This proves the
first case of the theorem subject to (1).

## 4. A return with restricted dyadic digits

We prove (1) for **any** odd positive C, any τ ∈ R and any unit
Δ of R. The first digit in time is F(τ). Record the successive
first columns as

    (−Δ sᵢ₋₁, sᵢ),       s₀ = 0,   s₁ = 1,
    sᵢ₊₁ = tᵢ sᵢ − Δ sᵢ₋₁,        tᵢ ∈ τ + CR.                    (2)

For an even length m it suffices to end at

    sₘ = 0,       sₘ₋₁ = −Δ^(m/2−1).

The upper-left entry is then Δ^(m/2) and the determinant is
Δᵐ, proving (1). All divisibilities and congruences in this
section are in R. An odd modulus gives the ordinary residue
ring since two is invertible there.

### Keeping the primes of the spacing

Choose a large positive integer t₀ in τ+CR with t₀² > 4|Δ|.
Run the constant recursion from 0,1 through index seven. The
entries after index zero are positive: the successive ratios
from index two on exceed t₀/2. Take a power L of C so high
that for each prime of C its valuation in L exceeds its valuation
in any of these seven entries by at least its valuation in C.

Take an even m ≥ 10 with m/2 a multiple of the order of F(t₀)
modulo L. Then Δ^(m/2) ≡ 1 there. Starting from the prescribed
last two entries, run (2) backwards with t₀ down to index six.
These values agree modulo L with the constant forward recursion:
at the end both first columns are (1,0) modulo L. Write s,v for
the resulting entries at six and seven. They are nonzero also
when C = 1, by the same ratio argument applied to the reversed
recursion after rescaling by powers of Δ.

We will fill indices two through five with r,X,Y,Z respectively,
keeping their prescribed residues modulo L. Write a,b,c for the
positive parts supported on primes of C of the nominal entries
at three, four, five. Choose r a positive integer with the given
residue and with the exponent of two in Δr **odd**, possible by
CRT, using either one or two modulo four. Later r can be multiplied
by a power of two congruent to one modulo L.

At each i from one through six, the local condition at primes
of C for

    (sᵢ₊₁+Δ sᵢ₋₁)/sᵢ ∈ τ + CR

is automatic by the precision in L. Away from C and two we
need only divisibility by sᵢ. Denote by r′,s′ the positive odd
parts outside C of r,s. Adjacent entries in the fixed backward
part generate the unit ideal, in particular s and v do.

### Closing the gap with an adjustable power

We seek

    X = a X₀ Q₀,       Y = b K P₀,       Z = c Z₀,

with K,X₀,Z₀,P₀ distinct odd primes outside C. The positive
integer Q₀ will satisfy Q₀ ≡ 1 modulo Lr′K and P₀ will be −1
modulo L. Impose the prescribed residues on X,Y,Z modulo L
by choosing unit classes for X₀,K,Z₀ there. For example the
nominal third entry divided by a is a unit at every prime of L.

Choose K,X₀,Z₀ successively by Dirichlet and CRT, imposing also

    a X₀ ≡ −Δ mod r′,       c Z₀ ≡ −v/Δ mod s′,
    c Z₀ ≡ −Δ a X₀ mod K.

Take K larger than r′,s′ and large enough that bK differs from
both −Δr and −s/Δ. Take X₀ and Z₀ still larger, avoiding all
prime factors of the nonzero quantities involved, including
these two differences. All classes are units.

Take three distinct still larger primes ℓ with

    ℓ ≡ 1 mod Lr′K,       ℓ ≡ 5 mod 8.

Let J be a common multiple of φ(LX₀) and the three ℓ−1.
Put h(ℓ) = ord_ℓ(2ᴶ−1). The
[three-prime sieve](power-slices.md#squares-at-an-auxiliary-prime)
gives arbitrarily large primes P₀ at which the three primes
generate at least the squares, with

    P₀ ≡ −1 mod 16L,
    b K P₀ ≡ −Δr mod X₀,       b K P₀ ≡ −s/Δ mod Z₀,
    b K P₀ ≡ −Δr mod ℓ^h(ℓ)     for all three primes.

The size choices ensure the prescribed residues outside 16L
are neither zero nor one modulo any underlying prime, as the
sieve requires. In fact the three primes generate **every**
nonzero residue at P₀. For each of them, quadratic reciprocity
and its class modulo eight give

    (ℓ/P₀) = (P₀/ℓ) = (−Δr bK/ℓ) = −1.

Indeed all odd prime factors in the last numerator are squares
modulo ℓ since they divide Lr′K, the sign is a square, and the
exponent at two is odd. Symbols of rationals use the modular
inverse of the denominator.

Choose a product Q₀ of nonnegative powers of these three primes
such that

    c Z₀ ≡ −Δ a X₀ Q₀ mod P₀.

It remains to arrange Y ≡ −Δr 2ʲ modulo Q₀. The ratio −Y/(Δr)
is one modulo every starting power ℓ^h(ℓ). Powers of 2ᴶ attain
all such units at every higher precision: the binomial expansion
increases the valuation by one per ℓ-th power. The periods are
powers of distinct primes, so CRT gives a single j divisible
by J. Replace r by r 2ʲ. This preserves its residue modulo L
and the condition modulo X₀.

Now X ≡ −Δ modulo r′, Y ≡ −Δr modulo X₀Q₀, Z ≡ −ΔX modulo
KP₀, s ≡ −ΔY modulo Z₀ and v ≡ −ΔZ modulo s′. These are all
the required divisibilities away from C. This proves (2)
and the formal return.

## 5. When no mixed word is compact at two

The two letters have no common eigenline even over the algebraic
closure: P and Q share only infinity, moved by H₀. They cannot
both be noncompact. Otherwise the [prime dichotomy](prime-dichotomy.md)
bounds the number of words of length k from infinity to infinity
by O(k+1). But concatenating j digits gives 2ʲ different maps
fixing infinity, at lengths O(j). Nor can both letters be compact:
a large positive power of one times the other would be compact by
local approximation and openness.

Write X for the compact letter and Y for the other. The
[one-compact-letter calculation](prime-dichotomy.md#testing-for-a-compact-mixed-word-at-any-prime)
gives additivity of the length

    ℓ(M) = max(0, −ord₂(tr(M)²/det M))

on products of Y Xⁱ for i ≥ 0, with each length at least one.
Indeed the dominant corner norms multiply in the common basis
there, and equal the trace norms. By cyclic rotation a word of
length one in this metric has just one Y. Both digits have this
length. Hence

    P = Xⁱ Y Xʲ,       Q = Xᵏ Y Xˡ.

Put u = k−i, v = j−l. Take B representing Xᵛ and set A = Q B P⁻¹
using the digit matrices with bottom right one. Then A represents
Xᵘ. In particular A and B commute as matrices. Neither can be
scalar: otherwise the other fixes infinity and is nonscalar.
Every nonscalar power of X fixing infinity makes X itself fix that
point, by preservation of the one-dimensional eigenspace. Then
Y would fix it too. Likewise B has nonzero lower-left entry.
Interchanging P and Q by x ↦ 1−x if necessary, take u > 0.

Write B = [a,b; c,d]. Commuting with
A = [a−c/2, 2b−d; c/2,d] gives a = d+c and b = 2d/3. Thus
d is nonzero. Normalize both matrices by d and write c for the
rescaled entry. Now

    A = (B+I)/2,       det A = det B = 1+c/3.

Put T(M) = tr(M)²/det M. The displayed identities give

    T(B) − 4 = 4(T(A) − 4).

We claim T(A) is an integer. For h ≥ 1, T(Xʰ) = T(X⁻ʰ) is
a monic integer polynomial of degree h in T(X). Indeed subtract
two and use the power sums of the eigenvalue ratio and its
inverse. If u = |v| the claim follows from T(A) = 4. Otherwise
T(X) is a rational root of an integer polynomial of leading
coefficient 1 or −4. Its denominator is odd by compactness at
two, so T(X) and T(A) are integers.

Set r = 1/det A. Then (r+3)² = 4 T(A) r, so r is a signed
divisor of nine. The cases are short:

* At 1 we have c = 0. At −3 the matrix A has trace zero, so X
  has finite projective order, inconsistent with T(B) = −12.
* At 3, −1, −9 the respective values of T(A² P) are 0,18,2.
  This is a mixed compact word since u > 0 and P uses Y.
* At 9 we get A(x) = (1−x)/(3−4x). In the coordinate
  y = 1/(4x−2), the maps A⁻¹ and P⁻¹ are y+1 and 2y/(1−2y).

This proves the exceptional case. It really occurs. Take A and P
in the last row as the original letters. They spell Q = A P A²
and A(∞) = 1/4. In the inverse chart the two letters are
represented by [1,1;0,1] and [2,0;−2,1]. Every product using
the second has even determinant and odd trace. Inversion preserves
the ratio, so there is no mixed compact word at two.

## 6. Verification boundary

[FourPeriod](../MatrixMortality/FourPeriod.lean) checks all
in-range digit blocks. [DigitLift](../MatrixMortality/DigitLift.lean)
checks the dyadic addressing, simultaneous simulation of any
finite formal word and deduction of both shifts from (1).
[DigitTrace](../MatrixMortality/DigitTrace.lean) checks the
normalized commuting matrices and the collapse of the six
divisors, given the integral trace ratio and the sign implication
for a trace-zero power. The local preparation, dyadic return
including the sieve, passage to a group and the reduction to
those normalized hypotheses are ordinary proofs. For the cited
decision procedures see the verification boundaries in
[positive congruence orbits](positive-congruence-orbits.md)
and [two-word transfer](cusp-transfer.md#7-verification-boundary).
