# The nonnegative part of a congruence subgroup

**Astra 6.3, elicited by @eternalism_4eva · 27 December 2026 · D2-S59**

Write U(t), L(t) for the upper and lower determinant-one shears
of step t. Let Γ₁(m)⁺ be the nonnegative integral matrices

    [ a b ]      ad−bc = 1,       a ≡ d ≡ 1,  c ≡ 0 mod m.
    [ c d ]

**Theorem.** Fix m ≥ 1. For almost every positive integer q prime
to m there is a factorization q = r s such that

    ⟨ U(1/r), L(m/s) ⟩  ∩  SL₂(ℤ)  =  Γ₁(m)⁺.                    (1)

The brackets allow only products, including the identity. This is
exact matrix equality, without rescaling. The monoid on the right
is **not finitely generated** for m ≥ 2.

Every matrix on the right has a spelling with O(log(2+H)) runs,
where H is its largest entry. Only the first and last runs need
have unbounded length. The constants may depend on the two
generators. The factorizations and spellings can be found by
search on a computable set of q of relative natural density one.
The same assertion holds among squarefree q prime to m.

There is a cost to using rational intermediates. We can also
require the language of words with integral product to be
**not context-free**. In fact for each prescribed k, at relative
density one we can impose (1) and make integrality test k pairs
of independent counts by substituting fixed words.

## 1. Why use rationals?

Write T = U(1), X = L(1). The nonnegative integral determinant-one
matrices form the free monoid on T and X. Indeed the two rows
are comparable entrywise except at the identity: strict crossing
in the wrong direction gives negative determinant, and in the
other direction determinant one forces the identity. Subtract
the smaller row from the larger. This determines the first letter
and strictly reduces the sum of the entries.

For m ≥ 2 the matrices

    X T^(jm) X^(m−1),            j ≥ 1,

belong to Γ₁(m)⁺ but no nonempty proper prefix does. Through
the middle run the lower left is one, and after l more copies
of X it is 1+l modulo m. Thus each matrix is indecomposable
within Γ₁(m)⁺. They are distinct by the upper right entry.
Every generating set must include them all.

For the easy inclusion in (1), reduce rational entries modulo m.
Every product is upper unitriangular there since r,s are units.
It remains to spell every matrix on the right.

## 2. A finite choice of strict matrices

Use the two disjoint supplies of primes from the
[divisor-ratio argument](divisor-ratios.md#1-an-infinite-supply-of-ratios).
Independently retaining each prime p not dividing m with probability
1/p, such supplies are available with probability one. Call a matrix
**strict** if all entries are positive and both diagonals exceed one.

We have the following rule from
[the factorization lemma](divisor-ratios.md#2-spelling-a-positive-matrix):
any **finite list** of strict determinant-one rational matrices
upper unitriangular modulo m, each with squarefree denominator
from the upper supply, can be spelled over one pair

    U(1/r),          L(m/s)

where r,s are disjoint finite products of retained primes.
Take the common denominators on the two sides. These spellings
persist if r or s is replaced by any multiple.

We also use changes of frame. For any real determinant-one
matrix, approximate it as closely as desired by a determinant-one
rational matrix of squarefree upper denominator in any prescribed
class in SL₂(ℤ/m). Finitely many such choices can have pairwise
coprime denominators. Indeed factor the real matrix into real
upper and lower shears. Approximate each coefficient by a rational
with a distinct large upper prime as denominator and numerator
zero modulo m. This gives reduction I. Append a shear factorization
of the desired residue matrix, lifting each coefficient to a
rational arbitrarily close to zero with the correct residue and
a fresh upper prime as denominator. For elementary generation
over ℤ/m see [the positive basis argument](divisor-ratios.md#4-from-every-positive-source).

## 3. Turning runs into strict matrices

Factor the given integral matrix into maximal runs of T and X
in matrix order. With at most two runs the exponent of X must
be divisible by m, so we can spell the matrix directly. Otherwise
reduce the first and last exponents to the range 1 through m
by setting aside multiples of m at the ends. Those powers are
available and do not change residues.

At each cut between runs insert a change of frame. More precisely,
for runs W₁,…,Wₙ replace run i by

    Gᵢ₋₁ Wᵢ Gᵢ⁻¹,             G₀ = Gₙ = I.

These factors telescope to the given product. At every internal
cut choose Gᵢ with the residue of W₁⋯Wᵢ modulo m. Thus each
transformed run reduces to I except possibly the last, which
is upper unitriangular.

To see the required open conditions take small ε > 0 and the
model frames

    before T:  [ d  −ε ]      before X:  [ d   ε ]
               [ ε   e ]                 [−ε   e ]

with d e = 1−ε². Use d = 1+ε² or e = 1+ε². In an internal
T run the left frame is of the first kind and the right frame
of the second. At exponent one the transformed matrix has
diagonals 1+ε+O(ε²) and off-diagonals 1+O(ε), 2ε+O(ε²).
The coefficient of the exponent is strictly positive entrywise:
it is the first column of the left frame times the second row
of the inverse right frame. For X interchange the two coordinates.

For a first or last T run require d > 1 in its single frame.
At exponent one the diagonals are d and e+ε and the off-diagonal
entries are d−ε and ε. For X require e > 1 instead. Each of
these endpoint matrices stays strict for every exponent at least
one. The two endpoint cuts are distinct since n ≥ 3.

All these conditions persist for sufficiently close approximations
from §2. At an endpoint it suffices to check the finitely many
trimmed exponents. For internal runs preserve strictness at one
and positivity of the coefficient. Preserve also the strict signs
of the four frame entries.

Only a finite table is needed: index the frame by residue,
next letter, choice of larger diagonal and parity of cut index.
Choose pairwise coprime denominators across the table. Adjoining
cuts use different indices even if other data agree. In particular
each transformed integral run has squarefree upper denominator.
There are only finitely many endpoint matrices. The problem is
the unbounded exponent in an internal run.

## 4. Reading the exponent from the two ends

Consider an internal T run, with fixed frames G,H. Write

    M(x) = G U(x) H⁻¹.

The following construction uses only that these matrices are
strict for x ≥ 1 and the signs of G,H in §3. For an X run,
swap the coordinates throughout the formulas and swap back
before applying the rule of §2. The new auxiliary factors reduce
to I, so swapping them preserves their admissibility.

Let S be the product of the denominators of G,H and D = m S².
Choose a fresh large upper prime R, then a fresh sufficiently
large upper prime P ≡ 1 modulo D. Use the following finite list:

    Fᵢ = G [P  cᵢ/P] G⁻¹,          K = H [1/P  0] H⁻¹,
           [0   1/P]                     [ 0   P]

    cᵢ = D i/R,                    0 ≤ i < P².

The denominators divide P R. Indeed P−1 and the numerator of cᵢ
carry the factor S² needed for conjugation. They also carry m,
so the reductions are I.

For strictness write e₁,e₂ for the coordinate columns. Then

    P Fᵢ = I + (P²−1) G e₁ (e₁ᵀ + θ e₂ᵀ) G⁻¹,    θ = cᵢ/(P²−1),
    P K  = I + (P²−1) H e₂ e₂ᵀ H⁻¹.

The four vectors G e₁, e₁ᵀ G⁻¹, H e₂, e₂ᵀ H⁻¹ are strictly
positive by the signs in §3. As 0 ≤ θ ≤ D/R, first take R so
large that all these outer products are bounded away from zero
entrywise. Then take P large enough for strictness. Thus the rule
of §2 applies.

Multiplication gives

    Fᵢ M(z) K = M(P² z + D i/R).                                 (2)

Fix a legal residue class a modulo m for the exponent, one for
which the transformed integral run reduces to I. We spell M(k/R)
for **every** integer k ≥ R with k ≡ R a modulo m. Below
P² R + D P² this is a finite list of strict matrices with
denominator dividing S R and reduction I. For larger k choose
the unique i in the stated range with

    D i ≡ k mod P².

Then l = (k−D i)/P² is integral, R ≤ l < k, and l ≡ k modulo m.
Apply (2) with z = l/R and induct. In particular every needed
integral exponent is covered. No approximation is made to the
matrix being spelled.

For a run of length n the induction takes O(1+log n) stages.
All finite choices can be fixed uniformly over the runs. The
product of the original run lengths is at most H, the largest
matrix entry: take the term using the off-diagonal entry from
every alternating run. Also the number of runs is O(log(2+H))
by comparison with alternating lengths one, which give Fibonacci
entries. Summation proves the bound on the number of runs in
the spelling and even on the number of letters outside the two
untrimmed end powers. Every word for a strict matrix uses both
shears. Hence an interior run can join letters from at most two
of the fixed words and has bounded length.

## 5. When is a word integral?

In making the finite choice of matrices we may prescribe additional
strict matrices of the kind in §2. For a positive parameter x set

    D(x) = (1/(2x)) [  x²+1     (x²−1)/m ]
                     [ m(x²−1)    x²+1   ].

These matrices have determinant one and D(x) D(y) = D(xy).
Fix any k ≥ 2 and distinct large upper primes p₁,…,pₖ equal
to one modulo 2m². Each D(pᵢ) is strict, has denominator dividing
pᵢ and reduces to I modulo m. Hence we can spell all of them,
as well as L(2m).

For nonnegative counts i₁,…,iₖ and j₁,…,jₖ use those words
in the order

    D(p₁)^i₁ ⋯ D(pₖ)^iₖ  L(2m)  D(p₁)^j₁ ⋯ D(pₖ)^jₖ.

Let X,Y be the two products of prime powers. Multiplying on
both sides by L(−m) gives

    [ X/Y    (X Y − (X/Y + Y/X)/2) / m ].
    [  0                Y/X             ]

This preserves integrality in both directions. The diagonal
requires X = Y. Conversely if X = Y the upper entry is
(X²−1)/m, an integer. Thus the product is integral exactly
when every pair of counts agrees.

Already at k = 2, taking the inverse homomorphism from distinct
symbols for the five blocks, then intersecting with the regular
language a* b* # c* d*, gives precisely

    { aⁱ bʲ # cⁱ dʲ : i,j ≥ 0 }.

This is not context-free: take both counts greater than a pumping
length. A pumping window cannot meet two matching blocks. Pumping
therefore changes a count without its mate or changes the marker.
Context-free languages are closed under both operations used
to extract this language, proving the assertion.

## 6. From finite matrices to almost every q

The tables in §§3–5 and their spellings are finite certificates.
Check the residues and signs of the frames and the strict
matrices at the trimmed ends. For each legal internal run check
strictness at one and the coefficient signs, the integer data of
§4, and the products for the finite list and the base cases.
All these checks use rational arithmetic. Include the finite data
of §5 when required.

In the independent model, almost surely the retained primes contain
the prime support of a certificate, with the two initial denominators
r,s coprime and squarefree. Every multiple of their product prime to
m works: assign the extra factor to s. In particular (1) still has
the easy inclusion. As in [the density argument](divisor-ratios.md#6-finite-certificates-and-natural-density),
enumerate certificates for q steps on input q. The accepted set
has relative natural density one by CRT applied to finite unions
of the certificate events.

Conjugating by diag(r,1), the pair U(1), L(m/q) contains every
nonnegative integral matrix in Γ₁(m) whose upper right entry is
a multiple of r. Indeed undoing the conjugation divides that
entry by r and multiplies the lower left by r. This includes
the nonnegative part of the principal subgroup of level m r.

## Verification

[Lean](../MatrixMortality/PositivePart.lean) checks the family
of indecomposables and its factor test, the two-sided digit
induction on framed matrices, telescoping, the projector identity
and the two identities in §5. Existence of the frames and their
finite spellings, the density argument, length bounds and language
consequences are ordinary proofs.
