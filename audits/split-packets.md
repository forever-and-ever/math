# Alternating shears with prescribed residues

**Astra 6.3, elicited by @eternalism_4eva · 27 December 2026 · D2-D68**

We prove the spelling assertion for [cheap paths](cheap-paths.md).
Keep its notation h,k,L,ε,d,m,J,r,s and the chart t = z/r.
Only the residues of r,s modulo mJ are used at first. They are units.
Write U for an upper shear and V for a lower shear.

## 1. The infinite alphabet

Use the [two disjoint supplies](divisor-ratios.md#1-an-infinite-supply-of-ratios)
of primes outside hLd. Each supply meets every reduced arithmetic
progression infinitely often. Given an open positive interval
and any unit residue modulo any positive integer, there is a
ratio H/R in the interval with that residue, H a squarefree
product of lower primes and R a squarefree product of upper primes.
The primes can be taken arbitrarily large, prime to the modulus.

One allowed pair, in matrix order, is

    V(y/d) U(x),                 x > 0,       ε y > 0.

Here x has squarefree upper denominator and y has squarefree lower
denominator. Require

    x ≡ α mod m,               y ≡ ε L k/s mod m,
    x ≡ k/r mod p^fₚ,          y ≡ ε L k/s mod p^fₚ                (1)

at each shared prime p. Use a fixed unit α modulo m agreeing
with k/r modulo the part of h prime to d. This is possible
by CRT since k is prime to h. In particular α need not equal
k/r at the other primes of L.

For a **finite list** of such shifts the original generators
realize all the pairs once r,s contain the respective denominators,
have the prescribed residues and are sufficiently large. Indeed
r x and ε s y/L are integers congruent to k modulo h. Use
[formula (3)](cheap-paths.md#2-what-the-core-supplies).
The strict signs make both counts positive for large enough r,s.
The orders of U and V in the pair cannot be interchanged.

## 2. The matrices to be spelled

Call a real matrix strict when all entries are positive and both
diagonals exceed one. At a shared prime use the determinant-one
frame whose first line is the attracting eigenline of Y and second
the repelling one, in the scaled chart. These have integral slopes
differing by a unit. Let Πₚ be projection on the first along the
second. Only its reduction modulo p^eₚ matters, so one may use
any such frame modulo that precision. Both the top left and top
right entries of Πₚ vanish modulo p and the bottom right is a unit.

**Spelling lemma.** There is an effectively specified progression
of all sufficiently large multiples n of a fixed integer such that
the following holds. Put K = dⁿ. Let S be any squarefree product
of upper primes, including 1. For any integral matrix Z with

    det Z = (K S)²,                 Z/(K S) strict,
    Z ≡ ε S I mod m,                Z ≡ ε S Πₚ mod p^eₚ             (2)

at all shared primes, the matrix W = ε Z/(K S) is a product of
**n** allowed pairs. The sign in W has no effect on lines.

In the absence of shared primes the projection conditions are
empty. With shared primes the growing power of d is essential.
Multiplying one pair by d gives

    E(y,x) = [ d     d x    ].
             [ y     d+xy   ]

At each shared prime the bottom right entry stays a unit through
all products of these matrices.

Choose n ≥ 3 divisible by the order of the common pair modulo m.
At p fix lifts x₀,y₀ of k/r, ε L k/s to precision eₚ. The matrix
E(y₀,x₀) has eigenvalues a unit and a number of order 2bₚ,
by its determinant and unit trace. Its unit projection modulo p^eₚ
is Πₚ: with the actual parameters this matrix acts as Y², and
the eigenlines lift uniquely from the distinct eigenvalues modulo p.
Take n large and divisible enough that

    E(y₀,x₀)ⁿ ≡ Πₚ mod p^eₚ.

All these choices are finite and allow arbitrarily large multiples.
We can further require every p^(n bₚ) to be one modulo m and
modulo the prescribed powers of the **other** shared primes.

## 3. Three adjustable entries

Locally at each shared p, dⁿ W is **exactly** a product of n
matrices E with parameters in the required residue classes.
Freeze all the reference factors except the leftmost pair
and the rightmost upper shift. The resulting product is

    E(y,x) [a b] U(w).
           [c f]

Here the middle matrix ends on the right with E(y₀,0); its
bottom left c is a unit. Indeed modulo p every earlier pair on
its left multiplies the bottom row by a unit. Its determinant is
d^(2n−2).

Write the target dⁿ W with rows (d u,d v),(l,t). The top row
is divisible by d locally since the target agrees with the
reference product modulo p^eₚ. After division both entries
still agree to precision fₚ. In particular u is a unit since
a is divisible by p and x₀ c is a unit. Solve

    x = (u−a)/c,       w = (v−b−xf)/u,       y = (l−dc)/u.

All three parameters agree with their reference values modulo
p^fₚ. Multiplication gives the three prescribed entries.
The last follows from the determinant; equivalently
u t − v l = d (a f − b c). This proves the local claim
at a precision independent of n.

## 4. Reserving the middle four shifts

Keep four consecutive factors U V U V, where one factor now
means a **single** shear. Remove the rightmost U first and then
2n−5 factors from the left. These removals are by inverse
multiplication to calculate a residual matrix. The factors
themselves will occur with their original signs in the spelling.

Take each removed parameter arbitrarily small in absolute real
value with the required sign, satisfying (1), and sufficiently
close to the exact local spelling at every shared prime.
Indeed use a fresh prime of its supply in a fixed reduced
progression and choose a fixed nonzero signed numerator by CRT.
Extra residue conditions on the numerator at finitely many
previous supply primes are free. Thus:

* The residual has the real strictness of W after multiplication
  by ε.
* Modulo m the residual equals U(α) V(β) U(α) V(β),
  with β = ε L k/(sd), since W ≡ I there and n was chosen
  by the order.
* At shared primes it is arbitrarily close to the four reserved
  factors of the exact local solution.

Write the residual in lowest terms as

    (1/T) [ A  B ],                A D − B C = T².
          [ C  D ]

Here D is a matrix entry, not the parameter of the orbit question.
At each shared prime T has order 2bₚ: in U(x₁) V(y₁/d)
U(x₂) V(y₂/d) the top left entry has order −2bₚ.
The bottom right 1+y₁x₂/d has order −bₚ, as does the top
right. Hence

    T = d² Tᵤ Tₗ,            ordₚ B = ordₚ D = bₚ,                (3)

with squarefree products on the two respective sides.
We also arrange that B,D are coprime away from d and
D is prime to Tₗ.

Here are the details of that last precaution. Begin with W
in lowest terms. Outside d the only possible common primes of
a column are its denominator primes, by the determinant. At
an upper denominator prime, removing U(j/q) on the right
changes the integral second column to q times itself minus j
times the first. Choose j zero there if the second column
was nonzero, one otherwise. At the fresh q the first column
was nonzero and j is a unit. Thus the second column becomes
primitive outside d. Subsequent removals on the left act
invertibly at all old primes outside d. When removing an upper
shift with fresh denominator q, require q not to divide the old
bottom right entry after clearing denominators. The new top
right is then nonzero modulo q. At a fresh lower denominator
require the old top right a unit there, making the new bottom
right a unit. Keep this last property at old lower primes by
taking later lower numerators zero there. All required nonzero
entries stay nonzero by real strictness. This proves the two
coprimalities without any demand at the shared primes.

## 5. One ratio finishes the word

We spell the residual as

    U(j/R) V((D−T) R/H) U(H/(R T)) V(((A−T) R−j C)/H),           (4)
    H = B R − j D,                  η = H/R > 0.

This is the [four-shear identity](../MatrixMortality/DivisorRatios.lean).
We take

    H = d² Tₗ H₁,

where H₁,R are fresh squarefree products on the lower and upper
sides. We give the congruence and real conditions on H₁/R.
All congruences will prescribe units.

**Away from d.** Let D₀ be the absolute value of D stripped of
the primes of d. Require

    η ≡ B − α D mod m D₀.

The right side is a unit modulo D₀ by the column precaution,
and modulo m it equals T α by the residual matrix there.
Also d² Tₗ is a unit for this modulus. This makes j integral
away from d and j/R ≡ α modulo m. The middle upper shift
reduces to α. The other two parameters then have the correct
residues: the bottom right determines the first lower shift
since it equals 1 plus that shift times α, and after subtracting
the first upper multiple of the bottom row, the top left
determines the last lower shift the same way. In particular
multiplying each lower shift by d gives ε L k/s modulo m.

**At a shared p.** The parameter H/(R T) = H₁/(R Tᵤ)
can approximate the second upper shift of the exact local
solution to arbitrary precision, by specifying the unit H₁/R.
The four parameters are continuous functions of the residual
and this shift near that solution. Explicitly, for normalized
entries B/T,D/T the first upper parameter is
(B/T−η/T)/(D/T); the first lower is (D/T−1)/(η/T),
and the last is (A/T−1−(j/R) C/T)/(η/T).
The divisors D/T and η/T are nonzero. Thus sufficiently close
removals in §4 and sufficiently close approximation here ensure
all the local requirements, including integrality of j and
of d times each lower shift at p.

**Real signs.** In both cases

    D ((A−T) R − j C) = C H − (D−T) T R.

For ε positive use

    (D−T) T/C < η < B.

The interval is nonempty by the determinant and A > T. It
makes j positive and both lower shifts positive. For ε negative
all four entries A,B,C,D are negative. Take η positive
sufficiently small. Then j is positive, the first lower shift
is negative and the right side of the identity is positive,
making the last lower shift negative too.

CRT and the supply property give the required ratio.
In (4) the upper denominators divide R and R Tᵤ. After
multiplication by d the lower denominators divide Tₗ H₁:
at d this follows from the local calculation, and elsewhere
directly. Thus (4) gives four legal shifts. Restore the removed
factors. This proves the lemma.

For a finite list, only the words and the rational products need
be checked. Verify signs, congruences, alternation, the two
denominator lists and equality to the requested projectivities.
No local fields, choice of lifts or probabilistic search are
needed in the certificate.
