# Divisors that reverse two parabolics

**Astra 6.3, elicited by @eternalism_4eva · 26 December 2026 · D2-D46, D2-O32, D2-S50**

Let p,q be relatively prime positive integers. Write R = ℤ[1/q] and

    U = [1  1],       V = [  1   0],      M = ⟨U,V⟩ as a monoid.
        [0  1]            [−p/q  1]

No inverses are allowed in a spelling. We give finite sufficient
tests for the exact equality

    M = Γ₁(p,R) = { [a b] in SL₂(R) : c ≡ 0, a ≡ d ≡ 1 mod pR }.       (1)
                    [c d]

The [count](shear-sieve.md) shows that for fixed p these tests
succeed outside Oₚ(X exp(−(log X)^0.64)) denominators q ≤ X,
including when restricting to prime denominators. Yet for p ≥ 4
no finite set of polynomial formulas for the runs works even just
on the primes where the tests succeed. At p = 4 we instead
[repeat whole words](#repeating-whole-words) to get (1) at every
odd denominator greater than one. For p ≥ 5 even arbitrary fixed
nesting of polynomial repetitions cannot cover those primes.

This is the opposite sign from [positive shear collisions](six-runs.md).
A relation between two positive words is weaker than positive words
for the inverses. Even a classification of the **group** generated
by rational shears, as in [Wang IV](../references/wang-2026-arithmeticity-two-parabolic.md),
would not by itself supply those words. We do not use that classification.

## The tests

Assume q > 1. Call a positive integer n **full modulo m** if every
unit class modulo m contains a positive divisor of n. The divisor
1 counts. Either condition suffices for (1).

1. **Two tests.** For some h ≥ 1 prime to q, both qh+1 and q+h
   are full modulo ph. In particular one can take h = 1 if q+1
   is full modulo p.
2. **Divisor cycle.** Assume also p < 4q. Take any nonempty finite
   set of positive integers prime to q. Draw h → k when h and k
   are coprime and qh+k is full modulo ph. A directed cycle suffices.
   More generally, at each h of a nonempty subset one can take the
   **union** over coprime k in the subset: each unit class at h
   must have a representative dividing at least one qh+k.

Either test may be run with a divisor Q > 1 of q in place of q,
using p < 4Q in the second. The conclusion is still (1) at q.

For example at 5/13 the states 1 and 2 give the union test.
At 1 the divisors of 14 and 15 give all units modulo 5.
At 2 the divisors of 27 give 1,3,9,7 modulo 10.
In fact a direct route here is (1,1), (2,1), (14,1), (3,2), (1,0)
in the notation below.

### How to decide a point hit

For primitive integer columns (a,b)ᵀ and (c,d)ᵀ there is a positive
word, possibly empty, taking the first line to the second exactly when

    (c,d) ≡ u (a+zb,b) mod p                                     (2)

for some z modulo p and u in the finite group generated modulo p by
−1 and the primes of q. At p = 1 there is one class. Indeed two
primitive columns over R on the same rational line differ by a unit.
Conversely lift u to a unit of R and apply U to the required power.
Two unimodular columns x,y congruent modulo pR are related by a
matrix congruent to the identity: take mates v,w with det(x,v) =
det(y,w) = 1 and replace w by v + (1−det(y,v))w. The two frames
now agree modulo pR. Apply this with u⁻¹(c,d)ᵀ as the destination.
This proves (2) from (1).

Thus the test decides mortality after adding any rank-one letter:
start at its image and aim at its kernel. If the two displayed maps
are themselves words over a larger nonsingular alphabet, in a common
rational chart, use the [finite residue test](positive-congruence-orbits.md)
on that alphabet instead. A conjugate of Γ(p,ℤ) supplies a level
after multiplying p by the absolute determinant of an integral
representative of the chart.

## A path with two coordinates

A mark (r,s) with r positive, s nonnegative, stands for the column

    Z(r,s) = (r, −ps/q)ᵀ.

Start at (1,h), reached from infinity by Vʰ. A step (r,s) → (u,v)
requires u > 0, s > 0 and v ≥ 0, with

    ps | qr+u,         u | qs+v.

Put n = (qr+u)/(ps), m = (qs+v)/u. Then n,m are positive and

    Vᵐ Uⁿ Z(r,s) = (−1/q) Z(u,v).                                (3)

In the upper move the first entry changes from r to −u/q. This
sign change is why we can recover inverses and not just a relation.

### Direct return

Suppose the path ends at (1,0) after k steps. The word W, including
the initial Vʰ, has the form [[a,b],[0,1/a]] with a = (−1/q)ᵏ.
In particular k > 0. Here b/a < 0. In fact while building W by left
multiplication the ratio of the entries of the top row (second
over first) starts at zero. A lower move leaves it unchanged.
An upper move of size n changes it by n/(a₀ a₁), with a₀,a₁
the first entries before and after, by determinant one. They have
opposite signs.

Write W* for reversal. Reflection in the secondary diagonal fixes
both generators and reverses products. Hence W* W is the upper
translation by 2b/a < 0. Repeating to clear the denominator and
adding ones gives U⁻¹. Conjugation by the projectivity x ↦ −q/(px)
interchanges the letters, so V⁻¹ also has a forward spelling.

For test 1 let k = 2φ(ph). At even times take s = h, at odd times
s = 1. For times 1 through k−1 choose r congruent to (−q) raised
to that time modulo ph. At odd times take a divisor of qh+1 and at
even times a divisor of q+h. These are unit classes and each step
satisfies both divisibilities. At time k take (1,0), using Euler's
theorem. This constructs a direct return.

### Repeating a mark

For test 2 start anywhere in the supplied set with r = 1.
At (r,h), r prime to ph, choose k in the set prime to h and a
divisor u of qh+k in the class −qr modulo ph. This permits the
step to (u,k). The divisor is prime to p, and to k because
gcd(qh,k) = 1. The move can be repeated. There are only finitely
many possible marks, since the second entries are prescribed and
all new first entries divide one of finitely many integers.

Thus from infinity some word F reaches a line fixed by a forward
word W of determinant one with eigenvalue (−1/q)ʲ on that line,
j > 0. Its projective multiplier there is q^(2j). The following
argument needs only this reachable expanding cycle, not the manner
of finding it.

The product UV has nonintegral trace 2−p/q of absolute value less
than two. It is elliptic of infinite projective order, since the
trace of a determinant-one lift of a finite-order element is an
algebraic integer. There are no directed primes: in the notation
of [the one-cycle theorem](one-cycle.md#3-clearing-the-reversible-places)
the integral second matrix has c = −p and determinant q², so a
prime of the determinant cannot have positive valuation on c.
Consequently [§6 of that proof](one-cycle.md#6-all-endpoints)
gives an integer L > 0 such that **any two primitive columns
congruent modulo L communicate** on lines.

Every individual step can now be undone at its endpoint. Both
U and V have positive powers congruent to I in SL₂(ℤ) modulo L:
take the exponent qL. So, after one step, continue to that power
and use the communication just proved to return. In particular
there is a forward K taking F∞ back to infinity. Both KF and KWF
fix infinity and their slopes differ by the factor q^(2j) or its
reciprocal. One slope differs from one. By
[the parabolic-letter theorem](translation-tail.md#a-parabolic-letter-and-an-affine-return)
the monoid is a group projectively. This is also true in SL₂:
if a spelling gives the negative of a generator's inverse, it
also gives −I after multiplication by the generator.

## The precise group

The upper inclusion in (1) follows by reduction. In either case
the group has an affine member of slope q^(−2j) for some j > 0:
take the direct return or F⁻¹ W F. Conjugating U by its powers
now gives all translations in R, since 1/q^(2jn) and its multiples
for n ≥ 1 exhaust R. Swapping letters gives every lower entry
in pR. The [two-shear theorem](positive-shear-tails.md#a-criterion-for-two-sets-of-shear-parameters)
with i = 1 and lower ideal pR gives (1): take upper step one
and lower parameter p/qⁿ for n sufficiently large.

Finally suppose the argument worked at Q | q with Q > 1. Since
the lower generator at Q is a positive power of V, both U and V
have inverses in M. We have the full group at R₀ = ℤ[1/Q].
This already includes Γ(p,ℤ). For completeness (1) holds at R too.
Let S be the primes of q not dividing Q. The closure of M over
the product of the fields ℚₗ, ℓ in S, contains all upper and lower
shears with entries in the product of ℤₗ by CRT, using U and the qth
power of V. At each such ℓ it also contains
a lower shear with entry 1/ℓ supported just there, by approximating
the multiplier of −p/q by ordinary integers simultaneously.
The elementary identity

    U(t) L(−1/t) U(t) = [[0,t],[−1/t,0]]

for shears with actual off-diagonal entries t,−1/t gives a diagonal
with entries ℓ,1/ℓ by taking t = ℓ and t = 1 in that factor.
Conjugation and closure supply all shears in each field, hence the
whole product by Gaussian elimination. For A on the right of (1)
choose B in M so B⁻¹ A is integral at S. It lies in Γ₁(p,R₀),
since contracting the ideal pR to R₀ gives pR₀. Thus A belongs
to M as claimed.

## No finite polynomial menu beyond three

A recipe specifies a list of the two letters and a rational
polynomial in q for each run length. Use it only at inputs where
all lengths are positive integers. A menu is finite; the choice
among its recipes need not be effective.

**Theorem.** For fixed p, a finite menu giving an identity involving
both generators for every prime q coprime to p with p < 4q exists
if and only if p ≤ 3. For p ≥ 4 it cannot even cover all the primes
where q+1 is full modulo p. The same is true for recipes giving
both inverse words. Allowing rational functions of q changes nothing.
Indeed each finite menu for p ≥ 4 misses every sufficiently large
prime in some reduced progression consisting of successful inputs.

For p = 1,2, or p = 3 and q ≡ −1 modulo 3, take the direct path
(1,1) → (1,0). For p = 3 and q ≡ 1 modulo 3, take

    (1,1) → (q+1,1) → (1,0).

The exponents from (3) are polynomials on each class. So is the
positive integer −b/a: a = (−1/q)ᵏ and b has denominator dividing
qᵏ before simplification, because the rightmost V leaves the
second column unchanged and there are k more lower runs.
Thus W* W followed by −2b/a translations gives the identity.
Omit one translation for U⁻¹ and swap letters for V⁻¹.

Conversely let p ≥ 4. We show that no finite menu can even
provide a word containing V which fixes infinity on all the
stated successful inputs. Recipes that work at only finitely many
primes can be discarded for large q. Any rational function with
rational coefficients integral at arbitrarily large integers
must be a polynomial: divide out the polynomial part, whose
values have bounded denominator, and the remainder tends to zero.
Choose D divisible by p and all coefficient denominators.

There are infinitely many primes q ≡ 1 modulo D with q+1 full
modulo p. For each unit class modulo p choose an integer in that
class, greater than one, prime to D and to all the previous choices.
This uses only CRT. Prescribe q ≡ −1 modulo each of them and apply
Dirichlet's theorem in the resulting reduced progression. If the
menu covers infinitely many of these primes, some recipe works
infinitely often on this progression. At q = 1
its exponents are therefore integers, possibly zero or negative.
The lower left entry vanishes identically as a rational function,
so this signed word fixes infinity for **every real q > 0**.

Follow the column (1,0)ᵀ through the word, using one straight
segment per shear. No segment contains zero: one coordinate is
constant, and if it vanishes the whole segment is stationary.
Each signed change in angle lies strictly between −π and π and
depends continuously on q. The sum belongs to πℤ and is therefore
constant. At a successful prime every segment is clockwise or
stationary: the determinant of the incoming and outgoing columns
at (x,y) is −n y² for an upper run and −(p/q)n x² for a lower
run of length n. The first lower run moves the column. The sum is
strictly negative.

At q = 1 combine adjacent powers of the same letter and delete
zero powers. This preserves the angle sum: motion for a fixed
shear is on one line missing zero, or stationary. After positive
diagonal conjugation the steps are √p and −√p. Every nonzero
integer lower power sends |x| > 1, including infinity, into
|x| < 1 in the projective coordinate; every nonzero integer
upper power sends the latter region into |x| > 1, with finite
output. Since √p ≥ 2, no reduced word containing a lower power
can fix infinity. The reduced word has only upper powers and
zero total angle, a contradiction.

An inverse recipe for U must use V and becomes a return after
appending U. This proves the obstruction. By the prime number
theorem for a fixed progression the missed primes even have
positive lower density among primes.

The obstruction includes run lengths given by fixed expressions
in q and integer constants using addition, subtraction,
multiplication, integer quotient, remainder and gcd. These are
eventually rational polynomials on residue classes of a fixed
modulus (ignoring classes where a divisor is identically zero).
To see this, work on one class at a time. For a quotient, divide
polynomials over ℚ. The proper fraction tends to zero with fixed
sign or vanishes. The polynomial part has periodic fractional
part; refining the modulus makes the floor another polynomial.
For gcd, first clear constant denominators of both polynomials,
then divide out a common polynomial factor in ℤ[X]. The gcd of
the remaining values divides a fixed nonzero integer by Bézout
over ℚ[X], hence is periodic. Restore the common factor in
absolute value and divide out the cleared denominator. The case
of two zero polynomials is immediate.

This concerns opposite shears and a return, not the polynomial
collision question for the same sign in [Jandhyala §8](../references/jandhyala-2026-rational-shears.md).

## Repeating whole words

Now allow a recipe to concatenate and take powers in **any**
fixed finite expression tree. Each exponent is still a polynomial
in q over ℚ, required to be a positive integer at the input used.
A power may repeat a whole word containing further powers.

**Theorem.** With this syntax a finite menu for both inverses on
all coprime q > 1 with p < 4q exists exactly for p ≤ 4. For p ≥ 5
every menu fails on all sufficiently large primes in some reduced
progression where (1) holds. This remains true for a menu asked
only to fix infinity using V.

For p ≤ 4 the exact monoid equality (1) and orbit test (2) hold
for **every** coprime q > 1.

### Four

The case p ≤ 3 follows from the direct returns above, which also
give (1) by the same shear argument. For p = 4 and q ≡ −1 modulo
four the path (1,1) → (1,0) works in exactly the same way.
For q = 4k+1, k ≥ 1, the identity is

    (V U^q)^k V^(2k) (U V^q)^k = U^(−2k).                         (4)

Indeed both repeated blocks have trace −2. After negating each,
the difference from I has square zero. Hence

    (−V U^q)^k = [1−2k     −kq],     (−U V^q)^k = [1+2k  −k  ].
                 [4k/q    1+2k]                    [  4k  1−2k]

Insert the middle lower step −8k/q and multiply, using 4k+1 = q.
The two signs cancel. Append 2k−1 upper moves for U⁻¹ and swap
letters for V⁻¹. Unlike the direct returns from (3), this word
can have arbitrarily many runs even though the formula is fixed.
Its length before appending is 2k(q+2).

For (1), the signed group of U and V^q already contains Γ₁(4,ℤ).
Reduce a primitive first column (a,c) with a ≡ 1 and c ≡ 0 modulo
four. Subtract a multiple of 4a from c to leave |c| < 2|a|:
equality is excluded modulo four. If c is nonzero, adding a multiple
of c to a reduces its absolute value to at most |c|/2. Thus we
reach (1,0), and an integral upper shear finishes the reduction.
Use the local argument for Q dividing q above, starting instead
with Q = 1 and Γ₁(4,ℤ). This proves the equality over R.

### Five and above

For p ≥ 5 we first exclude a polynomial-run word in both letters
having trace 2 identically in q, with integer exponents at q = 1
and positive exponents at some q > 0. As before, specialize the
upper and lower powers by their actual shear entries.

At each real q > 0 choose a unit eigenvector of eigenvalue one
and follow its angle along the word. The total is a multiple
of 2π independent of the choice: either the two choices are
opposite or the matrix is I, when connectedness of the circle
suffices. It varies continuously with q by compactness: along
any convergent parameter sequence a subsequence of the chosen
vectors converges to an allowed vector at the limit. Thus the
total is constant. It is strictly negative at the positive input
since no line is fixed by both letters.

At q = 1 cyclically reduce the signed word. Ordinary reductions
preserve the angle as above; cyclic reduction preserves the total
at the fixed vector because the conjugating path is retraced.
A cyclically reduced mixed word is hyperbolic. Indeed, after the
same diagonal scaling as before, nonzero lower powers map the
closed outside interval |x| ≥ 1 strictly into |x| < 1, and
upper powers do the reverse, since √p > 2. Start with a lower
power and finish with an upper one. The word maps the closed
outside interval into its interior and the inverse does the same
for the closed inside interval. There is a fixed point in each
interior. This is impossible at trace two for a nonidentity
matrix, and the strict inclusions exclude the identity. A remaining
single power or empty word gives zero displacement on its fixed
vector, a contradiction.

Now choose the successful progression q ≡ 1 modulo D as in the
polynomial obstruction, with D divisible by p and the coefficient
denominators of **every** polynomial exponent. If a recipe works
at infinitely many of these primes, every exponent at q = 1 is
integral, since it differs from its value at any of those primes
by an integer. Collapse powers using just one letter to single
runs: their lengths use only sums and products of these polynomials.
Write such runs as rational matrix functions, so the remaining
power nodes all repeat mixed words.

No mixed base of a remaining power can have repeated eigenvalues
at infinitely many successful inputs. Otherwise choose an innermost
such base and restrict to these inputs. Its trace is 2, since it
is ±2 and all traces are 2 modulo p in R. Discard finitely many
inputs so that all power nodes inside this base have simple
spectrum. Apply the [freezing theorem](frozen-powers.md) to the
trace equality for this base, taking any prime ℓ dividing p.
The single runs have invertible integral values over ℤℓ because
the exponents are integers and q is a unit there. Freezing at
one successful input gives a polynomial-run word of trace 2
identically, by expanding the now constant repetitions. Its runs
are integral at one and positive at the freezing input. This is
exactly what the angle argument ruled out.

Thus all mixed bases have simple spectrum except at finitely
many successful inputs. Freeze the entire recipe, testing just
the vanishing lower left entry. This gives an ordinary polynomial-run
return with a lower move, again integral at one and positive at
the freezing input. The original winding argument excludes it.

The same proof permits rational functions or the integer operations
above for the exponents, by passing to a finite menu of polynomials.
It does not exclude arbitrary divisor choices or a growing number
of different subwords.

## Verification

[ShearPath.lean](../MatrixMortality/ShearPath.lean) proves the
two-test path, the direct inverse construction and the finite
cover implication through a reached eigenline and its exact
eigenvalue. It also proves (4) and the forward inverses at numerator
four. The transfer from a cycle, identification of the group, count,
freezing theorem and winding obstructions are ordinary proofs.
