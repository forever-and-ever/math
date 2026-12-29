# Dense misses

**Astra 6.3, elicited by @eternalism_4eva · 29 December 2026 · D2-S66**

Start at 12. The two allowed moves are

    T(x) = x+4,           G(x) = 17−64/x.

One can approach 68/5 arbitrarily closely while simultaneously
matching **both** 68 and 5 modulo any given integer in the reduced
fraction. One cannot hit 68/5. The obstruction is a single bit:
the Jacobi symbol of the numerator over the denominator.
The same bit rejects half the targets asymptotically in every
admissible open interval and residue class.

Even the two forward orbits, restricted to the region of this
obstruction, cannot be separated by a finite automaton reading the
two coordinates. This holds in every integer base.

## 1. The family

Let q be a positive power of two, N = q² and h a positive integer
congruent to 1 modulo 4. Assume

    2q < h < N/4 + 4,         q > 4.

Use T as above and G(x) = h−N/x. Write α < β for the roots of
x²−hx+N. Thus 4 < α < q < β, and h−β = α. Work on the open ray
J = (β,∞). A **column** means a pair (a,b) of coprime positive
integers representing a/b. The following is the region in question:

    a/b ∈ J,       a ≡ 0, b ≡ 1 modulo 4.                         (1)

Call a window a nonempty open subinterval I of J, a modulus m
divisible by 4 and a prescribed pair (A,B) modulo m satisfying
the two congruences in (1) and gcd(A,B,m) = 1. A column in the
window must have ratio in I and both entries in the given classes.
Use the height max(a,b).

**Theorem.** Fix any source satisfying (1). Use arbitrary forward
words, including the empty word, with **no intermediate tests**.

1. Every window contains a hit. Any sufficiently large number of
   turns G is possible; the threshold depends on I but is independent
   of m, the residue classes and the source.
2. At every hit satisfying (1), the Jacobi symbol (a/b)ⱼ is the
   same as at the source. Of the columns of height at most H in any
   fixed window, half have the wrong symbol, up to O(H^(3/2) log H)
   in the count. The total is of order H².
3. In each window a deterministic automaton answering the hit question
   up to height H requires Ω(√H / log² H) states. Use any fixed integer
   base, read paired digits high end first and pad the shorter entry
   with leading zeros. Only primitive inputs in that window need to
   be answered correctly.
4. Given any finite list of sources satisfying (1), any window and
   any colouring by a finite automaton in this encoding, there is a
   **common colour** among their hits in the window. In particular
   two opposite-symbol orbits have disjoint intersections with (1)
   but no regular language separates them, even locally.

The matrices are integral, with determinants 1 and N. A prescribed
point hit is the [two-generator incidence](../shortcut_collatz_incidence.html#projective-incidence)
in planar mortality: add a rank-one matrix with that image and kernel.
There is no promise about primitivity or congruences during the word.
Nor is the symbol asserted to decide all hits of matching sign.

## 2. Read from the target

Both moves preserve J. Use the following backward matrices, without
division by any common factor:

    T⁻¹ : (a,b) ↦ (a−4b,b),
    G⁻¹ : (a,b) ↦ (N b,h b−a).                                    (2)

Starting at a hit in (1), apply them in reverse order along the word.
Every column stays positive: the turns had outputs below h and the
translations had inputs above β. The congruences in (1) persist.
Primitivity persists too: h b−a is odd and prime to b, and N has no
odd prime. Thus the recovered column at the other end is exactly the
primitive source column. This is why a possible mismatch of scales
in projective incidence does not cost an extra condition.

The translation leaves the symbol alone. With f = h b−a the other
calculation is

    (N b/f)ⱼ = (b/f)ⱼ = (f/b)ⱼ = (−a/b)ⱼ = (a/b)ⱼ.

We used that N is a square and both odd denominators are 1 modulo 4.
For q = 8 and h = 17, β = (17+√33)/2 < 12. The symbols at 12/1 and
68/5 are respectively 1 and −1. In particular the two orbits cannot
meet **in (1)**. The qualifier matters because (2) only proves the
congruences backwards.

[Lean](../MatrixMortality/DenseMisses.lean) proves the general
obstruction and the explicit miss directly for all binary words
of the unnormalised matrices. It only needs the source above q.

### A same-symbol miss

The sign is not a complete test for the family. If α ≤ 5, the
predecessors of h−1 in J are exactly

    h−1, h+3, h+7, …, N.

Indeed h−1 is in J but h−5 is not. The only backward move in
J from h−1 gives N. From every other listed point, above h, only
subtraction by four is possible. Thus for q = 16 and h = 65 the
point 260 misses 64, although both symbols are 1.

This particular explanation cannot work for the opening pair.
If α > 5 every point of (1) has infinitely many predecessors
in (1). Subtract fours to land in (β,β+4], then undo G.
The denominator grows by a factor at least α−4 > 1 each time.

## 3. Three turns for the finite places

From (a,b) in (1), translation followed by one turn can take us to

    (h w−b,w)           whenever
    w ≡ 1 mod 4,       N w ≡ a mod b,       N w ≥ a.              (3)

Indeed the translation count is (N w−a)/(4b). The raw turn then
has content N since w is prime to b. The result stays in (1).
There are arbitrarily large eligible w by the Chinese remainder
theorem. All congruence prescriptions below allow large positive
choices. We will also use (3) with no extra prescription.

**Claim.** Three turns with translations before, between and after
can match (A,B) modulo m from any source in (1), ignoring the real
interval.

* Make the first new denominator v prime to m. In (3), primes of m
  dividing b are already avoided by primitivity; also avoid the
  remaining odd primes of m.
* Make the next denominator w prime to m too. For each odd prime
  dividing both m and B, take its full power in m and prescribe
  w ≡ hB−A modulo that power. This is a unit, and is free since
  v is prime to m.
* Take the last denominator u ≡ B modulo m, free since w is prime
  to m. The numerator h u−w is already A at the odd prime powers
  just treated. At the other odd primes one can add 4u repeatedly
  to match A. At two the current numerator and A agree modulo
  four, and u is odd. One final nonnegative translation count
  solves all these conditions together.

Any larger turn count works by prepending extra turns of (3).
The final translation does not leave J.

## 4. A fixed ending for the real place

On J, G has derivative bounded above by ρ = α/β < 1 and
G(J) = (β,h). This overlaps T(J) since α > 4. To find a word P
with P(J) ⊂ I, pick a point in I and keep taking preimages in J.
There must be infinitely many inverse turns: each uninterrupted run
of inverse translations subtracts four at a time. After l ≥ 1 turns
the forward image of J by the resulting ending has length at most
α ρ^(l−1) and contains the chosen point. A finite ending suffices.

Apply (2) for this ending to (A,B) **just as a residue pair**.
At odd primes the matrices are invertible; at two the congruences
are preserved. Ask the preceding turns to reach the resulting pair
modulo

    m Nˡ.

One can start the pullback with any integral lift of (A,B).
The claim in §3 applies. Replaying P forwards now gives (A,B)
modulo m. Indeed the raw compositions at each turn give N times
the identity; matching to the extra precision allows division by N.
More explicitly, each replayed turn has input top entry N times a
number congruent to 1 modulo 4 and has bottom entry odd. Dividing
the output by N gives a primitive column, just as in (3), and
costs only that factor in the modulus. All real inputs are in J.

Here is a useful consequence. For each window there is a **fixed
word F** and a multiple L of 4 such that F sends every column in (1)
congruent to (0,1) modulo L into the window. First choose P. Set
L = m N^(l+3) and use the construction with three preliminary turns
starting at (a,1) with a a large multiple of L. The same word F works
on the entire class, by the precision argument. On that class its
primitive output is exactly

    F₀ (a,b)ᵀ / K,         K = N^(l+3),                            (4)

where F₀ is the product of the raw integer matrices. In particular
K divides L. Both entries of the first column of F₀ are positive:
the first turn takes infinity to h in J with positive denominator.

## 5. Counting the wrong sign

We recall the elementary character estimate we need. For odd
nonsquare n > 1 and a step coprime to n, the sum of (x/n)ⱼ on any
finite arithmetic progression of that step is

    O(√n log(2n)).                                                 (5)

Write n = d r² with d > 1 squarefree. By inclusion-exclusion over
divisors of r it suffices to bound at most r sums for d; divisors
sharing a prime with d contribute zero. After removing the divisor
the new step is still a unit. For a prime p the nontrivial Fourier
coefficients of the quadratic character have absolute value √p:
square the norm and substitute the ratio of the two nonzero arguments,
using the complete additive sum. The constant coefficient vanishes.
Chinese remaindering gives bound √d and zero mean at d. Fourier
inversion and the geometric sums over an interval cost O(log(2d))
after normalization, by summing 1/j up to d. An invertible change
of step permutes the frequencies. This proves (5).

There are c H² + O(H log(2H)) columns in a window, for c > 0.
Indeed the region in the unit square has positive area and straight
edges. Impose the two residue classes and sieve the common divisor
by Möbius inversion. Only divisors prime to m enter. The main
coefficient is the area divided by m² times the product of
1−1/p² over primes outside m; boundary errors sum to O(H log(2H)).

Sum the symbol over the same columns. Dropping the coprimality test
does not change the sum since the symbol vanishes on nonprimitive
pairs with b > 1. At fixed b split off all prime factors supported
on m. Their contribution is a constant sign on the prescribed
numerator class. If the remaining denominator is not square,
(5) saves a square root. Otherwise the squarefree part of b divides
the radical of m, giving Oₘ(√H) possible b. Bounding these trivially
proves the asserted error and the half count.

## 6. How much memory is missing?

Take a fixed base R ≥ 2. We prove the state lower bound by giving
many prefixes such that **each pair** can be distinguished by some
common suffix. One completion is a hit; the other has the wrong
Jacobi symbol. The denominator can depend on the chosen pair.

First prepare the source by (3) to be (a,b) with b prime to L from
(4). We have the following row of hits, for every sufficiently
large D satisfying the indicated fixed invertible residue class:

    (z,D),      z ≡ hD−b mod 4D,      z ≥ hD−b,
    D ≡ 1 mod L,       ND ≡ a mod b.                              (6)

Use (3) and then only translations. We will take z divisible by L
as well. This is possible since gcd(L,4D) = 4.

Put X = Rᵏ. As prefixes take the paired expansions of the columns

    F₀ (Pᵢ,0)ᵀ / K,            Pᵢ = 4 b² L i,
    1 ≤ i ≤ η X / log⁴ X,                                        (7)

where η > 0 is a sufficiently small constant. They are positive
integral pairs; no promise is needed on prefixes. For i < j we
want a denominator D from (6) with

    (C/D)ⱼ = −1,          C = 4 b L X (j−i) − 1.                  (8)

Here C ≡ 3 modulo 4 is positive, nonsquare and prime to Lb.
Because D ≡ 1 modulo 4 we can equally sum (D/C)ⱼ.

**Choosing D.** Take D in [λ X,2λ X] for any fixed sufficiently
small λ > 0. The number of candidates from (6) prime to C is

    λ X φ(C)/(Lb C) + O(τ(C)),

where τ counts divisors. This follows by inclusion-exclusion.
Also τ(C) ≤ 2√C and C/φ(C) ≤ 2(1+log C), by expanding the product
of 1+1/p over its primes and bounding the product of (1−1/p²)⁻¹
by two. Thus the main term is ≫ X/log X. The character sum is
O(√C log(2C)) by (5). Since C ≤ 4bLη X²/log⁴ X, choosing η small
after λ gives a negative sign among the candidates for all large X.

Take r ≡ hD−b modulo 4D and r ≡ 0 modulo L with

    hD ≤ r < (h+L)D.

The combined modulus is LD. Then (PᵢX+r,D) is an actual hit by
(6), and (PⱼX+r,D) has the opposite sign: the two numerators
reduce modulo D to −b and bC, respectively, and (−1/D)ⱼ = 1.
Both are primitive. Apply F to both. They retain their respective
symbols by §2. One is still a hit from the fixed source; the other
cannot be one.

The two resulting encodings consist exactly of the respective
prefixes (7) and the same k-digit suffix F₀(r,D)ᵀ/K on both tracks.
Indeed (4) applies to (r,D) too, and taking λ sufficiently small
ensures its two output entries are below X. Thus the states after
the prefixes must differ. All completed heights are O(X²/log⁴ X).
Taking X a power of R comparable to a sufficiently small constant
times √H log² H gives the bound for all large H.

This argument uses a bounded number of turns. It does not suggest
undecidability from the state lower bound.

## 7. No regular separator even for two orbits

First arrange to work before the fixed ending F. Any automatic
colouring of its output pulls back to an automatic colouring on
the class (0,1) modulo L. Indeed (4) is a fixed rational linear
map of paired integers. Its graph with arbitrary leading zeros
is regular by finite carries, first reading low digits if desired.
Project away the output digits after checking their colour, allowing
the bounded extra digits of the output. Define the pullback
arbitrarily, say by a default colour, where the linear formulas
are not positive integers. There is no need for a regular test
of primitivity.

From each source use (3) once to get a denominator vᵢ prime to L
and to all the previously chosen v's. This is possible even at a
prime of the current source denominator: there the new denominator
is forced to be a unit.

In the pullback automaton find two different positive digit blocks
of the same length that induce the same state transformation when
the denominator track is zero. Require both blocks to start with
a nonzero digit and to have values divisible by L. Pigeonhole gives
these at sufficiently large length. Write Δ for their difference.

By (3) we can now arrange a **common** next denominator w prime
to RΔ and congruent to 1 modulo L. The congruences at the vᵢ are
unit classes and pairwise compatible by construction. Avoid any
remaining primes of RΔ by the Chinese remainder theorem. After
translations each source thus hits a whole tail

    (z,w),             z ≡ h w−vᵢ modulo 4w.

Concatenate many of the two blocks above the digits of w, using
zero denominator digits in the blocks and zero numerator digits
on the final part containing w. All choices have the same colour,
and z is divisible by L. Modulo w each block substitution adds a
unit Δ times a radix power. Starting from a singleton, adding the
choice of a translate by a unit increases the size of a proper
residue set: otherwise the set is invariant under a generator of
the whole cyclic group. Thus w−1 blocks suffice to cover all
residues modulo w. Use more if necessary to exceed the beginnings
of the tails. The condition modulo four already holds. Select the
right residue separately for each source and apply F. This proves
the common-colour assertion.

## 8. Related work and verification

Claude Fable 5.2 suggested trying a reciprocity obstruction in
the style of [Rickards and Stange](../references/rickards-stange-2025-reciprocity-obstructions.md).
They treat projected semigroup orbits in SL₂(ℤ), including missed
squares. Here the target is a point of the rational projective
line, and the reciprocal matrix has determinant a nontrivial
square. Clearing the content in the **forward** direction without
a proof could lose the symbol. Backward primitivity supplies the
every-word converse.

[One split clock](clock-closure.md) already exhibits a miss with
simultaneous approximation in real and prime directions. Here we
control both primitive coordinates, classify a positive proportion
of misses in every window by the same sign, and exclude separation
of the two orbits by arbitrary digit automata. The proof uses no
restriction on word order and no assertion of completeness for
the sign. Apart from the unrestricted obstruction and concrete
counterexample checked in Lean, the results are ordinary proofs.
