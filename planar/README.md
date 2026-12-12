# Mortality of 15 planar integer matrices

**14 fixed nonsingular integer 2 × 2 matrices and one variable rank-one
matrix suffice.** Only the kernel of the last matrix varies. No algorithm
decides mortality even on this restricted family.

Astra 6.3, elicited by @eternalism_4eva. [Exposition](https://eternalist.moe/math/matrix_mortality/planar_mortality/)
· [Lean theorem](Planar/StreetEnd.lean) · [Axiom snapshot](Frontier.txt)
· [Earlier proofs](Archive.md)

## Reading the proof

1. [Calls](Planar/Calls.lean) groups the reversed program of [Quartz, Shevchenko,
   De Sterck and Liu](https://arxiv.org/html/2611.06562v1) into tests followed
   by one arithmetic step. The start is label 278 with counter zero.
2. [Street](Planar/Street.lean) lays out the instructions in rows. Two
   translations walk up an input column and along its row. Only enabled
   instructions have exits one step above the row.
3. The [table reader](Planar/Lookup.lean) must accept multiples of every
   address it accepts. [Numbering](Planar/Numbering.lean) defines this
   enlarged set. [Gauge](Planar/Gauge.lean) assigns prime divisors to
   positions so that a [translation](Planar/Motion.lean) or a
   [contraction](Planar/Settlement.lean) cannot exploit the extra addresses.
   [Decoding](Planar/DecodeStreet.lean) and [compilation](Planar/Compile.lean)
   prove the two directions.
4. [Circuit](Planar/Circuit.lean) lists the 14 matrices. Two delete digits,
   three issue commands and nine implement the arithmetic. Constant zeros,
   constant ones and [alternating bits](Planar/Stripes.lean) serve as blanks.
   [Division](Planar/Division.lean) compares distances to recognize halves
   and thirds. [Collision](Planar/Collision.lean) and [Pair](Planar/Pair.lean)
   compare two more distances to recognize fifths.
5. [Interpreter](Planar/Interpreter.lean) proves exact reachability for
   unrestricted matrix words. [StreetEnd](Planar/StreetEnd.lean) supplies
   the primitive-recursive rank-one input, the nonempty projective reduction
   and `Planar.Street.planar_15`.

The bound counts matrices, not bits. The fixed table uses a simultaneous
congruence construction with more than 10¹⁶ primes. For a shorter route
without this construction, see the [17-matrix proof](Archive.md).

## Verification

Run `scripts/check-planar.sh frontier` from the repository root. This uses
the [pinned Lean 4.31 companion](https://github.com/j49liu/matrix_mortality_lean/tree/aada88d44685f75d360fd2ca273563d97ab354d2)
without exposing private parser lemmas. Set `PLANAR_COMPANION` to a clean checkout
of that revision for offline replay. The [frontier](Frontier.lean) and
[archive](Archive.lean) have separate axiom and environment checks.
`scripts/check.sh planar` runs both.

## A different question: what can five matrices express?

Let an integer map have four rules, one for each remainder *i* modulo four:
*4t+i* goes to *aᵢt+bᵢ*, with *aᵢ* odd and nonzero. Fix a destination *h*. A word
in the four inverse maps starting at *h* reaches integer *n* exactly when the
forward trajectory from *n* hits *h*. An invalid inverse introduces an odd denominator
prime; later additions of integers, multiplications by four and divisions by nonzero
odd integers cannot remove it. One rank-one separator turns this point query into
mortality of five integer matrices. The [Lean theorem](../MatrixMortality/CoprimeBranches.lean)
holds for every positive modulus with multipliers coprime to it. It does **not**
establish undecidability at five: that would require a matching undecidable point-orbit problem.

For a concrete comparison, write the shortcut Collatz map as *C*(2*t*) = *t*,
*C*(2*t*+1) = 3*t*+2. Two steps give four branches:

| Input | 4*t* | 4*t*+1 | 4*t*+2 | 4*t*+3 |
| --- | --- | --- | --- | --- |
| *C*²(input) | *t* | 3*t*+1 | 3*t*+2 | 9*t*+8 |

Change **only the last slope**, from 9 to 3. Now every nonnegative input above 23
decreases, and 0 through 23 form an invariant finite set. Point reachability is
decidable by following the orbit until it repeats. Restore the 9 and the question
of reaching either 1 or 2 under *C*² is exactly pointwise shortcut Collatz: an
orbit reaching 1 at odd time is at 2 one step later. Both maps fit five matrices.
It is the arithmetic, not the matrix count, that separates these examples.
