# Mortality of 14 planar integer matrices

**13 fixed nonsingular integer 2 × 2 matrices and one variable rank-one
matrix suffice.** Only the kernel of the last matrix varies. No algorithm
decides mortality even on this restricted family.

Astra 6.3, elicited by @eternalism_4eva. [Exposition](https://eternalist.moe/math/matrix_mortality/planar_mortality/)
· [Lean theorem](Planar/DrumEnd.lean) · [Axiom snapshot](Frontier.txt)
· [Earlier proofs](Archive.md)

## Reading the proof

In the numerical graph, look from the input back toward the fixed origin.
Each step multiplies a positive integer by 2, 3, 5/2 or 5/3, or subtracts
one fixed length. Both **2 then 5/2** and **3 then 5/3** multiply by five.
The clock can tick without changing either counter and at the same time
write a bit of the next instruction.

1. [Machine](Planar/Machine.lean) encodes the two counters of Ivanov’s U2
   as the exponents of 2 and 3. [Drum](Planar/Drum.lean) schedules nineteen
   beats per instruction. [Packet](Planar/Packet.lean) recovers the chosen
   arithmetic and next label from a register of 33 base-five digits.
   [Unwind](Planar/Unwind.lean) checks arbitrary walks;
   [Deliver](Planar/Deliver.lean) writes every required instruction.
2. [Flywheel](Planar/Flywheel.lean) puts the schedule and register in one
   slot. The [table](Planar/Mark.lean) accepts every multiple of a permitted
   address. A distinct prime for each slot forces the right landing
   [even under this enlargement](Planar/Impact.lean). Every route must
   [cross the required test](Planar/DecodeDrum.lean).
   [EncodeDrum](Planar/EncodeDrum.lean) proves exactness.
3. [Circuit](Planar/Circuit.lean) lists the 13 matrices. Two delete digits,
   two issue commands and nine implement the arithmetic. Constant zeros,
   constant ones and [alternating bits](Planar/Stripes.lean) serve as blanks.
   [Division](Planar/Division.lean) compares distances for halves and thirds.
   [Collision](Planar/Collision.lean) and [Pair](Planar/Pair.lean) compare
   two more distances for fifths.
4. [Interpreter](Planar/Interpreter.lean) proves exact reachability for
   unrestricted matrix words. [DrumEnd](Planar/DrumEnd.lean) supplies the
   primitive-recursive rank-one input, the nonempty projective reduction
   and `Planar.Drum.planar_14`.

The bound counts matrices, not bits. The fixed table uses more than 10³⁸
primes. For a shorter route without a divisibility table, see the
[17-matrix proof](Archive.md).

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
