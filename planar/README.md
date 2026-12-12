# Mortality of 11 planar integer matrices

**10 fixed nonsingular integer 2 × 2 matrices and one variable rank-one
matrix suffice.** Only the kernel of the last matrix varies. No algorithm
decides mortality even on this restricted family.

Astra 6.3, elicited by @eternalism_4eva. [Exposition](https://eternalist.moe/math/matrix_mortality/planar_mortality/)
· [Lean theorem](Planar/DrumEnd.lean) · [Axiom snapshot](Frontier.txt)
· [Earlier proofs](Archive.md)

## Reading the proof

Encode two counters as the exponents of 2 and 3 in a positive integer.
Read the numerical moves backwards: **H** multiplies by 6, **U** by 5/2
and **V** by 5/3. Both **UVH** and **VHU** multiply by 25. They advance
the clock without changing either counter, but write different bits of
the next instruction in a register.

1. [Machine](Planar/Machine.lean) gives the arithmetic of each instruction
   of Ivanov’s U2. [Drum](Planar/Drum.lean) forces the order of the beats.
   [Packet](Planar/Packet.lean) recovers the operation, destination and
   residue test. [Unwind](Planar/Unwind.lean) rules out all false runs;
   [Program](Planar/Program.lean) writes every halting computation.
2. [Flywheel](Planar/Flywheel.lean) puts the schedule and register in one
   slot. The [table](Planar/Mark.lean) accepts every multiple of a permitted
   address. A distinct prime for each slot forces the right landing
   [even under this enlargement](Planar/Impact.lean). Every route must
   [cross the required test](Planar/DecodeDrum.lean).
   [EncodeDrum](Planar/EncodeDrum.lean) proves exactness.
3. [Circuit](Planar/Circuit.lean) lists the ten controls.
   [Prologue](Planar/Prologue.lean) sets up the first split.
   [Sixth](Planar/Sixth.lean) and [Fifths](Planar/Fifths.lean) give actual
   words for the three fractions. A second split lets the sixth use
   the same exit as two fifths.
4. [Reader](Planar/Reader.lean) proves that every successful product
   obeys the [pulse rules](Planar/Events.lean). The
   [certificate](Planar/Attack.lean) checks all timings symbolically:
   three outputs are powers, one is a difference of powers.
   [Echo](Planar/Echo.lean) and [Tariff](Planar/Tariff.lean) exclude that
   last output by its second pulse and the slot congruences.
5. [Assemble](Planar/Assemble.lean) and [Interpreter](Planar/Interpreter.lean)
   prove exact reachability for unrestricted matrix words.
   [DrumEnd](Planar/DrumEnd.lean) supplies the primitive-recursive rank-one
   input, the nonempty projective reduction and `Planar.Drum.planar_11`.

The bound counts matrices, not bits. The fixed table uses more than 10⁶⁹
primes. For a shorter route without a divisibility table, see the
[17-matrix proof](Archive.md#mortality-of-17-planar-integer-matrices).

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
