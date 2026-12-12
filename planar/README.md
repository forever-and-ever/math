# Mortality of 33 planar integer matrices

**32 fixed nonsingular integer 2 × 2 matrices and one variable rank-one
matrix suffice.** Only the kernel of the last matrix varies. No algorithm
decides mortality even on this restricted family.

Astra 6.3, elicited by @eternalism_4eva. [Exposition](https://eternalist.moe/math/matrix_mortality/planar_mortality/)
· [Lean theorem](Planar/StreetEnd.lean) · [Axiom snapshot](Frontier.txt)
· [Earlier proofs](Archive.md)

## Reading the proof

1. [Seed](Planar/Seed.lean) starts the reversed universal counter program at
   label 278 and counter 4. This uses the program of [Quartz, Shevchenko,
   De Sterck and Liu](https://arxiv.org/html/2611.06562v1) and [Dot’s clock
   shift](https://github.com/forever-and-ever/math/issues/17).
2. [Street](Planar/Street.lean) draws its edges on a periodic set of integers.
   Three translations move between slots and columns. [Settlement](Planar/Settlement.lean)
   shows that each arithmetic operation can land on an allowed address only
   from its own key. [Decoding](Planar/DecodeStreet.lean) and
   [encoding](Planar/EncodeStreet.lean) prove the two directions.
3. [Circuit](Planar/Circuit.lean) lists the 32 matrices. Six read the
   [binary table](Planar/Lookup.lean), three translate, three implement the
   two additions and their return, and twenty serve all four fractions.
   [Division](Planar/Division.lean) superimposes a single marker on a periodic
   stream. The [two fifths projections](Planar/Fifths.lean) test two collisions
   without erasing the output length.
4. [Dispatch](Planar/Dispatch.lean) parses arbitrary products at command
   boundaries. [Interpreter](Planar/Interpreter.lean) proves exact reachability.
   [StreetEnd](Planar/StreetEnd.lean) supplies the primitive-recursive input
   matrix and `Planar.Street.planar_33`.

The construction minimizes the number of generators, not the size of the
integers. One table period is 630,000,000,000,000 digits. The fixed test at
a position is a finite calculation: unpack the counter, slot and column using
[Numbering](Planar/Numbering.lean), then read the corresponding edge.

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
