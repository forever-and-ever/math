# Zero in the upper-right corner for two matrices of order three

[Construction](../r3_2.html) · [Reduction](../MatrixMortality/Undecidability/UniversalCorner32.lean)
· [Lean proof](../MatrixMortality/Corner)

## Contract

The row and column are the first and last coordinate vectors, not part of
the input. The empty word is excluded even though it passes the test.
`Unary.positive_orbit` splits off the last chronological operation. In the
clock representation, positive length means a nonempty list of commits or
a strictly positive trailing wait, including words with no commits at all.

Both integer matrices have zeros below the diagonal and no zeros on it.
Scaling is per generator. Thus every product has nonzero determinant.
This construction cannot be used as a mortality instance without a further
reduction.

## Quantifier checks

- The one-mark start changes the phase of the output clock. It advances
  from 1 by two for each deleted mark, including marks on silent rows.
  The offset of every packet firing compensates for this initial 1 and
  the number of preliminary deletions. Using the other free correction bit
  preserves the offset parity. The reserved tree rows and packet rows are
  disjoint even after projecting modulo the smaller period.
- The two possible overlaps with the terminal test are treated separately.
  In the first block the digit 2 forces the word to be long, and at least
  two of three ordinary waits put the output beyond the block. At the last
  block, testing the actual bit and an extra mark together cannot succeed
  if the bit is already a mark. The difference is proportional to
  1 + r − rᵇ − r²ᵇ, which is strictly negative.
- The input controls the table itself, hence also the radix. The packet table
  is fixed and finite but the temporary rows are not. `Plate.wired` supplies
  primitive-recursive indexed lookup. `Wired.chart` evaluates the program
  at the variable radix, without a search for the first return.

## Independent integer replay

Use period 8, row zero firing at offset 1, row one firing at offset 2,
and silence elsewhere. Then h = 44, b = 91, N = 728 and the radix is
15921361/7960680. Clear the two displayed triangular matrices separately
and divide out their integer contents. Their largest absolute entries have
38167 and 53381 bits respectively.

Begin with 10000000 at row one. Read the ordinary blocks until row zero,
then test the extra marked block. For later tests continue from the
ordinary prefix, not from the extra block. Each group of k waits followed
by a commit is the matrix of the commit times the kth power of the wait
matrix. Multiply the groups in reverse chronological order, dividing out
common integer factors. No scalar formula for the tested entry is needed.

| Next absolute row | Marks before extra block | Total commits | Total waits | Upper-right zero |
| ---: | ---: | ---: | ---: | :--- |
| 8 | 2 | 728 | 12012 | no |
| 16 | 2 | 1456 | 23660 | no |
| 24 | 0 | 2184 | 35672 | yes |

Changing the third wait of the last block by either one tick up or one tick
down destroys the zero. So does adding one trailing wait. An independent
queue replay for each size from 1 to 329 sibling pairs also checked the
heap indexing and the parity of every leaf. These are finite checks;
the halting equivalence is the Lean theorem.
