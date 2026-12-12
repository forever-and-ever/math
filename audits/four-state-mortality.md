# Mortality of two 4 × 4 integer matrices

[Proof](../m4_2.html) · [Lean endpoint](../MatrixMortality/Undecidability/UniversalMortality42.lean)
· [Construction](../MatrixMortality/Pendulum)

## Scope

The input to the reduction is a program. The output is a pair of integer
matrices. There is no word constraint and no supplied boundary vector. One
generator is fixed; before clearing denominators, only the last column of
the other varies. The no-decider theorem is for ordinary mortality. The
rank and column restrictions can also be read off the displayed matrices:
the load is injective and fixed, and the unload has an identity block.

- Pure clock powers are nonzero. The return at gap zero projects; gap one
  is an ordinary commit with zero wait. In the proof's list representation
  the leading zero stands for wait −1 *only* at the start of a passage.
  The two compressions account for exterior runs without assuming either
  physical generator invertible.
- Products of inverse actions in written order invert a chronological run.
  The determinant detects a scalar hit, not mortality. No hit means that
  all plane products are invertible. The digit argument covers premature
  cuts, arbitrary wait lengths and all attempts to skip the launch.
- A hit leaves a line. Both signs of the translation are realized by
  positive words. The arithmetic also handles a vertical line, primes at
  which the translation step is not a unit, and a possible zero in the last
  steering calculation. Neither a group inverse nor a rationally chosen
  matrix outside the semigroup is a legal step.
- Only the construction of the pair must be primitive recursive. The long
  erasing words occur under an existential quantifier. Rescaling the two
  rational generators independently preserves every zero test.

## Independent exact replay

Use a period-four table: row zero fires at offset one, other rows are silent.
Take the four input bits 1000. This checks a small queue, not the universal
table. The constants in the exposition are
h = 28, b = 59, N = 236, S = 1652, q = 781396, p = 1562793, L = 9440.
The output multiplier is r²⁹⁰²⁸. Clearing each physical generator to a primitive
integer matrix gives ranks 3, 3 and rank 2 for the square of the cut. The
largest absolute entry of the cut has 602133 bits.

The calculation used rational matrix multiplication, not the determinant
criterion. In the original basis each inverse action has rows
(1, −k/r, −b), (0, 1/r, 0), (0, 0, −1/(−r)ᵏ). Conjugate their product by
the basis change with top row (1, E, D). Compare with the physical return
for gaps 1 through 118, and check the projection separately at gap zero.
For longer words, restrict the product to the columns (0, 1, 0) and
(0, 0, Y), then apply the rows (1/m, 1, 0) and (1/m, 0, 1/Y).

The 28320-commit launch leaves 44 blanks, 1282 output cells and 32 blanks.
Of the 1358 pending cells only positions 49 and 50 (zero-based) are marked.
Totals include the initial extrapolated wait.

| Further cells read | Commits | Total wait | Marks remaining | Plane rank |
| ---: | ---: | ---: | ---: | ---: |
| 48 | 31152 | 102070 | 2 | 2 |
| 52 | 31388 | 104194 | 0 | 1 |

The latter matrix kills (1, r⁷²⁸⁰⁶). Changing the third wait of the middle
launch list by either +1 or −1 restores rank two. For the four-list reading,
the intercept is 1 + 1/R and the slope is −r²⁰⁵³²; appending thirteen blank
periods keeps the intercept and gives slope −r⁻⁹⁴⁴. This checks the first
rank drop and both directions of scaling, not a numerical expansion of the
final erasing word.

Run `scripts/check.sh frontier` for the proof including the last rank drop,
the program reduction and the transitive axiom check.
