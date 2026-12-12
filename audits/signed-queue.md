# Signed queue: scope and arithmetic replay

**Claim.** Two fixed upper triangular nonsingular integer matrices and a fixed
row suffice for undecidable scalar zero reachability with varying column.
Adding a single rank-one generator of fixed kernel gives ordinary mortality on
three 3 × 3 integer matrices. See the [construction](../m3_3.html) and
[Lean reduction](../MatrixMortality/Undecidability/UniversalMortality33.lean).

## Interfaces checked

- The source is program halting at input zero. The tag simulation needs both
  directions of the halt-head promise. A queue of length one need not drain
  for an arbitrary production; the accepting simulation ends specifically
  with the halt letter, whose production is suppressed.
- Labels count *marks* removed, not all tape cells. A silent mark still
  appends two extra blanks. Its effect on the absolute output position is
  the same as that of a firing mark.
- The controls act on columns. A run of k waits then a commit is the
  matrix A Bᵏ, not Bᵏ A. The word parser also covers a last run without a
  commit. That run affects the wait polynomial and final gain but sends no
  pulse. An unbounded number of commits at one time still contributes at
  most one signed unit.
- The periodic tails are rational solutions of recurrences, not convergent
  series. The coprimality requirement applies to every tail. The bound is
  on signed reference coefficients only; guesses are not assumed bounded.
- An initial packet is nonempty. The empty scalar word evaluates to minus
  the mark weight before clearing. Exterior ordinary factors are invertible
  and a single separator cannot vanish. Integer rescaling is by nonzero
  factors for every word, not only for intended runs.

## Independent small instance

Take period 4, offset 1 on row 0 and silence elsewhere. Start with one mark
and 15 blanks. Use h = 28, b = 59, q = 473, p = 947. This replay uses the
smallest q > 8b. The Lean specialization multiplies q by (2P−1)Pb and sets
p = 2q+1 so that the same radix also works for the [binary
pair](four-state-mortality.md). The first block has
prefix 2, 0, 27 and four waits of 59. Pad to index 27, use 58, 59, 60,
then two waits of 59, 30 and padding to length 59. This costs 590 waits
and produces two marks at positions 5 and 6 in the appended word. They
enter at absolute positions 21 and 22 and are both silent. The first
aligned blank state is after 24 cells.

For a direct integer replay, clear the initial column and row separately.
Update (d,x,y) for k waits to (qᵏ(d+kx), qᵏx, (−p)ᵏy), then for a commit
to (q(d−by), px, −qy). Checking the dot product before each of the first
32 cells gives zeros only at 24 and 28. After cell count 32 the queue has
246 cells, all blank. Additional trailing waits of 1, 2, 3, 40 or 333
each break the zero. This replay exercises signs, multiplication order
and tail alignment. The universal quantifiers come from Lean, not the replay.

The [upper-right corner proof](triangular-corner.md) uses the same packet and
clock identities. Its initial column already passes the test, so excluding the
empty word requires a separate argument.
