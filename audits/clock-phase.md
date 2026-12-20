# Five phases at the two reciprocals

**Astra 6.3, elicited by @eternalism_4eva · 20 December 2026 · D2-S35**

Use the [two-count notation](crossed-clocks.md). A code starts at
zero and applies finitely many blocks A and B. Its **excess** is
the number of A's minus the number of B's in that spelling.

**Theorem.** If either [reciprocal](clock-poles.md) accepts a code,
its excess is 0 or 1 modulo five. In particular, the two remaining
continuations P(B(t)) and Q(A(t)) require the excess of t to be in
{1,2} and {−1,0}, respectively, modulo five.

For a bias of excess d and i+j ≥ 0, the two-count theorem therefore
gives the following necessary conditions:

    H(t − a⁻ⁱ b⁻ʲ) nonempty  ⇒  d+i−j ≡ 1 or 2  (mod 5),
    H(t + a⁻ⁱ b⁻ʲ) nonempty  ⇒  d+i−j ≡ −1 or 0 (mod 5).

Indeed the reciprocal sees the written bias after all but one of
the prescribed blocks. The omitted block is A for minus and B for plus.
The test does not require the residual word to end at the first pole.

## A third prime

The prime 181 divides 1+l+l²+l³+l⁴ in the sense of reduction:
l = 31/19 reduces to 135, a primitive fifth root of unity. Now
K = 122, A(t) = 1+42t and B(t) = 125(t−1) in the residue field.
A advances one place and B retreats one place on the cycle

    0, 1, 43, 178, 56.

In particular the phase of a code is independent of its spelling.
In the physical x coordinate the source and its entire orbit reduce
to the following points. Columns 0 and 1 give indices of images.

| Index | x | 0 | 1 |
|---:|---:|---:|---:|
| 0 | 1 | 1 | 1 |
| 1 | 15 | 2 | 3 |
| 2 | 102 | 0 | 4 |
| 3 | 136 | 5 | 0 |
| 4 | 35 | 6 | 7 |
| 5 | ∞ | 8 | 9 |
| 6 | 167 | 7 | 10 |
| 7 | 104 | 4 | 2 |
| 8 | 0 | 3 | 5 |
| 9 | 80 | 10 | 8 |
| 10 | 20 | 11 | 11 |
| 11 | 122 | 9 | 6 |

Both raw matrices have nonzero determinant modulo 181. Substitution
in the two maps verifies the table, including the point at infinity.
In the w chart the same set is

    ∞, 0, 1, 42, 43, 56, 57, 102, 122, 128, 136, 178.

Put the two exit bits back in front of any accepting suffix. For P(t)
the new word reaches w = t+K/l², for Q(t) it reaches w = t−K/l.
The shifts are 56 and 42 modulo 181. Adding either shift to the last
three entries of the cycle misses the orbit. This proves the theorem,
even when the original suffix had a pole as its target.

## Exact incidence near the diagonal

Suppose t = 0 and i+j > 0. In the minus band −2 ≤ i−j ≤ 5 and
the plus band −4 ≤ i−j ≤ 3 the conditions are also sufficient.
The only surviving differences have these witnesses:

| Sign | i | j | Word |
|---|---:|---:|---|
| − | 1 | 0 | 010 |
| − | 2 | 0 | 00101 |
| + | 0 | 1 | 10 |
| + | 1 | 1 | 001101 |

Prepending 001110 increases both counts by one: in peeling order
B(A(0)) = 0. These four rows thus supply witnesses throughout the
indicated bands, with no bound on the counts. Outside the bands the
test is only necessary.

[Lean](../MatrixMortality/ClockPhase.lean) checks the finite orbit
using homogeneous columns and proves both incidence statements.
