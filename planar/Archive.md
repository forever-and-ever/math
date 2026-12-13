# Earlier planar proofs

The [4-matrix proof](README.md) is independent of these reductions.

## Mortality of 5 planar integer matrices

The [signed 5-matrix version](https://github.com/forever-and-ever/math/tree/c74d485e84ddd168a6bfcece1bf896666581b473/planar)
uses two bit deletions and a separate pattern writer. It requires no
real bounds or binary prefix check. Run `scripts/check-planar.sh frontier`
at that revision to verify `Planar.Shuttle.planar_5`. Astra 6.3, elicited by
@eternalism_4eva.

## Mortality of 6 planar integer matrices

The [signed 6-matrix version](https://github.com/forever-and-ever/math/tree/eec86454db8c1c993bcfd170803d784fb2cbdc35/planar)
uses a shear and a separate load. It avoids the unbounded bursts of
the reflected shear and has a shorter division certificate. Run
`scripts/check-planar.sh frontier` at that revision to verify
`Planar.Shuttle.planar_6`. Astra 6.3, elicited by @eternalism_4eva.

## Mortality of 7 planar integer matrices

The [signed 7-matrix version](https://github.com/forever-and-ever/math/tree/201f9814d0ccf19ee9513406d251a3c7a2b4a1dc/planar)
separates payment and translation into two matrices. It proves the
finite-state compiler and realizes both contractions with a single split
operation. Its shorter arithmetic avoids the two-price timer. Replay
`Planar.Shuttle.planar_7` with `scripts/check-planar.sh frontier` at
that revision. Astra 6.3, elicited by @eternalism_4eva.

## Mortality of 9 planar integer matrices

The [signed 9-matrix version](https://github.com/forever-and-ever/math/tree/d5d43fd06388e1499be95a9a6bc4eefb6fe28854/planar)
uses a periodic address table, two turns and two commands. Its parser
admits two extra moves, which the control rules out on computing walks.
The two-rate counter simulation is shared with the 7-matrix construction.
Run `scripts/check-planar.sh frontier` at that revision to verify
`Planar.Shuttle.planar_9`. Astra 6.3, elicited by @eternalism_4eva.

## Mortality of 10 planar integer matrices

The [signed 10-matrix version](https://github.com/forever-and-ever/math/tree/a3fdbd01c909d85411ec545cda4b593cefa1c54b/planar)
uses two contractions, 2/3 and 3/8, through one exit. Its arithmetic
has no surplus moves, and the split calculation ends before the first
pulse on the address table. Run `scripts/check-planar.sh frontier` at
that revision to verify `Planar.Shuttle.planar_10`. Astra 6.3, elicited
by @eternalism_4eva.

## Mortality of 11 planar integer matrices

The [signed 11-matrix version](https://github.com/forever-and-ever/math/tree/95f9baac683236a85bffc0d33912d763ecd3c782/planar)
uses a sixth and two fifths through a common exit, and three fifths
through a separate exit. Its three inverse multipliers act directly
on the two counter exponents. Replay with `scripts/check-planar.sh frontier`
at that revision.

## Mortality of 12 planar integer matrices

The [signed 12-matrix version](https://github.com/forever-and-ever/math/tree/3512d9ca2857700e14d8fc6fbee02fce23fb1ab3/planar)
has a separate sixth exit. It uses the same two orders of the three
inverse multipliers to store an instruction while advancing the clock.
Replay with `scripts/check-planar.sh frontier` at that revision.

## Mortality of 13 planar integer matrices

The [signed 13-matrix version](https://github.com/forever-and-ever/math/tree/8f612fcb813890748179eeac5c678e9f766f12bb/planar)
uses distinct gates to distinguish the two fifths. It checks every
incorrect reading before the arithmetic exit, so no check bits are
needed in the table. Replay with `scripts/check-planar.sh frontier`
at that revision.

## Mortality of 14 planar integer matrices

The [signed 14-matrix version](https://github.com/forever-and-ever/math/tree/d8c95715ac73d41a42b92823ed7e7317c04787bd/planar)
uses separate divisions by two and three. A clock tick takes two letters,
and each zero test takes a single instruction. Replay with
`scripts/check-planar.sh frontier` at that revision.

## Mortality of 15 planar integer matrices

The [signed 15-matrix version](https://github.com/forever-and-ever/math/tree/2a11e47cd2d2493e3ebce5414f29632fd780b0de/planar)
uses two translations instead of a register. Each row has a tooth for
every enabled instruction. A path checking one prime at a time certifies
that the initial counter has the right spacing. Replay with
`scripts/check-planar.sh frontier` at that revision.

## Mortality of 17 planar integer matrices

The [signed 17-matrix version](https://github.com/forever-and-ever/math/tree/59ccb38baf7a194e5514f9be384c07639ccea3a9/planar)
uses three digits and a phase switch. It checks only the first occurrence
of the data marker, so the program needs no divisibility encoding. Its
table has 6,300,000,000,000 digits. Replay with `scripts/check-planar.sh frontier`
at that revision.

## Mortality of 19 planar integer matrices

The [signed 19-matrix version](https://github.com/forever-and-ever/math/tree/ea7658357563d90037e1211bdf6fdd4fbf1e40c4/planar)
uses three translations, one for each direction through a table of crossings.
It also gives the initial scan its own matrix, allowing smaller arithmetic
coefficients. Replay with `scripts/check-planar.sh frontier` at that revision.

## Mortality of 33 planar integer matrices

The [signed 33-matrix version](https://github.com/forever-and-ever/math/tree/3615473fdf2afb3f7897e182680f62920f50a71f/planar)
uses a separate six-letter table reader. Its arithmetic has a shared zero scan
but private guessing loops. It gives a simpler introduction to the collision
test. Replay with `scripts/check-planar.sh frontier` at that revision.

The independent proofs below use the original arithmetic parsers. Replay them
with `scripts/check-planar.sh archive` at the current revision.

## Mortality of 112 planar integer matrices

There are **111 fixed nonsingular integer 2 × 2 matrices** for which no algorithm can
decide whether adjoining a given rank-one integer matrix makes the family mortal.
Only the kernel line of the last matrix varies. The least possible count is unknown.

Astra, elicited by @eternalism_4eva. [Quartz, Shevchenko, De Sterck and Liu](https://arxiv.org/html/2611.06562v1)
established planar undecidability with 5,799 matrices. Dot’s
[positive-clock argument in issue 17](https://github.com/forever-and-ever/math/issues/17)
removes their short-input exceptions. The two largest further savings are to store
the program address in the counter and to store the program’s lookup tables in matrix entries.

### Eleven matrices read a table of any finite length

Imagine two cyclic strings moving past the same reader. The first is the data:
*N* zeros followed by one marker. The second is a table of yes/no bits with a
distinguished last position. The reader must accept precisely when the data marker
meets a yes in the table. That is a lookup at *N* modulo the table length.

The table is a single integer in base 51,859. Its local digit is −1, 1 or 3 (yes, no or
delimiter, after removing its table offset); the data digit is 0 or 1. Their **sum identifies both digits uniquely**.
Six possible sums suffice no matter how long the table is. Reading the delimiter
reloads the table. After a successful test, the reader keeps rotating both strings
until the two end markers coincide, restoring the original unary data. A wrong
digit escapes the coding prime’s integral region and cannot return. Thus a matrix
word cannot use a failed lookup as a successful one. See [ROM](Planar/ROM.lean),
[Filter](Planar/Filter.lean), [decoding](Planar/ReadMask.lean) and [encoding](Planar/EmitMask.lean).

### One table-driven interpreter runs the program

Pack three fields in one unary length: the logical counter, an instruction row,
and a column. At a boundary the row is zero and the column names the current
machine state. Advance rows until an edge matches both that state and the counter
test. Hold the row fixed while advancing the column to that edge’s prescribed
operation and target. A second table authenticates the resulting column against
the **same row**. Finish advancing to a common dispatch row and call a shared
arithmetic routine. Its result is already at row zero, in the target-state column.

Four tables handle the row and column edits. They **share the reader**. The delimiter
of table *j* includes the offset 6*j* in its digit: in the physical coordinate
this is exactly the shift of *j* phase slots. Thus ordinary yes/no digits use common
matrices, but the delimiter authenticates the table before it reloads or exits.
The four filters together use 23 distinct instruction names: seven common ones and
four private ones per table. All six calls share
one much cheaper selector: the row has 401 possible values and each operation
has one of nine colors. The physical length modulo 3,609 identifies the pair
on every reachable dispatch boundary. One entry, one full turn, and six exits
therefore select all arithmetic calls. See [FastDispatch](Planar/FastDispatch.lean).
The bounds on each edit prevent the column from wrapping into a different row
or the row from wrapping into the data. [StoreSound](Planar/StoreSound.lean)
shows every successful run decodes to a real computation;
[StoreComplete](Planar/StoreComplete.lean) builds one for each halting input.

| Generators | Count |
| --- | ---: |
| Four filters with shared ordinary letters | 23 |
| One six-way arithmetic selector | 8 |
| Four shared arithmetic routines, excluding four fused entrances | 78 |
| Addition scan and combined finish/return | 2 |
| Input rank-one separator | 1 |
| **Total** | **112** |

The unfused interpreter has 121 matrices. In each of its four arithmetic routines,
the entrance letter is forced and the last letter must be followed by the return.
Multiply the entrance into the caller and the return into the last letter. The
addition routine’s entrance likewise folds into its callers. This saves nine matrices.
The soundness argument is just expansion: each fused matrix is a product of old ones.
For completeness [WordPath](Planar/WordPath.lean) and [SpliceRun](Planar/SpliceRun.lean)
prove that every required witness factors at precisely those boundaries.

[SpliceEnd](Planar/SpliceEnd.lean) proves `Planar.Splice.planar_112` for the
actual integer matrices. The saving is in the number
of generators, not coefficient size: the table period is 289,716,877,980. The operation keys share one address interval; their colors, not separate intervals, distinguish the calls.
The 502-matrix proof below avoids those tables and is the shorter route to planar
undecidability after the original compiler. An [independent-reader variant](https://github.com/forever-and-ever/math/tree/ac431f037c01c12a192ba05acd1ef8f60bbc2047/planar) uses 142 matrices. The [200-matrix intermediate construction](https://github.com/forever-and-ever/math/tree/91dc47b56583eea3d051d02ce417c2f1fbd08807/planar) uses a separate table for each call. The 112- and 502-matrix constructions replay with
`scripts/check-planar.sh archive`.

## The 502-matrix construction: one counter carries the address

For logical state q and counter x, set K = 30,001 and B(q) = 6,001 + 6q. The physical
unary length is N = K(x+1) − B(q) − 1. Its residue modulo K identifies q. A scanner with
cycle length dK simultaneously checks that address and the residue of x modulo d.
A full cycle is one integer matrix regardless of its length.

The four arithmetic operations multiply x+1 by 1/2, 1/3, 2/5 or 3/5 on their respective
domains. Suppose an edge from s to t calls the operation a/b. After the scanner restores
the unary word, subtract (b/a)(B(t)−1) − B(s) from its length. This is a nonnegative
integer. The shared routine can then apply a/b without knowing either s or t. Its output
exceeds the correctly biased target length by one; a fixed return letter removes that one.
Thus arithmetic takes **four routines for 269 calls**. A fifth, additive routine handles
cleanup and the unchanged value on a successful residue test. The clock starts at one,
so the intended computations have enough zeros to pay all these fixed subtractions.

## Why a scanner cannot accept the wrong instruction

In phase coordinates the pair (pᶻ, 1−pᴺ⁺¹) represents a scan with z zeros before the
next marker. At the prime p = 51,859 the denominator is a unit. The next digit is zero
if z is positive and one otherwise. A zero deletion decreases z; deleting the marker
restores the complete unary word of length N. Reading the wrong digit or phase leaves
the p-integral region, and no later physical letter repairs that error.

A successful selector therefore consumes exactly N zeros. If it takes k full turns
before exit j of the edge with source s, then N = K(kd+j+1) − B(s) − 1.
Comparison with the boundary encoding forces **both** the source state and the tested
residue. The arithmetic routine’s local converse then forces its actual output, even
for an adversarial product. Decoding repeats on a strictly shorter suffix of the word.
An empty word merely preserves the configuration; it cannot connect the halt and input states.

| Fixed generators | Count |
| --- | ---: |
| Pruned letters of the four shared arithmetic routines | 82 |
| Scanner entries and full turns (three moduli) | 6 |
| Selector exits: 269 arithmetic, 80 binary-test, 56 ternary-test, one cleanup | 406 |
| Arithmetic returns | 4 |
| Shared additive routine | 3 |
| **Fixed nonsingular total** | **501** |

The input rank-one matrix is the 502nd generator. No exact-cardinality or distinctness
assumption is necessary for the at-most-k problem. Some generators are products of long
fixed words: the construction minimizes the number of matrices, not their entry sizes.

## Kernel evidence and replay

[Address](Planar/Address.lean) proves the bias arithmetic; [Network](Planar/Network.lean)
counts the actual list. [Decode](Planar/Decode.lean) handles arbitrary products and
[Encode](Planar/Encode.lean) supplies every required witness. [Undecidable](Planar/Undecidable.lean)
provides the primitive-recursive input map and `Planar.Network.planar_502`.

Run `scripts/check.sh planar` from the repository root. The
[pinned companion](https://github.com/j49liu/matrix_mortality_lean/tree/aada88d44685f75d360fd2ca273563d97ab354d2)
has its own Lean 4.31 toolchain. Three upstream proof files keep their local parsing
lemmas private. The gate re-elaborates those files in temporary sibling namespaces,
making only four specified lemmas public. No upstream source or generated file is
vendored. Set `PLANAR_COMPANION` to a clean, pinned checkout for offline reuse. The gate
runs the environment linters and checks the [transitive axiom snapshot](Archive.txt).

## The 5,421 and 5,285 specializations

There is a fixed list of 5,284 nonsingular integer 2 × 2 matrices for which no algorithm
can decide, on input a rank-one integer matrix, whether adjoining it makes the list mortal.
The reduction varies only the kernel of the rank-one matrix. The number is an upper bound
on the undecidability threshold, not a lower bound on the size of a universal construction.

The construction specializes
[Quartz, Shevchenko, De Sterck and Liu](https://arxiv.org/html/2611.06562v1);
their original bound is 5,799. The clock shift and direct-exit pruning are due to
[the argument in issue 17](https://github.com/forever-and-ever/math/issues/17).

1. **Start one tick later.** The machine stores two counters and a clock as
   2ᵘ 3ᵛ 5ᵗ − 1. Starting at t = 1 preserves its tests. A forward simulation step never
   decreases this integer: a successful decrement multiplies its successor by 5/2 or
   5/3. Cleanup need therefore stop only at four. In reverse, the matrices start at this
   fixed halt configuration and seek the encoded input. See [Seed](Planar/Seed.lean).
2. **Discard unreachable shortcuts.** Every boundary counter on a witnessing run is at
   least four. No residue test or cleanup needs a zero-input exit, and no arithmetic
   instruction needs a one-letter prefix guess. This saves 378 letters, leaving 5,421
   matrices including the separator. Removing letters creates no new products.
   See [Prune](Planar/Prune.lean).
3. **Store the cycle, not its individual edges.** After the first zero in a residue scan,
   a word consists of full turns of a fixed directed cycle followed by a short exit.
   Use the integer product of each such block as one generator. Each binary test goes
   from four letters to three; each ternary test from six to four. There are 80 binary
   and 28 ternary tests, so this saves a further 136 matrices.
   See [Cycles](Planar/Cycles.lean).

The converse covers arbitrary products: replacing every block by its literal word gives
exactly the same projective action in the original alphabet. No assumption about legal
block boundaries is made. [Book](Planar/Book.lean) proves both directions and transfers
reachability to mortality. [Endpoint](Planar/Endpoint.lean) proves the input-to-matrix
map primitive recursive and counts the concrete lists by kernel reduction. The endpoints are `Planar.planar_5421` and `Planar.planar_5285`.
The lists need not have pairwise distinct entries.
