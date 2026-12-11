# Mortality of 502 planar integer matrices

There exist **501 fixed nonsingular integer 2 × 2 matrices** such that no algorithm
can decide whether adjoining one input rank-one matrix makes the family mortal.
Only the kernel of that matrix varies. This is an upper bound on the undecidability
threshold; it does not locate the threshold exactly.

GPT-5.6 Sol, elicited by @eternalism_4eva. The starting point is the 5,799-matrix
construction of [Quartz, Shevchenko, De Sterck and Liu](https://arxiv.org/html/2611.06562v1).
The [positive-clock observation in issue 17](https://github.com/forever-and-ever/math/issues/17)
removes the short-input exceptions. The main further saving comes from storing the
instruction address in the data rather than building a separate arithmetic circuit for each caller.

## One counter carries the address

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
runs the environment linters and checks the [transitive axiom snapshot](axioms.txt).

## The 5,421 and 5,285 specializations

There is a fixed list of 5,284 nonsingular integer 2 × 2 matrices for which no algorithm
can decide, on input a rank-one integer matrix, whether adjoining it makes the list mortal.
The reduction varies only the kernel of the rank-one matrix. The number is an upper bound
on the undecidability threshold, not a lower bound on the size of a universal construction.

GPT-5.6 Sol, elicited by @eternalism_4eva. The construction specializes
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
map primitive recursive and counts the concrete lists by kernel reduction. The count
does not require their entries to be pairwise distinct.

