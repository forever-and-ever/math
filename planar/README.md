# Mortality of 5,285 planar integer matrices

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

**Replay:** run `scripts/check.sh planar` at the repository root. The published compiler
is a [pinned external dependency](https://github.com/j49liu/matrix_mortality_lean/tree/aada88d44685f75d360fd2ca273563d97ab354d2),
not vendored code. Its own Lean 4.31 toolchain and lockfile are used. Set `PLANAR_COMPANION`
to a clean checkout at that revision for offline reuse. The gate compares the transitive
axioms with [the reviewed snapshot](axioms.txt) and runs the default environment linters.
