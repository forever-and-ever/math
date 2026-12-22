# Integer matrix mortality

[The table theorem](Planar/RelayTable.lean) covers every positive
dimension and generator count except three matrices in dimension two.
The [two minimal lower bounds](Planar/RelayCorners.lean) give
[recursively enumerable completeness](Planar/RelayFrontier.lean) at
every undecidable entry.

## Four planar matrices

**3 fixed nonsingular integer 2 × 2 matrices and one variable rank-one
matrix suffice.** Only the kernel of the last matrix varies. No algorithm
decides mortality even on this restricted family.

Astra 6.3, elicited by @eternalism_4eva. [Exposition](https://eternalist.moe/math/matrix_mortality/planar_mortality/)
· [Lean theorem](Planar/ShuttleEnd.lean) · [Axiom snapshot](Frontier.txt)
· [Earlier proofs](Archive.md)

### Reading the proof

A rank-one separator asks whether a word in three fixed matrices takes
one line to another. Read the word backwards from the target.

1. [Alphabet](Planar/Alphabet.lean) and [Gains](Planar/Gains.lean) give
   three equal-slope words in **two** affine maps. They read a bit or
   write a pattern. [Net](Planar/Net.lean) checks prefixes by real
   intervals and residues. [ParserSoundness](Planar/ParserSoundness.lean) proves
   completeness of this check; [Spelling](Planar/Spelling.lean)
   recovers the digit.
2. [Straight](Planar/Straight.lean) forces every write to start in a
   long zero corridor. The offset of the write chooses a graph edge.
   [Fields](Planar/Fields.lean) and [Etch](Planar/Etch.lean) check
   the old state and the digit and install the new state. A third
   matrix changes the denominator only at a designated gate.
   [Prism](Planar/Prism.lean) proves both directions and
   [Operators](Planar/Operators.lean) handles unrestricted products.
3. [Tracks](Planar/Tracks.lean) gives the pulse rules. The reflected
   shear in [Taps](Planar/Taps.lean) reverses the sign and changes
   the denominator. [GeometricSum](Planar/GeometricSum.lean) sums any number of
   consecutive reflections. [LiftOff](Planar/LiftOff.lean) gives translation,
   [Timer](Planar/Timer.lean) removes a fixed cost, and
   [Trades](Planar/Trades.lean) gives the division traces.
   [Mass](Planar/Mass.lean) controls the real tails of Laurent sums.
   [Reader](Planar/Reader.lean) and the [certificate](Planar/Splits.lean)
   exclude all unintended division exits.

The numerical graph computes **backwards**. Multiplying by 3/2 trades
a factor of two for a three. Multiplying by 4/3 trades a three for
two twos. Their order changes the control but not the net trade.

4. [Cargo](Planar/Cargo.lean) stores both counters in one positive load.
   [Crossbar](Planar/Crossbar.lean) moves that load between two balances.
   [ScanLoad](Planar/ScanLoad.lean) and [LoadPath](Planar/LoadPath.lean)
   recover and realize the instructions of Ivanov’s U2.
5. [Dials](Planar/Dials.lean) checks the current instruction while the
   next is written. [ControlWords](Planar/ControlWords.lean) gives six explicit words.
   Their [parsing](Planar/ReturnWord.lean), [dial action](Planar/Rotate.lean)
   and [balances](Planar/Stroke.lean) turn single fractions into whole
   transfers. [Wins](Planar/Wins.lean) covers even an unchecked last division.
6. [Mark](Planar/Mark.lean) uses only divisibility to allow or reject
   addresses. A [slot prime](Planar/Impact.lean) forces each landing;
   [Reap](Planar/Reap.lean) forces the data test on the descent.
   [Carry](Planar/Carry.lean) proves exactness for numerical walks.
7. [Inverse](Planar/Inverse.lean) and [Lift](Planar/Lift.lean) connect
   arbitrary products to the numerical graph in both directions.
   [Mesh](Planar/Mesh.lean) and [ShuttleEnd](Planar/ShuttleEnd.lean)
   give the primitive-recursive
   rank-one input, the nonempty-word reduction and
   `Planar.Shuttle.planar_4`.

The bound counts matrices, not bits. Even the set of slot primes alone
has more than 10³² elements. [Earlier proofs](Archive.md) include
constructions with much smaller control tables.

## Two letters with a finite automaton

A different use of the pulse arithmetic gives [a fixed rational subset
with undecidable membership](../binary_rational_subset.html). The letters
act by x ↦ x+1 and x ↦ −p²/x, with p any fixed integer at least two.
The input is just the exponent of the translation.
[RelayEnd](Planar/RelayEnd.lean) proves undecidability for exact matrices
and for projective incidence with the same regular restriction.
Dropping that restriction would make all these queries succeed.

## The group of Collatz predecessors

[One fixed rational subset](../collatz_group.html) has undecidable
membership even on integer translations. The letters are the two
shortcut Collatz predecessors and the inverse of their composition.
[Tagged](Planar/Tagged.lean) proves exact cancellation using just two
primes. [CuspLoad](Planar/CuspLoad.lean) checks U2 simulation,
[CuspLanguage](Planar/CuspLanguage.lean) proves regularity and
[CuspEnd](Planar/CuspEnd.lean) gives both reductions from halting.
The theorem requires inverses and regular control.
Astra 6.3, elicited by @eternalism_4eva.

## Two three-dimensional matrices

[RelayPhrases](Planar/RelayPhrases.lean) proves the reduction to the
three-dimensional pair **conditional on two layout certificates**.
[Layout](Planar/RelaySites.lean) accounts for every possible choice
up to the first pulse or gate. `Casting` supplies the reverse direction
by balancing each allowed segment. [RelaySplice](Planar/RelaySplice.lean)
reduces these tasks to **two finite tables**. [RelayLocal](Planar/RelayLocal.lean)
proves that the finite tables cost no extra hypothesis given one-tick
checks with finitely many slopes, the prime-power numerator condition
and balances for all phrases. [RelayLedger](Planar/RelayLedger.lean)
derives the balance from signed field and activation sums.
[RelayCircuit](Planar/RelayCircuit.lean) proves that the local control
tests accept exactly the prefixes of legal plans, before the physical
placement of the taps. [RelayDrench](Planar/RelayDrench.lean) gives the
response of the shared mask of fast taps in integer cells, including
unintended deliveries. [RelayInterlock](Planar/RelayInterlock.lean)
proves that the actual changes to those cells enforce the tests.
[RelayCasting](Planar/RelayCasting.lean) constructs the spelling side of
the reduction: its reader has a finite funding table for every input
above the threshold. [RelayScrutiny](Planar/RelayScrutiny.lean)
handles an attempted reading of a frame, including failed tests.
[RelayHarbor](Planar/RelayHarbor.lean) supplies the panels at gates.
[RelaySentinel](Planar/RelaySentinel.lean) builds the unrestricted
watch. [RelayAccord](Planar/RelayAccord.lean) constructs both finite
tables for the same reader and equates its mortality to halting.
[RelayQuotation](Planar/RelayQuotation.lean) puts that reader in a
family with primitive-recursive numerical data.
[RelaySearch](Planar/RelaySearch.lean) checks the finite evidence and
[RelaySelector](Planar/RelaySelector.lean) proves totality of the search.
[RelayEmit](Planar/RelayEmit.lean) gives the integer entries, and
[RelayMortality](Planar/RelayMortality.lean) reduces program halting to
mortality of a pair of ranks three and two. See the
[proof map](../FORMALIZATION.md#the-three-dimensional-pair).

## Verification

Run `scripts/check-planar.sh frontier` from the repository root. This uses
the [pinned Lean 4.31 companion](https://github.com/j49liu/matrix_mortality_lean/tree/aada88d44685f75d360fd2ca273563d97ab354d2)
without exposing private parser lemmas. Set `PLANAR_COMPANION` to a clean checkout
of that revision for offline replay. The [frontier](Frontier.lean) and
[archive](Archive.lean) have separate axiom and environment checks.
The frontier replays the [shared modules](../Verification/Table.lean),
including the physical reader and the decision algorithms, from source
in the companion environment. No compiled Lean
artifact crosses toolchain versions. `scripts/check.sh planar` runs both.

## A different question: what can five matrices express?

Let an integer map have four rules, one for each remainder *i* modulo four:
*4t+i* goes to *aᵢt+bᵢ*, with *aᵢ* odd and nonzero. Fix a destination *h*. A word
in the four inverse maps starting at *h* reaches integer *n* exactly when the
forward trajectory from *n* hits *h*. An invalid inverse introduces an odd denominator
prime; later additions of integers, multiplications by four and divisions by nonzero
odd integers cannot remove it. One rank-one separator turns this point query into
mortality of five integer matrices. The [Lean theorem](../MatrixMortality/CoprimeBranches.lean)
holds for every positive modulus with multipliers coprime to it. It isolates a single deterministic
trajectory, unlike the branching reduction above.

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
