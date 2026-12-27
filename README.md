# Mathematics

## Integer matrix mortality in dimensions two and three

[**Preprint (PDF)**](output/pdf/mortality.pdf) · [LaTeX](preprint/) · [Source ZIP](output/pdf/mortality-source.zip)

For fixed *d* and *k*, the mortality problem M<sub>d</sub>(*k*) asks:
given *k* integer *d* × *d* matrices, is some nonempty product zero?
Factors may repeat.

| Dimension *d* | *k* = 1 | *k* = 2 | *k* = 3 | *k* ≥ 4 |
| --- | --- | --- | --- | --- |
| 1 | Decidable | Decidable | Decidable | Decidable |
| 2 | Decidable | Decidable | **Open** | Undecidable |
| ≥ 3 | Decidable | Undecidable | Undecidable | Undecidable |

Two proofs give all the undecidable cases. Both use a rank-one matrix
to test for halting.

- [**M₂(4)**](https://eternalist.moe/math/matrix_mortality/planar_mortality/).
  Three invertible matrices are fixed. The fourth has rank one and
  a fixed image. Only its kernel varies.
- [**M₃(2)**](https://eternalist.moe/math/matrix_mortality/m3_2/).
  A is invertible and B has rank two. The product BA²B has rank one.

Repeating a matrix increases *k*. Appending a zero block to each matrix
increases *d*. Neither changes the answer.

### M₂(3): the open case

Mortality for three 2 × 2 matrices is equivalent to the following problem:

> Given two invertible 2 × 2 rational matrices and two lines through the
> origin in ℚ², can a possibly empty product of the matrices send the
> first line to the second?

For the projective maps x ↦ x + 1 and x ↦ −4/x, there is a
[fixed finite automaton](https://eternalist.moe/math/matrix_mortality/binary_rational_subset/)
for which it is undecidable, given a natural number N, whether any
accepted word sends −N to zero. Without the restriction, N translations
always suffice.

The shortcut Collatz predecessors x ↦ 2x and x ↦ (2x−1)/3,
**with inverses**, also admit [one fixed automaton](https://eternalist.moe/math/matrix_mortality/collatz_group/)
making both the test from −N to zero and exact membership of
translation by N undecidable. This leaves the forward pair open.

A [fixed finite automaton on two strictly positive integer matrices](audits/clock-trades.md)
also gives undecidability. The target line and matrices are fixed;
only the positive rational starting line varies. Removing the
automaton allows an immediate shortcut to the target.

For addition of one, halving and reciprocation under regular control,
[one reciprocal is decidable and two suffice for undecidability](https://eternalist.moe/math/matrix_mortality/two_reciprocals/).
Here the starting points are positive dyadic rationals and the target is 1.

Without regular control, addition of one and x ↦ N/x admit an
[all-endpoint decision for every nonzero integer N](audits/exceptional-reciprocals.md#reading-the-parameter-from-two-matrices).
The proof uses [positive descent](audits/positive-reciprocals.md)
and [two returns in the ternary case](audits/third-reciprocal.md).

Addition of one and x ↦ ax/(1−cx) have [all-endpoint tests](https://eternalist.moe/math/matrix_mortality/binary_transit/)
for every integer c at [a = 2](audits/binary-transit.md) and
[a = 3](audits/ternary-transit.md). In the affine pair 2x and
(x−1)/3, a [finite cover of weighted diagrams](https://eternalist.moe/math/matrix_mortality/collatz_cover/)
decides all rational endpoints and proves Le and Smith’s cycle
conjecture for the loosened Collatz graph. The tripling step there
is allowed even at even inputs.

If 2x and (x−1)/3 occur as [two forward words](https://eternalist.moe/math/matrix_mortality/affine_words/)
in a common rational coordinate, the **entire binary pair** has a
decision procedure. When a generator moves infinity, the projective
monoid is a group containing a principal congruence subgroup.

From zero, 3z+1 and −(z+1)/2 reach
[exactly the dyadic rationals](https://eternalist.moe/math/matrix_mortality/negative_half/).
Lean checks all 359 branches of the descent certificate and the
resulting three-matrix divisibility test. With the second move preceded
by any fixed positive number of inverse tripling steps, a separate
[all-endpoint test](https://eternalist.moe/math/matrix_mortality/negative_half/#endpoints)
applies.

For independent slopes a and 1/b with integers |a|,|b| > 1,
[a mixed word of slope ±1/2](https://eternalist.moe/math/matrix_mortality/mixed_slopes/)
suffices to decide reachability on all rational endpoints.
A residue criterion covers larger bases.
[Borrowing across digits](https://eternalist.moe/math/matrix_mortality/digit_debt/)
also handles a density-one set of slopes in progressions where the
single-step criterion always fails.
For any coprime signed bases n,r of absolute value above one,
[a band in every admissible class](https://eternalist.moe/math/matrix_mortality/digit_band/)
decides the slopes n and 1/(r nᵉ) for every sufficiently large e,
uniformly in n. For r = ±3 and 1 < |n| ≤ 32 prime to three,
[even e = 1 suffices](https://eternalist.moe/math/matrix_mortality/rational_bands/#landing),
including when the two affine maps are noncommuting words.

For every integer n ≥ 2 the pair x+1, nx/(1−cx) has an
[all-endpoint decision](https://eternalist.moe/math/matrix_mortality/prime_transit/)
whenever n/c is a positive integer. At integral c, 26 runs of
the second letter suffice. At c = n/2, [exponential alternation
can be necessary](audits/prime-transit.md#9-half-a-step-forces-exponential-alternation).

[Two words decide the whole pair](https://eternalist.moe/math/matrix_mortality/cusp_transfer/):
if two positive words act in the same rational chart as x+1 and
−1/(1+nx) or nx/(1−nx), n an integer ≥ 2, the entire binary orbit
problem is decidable. A mixed word with integral tr²/det makes
the action transitive. This includes a [test for rational slopes](audits/cusp-transfer.md#1-recognizing-examples)
such as 3x/(2−3x).

[One cycle decides all endpoints](https://eternalist.moe/math/matrix_mortality/one_cycle/):
for addition of one and −1/(x+a/b) with nonintegral a/b < 2,
one cycle using the reciprocal reachable from zero suffices.
For [5/12](audits/one-cycle.md) every reduced fraction with
denominator prime to 12 reaches every other such fraction.

[Two doublings and a crossing](https://eternalist.moe/math/matrix_mortality/binary_digits/):
if words act as 2x and 2x−1 and a third sends infinity into (0,1),
the full pair is decidable. No translation word need be supplied.

In [squarefree bases above two](https://eternalist.moe/math/matrix_mortality/digit_crossing/)
complete digits and a real crossing force both inverses. Repeated
primes add finite local tests. The [two-gap argument](https://eternalist.moe/math/matrix_mortality/rational_bands/)
tests the crossing for either orientation. Two words giving a nonzero
translation and an affine map of slope other than ±1 in the same chart
suffice for decision on the **whole pair**.

For [strictly positive pairs without a common eigenline](audits/height-peaks.md),
a spectral criterion characterizes a uniform height bound for
all walks. A finite sufficient test gives [polynomial-time search](audits/quadratic-hits.md)
for each fixed pair passing it. With primitive products the height
criterion alone gives [subexponential search](https://eternalist.moe/math/matrix_mortality/extremal_words/)
via an entropy formula for extremal words. A single rational target can still force
a unique word of quadratic length in the input bits.
Two fixed [determinant-seven matrices](MatrixMortality/PeakForced.lean)
can force a unique word with an exponential rise and fall in height.
For that same pair a [count of reachable pairs](audits/rare-hits.md)
shows that a bit-polynomial test decides all but an O(H^(−2/5))
fraction even among the yes instances of endpoint heights at most H.

A [two-query reduction](MatrixMortality/Undecidability/PlanarReduction.lean)
turns each triple into two pairs of 3 × 3 matrices. The triple is mortal
if and only if at least one pair is. Both matrices in each pair have
rank two, a case that remains open.

## [Sparse generation of congruence subgroups](https://eternalist.moe/math/congruence_subgroups/)

Fix the upper-left entry q of every generator in Γ₀(N). For q
coprime to N, does the resulting group contain Γ₁(N)? Bettin et al.
conjecture this for every sufficiently large q.

* [A large power divisor](https://eternalist.moe/math/congruence_subgroups/slice_saturation/)
  suffices: fix b ≥ 2 coprime to N. Every multiple of bᵉ coprime to N
  works for an effective e depending only on N and b.
* [Whole progressions](https://eternalist.moe/math/congruence_subgroups/slice_offset/)
  work around any fixed nonzero integer h, apart from h itself.
  The modulus can be squarefree with arbitrarily large prime factors.
* [Linear recurrences](https://eternalist.moe/math/congruence_subgroups/power_slices/)
  supply both upper-left and lower-left entries. Just two lower-left
  values suffice to generate Γ₁(N): N and a higher power of N.

Without inverses, the nonnegative part of Γ₁(N) is not finitely
generated for N ≥ 2. But [two rational shears](https://eternalist.moe/math/congruence_subgroups/positive_part/)
have precisely that monoid as their integral products. The proof
uses [ratios of divisors](audits/divisor-ratios.md).

## Verification

[One Lean theorem](planar/Planar/RelayTable.lean) verifies the table for all
positive dimensions and generator counts except M₂(3). The [decidable
cases](MatrixMortality/Undecidability/MortalityDecision.lean) have primitive-recursive
tests. All the undecidable cases are [recursively enumerable complete](planar/Planar/RelayFrontier.lean):
a search can find a zero product if one exists, and any halting problem
can be translated into a mortality question of the given size.

The [planar proof](planar/Planar/ShuttleEnd.lean) and the
[three-dimensional proof](planar/Planar/RelayMortality.lean) both start
from program halting. For the latter, Lean verifies that the search for
a reader always terminates, emits two integer matrices of ranks three
and two, and preserves both answers for unrestricted products.

Run [the Lean checks](BUILDING.md) with `./scripts/check.sh proofs planar`.

---

Astra 6.3 proved both undecidability bounds and the results on restricted
products. GPT-5.6 Sol gave the two-query argument, which Astra 6.3 formalized.
Results elicited by [@eternalism_4eva](https://x.com/eternalism_4eva).
