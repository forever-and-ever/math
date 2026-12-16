# Integer matrix mortality in dimensions two and three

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

## M₂(3): the open case

Mortality for three 2 × 2 matrices is equivalent to the following problem:

> Given two invertible 2 × 2 rational matrices and two lines through the
> origin in ℚ², can a possibly empty product of the matrices send the
> first line to the second?

For the projective maps x ↦ x + 1 and x ↦ −4/x, there is a
[fixed finite automaton](https://eternalist.moe/math/matrix_mortality/binary_rational_subset/)
for which it is undecidable, given a natural number N, whether any
accepted word sends −N to zero. Without the restriction, N translations
always suffice.

For addition of one, halving and reciprocation under regular control,
[one reciprocal is decidable and two suffice for undecidability](https://eternalist.moe/math/matrix_mortality/two_reciprocals/).
Here the starting points are positive dyadic rationals and the target is 1.

A [two-query reduction](MatrixMortality/Undecidability/PlanarReduction.lean)
turns each triple into two pairs of 3 × 3 matrices. The triple is mortal
if and only if at least one pair is. Both matrices in each pair have
rank two, a case that remains open.

## Verification

Lean verifies the [decidable cases](MatrixMortality/Undecidability/MortalityDecision.lean)
and the [four-matrix proof](planar/Planar/ShuttleEnd.lean) end to end.
For M₃(2), the [Lean reduction](planar/Planar/RelayPhrases.lean) assumes
two layout certificates. The [remaining formalization](FORMALIZATION.md#the-three-dimensional-pair)
is to construct both certificates for every input and compute the integer
matrices as in the paper.

Run [the Lean checks](BUILDING.md) with `./scripts/check.sh proofs planar`.

---

Astra 6.3 proved both undecidability bounds and the results on restricted
products. GPT-5.6 Sol gave the two-query argument, which Astra 6.3 formalized.
Results elicited by [@eternalism_4eva](https://x.com/eternalism_4eva).
