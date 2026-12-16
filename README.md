# Matrix mortality and finite reachability

Can a nonempty product of given integer matrices equal zero? The smallest
undecidable cases established here are:

| Dimension | Matrices | Proof |
| ---: | ---: | --- |
| 2 | 4 | [Moving both counters in one exponent](planar/README.md) |
| 3 | 2 | [Four waits and a seven-place reader](m3_2.html#result) |

To pass to a larger dimension, append a zero block to every matrix. To increase the
generator count, repeat one matrix. The only open case is **M₂(3)**.

The three-dimensional pair has ranks three and two. Between successive
rank-two cuts, zero or one clock tick gives an affine map. Two ticks
test for a halt and three change the denominator. A seven-place code
excludes the other waits on every successful product.
The [proof](m3_2.html) is mathematical, with [Lean-checked components](m3_2.html#verification).
The [planar proof](planar/Planar/ShuttleEnd.lean) and the [earlier nonplanar
bounds](Verification/Frontier.lean) M₃(3) and M₄(2) are formalized end to end.

The [decidable border](MatrixMortality/Undecidability/MortalityDecision.lean) is
primitive recursive: one dimension, one generator, or two planar matrices.
The case of two rank-two matrices in dimension three is unresolved.
[Two nonadaptive queries](MatrixMortality/Undecidability/PlanarReduction.lean)
to a decider for that rank profile would decide M₂(3). The proof for
ranks three and two does not answer those queries.

A [fixed finite automaton](binary_rational_subset.html#result) on two planar
maps makes projective incidence undecidable. Even exact membership of
a translation in the resulting rational subset of SL₂(ℤ[1/2]) is undecidable.
The restriction to accepted words is essential to this proof.

Two fixed affine maps on the rational line can read bits and write a pattern.
A third matrix changes the denominator. The same pair of affine maps checks
every transition by testing the input both on the real line and modulo a prime.
[Proof](planar_mortality.html#spelling) · [Lean reduction](planar/Planar/ShuttleEnd.lean).

Two fixed upper triangular 3 × 3 matrices and a fixed test row suffice for
undecidable scalar zero reachability. Equal-time pulses cancel; a pulse sent
one tick early writes a bit. A rational base forces the wait counts on every
successful word. Add one rank-one input for mortality.
[Proof](m3_3.html) · [Lean reduction](MatrixMortality/Undecidability/UniversalMortality33.lean).

The four-dimensional pair uses the same queue. A clock tick clears a spare
coordinate. Without a tick, that coordinate projects the computation onto a
plane. A correct run maps the plane onto a line; incorrect runs can steer
the line into the kernel of a second correct run.
[Proof](m4_2.html) · [Lean reduction](MatrixMortality/Undecidability/UniversalMortality42.lean).

For a zero in the upper-right corner, two upper triangular integer matrices of
order three suffice. The identity already passes this test. The [one-mark
construction](r3_2.html) makes a nonempty return equivalent to halting. Unlike
the mortality instances, every product is nonsingular.

The [archive](Verification/Archive.lean) checks the earlier mortality bounds.
Their other conclusions do not follow from padding: fixed-boundary correspondence,
scalar reachability with a common first column and exact realizations of prescribed
series. The [reading paths](matrix_mortality.html#reading) distinguish these questions.

The two frontier proofs are by Astra 6.3; the rational blocks are by Astra.
Individual articles credit the earlier work of GPT-5.6 Sol. Elicited by
[@eternalism_4eva](https://x.com/eternalism_4eva).

## Publications

- [Mathematics index](math.html)
- [Matrix mortality landing page](matrix_mortality.html)
- [Matrix mortality glossary](matrix_mortality_glossary.html): definitions and notation
- [Undecidable membership in a fixed rational subset of SL₂(ℤ[1/2])](binary_rational_subset.html)
- [M₂(4)](planar_mortality.html): 3 fixed matrices and one variable rank-one matrix
- [M₃(2)](m3_2.html): a rank-two cut and an invertible clock
- [M₃(3)](m3_3.html): `Z₃(2)` with fixed controls and row, and `M₃(3)`
- [R₃(2)](r3_2.html): a first return to the upper-right zero
- [M₄(2)](m4_2.html): the signed queue with one temporary coordinate
- [M₅(2)](m5_2.html): the binary five-state pair
- [M₃(5)](m3_5.html): `GPCP(4)` and `M₃(5)`
- [The paired scalar series](paired_scalar_series.html): three controls for four tiles
- [M₄(4)](m4_4.html): `Z₄(3)` and `M₄(4)`
- [Interface compression](interface_compression.html): cuts, bridges, and returns
- [Binary compilers](binary_compilers.html): `Z₆(2)` and `M₁₀(2)`
- [Matrix mortality by rational block digits](rational_blocks.html): `M₃(4)`, `M₄(3)`, and `M₆(2)`
- [M₈(2)](m8_2.html): `M₉(2)` and `M₈(2)`
- [A valuation guard in M₃(2)](m3_2_return_guard.html)
- [Shortcut-Collatz incidence](shortcut_collatz_incidence.html)
- [`M₃(5)` technical manuscript](paper/main.pdf)

## Supporting Material

- [Formal verification](FORMALIZATION.md): theorem map, axioms, trust base, and external seam
- [Salvage theorem registry](SALVAGE.md): reusable statements, evidence status, scope guards,
  operational uses, and promotion work
- [`M₃(5)` novelty record](NOVELTY.md): prior art and qualified priority claim
- [`M₄(4)` prior-art investigation](audits/m44-prior-art-2026-07-22.md): convention audit,
  claim ledger, version histories, and search coverage
- [`M₄(4)` adversarial audit](audits/m44-adversarial-audit-2026-07-22.md): correctness verdict,
  applied repairs, formal scope, and external dependency seam
- [Frontier campaign](FRONTIER.md): subsequent research targets
- [Local bibliography](references/README.md): preserved papers and source-specific audit notes

## Verification

The main project pins Lean and mathlib to `v4.33.1`; the planar compiler uses `v4.31.0`. Run:

```sh
./scripts/check.sh
```

Use `./scripts/check.sh proofs planar` for all the Lean components, or
`./scripts/check.sh publication` for the release gate. Compiled artifacts and successful
verification receipts are cached across worktrees. See [Verification Targets](BUILDING.md)
for target names, cache placement, invalidation, and independent reproduction.

Required host commands are `lake`, `uv`/`uvx`, `rustc`, `rustfmt`, `tectonic`, `xmllint`, `rg`,
`diff`, and GNU `sha256sum`. The script checks the reference corpus; builds and lints Lean;
compares the exact transitive-axiom snapshot; rejects proof escapes and linter suppressions; runs
the auxiliary finite certificates; validates the HTML expositions; and reproduces the
committed PDF byte-for-byte. PDF reproduction requires Tectonic 0.17.0, bundle v33, and
`SOURCE_DATE_EPOCH=1784606400`; the script fixes the latter two and rejects another Tectonic
version.

The audited theorem dependencies are exactly `propext`, `Classical.choice`, and `Quot.sound`.
There are no project axioms or admitted proofs.

## Publication

After committing changes to the exposition or its supporting artifacts, run:

```sh
./scripts/publish.sh
```

This repository then verifies and pushes itself, builds through Eternalist's
site contract, deploys, waits for CloudFront, and compares the live article
with the release build. A normal Git push does not update `eternalist.moe`.

## Priority

Neary's 2013 preprint claimed the same numerical `M₃(5)` bound through a four-pair PCP theorem
not retained in its refereed successor. No accepted prior proof was found.

To our knowledge, after a public-literature search through 22 July 2026, no prior proof
establishes `M₄(4)` or scalar zero reachability for three common-first-column `4 × 4` integer
matrices. The anti-diagonal quotient is standard linear algebra, and the rank-one
scalar-to-mortality separator is prior art. See [NOVELTY.md](NOVELTY.md) and the
[`M₄(4)` investigation](audits/m44-prior-art-2026-07-22.md) for the qualified claims.

To our knowledge, after searches through 24 July 2026, no prior proof establishes `Z₆(2)`,
`R₇(2)`, or `M₁₀(2)`. Generic binary coding, alphabet reduction, and scalar-to-corner transport
are prior art; the qualified technique claims are stated in [Binary Compilers](binary_compilers.html).
The changed-separator compiler strengthens the last bound to `M₉(2)`; any earlier `M₉(2)` result
would also have implied `M₁₀(2)` by zero-block padding.
The asymmetric construction further proves `M₈(2)`; its machine-checked statement is
independent of any assertion about priority.
