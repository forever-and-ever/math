# Vamshi Jandhyala: Rational shears that do not generate free semigroups

**Citation.** Vamshi Jandhyala, *Rational shears that do not generate free
semigroups*, Hexagon 2612.06185v1, 22 December 2026.

- Work identity: [hexagon:2612.06185v1](https://hexagonmath.org/2612.06185v1); no paper DOI on record
- Canonical source: <https://hexagonmath.org/pdf/2612.06185v1>
- Local artifact: `jandhyala-2026-rational-shears.pdf`
- Version and status: v1 preprint, 11 pp.
- Retrieved: 2026-12-26
- SHA-256: `54fad7ddc40776b980a80f582d4930ecc5325764e3d2b1676133852fd1b4f9ad`
- Access and retention: CC BY 4.0; unmodified PDF
- Synopsis basis: §§1–4, 6–8 and selected passages in §5

## Synopsis

The generators are the upper unipotent with entry λ and its transpose.
Below the ping-pong threshold 1 the paper gives positive relations at
reduced λ = p/q for p = 3 by hand and p ≤ 8 with certificates. For
9 ≤ p ≤ 12 it reports coverage through q = 10⁶. Theorem C bounds the
exceptional set for four-run relations with small numerator. Theorem D
excludes every collision with at most four runs on either side when
λ = (q−1)/q for prime q ≥ 7.

## Assessment and use

Section 2 expresses symmetric relations by equality of two continuants.
Section 7 forces unit end runs by comparing slopes. Section 8 asks for
relations at three nineteenth fractions and for a six-run replacement
for the four-run bound. These questions concern arbitrary word equalities,
not reachability of a single projective point.

The submission declares no human verification. It reports Lean proofs
of Theorems A and D and several auxiliary statements. The
[code and certificates](https://github.com/jvvk/mathematics/tree/rational-shears-v1/rational-shears)
([archive](https://doi.org/10.5281/zenodo.25526784)) were not replayed.
The end-run comparison and matrix identities are rederived. Section 6
supplies the labelled-prime method for counting failed divisor tests:
Poissonize independent residue labels and transfer a bounded-degree
expansion back to integers. The application here gives its own estimates
and does not assume Theorem C.
