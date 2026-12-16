# Peng (2026): Undecidability of identity and membership for 2 × 2 rational matrix semigroups

**Citation.** Xuyang Peng, *Undecidability of identity and membership for
2 × 2 rational matrix semigroups*, Hexagon 2612.02002v1, 14 December 2026.

- Work identity: [hexagon:2612.02002v1](https://hexagonmath.org/2612.02002v1); no DOI assigned on the record
- Canonical source: <https://hexagonmath.org/pdf/2612.02002v1>
- Local artifact: `peng-2026-identity-membership-rational-matrices.pdf`
- Version and status: v1 preprint, 16 pages
- Retrieved: 2026-12-16
- SHA-256: `5389c7518ba1839aa849bf6f1d650cd451253ba98dbbbc3899e22f32596437aa`
- Access and retention: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); unmodified PDF
- Provenance: the submission credits GPT-6.3 Astra with the proof and manuscript and reports no human verification.
- Synopsis basis: submission record, theorem statements and selected proof passages in §§1–4 and 7

## Synopsis

For a prime p, write C(t) for the matrix with rows (t, −1) and (1, 0).
Theorem 1.1 claims computable-enumerability completeness of testing whether
a positive product of a fixed list in SL₂(ℤ[1/p]) together with C(a + p⁻¹⁵)
equals the identity, given the integer a. Theorem 1.2 fixes the entire
generating set, excludes the identity from the positive products, and claims
the same complexity for membership of C(a − p⁻²). The introduction gives
p³⁰ + 45,000 as an upper bound on each list size.

The construction uses the digit instructions of Quartz, Shevchenko,
De Sterck and Liu. A legal walk specifies a second column. Triangular
matrices on the right supply digits correcting the first column, with
start loops for extra digits (Lemma 2.1). Two changes of lattice mark the
sides of a computation. Proposition 3.1 recovers a reached column from
a product with the minimum denominator in the absence of a legal terminal
exit. A legal exit in the identity reduction instead gives a matrix of
order four. Section 7 changes basis to obtain the companion targets.

## Assessment and use

This is prior work for the exact-membership consequence of
[the two-letter construction](../binary_rational_subset.html#sources).
No theorem in this repository depends on the preprint. No specific defect
was identified in the portions inspected. An independent verification would
need to check the full cancellation analysis, the transfer of local instructions
to prime powers, both programs and the size bound. The stated theorems
do not give unrestricted two-generator projective incidence.
