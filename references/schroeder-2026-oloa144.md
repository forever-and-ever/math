# Michael Schroeder: Universal Computation With 144 Residue Classes: A One-State Linear Operator Algorithm

**Citation.** Michael Schroeder, *Universal Computation With 144 Residue Classes: A One-State Linear Operator Algorithm*, preprint 1.0, 28 September 2026, 23 pp.

- Work identity: DOI 10.5281/zenodo.23018009
- Canonical source: <https://michaelschroeder.ai/research/OLOA144/oloa144_manuscript.pdf>
- Local artifact: `schroeder-2026-oloa144.pdf`
- Retrieved: 2026-12-16
- SHA-256: `bc59d76eb6e4b6d2591785fbf04807596a1003b8be6ea580d6961b3c815b1845`
- Access and retention: CC BY 4.0 (Zenodo); author SHA-256 and archive MD5 matched; unmodified PDF
- Synopsis basis: record, theorem statements and selected passages; not a complete proof audit

## Synopsis

Theorem 1.1 gives an explicit fixed table of affine rules selected by
residues modulo 144. Programs and inputs enter through a computable
initial integer. A successful run stops in class 43 or 139 and an
external decoder reads its value. Divergence is preserved; the claimed
halting set is computably enumerable complete.

The machine encodes a location s and two nonnegative counters X,Y as
Kₛ·2ˣ·Bₛʸ + oₛ with Bₛ = 3 or 9. Equation (5.2) uses 9ʸ ≡ 1+8Y mod 16 to
read the parity of Y precisely on the exit X = 0. Section 6 accounts for
140 occupied residues, including two halts, and four identity fillers.
Appendix A lists the coefficients.

## Assessment and use

A local parse of all 144 rows checked divisibility and nonnegative output
on each continuing residue progression. The 103 distinct continuing maps
have 37 slopes, all products of powers of 2 and 3 with integer exponents.
The [companion](https://michaelschroeder.ai/research/OLOA144/companion)
reports a Lean proof, not replayed here. This is a residue-guarded
construction, not a proof for arbitrary compositions of the same maps.
