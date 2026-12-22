# Claude (2026): Mortality of 2×2 integer matrices is undecidable

**Citation.** Claude, *Mortality of 2×2 Integer Matrices Is Undecidable*,
Anthropic, Crypto Notes 000191, December 2026.

- Work identity: [note 000191](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable); no DOI listed
- Canonical source: [PDF](https://github.com/anthropics/crypto-notes/blob/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000191-matrix-mortality-undecidable/matrix-mortality-undecidable.pdf)
- Local artifact: `claude-2026-matrix-mortality-undecidable.pdf`
- Version and status: initial release, 22 December 2026, 20 pages, research note with accompanying Lean sources
- Retrieved: 2026-12-22
- SHA-256: `0b38cd8d0ae193d7dac09c5278d6e6c835b554c0ce3bad93f62a265cbc7bc919`
- Access and retention: MIT or CC0 1.0 per repository; unmodified PDF
- Synopsis basis: §§1, 3–5, opening of §6, repository summary and Lean guide

## Synopsis

Theorem 1.1 fixes a finite set of planar integer matrices of positive
determinant. Mortality after adjoining an input rank-one matrix is
undecidable. Section 3 gives the bound 4r+9 including the input, or
1,517 for the cited machine with 377 rules. Proposition 5.1 reduces
halting to a prescribed matrix product, exact vector reachability,
projective incidence and mortality. Theorem 1.2 concerns a fixed
subsemigroup of GL₂(ℚ). Clearing denominators preserves mortality and
incidence but need not preserve the prescribed product.

The walk in §5.1 leaves signed marks in ℤ². At most four points can
maximize one of four linear forms on the surviving marks. A convexity
argument gives a unique maximum for at least one form, so evaluation
with four primes detects every nonzero configuration (Lemma 5.4).
Affine labels suffice with graph control (Corollary 5.5). Conjugations
at the vertices enforce matching, after a residue test at 2 forces
exactly three switches (Lemmas 5.6–5.7). Theorem 1.3 instead uses
continued-fraction weights to prove undecidable membership for a fixed
subsemigroup of ℤ² ⋊ SL₂(ℤ), hence of SL₃(ℤ).

## Assessment and use

The nine-matrix bound cited in §3 was superseded by the four-matrix
proof on 13 December. The range for the minimum in Problem 3.1 is
three to four. The membership theorem differs from the fixed-target
rational subset result and overlaps [Peng](peng-2026-identity-membership-rational-matrices.md).
The independent-proof claim concerns [QSDL](quartz-2026-planar-matrix-mortality.md).
No replay of the accompanying Lean project or audit of §7. The binary
compression question uses the exact product in Proposition 5.1 and
the unmarked last two sweeps in Table 1.
