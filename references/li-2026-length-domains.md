# Qiaoshu Li: Undecidability of Word Equations with Length Constraints

**Citation.** Qiaoshu Li, *Undecidability of Word Equations with Length Constraints*, preprint dated 4 December 2026, 20 pp.

- Work identity: DOI 10.5281/zenodo.24817909
- Canonical source: <https://zenodo.org/records/24817909>
- Local artifact: `li-2026-length-domains.pdf`
- Retrieved: 2026-12-16
- SHA-256: `43a68ca6f3f6f8ed118dbd0179317e33e6195812002c547f5263f1fbee33f4c7`
- Access and retention: CC BY 4.0; Zenodo MD5 matched; unmodified PDF
- Synopsis basis: record, theorem statements and selected passages; not a complete proof audit

## Synopsis

Theorem 1.1 reduces natural-number polynomial solvability to a single
binary word equation in which each variable occurs once on each side,
with linear equalities on lengths. Empty words are allowed. Theorem 1.2
fixes a Presburger domain for the lengths of groups of variables. The
uniform problem over equations and group assignments is decidable iff
the maximal rank of the periods of a semilinear component is at most
one. Corollary 1.3 separates one common unknown length from two reusable
unknown lengths. The stronger hardness uses a finite disjunctive reduction.

The argument uses a scaled matrix orbit and a signed register. Lemma 5.1
packs a tuple into two read-only parameters R,G, with field j recovered
as G modulo 1+(8+j)R and checked against R. Theorem 6.1 turns the program
into an equation with lengths affine in the parameters. Theorem 8.1
computes eventual periodicity of the solution spectrum on an affine ray.

## Assessment and use

The author distinguishes previously formalized parts and executable
checks from a single end-to-end Lean theorem, which is not claimed. The
two parameters are reusable across unboundedly many variables, not two
generators of a semigroup. No independent proof audit here.
