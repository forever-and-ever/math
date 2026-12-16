# Sankalp Gambhir: Satisfiability of Word Equations with Length Constraints Is Undecidable

**Citation.** Sankalp Gambhir, *Satisfiability of Word Equations with Length Constraints Is Undecidable*, preprint v1, 8 December 2026, 27 pp.

- Work identity: arXiv:2612.13897; DOI 10.48550/arXiv.2612.13897
- Canonical source: <https://arxiv.org/abs/2612.13897v1>
- Local artifact: `gambhir-2026-word-equations-length-constraints.pdf`
- Retrieved: 2026-12-16
- SHA-256: `5b71c55293b012672f8c80a36001a80e98aeb13ab7e08337454f7449954ffbe6`
- Access and retention: CC BY-SA 4.0; unmodified PDF
- Synopsis basis: record, theorem statements and selected passages; not a complete proof audit

## Synopsis

Theorem 1 (PDF, §3) reduces natural-number Diophantine satisfiability to
positive existential conjunctions over addition, order, divisibility and
exactly two tests n/g ∈ U with g > 0, for any fixed unbounded set U of
positive integers with successive terms at least doubling. Choose B ≥ 2
above all values, B | D and B+1 | D. The tests H/D, (H+B)/(D+1) ∈ U
force equal quotients B by the gap, so H = DB and D ≥ B(B+1). For y < B
impose p < H, D | p and D+1 | p+y. Then p = Dy, and for x,z < B,
D+x | p+z is equivalent to z = xy.

Sections 4.5–4.7 use a nine-move Nielsen cycle at AABC = CDDB. Linked
return tests on profiles transformed by matrices commuting with the reverse
cycle isolate a single orbit of lengths. Its padded totals supply U. Theorem
5 and Corollary 6 yield undecidability for a single binary word equation with
a conjunction of length equalities, allowing empty variable values.

## Assessment and use

The paper reports a [Lean formalization](https://doi.org/10.5281/zenodo.24983990);
not rebuilt here. The gap argument supplies a low-count nonlinear source,
not a reduction of arbitrary linear and divisibility constraints to one
two-generator orbit. HTML and PDF theorem numbering differ.
