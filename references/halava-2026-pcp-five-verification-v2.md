# Vesa Halava: A detailed verification of Neary’s PCP(5) construction

**Citation.** Vesa Halava, *A detailed verification of Neary’s PCP(5) construction*, preprint v2, 3 December 2026 (v1: 22 November), 15 pp.

- Work identity: arXiv:2611.29559; DOI 10.48550/arXiv.2611.29559
- Canonical source: <https://arxiv.org/abs/2611.29559v2>
- Local artifact: `halava-2026-pcp-five-verification-v2.pdf`
- Retrieved: 2026-12-16
- SHA-256: `b632f3e189f5c9972cac39190ce9dcefc28117505a72751c3276a5b8ebf3a96c`
- Access and retention: CC BY 4.0; unmodified PDF
- Synopsis basis: record, theorem statements and selected passages; not a complete proof audit

## Synopsis

Theorem 1 proves undecidability for five binary pairs. Lemma 2 constructs
a binary tag system of deletion number β with b ↦ b, c ↦ Ub and start
(Ub)[β−1:]. The cyclic-tag doubling pass uses modified appendants μμ at
indices 45 and 46 to handle live counters preceding D. Four tiles simulate
the queue. A fifth closes the match using a run of |Ub| + 99 ones, as
suggested by Rote. The bound on runs of c in reachable words excludes a
premature close. Section 4 proves soundness for arbitrary matches.

## Assessment and use

This verifies a repaired construction, not the shorter terminal tile.
The [companion](https://doi.org/10.5281/zenodo.24778217) is reported to
formalize the reduction; not rebuilt here. Historical comparison for tag
simulation and closing conditions. [Halava–Salo](halava-salo-2026-pcp-four-pairs-v2.md)
use the repaired cyclic source for ordinary PCP with four pairs.
