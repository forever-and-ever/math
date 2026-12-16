# Vesa Halava and Ville Salo: The Post Correspondence Problem with Four Pairs

**Citation.** Vesa Halava and Ville Salo, *The Post Correspondence Problem with Four Pairs*, preprint v2, 10 December 2026 (v1: 6 December), 16 pp.

- Work identity: arXiv:2612.09469; DOI 10.48550/arXiv.2612.09469
- Canonical source: <https://arxiv.org/abs/2612.09469v2>
- Local artifact: `halava-salo-2026-pcp-four-pairs-v2.pdf`
- Retrieved: 2026-12-16
- SHA-256: `ac0065b39f9d5c9c5b4f7aeb01566bb118f7c332a6984cbf56f97bb620ab80b6`
- Access and retention: CC BY 4.0; unmodified PDF
- Synopsis basis: record, theorem statements and selected passages; not a complete proof audit

## Synopsis

Theorem 1 and Proposition 7 give undecidability of ordinary PCP on four
distinct pairs of nonempty binary words. Lemma 3 constructs binary tag rules
b ↦ b and c ↦ P = Ub with deletion number d = 24p for a p-instruction cyclic
tag program. Put k = d − 1. The start word is the suffix P[2k:]. With
zero-based indices, |P| = 1 + qk, P[k−1] = c and P[jk−1] = b for 2 ≤ j ≤ q.
Two equal-length representations move a c by two positions while preserving
the exit offset. Every reachable halting word is b.

In §3, E(b) = 0ᵏaz and E(c) = a. The tiles are (E(b),0), (a,0), (E(b),az)
and (a,az E(U)). In a match each production follows exactly k deletions:
az on the upper row can only end a b-code. Section 4 uses the positional
guard to recover the intended start. A fixed two-bit code makes the instance
binary without changing the set of solutions.

## Assessment and use

The [Lean 4.35.0 companion](https://github.com/vosalo/PCP4) advertises both
an unrestricted formulation and a promise theorem on distinct nonempty
pairs. The authors credit ChatGPT with the four-pair construction. Neither
the build nor its full proof dependencies were checked here. Independent
source for the four-pair bound; unlike a fixed-boundary construction this
uses no extra terminal pair. It does not assert planar matrix mortality.
