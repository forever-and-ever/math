# Xu Cao and Wenxuan Xiao: Minimum Rank in Irreducible Matrix Semigroups

**Citation.** Xu Cao and Wenxuan Xiao, *Minimum Rank in Irreducible Matrix Semigroups*, preprint 1.0, 15 December 2026, 16 pp.

- Work identity: DOI 10.5281/zenodo.25203245
- Canonical source: <https://zenodo.org/records/25203245>
- Local artifact: `cao-2026-minimum-rank.pdf`
- Retrieved: 2026-12-16
- SHA-256: `063439a534a16b7943e452538431be5b6ca91fcf1080e5bea396940b8e9a9716`
- Access and retention: CC BY 4.0; Zenodo MD5 matched; unmodified PDF
- Synopsis basis: record, theorem statements and selected passages; not a complete proof audit

## Synopsis

For positive target rank r, Theorem 1.1 claims c.e.-completeness of
attaining r with two generators in dimension d ≥ r+3 or at least three
in d ≥ r+2. Products span the full matrix algebra over ℚ and all have
rank at least r; a specified word of length at most two has rank r+1.
Only one integer generator varies; over ℚ a single diagonal entry varies.
Theorem 1.3 and §2 give equivalence to order-at-most-d Skolem for two
generators in d = r+2 without these promises. One generator or d−r ≤ 1
is decidable.

Lemma 3.1 gives two fixed rational affine maps A,C of the plane, a fixed
start and a varying line X+κY = q. With B = C², the words BAA,AAB,ABA
share linear part diag(t,t²). A signal written at time k is also read at
2k. Two triples cancel the second translation for a negative trit but not
for a positive one. Halting restores a periodic background, producing a
finite endpoint; §6 excludes all spurious words in the nonhalting case.
A modular invariant protects r directions while allowing irreducibility.

## Assessment and use

The authors cite the four-dimensional binary mortality construction at
commit c9666eb1db2a and explicitly distinguish its further rank drops.
The scalar source acts on a two-dimensional affine plane, not a projective
line. The lower bound on rank is essential; the claimed classification is
not a mortality result at r = 0. The companion scripts test examples, not
the general theorem. No independent proof audit here.
