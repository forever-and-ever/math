# Bugeaud and Evertse (2017): S-Parts of Terms of Integer Linear Recurrence Sequences

**Citation.** Yann Bugeaud and Jan-Hendrik Evertse, “S-Parts of Terms of Integer
Linear Recurrence Sequences,” *Mathematika* 63, no. 3 (2017), 840–851.
https://doi.org/10.1112/S0025579317000298.

- Work identity: DOI 10.1112/S0025579317000298; arXiv:1611.00485
- Canonical source: https://doi.org/10.1112/S0025579317000298
- Local artifact: `bugeaud-evertse-2017-s-parts-recurrences.pdf`
- Version and status: arXiv v1, 2 November 2016; peer-reviewed publication in 2017
- Retrieved: 2026-08-06
- SHA-256: `f6e1c154effe7127e522a9eaa7e5821d106b5453237fef80de905840e93e26bb`
- Access and retention: author-distributed arXiv manuscript; no explicit artifact license was located
- Synopsis basis: full-text inspection of the main theorems, hypotheses, and effectivity discussion

## Synopsis

For a fixed finite set `S` of primes, the paper bounds the `S`-part of terms of a nondegenerate
integer linear recurrence sequence. In the general asymptotic theorem, the `S`-part is at most
`|uₙ|^ε` for all sufficiently large `n`; this uses the Subspace Theorem and is ineffective.

The authors also give weaker but effective power-saving estimates under additional hypotheses,
notably the existence of a dominant characteristic root or the binary-recurrence setting. The
nondegeneracy condition excludes quotients of distinct characteristic roots that are roots of
unity, and the recurrence itself is fixed while the index varies.

The theorems do not cover a sequence obtained by changing the recurrence matrix at each index,
even if every individual branch is linear. A reduction to one fixed recurrence, or to finitely
many fixed subsequences, is required before the estimates apply.

The auxiliary Theorem 3.2 (p. 8 of the arXiv version), extracted from Yu (2007), bounds
a p-adic valuation of a product of powers minus one. Its parameters include the field
degree, prime, logarithmic heights, exponent bounds and a free parameter δ.

## Source Assessment

The local artifact is the sole arXiv revision preceding publication. The displayed
statement of Theorem 3.2 must exclude a product equal to one: in that case the
logarithm on the left is not finite.

## Project Use

[The unread bits](../audits/unread-bits.md#3-finding-scales-that-separate-the-records)
uses Theorem 3.2 for two rational bases at the prime two, with a nonzero difference.
[The two directions of a bit](../audits/crossed-bits.md#quadratic-separation)
uses the same estimate over fields of degree at most two.

Offers a power-saving bound on fixed-prime cancellation if a legal wait schedule can first be
compressed into a nondegenerate fixed linear recurrence.
