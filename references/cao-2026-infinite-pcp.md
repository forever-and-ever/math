# Xu Cao and Wenxuan Xiao: The Exact Decidability Threshold for the Infinite Post Correspondence Problem

**Citation.** Xu Cao and Wenxuan Xiao, *The Exact Decidability Threshold for the Infinite Post Correspondence Problem*, preprint 1.0, 15 December 2026, 15 pp.

- Work identity: DOI 10.5281/zenodo.25202792
- Canonical source: <https://zenodo.org/records/25202792>
- Local artifact: `cao-2026-infinite-pcp.pdf`
- Retrieved: 2026-12-16
- SHA-256: `72d2baf33669b1a7ac6b3d7d6353fe450dc24a41c46cd2221e4c7541ce4a359a`
- Access and retention: CC BY 4.0; Zenodo MD5 matched; unmodified PDF
- Synopsis basis: record, theorem statements and selected passages; not a complete proof audit

## Synopsis

Theorem 1.1 fixes nonempty binary words t,u,X,Y. The set of n for which
(t,0), (u,0), (t,XYⁿ) admit a one-sided infinite match is Π₁⁰-complete.
The same index sequence is used on both sides. Every member has no finite
match and at most one infinite one; neither a solution sequence nor its
output is ultimately periodic. Corollary 1.2 gives the threshold at three
pairs using known two-pair decidability.

Sections 2–3 translate matches to a walk of steps one or two over a sparse
grid. Forbidden sites force readings of packets simulating a cyclic program.
Prefix comparability and finite branching turn arbitrarily long compatible
continuations into a single stream.

## Assessment and use

The reported Lean companion verifies the classification and hardness with
five fixed words and a varying sixth. That endpoint alone does not give the
specific XYⁿ slice. No replay here. Compare the different terminal mechanism
in [finite PCP](cao-2026-three-pairs.md).
