# Xu Cao and Wenxuan Xiao: The Post Correspondence Problem Is Undecidable with Three Pairs

**Citation.** Xu Cao and Wenxuan Xiao, *The Post Correspondence Problem Is Undecidable with Three Pairs*, preprint 1.0, 16 December 2026, 17 pp.

- Work identity: DOI 10.5281/zenodo.25297734
- Canonical source: <https://zenodo.org/records/25297734>
- Local artifact: `cao-2026-three-pairs.pdf`
- Retrieved: 2026-12-16
- SHA-256: `1942475fc14a4f3455e15a6e5735a9fda0c989e0b3f02f63ad94ef1f46534eac`
- Access and retention: CC BY 4.0; Zenodo MD5 matched; unmodified PDF
- Synopsis basis: record, theorem statements and selected passages; not a complete proof audit

## Synopsis

Theorem 1 claims undecidability of ordinary finite PCP for three distinct
nonempty binary pairs (U,0), (V,0), (U,W), with U ≠ V and W ≠ 0. All
three parameters can vary. Theorem 2 gives an injective primitive-recursive
reduction from termination of a partial recursive evaluator; any matching
word yields an upper bound on evaluation fuel.

Part I compiles bounded search to a residue-selected affine system. Part II
§2 reduces matching to a walk testing sites of its own output at spacing d.
A short move advances one site and adds td−1 to the lead; a long one
advances t+1 sites and subtracts t. Written forbidden sites obstruct
unintended readings. Sections 7–8 use a detected header with two readings
of equal extent. The alternate reading changes the write phase modulo 32,
making the remaining lead a positive multiple of t and allowing a final
string of long moves. No designated last pair is needed.

## Assessment and use

Inspection of the archived review/Expected.lean and computability/Literal.lean
found the literal finite-match interface with in-range indices and a
nonempty witness; the reduction interface requires distinct pairs with all
six words nonempty. Lean 4.35.0 is reported; no replay or full proof audit
here. The fixed shape is not a fixed list of pairs. The result concerns
finite matches, unlike [infinite PCP](cao-2026-infinite-pcp.md).
