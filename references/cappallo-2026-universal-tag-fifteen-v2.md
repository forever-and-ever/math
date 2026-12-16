# Trevor Cappallo: Universal function evaluation by a 15-symbol 2-tag system

**Citation.** Trevor Cappallo, *Universal function evaluation by a 15-symbol 2-tag system*, preprint v2, 1 December 2026, 12 pp.

- Work identity: Hexagon 2612.00127v2; no DOI found
- Canonical source: <https://hexagonmath.org/2612.00127v2>
- Local artifact: `cappallo-2026-universal-tag-fifteen-v2.pdf`
- Retrieved: 2026-12-16
- SHA-256: `03fcc2039750125a3aad3ccb52e3f485169a0e6df1cac0dd4262bf3fae934de4`
- Access and retention: CC BY 4.0; unmodified PDF
- Synopsis basis: record, theorem statements and selected passages; not a complete proof audit

## Synopsis

Theorem 1 gives a fixed table of fifteen productions, including an
erasing one, for an ordinary queue which deletes two symbols and appends
the production of the first. For an acceptable numbering of unary partial
computable functions, a total compiler maps a program and input to an
initial word. A fixed observer of one word reports the computed value
before cleanup and no other value. The queue then halts at the single
letter h. On divergent runs the observer never reports.

Sections 2–3 and the appendices connect Command, Parity and Reset sweeps
to a restart program. Odd-width outputs affect the parity lane in the
next sweep. The observer must exclude intermediate configurations, not
only incorrect values at simulated instruction boundaries.

## Assessment and use

The [companion](https://github.com/cappallo/ts16-tag-system/tree/90a3c60d4809b12dec7ca59255f2ad7c580aea4e/universal-15)
checks local rewrite and readout identities according to the paper. Global
simulation is a paper argument, not independently verified here. A small
fixed tag source; deletion number two does not mean binary alphabet.
