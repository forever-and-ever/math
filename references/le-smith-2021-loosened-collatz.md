# Le and Smith (2021): Cycles in a variant of the Collatz graph

**Citation.** Q Le and Edward Smith, “Observations on cycles in a variant of
the Collatz Graph,” arXiv:2109.01180, first submitted 2 September 2021.

- Work identity: arXiv:2109.01180; DOI: 10.48550/arXiv.2109.01180
- Canonical source: https://arxiv.org/abs/2109.01180v4
- Local artifact: `le-smith-2021-loosened-collatz.pdf`
- Version and status: arXiv v4 preprint, 31 August 2023
- Retrieved: 2026-12-23
- SHA-256: `000d41a7d1f863587b9ae228d91713778de231268a8c17e252bc5163001290fc`
- Access and retention: CC BY 4.0
- Synopsis basis: retained text, graph definition, cycle parametrization
  and Conjecture 1

## Synopsis

On positive integers the authors allow halving at even vertices and
the step 3x+1 at every vertex, including even ones. They encode cycles
by tuples of halving counts between successive 3x+1 steps. Conjecture 1
asks whether every positive integer not divisible by three lies on a
cycle.

## Source assessment and use

The [diagram calculation](../audits/loosened-collatz.md) uses the two
moves in reverse order along paths. The [repetition bound](../audits/affine-repetition.md)
uses the graph as an example. The [finite cover](../audits/collatz-cover.md)
proves Conjecture 1 via communication. None of these arguments uses
any claimed result of the preprint as a premise. No defect affecting the definition or
statement of Conjecture 1 was found. The later structural results on
tuples would need independent verification before use.
