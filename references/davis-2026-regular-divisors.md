# Shallit’s divisibility problem for finite automata

*Solved conjectures, issue 229*, 12 December 2026.
[Result and proof links](https://itsdavis.com/solved-conjectures/results/shallit-divisibility/);
[checks](https://itsdavis.com/solved-conjectures/results/shallit-divisibility/source-and-checks/).
The catalogue credits OpenAI Codex and Cinna Davis as curators.
Consulted 2026-12-16. Online notes, no paper PDF or DOI identified.
Metadata only; SHA-256 not applicable.

The notes classify regular restrictions on the divisor for which a
finite automaton can always record the divisor together with the
corresponding low part of a successful dividend of the same digit length.
They give a decision procedure on the positive side of that classification.
The negative side rules out the recording strategy, not decidability.
The residue-length lemma bounds witnesses for a coprime modulus by a
constant times the multiplicative order of the base.

**Assessment.** Overview, selected proof passages and source notes.
The authors report finite checks but no independent proof review or
Lean verification. Used for comparison only. The unrestricted problem
concerns a synchronous language of dividend and divisor, with no
language imposed on the quotient.
