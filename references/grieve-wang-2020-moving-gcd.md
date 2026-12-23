# Grieve and Wang (2020): Greatest Common Divisors with Moving Targets

**Citation.** Nathan Grieve and Julie Tzu-Yueh Wang, “Greatest Common Divisors with
Moving Targets and Consequences for Linear Recurrence Sequences,” *Transactions of the American
Mathematical Society* 373, no. 11 (2020), 8095–8126.
https://doi.org/10.1090/tran/8220.

- Work identity: DOI 10.1090/tran/8220; arXiv:1902.09109
- Canonical source: https://doi.org/10.1090/tran/8220
- Local artifact: `grieve-wang-2020-moving-gcd.pdf`
- Version and status: arXiv v2, 10 August 2021; peer-reviewed publication in 2020
- Retrieved: 2026-08-06
- SHA-256: `cb406c594f528e69359268af73f38f1facd98eb4afeecd47e0ba9658cd215e9f`
- Access and retention: author-distributed arXiv manuscript; no explicit artifact license was located
- Synopsis basis: full-text inspection of Theorems 1.1–1.7, their moving-target hypotheses, and Theorem 2.1

## Synopsis

The paper applies a moving form of Schmidt's Subspace Theorem to greatest common divisors of
multivariable polynomials evaluated at moving S-unit points. The polynomial degrees remain
fixed, the two polynomials are coprime, at least one has a nonzero constant term, and the heights
of their moving coefficients must be negligible relative to the height of the S-unit point.

Under those hypotheses, either the logarithmic gcd is arbitrarily small relative to point
height on an infinite subsequence, or the S-unit points lie in a finite union of moving
translates of proper algebraic subgroups. The latter alternative is an explicit multiplicative
degeneracy, not an uncontrolled exceptional set. Applications treat gcds of pairs of algebraic
linear recurrence sequences.

The result is ineffective and its small-gcd alternative is guaranteed only on an infinite
subset in the stated moving form. It requires a fixed finite `S` and fixed ambient torus rank;
arbitrary new prime support or coefficient height comparable to orbit height invalidates the
criterion.

## Source Assessment

The local arXiv v2 postdates the journal publication and identifies the version of record. No
correction or source-level defect was found.

## Project Use

The [short powers](../audits/short-powers.md) and [affine repetition](../audits/affine-repetition.md)
proofs use Theorem 2.1, the ordinary fixed-linear-form Subspace Theorem,
not a moving-target extension. In particular the forms at each place
come from fixed finite lists; it is the point that varies.

Supplies a classification theorem for the equality locus of an adelic height bound, provided
guard endpoints can be encoded as fixed-rank S-unit points with slow-moving coefficients.
