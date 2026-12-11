# Quartz, Shevchenko, De Sterck and Liu (2026)

Thanin Quartz, Ivan O. Shevchenko, Hans De Sterck, and Jun Liu, *Mortality Is Undecidable
for 2×2 Integer Matrices*, arXiv:2611.06562v1, November 2026.
[Paper](https://arxiv.org/html/2611.06562v1), [record](https://arxiv.org/abs/2611.06562),
[DOI](https://doi.org/10.48550/arXiv.2611.06562). Consulted 2026-12-10.
The arXiv record lists the nonexclusive distribution license, not a redistribution
license for this repository. No PDF is redistributed; no artifact checksum applies.

The construction has 5,798 fixed nonsingular integer matrices of determinant ±51,859
and one input-dependent rank-one matrix with fixed image. Configurations of a universal
machine are encoded as rational lines. A wrong digit or phase introduces a denominator
divisible by the coding prime; subsequent generators cannot recover an accepting line.
Sections 4–7 give the reduction, Appendices B–E the program, arithmetic and cardinality.
The bound concerns ordinary nonempty products, not just instruction-shaped words.
The [companion formalization](https://github.com/j49liu/matrix_mortality_lean/tree/aada88d44685f75d360fd2ca273563d97ab354d2)
states its endpoint in `Mortality.PaperTheorem.paper_result`. There is no assertion of
minimality. Deleting or sharing instructions requires its own completeness and soundness proof.
