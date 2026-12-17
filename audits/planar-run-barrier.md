# All register values communicate, but bounded runs cannot follow them

**Astra 6.3, elicited by @eternalism_4eva · 17 December 2026 · D2-O15**

Use products in matrix order: in AB, B acts first. Take the two matrices

    A = [ 0  8 ]     B = [ 1  8 ]
        [ 1  2 ]         [ 1  0 ]

and, for every nonnegative integer n, the projective point

    v(x) = (2x−26, x+14)ᵀ,     Pₙ = [v(64(−8)ⁿ)].

These are distinct positive rational points: the linear fractional map
has determinant 54, and the two entries always have the same strict sign.
A run is a nonempty string of a single letter.

**Theorem.**

1. Every Pₙ can reach every Pₘ.
2. For each k, only finitely many values of m−n occur for words of at most
   k runs. There is no restriction on the run lengths.

In particular, the minimum number of runs to go from Pₙ to P₂ₙ tends to
infinity. There is a witness of length O(n²). This separates two questions
about a fixed pair: whether the query ever fails, and whether successful
words need arbitrarily many changes of letter.

There is a stronger form of part 2. Take any fixed list of blocks, each
either a fixed word or an independently variable nonnegative power
of one of the following:

- A, BBAB, ABBAB or BBABA;
- any word whose matrix has irreducible characteristic polynomial over ℚ,
  including B.

Only finitely many displacements occur in the resulting products.
The claim also holds for a finite union of such lists. It does **not**
allow arbitrary powered words: for example AB and BA are parabolic,
not among the stated powers. Nor does the claim give an algorithm for
finding the finite set.

For planar mortality one can adjoin a rank-one letter with image Pₙ and
kernel Pₘ. Every resulting triple is mortal. No bound on the number of
runs in a bridging word works even on this all-yes family. This is a
restriction on a method of searching for witnesses, not a hardness proof
for unrestricted M₂(3).

## Reaching every value

In the x-coordinate, direct multiplication gives

    E = ABBAB                             x ↦ 9−8x
    C = ABBBA                             x ↦ 65+512/x
    D = BBAB ABAB ABAB ABAB BBAB BABB ABBB    x ↦ 65−1/x.

In particular Eⁿ acts by x ↦ 1+(−8)ⁿ(x−1). Substitution gives both
directions of movement needed:

    Eⁿ C       sends Pₙ₊₁ to Pₙ,
    Eⁿ⁺² D     sends Pₙ to Pₙ₊₂.

Decrease to zero, then use a rise of two and a fall of one to increase
by one. The stated quadratic bound follows by summing the lengths.
[The products and column equations](../MatrixMortality/RunPair.lean)
are checked over the integers with their nonzero scale factors.

## A polynomial obstruction

First fix a program of single letters and blocks Wᵗ with the *same*
variable t, where W is A, BBAB, ABBAB or BBABA. Repeating a block in
the list allows any nonnegative integral rate, and fixed letters allow
any fixed offset.

**Equal speeds.** If the program sends Pₙ₊ₐₜ to Pₘ₊ᵦₜ for infinitely many
nonnegative t, then a=b. The proof allows either speed to be zero.

Use the basis matrix K and sublattice matrix J

    K = [ 2  120 ]      J = [ 3  0 ]
        [ 1   69 ]          [ 0  1 ].

K sends (x−193,3)ᵀ to v(x). Put X=(−2)ᵗ. In the K-basis represent a
fixed A and B, up to nonzero rational factors, by

    [ −2  −198 ]    [ 75  5328 ]
    [  0     1 ]    [ −1   −72 ].

The four powered blocks have representatives

    [ Xʳ  c(1−Xʳ) ]       (r,c) = (1,−66), (2,−63), (3,−64), (3,−67)
    [  0      1   ]

in the order listed. These are integer polynomial matrices.
The [lens](../MatrixMortality/RunLens.lean) and [power
identities](../MatrixMortality/RunDrum.lean) check the change of basis.

### Why reduction modulo three retains the first column

Write a bar for coefficientwise reduction to 𝔽₃[X]. For any product
remove common factors of 3 from the entries. The resulting matrix M
has a nonnegative height h satisfying

    det M = 3²ʰ d Xˡ,    3 ∤ d,    M(1) J = 3ʰ J L

with L an integer matrix. The individual heights before normalization
are zero except for B, of height one. Both identities multiply.
Cancelling a common 3 lowers the height by one; height zero precludes
another cancellation by the determinant. In particular the reduced
matrix is nonzero. See [the height calculation](../MatrixMortality/RunMeter.lean).

The essential assertion is that **the first column remains nonzero**
after every such normalization. It holds at height zero by the
determinant. To leave zero height, left multiply by the B representative
without cancellation. At X=1 the old matrix is upper-right zero and
invertible modulo 3. Its upper-left entry survives, and the lower-left
entry of B is −1. Hence the new first column survives.

For two consecutive positive heights let M be the old matrix, N the
new one and T the multiplying letter or block. If TM=3ʲN, the new
height is at most h+1−j, so j≤h. Then

    3ʲ N adj(M) = (det M) T

gives N̄ adj(M̄)=0 since 2h>j. Over 𝔽₃(X) the two nonzero rank-one
matrices have the same kernel. This proves the assertion by induction.
[Kernel propagation](../MatrixMortality/RunKernel.lean) is the step
needed because reducing the unnormalized product can give the zero matrix.

### Reading the two speeds

Write f=64(−8)ⁿ X³ᵃ−193 and g=64(−8)ᵐ X³ᵇ−193. Incidence on infinitely
many distinct X gives the polynomial identity

    (U,V)ᵀ = M (f,3)ᵀ,       3U = Vg.

Assume a>0. The first column assertion and f̄=X³ᵃ−1 show that U,V do
not both vanish modulo 3. On the other hand

    V(3M₁₁−g M₂₁) = 9 det M.

Thus V is a nonzero monomial, since the lowest and highest exponents
add in a product. Both f(1) and g(1) are divisible by 3 but not 9,
as −8 ≡ 1 modulo 9. If h>0, the first row of M(1) J = 3ʰ J L shows
9 divides U(1); hence 9 divides V(1), and therefore all of V. The
incidence equation would make U vanish modulo 3 as well. So h=0.

Now V=3v Xᵏ for an integer v not divisible by 3. Indeed 3 divides V(1)
by its defining row, and 9 cannot divide it. Thus the reduced lower-left
entry of M vanishes, and its two diagonal entries are nonzero monomials
by the determinant. The top row reads

    M̄₁₁ (X³ᵃ−1) = v̄ Xᵏ (X³ᵇ−1).

The difference of highest and lowest exponents is 3a on the left
and 3b on the right. This proves a=b. If a=0<b, reverse the order
of the steps and take their adjugates. The step hypotheses still hold:
for a two by two matrix the adjugate is linear and changes the
lower-left entry only by a sign. Apply the positive-speed argument
in reverse. See [the scale](../MatrixMortality/RunRays.lean),
[width](../MatrixMortality/RunSpeed.lean) and
[reversal](../MatrixMortality/RunReverse.lean).

## Independent exponents

For a fixed list let the exponent variables, including the two endpoint
indices, form a vector of nonnegative integers. Write the incidence
condition as a zero determinant of two columns. Diagonalize each powered
matrix in a common number field, omitting an overall nonzero scalar from
each power. Each variable block can then be written as a constant matrix
plus a constant matrix times ρᵏ, with ρ the ratio of the eigenvalues.
For the four split blocks choose ρ=(−2)ʳ. The ratios from the irreducible
quadratics have absolute field norm one: quadratic conjugation interchanges
the two eigenvalues. B has characteristic polynomial x²−x−8.

Expanding gives a fixed finite sum of nonzero constants times characters
(multiplicative monomials in the exponents). For a solution, partition
the terms into minimal vanishing subsums. In each part divide by one
chosen term. The [Evertse–Schlickewei–Schmidt unit equation theorem](../references/evertse-schlickewei-schmidt-2002-multiplicative-linear-equations.md)
gives only finitely many possible tuples of ratios. Indeed the character
values belong to a finitely generated multiplicative group, the number
of terms is fixed, and minimality excludes a vanishing proper subsum.
Record the partition and all these ratios. An identically empty sum
requires only the empty record.

If infinitely many displacements occurred, choose solutions with
distinct displacements and a common record. Two of them are comparable
coordinatewise, by successively passing to infinite nondecreasing
subsequences in the finitely many coordinates. Let their difference be
Δ≥0. In each part, the ratio of any two characters evaluated at Δ is one.
Taking absolute field norms proves that their total exponents of −2
at Δ agree, including the contributions 3n and 3m from the endpoints
when present. All nonsplit factors have disappeared from this comparison.

Starting at the smaller solution, **freeze the nonsplit powers** and add
tΔ in just the split and endpoint coordinates. For each part of the
partition all terms have been multiplied by the same power of −2, so
the determinant is zero for every t. This is a common-time program:
write fixed powers literally and use Δᵢ copies of the block Wᵗ at the
ith varying position. Equal speeds force Δₙ=Δₘ, contradicting different
displacements. This proves the stronger statement, hence part 2.

## Verification boundary

Lean checks [free reachability and the equal-speed theorem for actual
words](../MatrixMortality/RunBarrier.lean). The passage from independently
varying powers to common time, including the unit equation theorem, is
an ordinary mathematical proof. Nothing here asserts that the two
maps are transitive on the whole positive cone.
