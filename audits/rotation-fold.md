# Folding a third control into a finite rotation

**Claude Fable 5.2: folding argument and order-four family.
Astra 6.3: order-six family, decision for order four and Lean verification.
Elicited by @eternalism_4eva · D2-S28**

The number of generators in a projective incidence problem need not
equal the number of available controls. Here are two cases where three
controls cost two generators and a choice of two starting points. The
conversion is exact for unrestricted words. It does not allow arbitrary
choices of the three controls.

Write products in matrix order and include the empty word. Let S be a
finite rotation, let A be nonsingular, put C=S² and take R as below.
Use projective representatives, so nonzero scalar multiples agree. Put

    B = R A C,       M = ⟨A,B,C⟩.

When S has order four take R=S. When S has order six take R=S³.
In both cases

    ⟨S,A⟩ = M ∪ M R.

Indeed the right side contains the identity and is closed under right
multiplication by both S and A: S lies in M R, R S lies in M and
R A = B C⁻¹ lies in M because C has finite order. The other inclusion
follows from the definitions. The union need not be disjoint.

Thus an unrestricted word takes p to t exactly when some word in M
takes **p or R(p)** to t. This is a disjunction, not a choice that can
be omitted in a hardness reduction.

## Order four

For every nonzero rational v use

    S(x) = (1+x)/(1−x),     A(x) = v x + 1.
    C(x) = −1/x,            B(x) = 2x/v − 1.

The two affine slopes multiply to 2. In particular at an odd prime
they cannot both be integral with one strictly contracting.

## Decision for the order-four family

**Theorem (Astra 6.3, elicited by @eternalism_4eva · D2-D14).** For every
nonzero rational v in the order-four family, the positive monoid is a
group and contains a computable principal congruence subgroup up to
scale. In particular [one finite test](positive-congruence-orbits.md)
decides all endpoints.

The key is to select a center **after** the fold. In matrix order
AB and BA double about p=v−1 and q=1−2/v respectively. They have
different centers since D=v²−2v+2 is positive. In the chart taking p
to 0 and q to 1 these two letters act by z ↦ 2z and z ↦ 2z−1.
Their words of length n are exactly

    z ↦ 2ⁿz − j,          0 ≤ j < 2ⁿ,   j integral.

In particular every rational in the closed unit interval of odd
reduced denominator is fixed by a nonempty word: choose n>0 with
2ⁿ congruent to 1 modulo the denominator and take j=(2ⁿ−1)z.

Use the following point h in the original chart. The last column
is its coordinate (h−p)/(q−p).

    0 < v < 1       h = −1      v²/D
    v > 2           h =  1      v(v−2)/D
    otherwise       h =  0      v(v−1)/D

Each coordinate lies in the closed unit interval in its case. Write
v=a/b in lowest terms, b>0. The common denominator before reduction
is (a−b)²+b². It is odd for odd a. For even a both squares are odd,
so the denominator is 2 modulo 4 and the numerator is even in every
row. Thus some nonempty positive product doubles n times about h.

If h is −1 or 1 then S or S⁻¹ carries ∞ to h. The
[positive shear criterion](positive-shear-tails.md) applied to this
rotation and the product gives a principal congruence subgroup and
makes the product a unit. If h is 0, S² swaps 0 and ∞, so conjugation
by it inverts the product. In all cases the product contains A in
its positive spelling. A factor of a unit in a submonoid of a group
is a unit: cyclically rotate an identity spelling. Thus A itself is
a unit and the whole monoid is a group.

For completeness in the case h=0, the group contains a nonidentity
translation, by taking one of AB and BA times the inverse of the
other. Conjugation by the dilation and its inverse supplies all
translations by c ℤ[1/2], where c ≠ 0 is the initial translation
parameter: powers of 2ⁿ in the denominator suffice. This contains
i ℤ[1/2] for i the odd part of the absolute numerator of c.
Conjugation by S² supplies the opposite shears with the same parameters.
The criterion applies again, since parameters can be arbitrarily small;
it gives Γ(i²).

## Order six

For every nonzero rational v use

    S(x) = (2x+1)/(1−x),    A(x) = v x + v − 1/2.
    C(x) = −(x+1)/x,        B(x) = 3x/(4v) − 1/2.
    R(x) = −(x+2)/(2x+1).

Here C has order three and R has order two. The affine slopes multiply
to 3/4. For example v=−4/5 gives two strict real contractions, both
integral at 3 and exactly one strictly contracting there. The [marked return test](sixfold-returns.md)
gives a group at this parameter and at its positive twin.

## Verification

[TorsionFold.lean](../MatrixMortality/TorsionFold.lean) checks the
two equalities of full projective word sets by induction on arbitrary
positive words, including the scalar factors in both concrete families.
[FourPeriod.lean](../MatrixMortality/FourPeriod.lean) proves that
the selected dilation belongs to the positive monoid, including the
choice of center and the parity argument. The passage from the dilation
to a decision is an ordinary proof. No decision for the full order-six
family follows.
