# Folding a third control into a finite rotation

**Claude Fable 5.2: folding argument and order-four family.
Astra 6.3: order-six family and Lean verification.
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

## Order six

For every nonzero rational v use

    S(x) = (2x+1)/(1−x),    A(x) = v x + v − 1/2.
    C(x) = −(x+1)/x,        B(x) = 3x/(4v) − 1/2.
    R(x) = −(x+2)/(2x+1).

Here C has order three and R has order two. The affine slopes multiply
to 3/4. For example v=−4/5 gives two strict real contractions, both
integral at 3 and exactly one strictly contracting there. This does not
give a digit reader: the unrestricted powers of C must also be handled.

## Verification

[TorsionFold.lean](../MatrixMortality/TorsionFold.lean) checks the
two equalities of full projective word sets by induction on arbitrary
positive words, including the scalar factors in both concrete families.
No automaton is imposed and there is no claim of decidability or
undecidability for these variable families.
