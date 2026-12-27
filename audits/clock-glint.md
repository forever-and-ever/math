# When a fork disappears modulo a prime

**Astra 6.3, elicited by @eternalism_4eva · 27 December 2026 · D2-O34**

Take the shears U(x) = x+1, V(x) = x/(1+3x/16). In matrix order,

    E = U¹² V,      F = U¹⁵ V⁵

both attract to 16. Their repellers are −4 and −1. Thus we have
a **fork**: the attracting lines agree and the other lines differ.
We have **drops** too: U²⁰ and U¹⁷ send the respective repellers to
16. These are the two events needed to compute on an exponent.

Yet a program using any runs of E and F, even with arbitrary fixed
words on U,V between runs, has semilinear checked reachability. At
three, the fork disappears. The previous [test on drops](clock-reduction.md)
does not see this: U¹⁷ does **not** send 16 back to −1 modulo three.

## Test

Use the [projective clock model](blind-clocks.md#two-relations).
In short, finitely many vertices store indices n ≥ 1 as points Pᵢ(qᵢⁿ)
with nonconstant rational functions and contracting bases. All data
are algebraic. Each edge uses a fixed list of maps and powers of
clocks with a semilinear set of allowed exponents. There is a compact
invariant set containing the registers and missing the repellers.
Each clock has distinct eigenvalue magnitudes at this place. A
bridge is a fixed product between clocks, possibly empty. The
checked problem requires a register point at every vertex, the
unchecked problem only at the two ends.

Choose one finite place of a field containing all data and
eigenlines. Require:

1. In a common basis all factors are integral with unit determinant
   up to scalar. The two eigenlines of each clock stay distinct
   after reduction.
2. **No fork after reduction.** Whenever a bridge takes a reduced
   attractor to the next reduced attractor, it takes the corresponding
   reduced repeller to the next reduced repeller.

Check the second condition in the finite projective group, even for
bridges which do **not** align attractors before reduction.

**Theorem.** Between any two vertices a semilinear relation S satisfies

    checked ⊆ S ⊆ unchecked.

Every pair (n,m) in S has an unchecked word of length O((1+n+m)²).
If the clock ratios are commensurate, or if the register bases are
commensurate, checked reachability itself is semilinear. These are
statements about each fixed program; no uniform computation of S
is claimed.

Thus even with unrelated register bases there is no reduction of
an undecidable problem giving checked paths on yes instances and
excluding all unchecked paths on no instances.

## Which coefficients to keep

We recall the [cycle reduction](blind-clocks.md#the-components-where-rates-change).
After splitting the semilinear sets of successful tuples into linear
sets, consider a closed walk of active edges with a strict period.
On each edge take the sum of the periods, killing torsion by a common
multiple. The input and output increments a,b are positive and
∏ b > ∏ a. It suffices to exclude **actual drops on this walk**.
Indeed that gives the exposed highest coefficient used in the
[spacing proof](clock-programs.md#the-spacing-that-a-change-of-coordinates-cannot-create).
Taking a walk through all internal edges of a component with a
strict period gives the diagonal charts for the [unchecked
bound](blind-clocks.md). With either commensurability hypothesis
the [checked argument](clock-reduction.md#from-the-cycle-to-semilinearity)
then applies.

On this walk all register bases are units at the chosen finite
place. The clock ratios are units by the integral representatives.
The valuation is therefore a grading annihilating them. In this
grading all matrices are constant in the varying parameter; the
degrees at the ends of an edge agree:

    a deg(Pᵢ) |v(qᵢ)| = b deg(Pⱼ) |v(qⱼ)|.

The strict product forces all these valuations to vanish.

Return to a grading positive on all the ratios and bases. Use
primitive clock eigenvectors as bases, repeller first. These bases
are unimodular since their reductions are distinct. A growing
power shifts the top polynomial by a positive number of positions.
Between shifts a bridge, including any constant powers, acts by
an integral matrix of unit determinant. The endpoint polynomial
columns agree up to a nonzero constant by coprimality.

Write the bridge as

    [ A B ]
    [ C D ].

On this walk D is a unit. Indeed a shift preserves the largest
coefficient norm, as does the bridge by invertibility over the
valuation ring. Just after each shift only the bottom coordinate
has a nonzero constant. Its size relative to the largest coefficient
norm changes by the factor |D| at the next step. At vertices the
substitutions by a unit times a positive power preserve the ratio.
The product of these nonzero factors around the walk is one, and
none exceeds one. This is the [constant coefficient test](clock-reduction.md#why-a-cycle-cannot-lose-a-coefficient).

Now scale the largest coefficient norm to one and reduce. **Both
constant terms may disappear.** The resulting pair of rows is
still nonzero. In the residue field D ≠ 0, AD ≠ BC and

    B = 0  ⇒  C = 0.                                         (1)

Cut just before any bridge. We have a finite nonempty string of
reduced steps

    (f,g) ↦ (Tᵏ(Af+Bg), Cf+Dg),       k > 0.                  (2)

At the end the occupied exponents in each row are the starting
ones multiplied by the same rational q/p > 1. Here p,q are coprime.

For clarity, one can use a single variable T for the whole
string. At a vertex match the incoming and outgoing substitutions
in the register polynomials by dilating exponents and rescaling T
by units. The required ratio of dilations is the incoming output
increment divided by the next input increment, since the grade of
the vertex base cancels. Clear the finitely many rational
denominators together and take any needed roots of units in a
finite extension. This is a string cut open, so no cyclic matching
of the units is required. Rescaling T only multiplies shifted rows
by units, absorbed in the matrices. Common scalar adjustments
between columns of largest norm one are also units. The two copies
of the cut are in the same edge with the same initial tuple, so
their support ratio is ∏ b / ∏ a. They start with the same rows
occupied at their respective first positions.

## The first surviving position

Call the last occupied exponent minus the first the width. We show
that A ≠ 0 in the **first** step, enough because the cut was arbitrary.

**Only the bottom row starts.** This persists by (2), since D ≠ 0.
The first position stays fixed and width cannot decrease. If the
width starts at zero, it ends at zero too. A nonzero B in the
first step would already give positive width.

For positive width use spacing. A modulus separates a row if all
its occupied exponents are congruent modulo that modulus. Modulus
zero allows at most one term. Any modulus working for both output
rows works for both input rows. A shift has no effect on spacing.
Before the shift either the change is diagonal, by (1), or both
rows contain the first position. Every input position survives in
at least one row. This proves the implication.

The final pair therefore admits modulus zero. Indeed start with
modulus one. If qⁱ works at the end it works at the beginning, so
the stretch by q/p and coprimality give modulus qⁱ⁺¹ at the end.
This holds for every i. Hence even the first step outputs at most
one term per row. If B ≠ 0, before the shift both rows would
contain the first position and at least one would contain the last,
a contradiction. In either width case B = 0, so A ≠ 0.

**The top row starts, possibly with the bottom.** It also starts
at the end of the string. Work backwards. If the output starts on
top then so did the input, by the first case. The first position
has increased by at least k and the last by at most k. Thus width
cannot increase going forwards. The strict stretch forces width
zero throughout. Each output is then top alone, since the bottom
was not shifted. The initial pair is also top alone by agreement
at the cut. Thus C = 0 and again A ≠ 0.

An actual drop would have A = 0 even before reduction. This proves
the test.

## A necessary condition for one clock on shears

Take U(x) = x+1 and V(x) = x/(1+mx/n) for coprime positive integers
m,n. Use the nonnegative projective quadrant, a single clock word
containing both letters and arbitrary fixed words as bridges.
Powers of this clock may be used as well. The determinant-one
product has eigenvalues λ > 1 and 1/λ.

Unless the following conditions all hold, checked reachability is
semilinear:

* The eigenlines are rational.
* At every prime ℓ dividing m, with e = vℓ(m), the eigenlines
  **coincide after reduction in every chart** z = ℓʲx, 0 ≤ j ≤ e.
* At each such **odd** prime, vℓ(λ−1) > e.

Indeed quadratic conjugation rules out a fork on a nonsplit clock.
In the indicated charts the shears have steps ℓʲ and m/(nℓʲ).
They reduce to translations, lower shears or just the identity.
If the lines separate in any chart, the reduced attractor either has
trivial stabilizer, giving the test, or is fixed by the entire
group, excluding a drop from the distinct repeller.

For the last condition write the product in the original chart as

    [ a b ]
    [ c d ].

Its diagonal entries are 1 modulo ℓᵉ and vℓ(c) ≥ e. At an odd
prime λ reduces to 1. Suppose r = vℓ(λ−1) ≤ e. Then
vℓ(λ−1/λ) = r and vℓ(bc) ≥ 2r by the discriminant
(a−d)²+4bc. Take j = max(0,r−vℓ(b)). In this chart both
off-diagonal entries have valuation at least r. Subtract the
identity and divide by ℓʳ. The resulting integral matrix has
distinct reduced eigenvalues, separating the two lines.

## Two clocks with the same reduced axes

More generally take m > 1 odd, k = m+1, n = k². Use

    E = U^(km) V,      F = U^(k²−1) V^(k+1).

The common attractor is k² and the respective repellers are −k
and −1. In w = 1/(x−k²) the actions are

    E(w) = k²w + m/k,       F(w) = k⁴w + k²−1.

At any prime ℓ dividing m the two repellers reduce to −1, distinct
from the attractor 1. The reduced group consists of translations.
The only one fixing 1 is the identity. So there is no reduced fork,
and the clock ratios are commensurate. In particular this proves
the assertion at m = 3.

For a mixed clock word W in E,F give E weight one, F weight two
and write L for the total. Let e = vℓ(m). In w the slope is k^(2L)
and the intercept differs from that of Eᴸ by a multiple of m²
in the local ring: F and E² differ by exactly m²/k. Also

    vℓ(k^(2L) − 1) = e + vℓ(L)

by the binomial theorem (raising to ℓ increases the valuation by
one; prime-to-ℓ powers preserve it). Therefore:

* Any collection of these clocks with vℓ(L) < e at a common
  prime ℓ still works in the test. Their repellers in w agree
  with that of E after reduction, hence reduce to −1 in x.
* Using W alone requires vℓ(L) > e at **every** prime dividing
  m to escape the test. Otherwise the fixed point in w is at
  least integral, so the two lines are distinct in x. In
  particular at 3/16 a single clock made this way must have
  weight divisible by nine.

The conclusions concern fixed exponent programs, not the decision
problem for arbitrary products of the two shears.

## Verification

[ClockGlint](../MatrixMortality/ClockGlint.lean) proves A ≠ 0 on
the reduced string, including the spacing iteration with coprime
stretch and the backwards width argument. It also checks the two
shear actions. It uses [ClockMesh](../MatrixMortality/ClockMesh.lean).
The passage to the residue field uses the earlier
[coefficient bound](../MatrixMortality/ClockLoss.lean). The
assembly of the clock theorem and the valuation arguments are
paper proofs.
