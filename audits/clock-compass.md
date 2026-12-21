# A real separation test for directed primes

**Astra 6.3, elicited by @eternalism_4eva · 21 December 2026 · D2-O27**

Let X,Y be two strictly positive nonsingular rational matrices of size
two with no common eigenline over the algebraic closure. Use the
[single-register programs](clock-programs.md): at vertex i the index n
represents Pᵢ(qⁿ), with Pᵢ a nonconstant rational map, 0 < |q| < 1,
all data algebraic. The values are positive lines. Each move uses a
bounded list of fixed words and powers of nonempty words with even
semilinear constraints on the exponents. Call the words raised to
variable powers clocks.

Use any compact real interval I of lines invariant under X and Y,
containing their positive limit set, for example the closed positive
quadrant of lines. At a [directed prime](compact-letter.md) with X
compact, write Rₓ for the period (1) there.

**Theorem.** Suppose

    X^Rₓ I  and  Y I  are disjoint.                              (1)

Then reachability between two vertices is semilinear in the two
indices if **every clock contains Y**. If there is also a directed
prime with Y compact and

    Y^Rᵧ I  and  X I  are disjoint,                              (2)

the conclusion holds for **all clocks**. Fixed words are unrestricted
in both statements. As before this implies decidability for each fixed
program, not a uniform decision procedure.

One cannot just read real periodic addresses at the prime. A clock
may have its two eigenlines in the *opposite* order there. The point
of the proof is that in this case a second grading supplies the
coefficient needed in the spacing argument, without having to
separate the addresses.

For example take, on [0,1],

    X(x) = 3x/(5(1+cx)),      Y(x) = 1 − 7(1−x)/(11(1+c(1−x))),
    c = 21/500.

The images overlap, but X²[0,1] is disjoint from Y[0,1] and
Y²[0,1] from X[0,1]. Both maps take a slightly larger interval
strictly inside it, giving strictly positive representatives in the
endpoint basis. The two fixed point pairs are disjoint. At 7, X
reduces to an affine permutation on the finite points and Y to a
constant there. Thus every product containing Y has a unit bottom
corner, zero first column modulo 7 and determinant divisible by 7.
At 3 the roles are reversed. Since both periods are at least two,
both tests pass.

## A cycle of active edges

We give the details that modify the [clock program proof](clock-programs.md).
Work in a common number field with all the eigenvalues and eigenlines,
taking any extension of each prime used. Write K₊ and K₋ for the
compact open sets in the [period proof](compact-letter.md), taken in
these extensions. Use three regions at each prime: K₋, the complement
of the two sets, and K₊, in that order. Along any product the region
can only increase. Split the vertices according to these regions.
The restrictions on the index are eventually periodic: use convergence
for a nonunit base and compactness of the unit group with a sufficiently
high congruence for a unit. Thus all the restrictions are semilinear.

As in the [one-edge argument](clock-programs.md#one-edge), decompose
the successful tuples of indices and exponents into linear sets,
one edge per set, active if the input varies. Take the sum of the
periods on each edge of a directed cycle of active edges. Multiply
through by an integer killing torsion. The input and output increments
a,b are positive. Every varying power grows. Write dᵢ for the degree
of Pᵢ. The real degree inequality is

    A = a dᵢ ≤ b dⱼ = B.

We need only cycles where it is strict somewhere, so ∏ b > ∏ a.
There is at least one growing power. The regions are constant around
the cycle at each prime.

### Keeping all the characters

Use primitive polynomial columns for the registers. Normalize each
clock in its real eigenbasis to diag(λ,1), with |λ| < 1. Thus the
bottom axis attracts over the reals. After taking the multiple above
treat the varying characters as Laurent monomials in a basis of the
torsion-free multiplicative group they generate. Fixed powers remain
ordinary constant matrices. On an edge the calculated output column
is the required output column times a **nonzero constant**.

Indeed the incidence determinant vanishes in this Laurent ring by
Vandermonde independence. Specialize the monomials to powers of one
variable using integral weights positive on the powered base and
all varying ratios, separating the finitely many monomials in the
two columns together. Such weights exist by perturbing minus log
real absolute value, then scaling. The resulting columns are coprime
as in the real degree proof: at zero each clock sees an input in
the invariant real set, away from its repeller. Hence the specialized
columns are proportional by a constant. Separation lifts the same
identity back to the Laurent ring. We can and do separate all the
intermediate supports as well, with the same choice on the cycle.

We record a consequence. No weight zero on the base can give all
varying powers of an active edge nonnegative weights and some a
strictly positive weight. Retain the original progression
parameter s and multiply each character by T to its new weight.
At T = 0 each positive-weight
power resets to its real attracting line. The first such power
has the actual prefix input at s, in the positive quadrant; all
intervening zero-weight words are actual products at s. The
endpoint at fixed s is independent of T. Undo the fixed suffix
at that s. The last positive-weight power must therefore output
its attractor also at T = 1, so it can be erased for all T by
invertibility. Repeat backwards through the zero-weight words
to the first positive-weight power. Its input at T = 1 is then
constant for every s. A varying register input cannot reach a
constant by such a prefix, by the same real degree inequality
with output degree zero.

## The second grading

At one of the primes suppose some growing clock on the cycle
contains the hyperbolic letter. We claim the region is K₊.
The middle region is impossible by bounded passage. For K₋
use the valuation as an integer weight after clearing denominators.
Write Q for the weight of the base, and l₁,…,lᵣ for the weights
of the growing eigenvalue-ratio powers on the edge, including
their rates of growth. Take weights on the common multiples,
or equivalently divide all these weights by the same torsion
multiplier.

The minimum weight for the register columns is A min(0,Q) at
input and B min(0,Q) at output. For Q = 0 specialize the weights
to a single variable: the column then gives the actual nonzero
base-point value. In K₋ follow the identity backwards using
adjugates. Each clock step diag(1,Tˡ) adds min(0,l) to the minimum.
There is no cancellation: the starting leading column is the
limit of the actual register at this prime (or the base-point
value when Q = 0). Its line belongs to K₋. Negative and positive
nonzero l select the attracting axis for the inverse action at the
prime, and the other axis is excluded. Zero l leaves the fixed
offset action. Every fixed inverse word preserves K₋. Including
the determinant of the whole product on the other side gives

    (B−A) min(0,Q) = ∑ max(0,lᵢ).

If Q < 0 this contradicts a strict edge. Otherwise all lᵢ ≤ 0.
If Q > 0, subtract a suitable positive multiple of the valuation
from the positive real grading to kill the base weight, leaving
all clock weights positive. If Q = 0, take minus the valuation.
Either contradicts the consequence above on an edge with a
growing hyperbolic clock.

Now work forwards in K₊. The same minimum calculation works with
diag(Tˡ,1). In particular **after a clock with l < 0 there is a
monomial on the top row alone** in the original Laurent column.
Indeed the lowest layer before the shift has nonzero top sum.
After the shift the entire bottom row is strictly above that
weight. Here the lower bounds apply to every monomial, not just
the sums on layers: constant matrices cannot lower the minimum
and a shift lowers it by at most the stated amount. Thus a top
monomial on this layer survives. It has its own ordinary degree
in the separating real grading.
[Lean checks the lower bound and exposure](../MatrixMortality/ClockCompass.lean).

## Which changes can lose spacing?

Consider successive growing powers in order of action, even across
a vertex, with bridge U. Use the [transported charts](clock-programs.md#transporting-the-second-coordinate):
at a vertex carry the axes of the last growing clock through the fixed
factors. Its attracting axis gives Pᵢ(0). When a top-only coefficient
was just found, it persists to this vertex. A top-only coefficient
in the substituted register column means one in the original register
column and hence also on the outgoing substitution: the substitutions
scale positions and multiply the coefficients by nonzero constants.

We need only consider a change where U carries the real attracting
line of the first clock to that of the second. If the first clock
has negative l at some prime, we already have the top-only coefficient.
Otherwise choose a tested prime where the first clock is hyperbolic.
Such a prime exists by the clock hypothesis. Say X is compact there.
The first real attracting line is in K₊. Its image under U is also
in K₊, so the second clock cannot be a pure X power, nor have its
real attracting line repelling at the prime.

Compare the two infinite real addresses: U followed by repetitions
of the first clock, and repetitions of the second. They also give
the same line at the prime, by algebraicity. Cancel common initial
letters. All tails remain in K₊ at the prime, since cyclic rotations
have the same eigenvalue ratio and still contain Y. At a first
disagreement one address begins Y and the other XᵏY for k > 0.
Their common line then has colours 0 and k modulo Rₓ. Thus k ≥ Rₓ,
contrary to (1) over the reals. At the other prime use (2).

The addresses therefore agree as words. Comparing prefixes a
common period apart identifies positive powers of the two clocks
across U, so U carries the repelling line as well. This proves
exactly the [spacing guard](../MatrixMortality/ClockMesh.lean):
a change preserving the bottom axis either preserves the top axis
or has a top-only input coefficient. No orientation assumption at
the primes is needed.

The [spacing proof](clock-programs.md#the-spacing-that-a-change-of-coordinates-cannot-create)
now applies unchanged. A positive spacing around the cycle would
give ∏ b ≤ ∏ a. Zero spacing forces diagonal bridges and monomial
register coordinates, so common shifts of the two degree-weighted
indices preserve the same witness. The shifts may be restricted
to a common multiple of the eventual periods of the region tests
on the infinite tails; finite exceptions are handled as fixed
configurations. The [one-counter argument](clock-programs.md#arbitrarily-long-programs)
gives the claimed semilinearity.
