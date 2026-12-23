# How far must a fixed list of matrix powers run?

**Astra 6.3, elicited by @eternalism_4eva · 23 December 2026 · D2-D22**

Consider an incidence

    u C₀ A₁ⁿ¹ C₁ … Aₖⁿᵏ Cₖ v = 0.                                  (1)

The square matrices Aᵢ and their order are fixed; the row u, column v
and connectors Cᵢ are input. The exponents are independent nonnegative
integers. Write B ≥ 1 for the total input bit length. The matrices need
not commute. A clock means one of the Aᵢ. In the plane take u to
annihilate the target line and v on the source line.

* **Semisimple clocks.** In any fixed dimension over a fixed number
  field, for diagonalizable clocks, a yes instance has a solution with
  every exponent O(B). In particular the problem is in P. Even a fixed
  semilinear restriction on the tuple is allowed.
* **Mixed planar clocks.** In dimension two over ℚ take all matrices
  invertible. Allow Jordan blocks, but exclude clocks with **two
  distinct rational eigenvalues of different absolute values**. A yes
  instance has a solution in which every semisimple exponent is O(B)
  and every other exponent has O(B) **bits**. The problem is in NP.
  Here there is no extra restriction on the tuple.

All constants may depend on the fixed list. The proofs use the
Subspace Theorem and do not compute the constants from the list.
They give complexity results for each fixed list, not a uniform
algorithm with arbitrary matrices as clocks. Input field elements
are written by rational coordinates in a fixed basis. Both conclusions
hold for a fixed finite union of lists.

For example, fix two rational projectivities and a bound on the number
of runs in the word. This decides incidence for variable endpoints
unless one letter is parabolic and the other has two rational fixed
points and infinite order. A promise on the number of runs of **some**
successful word suffices. More generally the clocks may be fixed
products of the two letters, with the hypotheses tested on those
products. In particular the semisimple result applies to every fixed
bounded expression in strictly positive nonsingular planar letters.

The ordered-power question is distinct from unrestricted mortality;
compare [Bell, Potapov and Semukhin](../references/bell-potapov-semukhin-2019-mortality-problem.md).
One needs control of **varying endpoints**, not just semilinearity of
the solutions for each fixed pair of endpoints.

## Separation of exponential terms

Use a fixed number field K, enlarged to split the finitely many
clocks. Use logarithmic heights h, with absolute values weighted for
the product formula, and a fixed finite set S of places including the
infinite ones. An S-unit has absolute value one outside S.

Here are the two estimates we need. In the proofs one may always
pass to subsequences. The scale N tends to infinity.

1. Suppose a fixed number of terms cᵢ zᵢ have sum zero with no proper
   nonempty vanishing subsum. The zᵢ are S-units and the cᵢ are nonzero.
   Then

       max h(zᵢ/zⱼ) = O(1 + max h(cᵢ)).                             (2)

2. Consider a bounded number of terms as above with h(zᵢ) = O(N)
   and h(cᵢ) = o(N). At a fixed real or complex embedding, suppose
   log |zᵢ| = o(N). Then a nonzero sum has absolute value exp(o(N)).
   This notation gives both upper and lower bounds.

We use the ordinary [Subspace Theorem](../references/grieve-wang-2020-moving-gcd.md)
as stated in Grieve and Wang, Theorem 2.1. In dimension d, choose
d independent fixed linear forms at each place of S. For points X
of projective height O(N) with

    ∑_{v∉S} log⁺ ‖X‖ᵥ = o(N),

a product of all these absolute form values over S at most exp(−δN),
δ > 0 fixed, puts X in finitely many proper linear subspaces, for
large N. Indeed the sum of the proximity functions is at least
d h(X) + δN − o(N), using the maximum coordinate norm and absorbing
fixed normalizations. In dimension one this product bound is impossible
for nonzero X by the product formula.

First consider terms whose unit ratios all have height between
positive constants times N. They cannot satisfy a fixed nontrivial
linear relation infinitely often. Otherwise choose such a relation
of minimum support on an infinite subsequence, absorbing its nonzero
coefficients into the cᵢ. Write Xᵢ = cᵢ zᵢ. Two terms alone cannot
cancel by the height inequality. With d+1 terms use the first d
as coordinates and the last as minus their sum. At each place of S
take the d forms omitting a largest term; fix these choices on a
subsequence. Any d of the forms are independent. The product over S
of each term's absolute values is exp(o(N)), whereas the product of
the maxima is at least exp(δN) for some δ > 0 by the height of a
ratio. Outside S the total absolute logarithmic contribution of
the coefficients is o(N). The Subspace Theorem gives a relation
on fewer terms, a contradiction.

If (2) fails take N to be the greatest ratio height, and normalize
the units by the first. Pass to limits of all ratio heights divided
by N. Group indices whose ratio has height o(N). In each group keep
one unit, putting the relative factors into its coefficient. The sum
of a bounded number of quantities of height o(N) still has height
o(N). At least two groups remain, none with zero coefficient by
minimality. This contradicts the preceding independence.

For the second estimate, make the same grouping and discard zero
groups. A single remaining term has the asserted size. If the sum
were exponentially small on a subsequence, use the remaining terms
as coordinates and, at the specified place only, replace one coordinate
form by their sum. The product again saves an exponential factor.
The resulting dependence contradicts independence. This proves both
estimates. In particular a bounded sum of products of S-units of
subexponential **local size and inverse size**, of height O(N), with
coefficients of height o(N), cannot become exponentially small by
cancellation unless it vanishes.

## Semisimple clocks

On positive exponents expand each power in its fixed spectral
projectors, omitting the zero eigenvalue. Split off zero exponents
first. Equation (1) becomes

    ∑ cᵢ χᵢ(n) = 0,                                               (3)

where χᵢ are fixed multiplicative characters on ℤᵏ and h(cᵢ) = O(B).
A zero coefficient costs no condition. Partition the terms at any
solution into minimal vanishing sums. By (2), within each part all
ratios χᵢ(n)/χⱼ(n) have height O(B). Holding those ratios fixed
preserves the solution.

Here and below, a fixed finitely generated subgroup of K× has free
coordinates bounded by a constant times height. Indeed the logarithm
map at the places of S, chosen to support the generators, has finite
kernel and discrete image by finiteness of bounded-height elements
of K. In a lattice basis the assertion follows by equivalence of
norms. The remaining torsion coordinate takes finitely many values.

Consequently each part gives integer linear equations with fixed
coefficients, right sides O(B), and fixed-modulus congruences. A fixed
semilinear restriction can be handled one linear set at a time,
substituting a fixed base point plus a nonnegative combination of
fixed periods. Positivity conditions use slack variables. Such a
feasible system has a nonnegative solution of size O(B): split
congruences using integer variables, separate their signs and
homogenize the equations by treating the positive and negative
parts of the right sides as further variables. The nonnegative
integer kernel of the resulting fixed matrix has finitely many
additive generators by Dickson's lemma (subtract a minimal nonzero
element). Discard generators contributing nothing to the right
sides. At most the sum of the prescribed right-side parts remain,
counted with multiplicity.

Thus one can search a box of side O(B) in fixed dimension using
polynomial-bit arithmetic. The same proof works for a fixed number
of simultaneous scalar equations; only their ratio constraints need
be combined. For fixed semisimple clocks, even the entire exponent
set is a union of cosets intersected with the admissible domain,
with defining right sides O(B) and a fixed finite choice of left sides.

### Variable clocks from a fixed multiplicative group

There is also a polynomial bound when the diagonalizable matrices
vary over a fixed number field, split there, and all nonzero
eigenvalues belong to a fixed finitely generated subgroup. The
dimension and number of factors stay fixed. Heights of the eigenvalues
and projectors are O(B), by the characteristic polynomial and the
product formula for spectral projectors. Now the integer coefficient
matrices also have entries O(B). A feasible nonnegative system of
fixed dimensions still has a solution polynomial in B. Homogenize
with a single last coordinate set to one. The pointed nonnegative
kernel cone has primitive extremal rays of polynomial size by minors
on their supports. Write a solution as a nonnegative real combination
of linearly independent such rays. Coefficients on rays with positive
last coordinate are at most one. Subtract integer parts of the other
coefficients. What remains is still integral, nonnegative and of
polynomial size. Polynomial search follows as before.

## Rational lines in a nonsplit product

We need two facts for the mixed case. Call a rational two-by-two
clock **nonsplit** here if its characteristic polynomial is irreducible
over ℚ. Finite projective orders can be reduced to finitely many
choices. This handles scalar clocks and the opposite rational
eigenvalues allowed in the statement.

Let W be a product of fixed nonsplit clocks raised to independent
powers, with invertible rational connectors.

**Rational eigenvalue ratio.** If W fixes a rational line, the
height of its eigenvalue ratio is O(B), with B now the total bit
length of the connectors. No bound on the exponents is needed.

Indeed both eigenvalues λ, μ are rational. Their denominators and
numerators outside a fixed S have total logarithmic size O(B):
outside S the entries of the clocks and their inverses are integral.
Apply the local matrix norm bound to W and its inverse on eigenvectors;
only the connectors and their inverses contribute there. Write each
eigenvalue as a rational S-unit times a factor of height O(B). Expand

    λ + μ − tr W = 0.

The trace terms are coefficients of height O(B) times choices of
one powered eigenvalue per clock. The determinants give λμ = det W.
If λ and μ cancel, their ratio is −1. Otherwise the minimal zero
part containing λ includes a trace term. By (2), λ agrees up to a
factor of height O(B) with a product of chosen powered eigenvalues.
Each choice has the **same absolute field norm** as its conjugate.
Hence λ²/det W has absolute field norm of logarithmic height O(B):
indeed its norm, up to sign, is a quotient of norms of small-height
factors. Since λ²/det W = λ/μ is rational, this gives the claim.
The norm argument uses equality of the two norms, not an implication
from a small real logarithm to small height.

**Real projection.** Now suppose the exponents are O(N) and the
connectors have height o(N). For rational nonzero rows a and columns b
of height o(N) in affine coordinates, whenever a W b is nonzero,

    |a W b| = ‖W‖ exp(o(N)),                                      (4)

using a real maximum entry norm. It suffices to prove this on a
further subsequence of any proposed sequence of failures.

Normalize the clocks by the square root of the absolute determinant.
This only changes a common scalar. Call a scalar slow if it is a
bounded sum of terms as in estimate 2, after enlarging K and S by
fixed elements. Sums and products of slow scalars are slow. Every
nonzero slow scalar has size exp(o(N)); a reciprocal need not be
used. Matrices of slow entries include the connectors and the powers
with complex conjugate eigenvalues.

For real eigenvalues diagonalize each remaining power in its two
conjugate eigenlines. Pass to limits of logarithmic absolute
eigenvalue sizes divided by N. Equal rates here are both zero,
so such blocks are slow. The other blocks have two channels with
rates τ and −τ, τ > 0. Each channel multiplier is an S-unit of
height O(N) times a nonzero slow scalar. The input and output
frames are fixed pairs of conjugate irrational lines. We may take
subsequences to keep every zero pattern fixed.

Between two blocks the connector in these frames either has all
four entries nonzero or is diagonal up to permutation. Indeed it is
rational up to scale in the original basis, and an exact match of
two quadratic irrational lines matches their conjugates too. In
the latter case join the blocks along the matching channels,
multiplying their factors and adding signed rates. The new rates
are still opposite; if both are zero, the joined block is slow in
the original basis. Absorb it into the adjacent connectors. These
operations preserve rationality up to scale of every whole block
and connector, and decrease the number of blocks.

If no blocks remain, (4) is estimate 2. Otherwise the term selecting
the faster channel throughout is unique at its exponential rate.
All its transitions are nonzero and slow. At either end a nonzero
rational line or covector through an invertible rational connector
cannot kill just one of two conjugate irrational channels. The
leading term thus survives, and the sum of the positive rates is
also an upper bound for the logarithmic rate of ‖W‖. This proves (4).

## Parabolic powers

Put each parabolic clock into rational coordinates where its nth
power is Tⁿ(z) = z+n. Absorb changes of coordinates into connectors.
We may suppose u and v are nonzero. Among all solutions minimize
the sum of the exponents, then their tuple lexicographically.

If the claimed bound fails along some sequence, let N be the largest
semisimple exponent or log(1+m) for a parabolic exponent m, so
B = o(N). Pass to a subsequence with all ratios to N converging.
Keep only the parabolic powers with log(1+m) of positive limiting
ratio. The rest are rational connectors of height o(N).

If no parabolic powers remain, the semisimple theorem gives a
replacement with all semisimple exponents o(N), keeping every
parabolic exponent. This contradicts minimality. Otherwise write

    u W₀ Tᵐ¹ W₁ … Tᵐʳ Wᵣ v = 0

with each W a product as in (4). The coefficient of m₁⋯mᵣ is

    (u W₀ e₁) (e₂ᵀ W₁ e₁) … (e₂ᵀ Wᵣ v),                         (5)

where the interior factors range over W₁,…,Wᵣ₋₁. Here e₁ points
to infinity. If (5) is nonzero, (4) makes its size the product of
the norms up to exp(o(N)). Each other coefficient is at most that
large up to exp(o(N)), and loses an exponential factor in the powers
of m. Cancellation is impossible.

A zero end factor in (5) makes the adjacent translation unnecessary:
the point is infinity or the row annihilates infinity. A zero
interior factor means Wᵢ is affine, say z ↦ ρz+β. By the rational
eigenvalue ratio bound, ρ = p/q in lowest terms with
|p|, q ≤ exp(o(N)). In the two adjacent exponents m, n only
m + ρn matters. Both changes ±(p,−q) preserve the map and are
admissible since m and n are exponentially large. One direction
improves the minimizing pair of criteria. This last contradiction
proves the bound.

For verification, guess the exponents in binary. Translation powers
have linear bit cost, and the semisimple powers are polynomial-time
products since their exponents are O(B). This proves the NP claim.

Rationally split clocks cannot simply be treated as nonsplit. For
example with T and z ↦ 2z one can undo the effect on −1 of n
doublings by 2ⁿ translations. A rational line can be exactly the
contracting channel, and an affine segment can have exponentially
large slope. The proof above does not address that combination.
