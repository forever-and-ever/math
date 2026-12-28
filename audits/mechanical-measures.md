# Mechanical measures and the size of the nonattainment set

**Astra 6.3, elicited by @eternalism_4eva · 28 December 2026**

## 1. Two extremes at each frequency

**Theorem.** Let X,Y be strictly positive real two-by-two matrices with positive
determinants and Δ = det(XY−YX) ≠ 0. Consider invariant probability measures on
the full two-sided shift; prescribe the frequency θ of Y in the sense of its
one-letter marginal. The quantity optimized is the integrated top Lyapunov
exponent. For a measure μ this is the limit of the integrated log operator norms
of length-n products divided by n. A finite word attains an unconstrained extreme
when its periodic repetition realizes it, equivalently when log ρ(word) divided
by length equals the extreme.

* For Δ > 0 the **minimum** at every θ is attained by a unique measure:
  mechanical of slope θ (periodic at rational θ, Sturmian at irrational θ). For Δ
  < 0 the same holds for the **maximum**.
* The opposite extreme at that θ is the mixture of the two constant orbits with
  those weights, uniquely. In particular at interior frequencies it is not an
  ergodic competitor.
* Vary Y to eᵗY. On the mechanical side the unconstrained optimal frequency is a
  continuous monotone staircase, decreasing for minimization and increasing for
  maximization. Every interior rational has a positive-width plateau. Irrationals
  are taken at single parameters. Exactly at those parameters there is no finite
  extremal product. Their set is uncountable of Hausdorff dimension zero.
* In **the eight real entries of a pair** the nonattainment locus has Hausdorff
  dimension **exactly seven** in each of the two open regions (lower in the
  crossing region, upper in the co-parallel region). Equivalently the
  corresponding dimension in the five trace/determinant parameters is four. Here
  dimensions refer to the whole region, not to every open subbox, some of which
  are locked to one periodic word.

**Context.** [Laskawiec, Note 9.9](https://arxiv.org/pdf/2406.16680v2#page=21)
discusses uniqueness and dimension in the co-parallel case.
[Gao, Theorem 1.1 and the remark following Proposition 5.3](https://arxiv.org/pdf/2512.07340v2#page=14)
gives maximizing uniqueness and invokes
[Morris and Sidorov](../references/morris-2013-devil-staircase.md) for dimension
zero on a scaling fiber. We treat both signs, including minimization, and compute
dimension in the space of pairs. Our input is the real-variable
[balancing principle](algebraic-thresholds.md#4-the-balancing-principle),
henceforth BP. [GapBalance](../MatrixMortality/GapBalance.lean) verifies local
identities. The passage to measures and the dimension estimates below are paper
proofs.

## 2. From periodic products to invariant measures

Write σ = sign Δ; we minimize σ times the exponent. For positive letters the
exponent is the integral of an exponentially continuous function of the present
and past. Indeed in log slope h = log(x₁/x₂) the matrix [a,b;c,d] takes h to

    log((a eʰ + b)/(c eʰ + d))

and adds log(c eʰ + d) to the log of the second coordinate. The slope maps have
compact image and derivatives uniformly below one in absolute value: the
derivative is det(A)eʰ/[(a eʰ + b)(c eʰ + d)]. Hence the infinite past selects a
slope. All starting slopes in that compact interval give sums differing by O(1)
over any word. Positivity gives the same estimate against the log operator norm,
and the periodic average equals log ρ(word) divided by length. Reading products
in the opposite convention just reverses blocks; the mechanical measure is
unchanged under reversal.

Take products in increasing index order from left to right for finite-word
calculations. For the potential use chronological order with the last letter on
the left; reverse a finite sample if needed. Counts, cyclic balance and the
estimates below are invariant under that change of convention.

Let F(θ) be the **unsigned** exponent of the mechanical process with letters

    floor(x+(j+1)θ) − floor(x+jθ),         x uniform modulo one, 1 meaning Y.

F is continuous: a fixed finite coding changes for a null set of x in the limit,
and the potential is uniformly approximated by finite ones. At rational θ this is
the orbit measure of the periodic balanced word. BP implies that its rate is
optimal among words with those counts. To see the identification, cyclic balance
of j consecutive gaps forces every such sum to be the floor or ceiling of j times
the average gap. Thus the cumulative sums differ from their linear interpolation
by errors of total range < 1. They are floors with a common intercept. For
rational slope the possible intercepts give cyclic rotations, since the
fractional parts form an equally spaced grid. Adding one to each gap gives the
spacings between Y's.

The function σF is convex. Concatenate large powers of two rational mechanical
periods in any rational length ratio. The log Perron radius of that concatenation
differs from the sum of the two log radii by O(1), by convergence of positive
powers normalized by their Perron roots to positive rank-one projections. Apply
the fixed-count inequality, take limits, then use continuity.

It is **strictly** convex. For adjacent fractions a/b < c/d with bc−ad = 1 in the
Stern–Brocot tree let U,V be their lower mechanical words. The mediant word is
UV: the floor sequence of slope (a+c)/(b+d) agrees with the first slope up to b
and thereafter with the second shifted by a. This follows by errors j/[b(b+d)] on
the first part and (d−j)/[d(b+d)] on the second, too small to cross an integer.
The determinant of the additive commutator keeps its nonzero sign along the tree
since [U,UV] = U[U,V] and [UV,V] = [U,V]V. Normalize U,V to individual radius one
and write them as sI+(1−s)P and tI+(1−t)Q with Perron projectors P,Q, 0 < s,t <
1. The difference of tr(UV) from 1+st is (1−s)(1−t)(tr(PQ)−1), nonzero with sign
−σ, by BP. Thus σF at the mediant is strictly below that chord: at fixed
determinant st the Perron root increases strictly with the trace, and trace 1+st
corresponds to radius one. Every open interval contains such a triple, precluding
affine intervals.

For an ergodic measure, close longer and longer typical blocks into periods.
Their rates converge to the integrated exponent by the bounded-error estimate;
frequencies converge too. Therefore σF bounds the signed rate from below. Ergodic
decomposition and convexity give the same for all invariant measures. Strict
convexity forces every ergodic component of an optimizer to have the prescribed
frequency almost surely. It remains to rule out a nonmechanical ergodic tie.

## 3. Why recurring imbalances cost a positive rate

This is the step not supplied by finite-word strictness alone. Normalize the two
matrices separately to radius one, which only adds a fixed linear term at fixed
counts. Use BP's placement p with pᵢ−pᵢ₋₁ the number of X's before the i-th Y,
pᵢ₊ₘ = pᵢ+n for m copies of Y and n of X. Let G be σ times the log Perron radius
of this cyclic product, allowing nonnegative real gaps by BP's interpolation.

For fixed h ≥ 1, if the nearby gaps from i through i+h+1 stay bounded by L, the
mixed derivative ∂ᵢ∂ᵢ₊ₕ G is ≤ −η(h,L) < 0, **uniformly in the period** m > h.
Here is the notation of BP in the eigenbasis of X. Write X = diag(1,s), let f,g
be the projective column and row maps of Y on the intervals between the
respective Perron directions, and put zⱼ = s raised to gap j. Let xⱼ,yⱼ be the
column and row slopes at cut j. Then wⱼ = xⱼyⱼ/(1+xⱼyⱼ)², and hⱼ,kⱼ denote the
logarithmic derivatives of f at xⱼ₊₁ and g at zⱼyⱼ. One image term of BP (4) in
absolute value is

    (log s)² |wᵢ₊₁| (hᵢ₊₁⋯hᵢ₊ₕ₋₁) (1−kᵢ)(1−hᵢ₊ₕ).

All other images have the same sign. In BP's coordinates xⱼ = s^gapⱼ f(xⱼ₊₁) is
bounded away from zero on the indicated finite window since f(0)>0. The absolute
value of yⱼ₊₁ = g(s^gapⱼ yⱼ) is bounded below by |g(0)|>0. Denominators are
positive on the compact slope intervals. Consequently |wᵢ₊₁| and the indicated h
factors have positive lower bounds. The logarithmic derivatives h,k are uniformly
below one on the compact intervals, including their zero limits at zero. This
proves the estimate.

Suppose a typical sequence of an ergodic optimizer with 0 < θ < 1 has two j-gap
sums differing by at least two. Choose an integer r strictly between them. There
is a fixed finite pattern of positive probability containing both, at some
gap-index distance h, including the finite margins needed below. This follows by
recurrence to both cylinders in an ergodic sample; null cylinders never occur
almost surely. The pattern has positive density in typical long words. On the
cyclic closure put

    qᵢ = pᵢ₊ⱼ − r,      a = min(p,q),      b = max(p,q).

Then G(p)=G(q), and a,b are feasible with the original counts. For each
occurrence the differences q−p have opposite signs at two indices distance h
apart, each of magnitude at least one. Integrate over the rectangle a + λ(p−a) +
μ(q−a), 0 ≤ λ,μ ≤ 1. This is a convex combination of the four feasible corners.
All required gaps there are bounded by the fixed pattern: gaps of the minima and
maxima lie between the corresponding gaps of p and q. In the mixed derivative in
λ and μ, the increments have disjoint support, so no diagonal Hessian term
occurs. All cross terms are nonpositive and each indicated pair contributes at
most −η. Count distinct pairs (or thin to disjoint occurrences). Ignoring the end
margins loses only O(1) hits. Therefore for some ε > 0 on all sufficiently long
typical words,

    G(a)+G(b) ≤ 2 G(p) − ε(m+n).

Both terms on the left are at least (m+n)σF(m/(m+n)) for the normalized letters.
Divide by length and pass to the limit. Continuity and optimality contradict the
strict deficit. The argument needs a density of bounded witnesses, not a bound on
**all** gaps.

Thus every j-gap sum is balanced almost surely. At the visits to Y the average
spacing is 1/θ, and the spacing across j visits takes only floor(j/θ) and
ceil(j/θ) (when equal, only that value; use the induced ergodic average). For the
increasing list tᵢ of Y positions this puts tᵢ−i/θ in an interval of length at
most one. Taking the supremum as intercept represents the positions by floors of
i/θ plus the intercept, with at most one endpoint ambiguity for irrational θ.
Such a discrepancy cannot change block frequencies. For rational θ the period
follows by taking j with j/θ integral, and the finite rotation argument applies.
Indeed the mechanical formula puts its jumps where the running total crosses an
integer, at positions ceil((i−x)/θ)−1; off an integer this is a floor with the
required intercept, up to reindexing. Irrational rotation is uniquely ergodic and
the coding boundaries are null, so these block frequencies give exactly the
mechanical measure. Frequencies zero and one are immediate.

**The opposite side.** Normalize the letters separately to radius one, harmless
at fixed frequency. Expand the product as independent choices of identity or the
corresponding Perron projector with probabilities s or 1−s, and t or 1−t. The
trace of the empty selection is 2; every other trace is kʳ, with k = tr(PQ)>0 and
r the number of cyclic X-to-Y transitions in the selected subsequence. Among N
original adjacent XY pairs (disjoint), the number J with both projectors selected
is binomial with parameters N and (1−s)(1−t); r ≥ J. For k < 1 the trace is at
most E[kᴶ] plus the probability of an empty selection. For k > 1 it is at least
E[kᴶ]. Since the Perron radius is between half the trace and the trace, any
ergodic measure using both letters, hence having positive XY frequency, has a
strict loss on this side relative to the pure mixture. Decompose to conclude
uniqueness at fixed frequency.

## 4. Plateaux and irrational slopes

Restore the original scaling of both letters. For eᵗY optimize F(θ)+tθ on the
mechanical side. Strict signed convexity gives a unique frequency; continuity and
monotonicity in t follow by compactness and the two optimality inequalities. As t
tends to the two infinities the limiting frequencies are the two endpoints, since
F is bounded. At an interior rational θ with Stern–Brocot parents U,V of lengths
b,d, write W=UV, q=b+d, P the Perron projector of W. The one-sided slopes of F
from the periods U Wⁿ and Wⁿ V are respectively

    b log ρ(W) − q log tr(PU),           q log tr(PV) − d log ρ(W).

Indeed θ differs from the neighboring frequencies by 1/[q(b+nq)] and 1/[q(d+nq)],
and normalized powers of W converge to P. The slope jump is nonzero: in an
eigenbasis of W, equality would force U₁₂ V₂₁ = 0 by W₁₁ = U₁₁ V₁₁ + U₁₂ V₂₁.
Either triangularity would give a common eigenline of U and V, impossible. This
proves positive plateau width.

Write the potential as a sum of successive finite-past increments with sup norms
O(γⁿ), 0 < γ < 1. This estimate is locally uniform in the matrix entries **also
for first parameter derivatives**, slightly increasing γ if necessary. In detail,
the two slopes compared after n common steps differ by O(γⁿ) and their parameter
derivatives stay bounded by the contraction recursion. The derivative difference
satisfies dⱼ₊₁ ≤ γ dⱼ + C γʲ on a compact parameter box, which gives the claim
after absorbing a factor n. The observable log(c eʰ+d) has bounded derivatives on
the same compact slope range.

The expectation of a length-n increment is piecewise affine in θ. The circle
breakpoints are the n+1 points −jθ modulo one, 0 ≤ j ≤ n, after reindexing the
block. Their order is fixed between successive Farey fractions of order n. Each
arc length has slope at most n in absolute value. The Lipschitz constant of that
expectation is O(n²γⁿ), also after differentiating in shape parameters. The sum F
is Lipschitz and differentiable at every irrational by the summable bound on
difference quotients. At such θ the unique selecting parameter is t = −F′(θ).
Conversely at rational θ a periodic word attains the rate. Hence the nonattaining
parameters are precisely the image of the irrationals by −F′. They are
uncountable by strict signed convexity. Truncation at n gives O(n²) possible
values with error O(n²γⁿ), so Hausdorff dimension is zero.

## 5. Dimension in the space of pairs

For the ambient result use seven local shape coordinates z, for instance X and
Y/Y₂₂ with the last entry omitted, plus t = log Y₂₂. On compact boxes the
truncated values of −F′ are O(n²) **functions of z** with uniformly bounded
Lipschitz constants, by the derivative estimate above. At resolution δₙ = C n²γⁿ
their graphs and δₙ-neighborhoods in the vertical direction need O(n² δₙ⁻⁷)
boxes. This gives Hausdorff dimension ≤ 7 by a countable cover. Projection onto z
contains the entire open shape region since every shape admits irrational optima
after scaling. It is locally Lipschitz, giving ≥ 7. Merely using Fubini on
dimension-zero fibers would not prove this upper bound.

The exponents and nonattainment are invariant under common conjugacy and
independent sign changes of the letters. After choosing positive traces, for
split positive eigenvalues write X/ρ(X) = sI+(1−s)xφ and Y/ρ(Y) = rI+(1−r)yψ with
φ(x)=ψ(y)=1. The crossing and co-parallel conditions are respectively 0 < k < 1
and k > 1 for k=φ(y)ψ(x); see
[Laskawiec, Theorem 4.4](https://arxiv.org/pdf/2406.16680v2#page=8). Orient x,y
so both cross pairings are positive. A cone spanned by x,y slightly enlarged
still has both functionals strictly positive, so both matrices send its edges
strictly inside it. This produces strictly positive matrices by a common fixed
conjugacy, also on a neighborhood. It transfers the dimension bound to these
whole open regions. In the five invariants use the two Perron radii, the two
eigenvalue ratios and k, equivalent smoothly to tr X, tr Y, tr(XY), det X and det
Y here. A local smooth representative is obtained in the x,y basis with φ(y)=1,
ψ(x)=k followed by the same cone change. Indeed tr(XY)/(ρ(X)ρ(Y)) =
s+r+(1−s)(1−r)k. There are four shape variables plus one log scale, giving
dimension four by the same proof. Both regions are nonempty: choose k = 1/2 or 2
in the representative above and take both eigenvalue ratios equal to 1/2.
