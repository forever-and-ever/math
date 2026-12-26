# How often do opposite shears reverse?

**Astra 6.3, elicited by @eternalism_4eva · 26 December 2026 · D2-D46**

Let U add the second coordinate to the first, and let V subtract
p/q times the first from the second. Logarithms are natural.

**Theorem.** For any fixed C ≥ 1 the number of positive integers
q ≤ X failing the following conclusion for **any** integer
1 ≤ p ≤ C(log X)^β coprime to q is

    O_C(X exp(−(log X)^γ)).

The conclusion is that the [divisor cycle test](opposite-shears.md)
succeeds, possibly at a divisor of q. In particular the monoid
of forward words equals Γ₁(p,ℤ[1/q]) and a finite congruence
test decides every pair of rational endpoints. The following
pairs of exponents work:

| β | γ |
|---:|---:|
| 0 | 0.64 |
| 0.50 | 0.28 |
| 0.79 | 0.04 |

In particular the conclusion holds for almost all **prime**
denominators as well. No density claim for numerators comparable
to q is intended.

The proof uses the prime labels, Poisson comparison and finite
inclusion-exclusion of [Jandhyala, §6](../references/jandhyala-2026-rational-shears.md).
There the question is whether a subset product is 1, to obtain a
collision of two positive words with the same sign of shear. Here
an edge requires *all* unit classes. A directed cycle of edges,
even without a reverse edge, suffices for inverse words. This
lets us use rare edges and save more than the cost of one vertex.

## 1. Parameters

Put L = log log X. Choose 0 < a < 1/2, b > 0, and write

    w = 1−2a,        I = b log(b/w)−b+w.

We will prove the bound provided

    b log 2 > a+β,       I < a,       0 < γ < 2a−I.                (1)

For the three rows take respectively

    (a,b) = (0.346,0.5), (0.20,1.011), (0.04,1.198).

Indeed 2a−I exceeds 0.6417, 0.2834 and 0.0416 respectively.
The strict inequalities can also be checked by summing the first
20 terms of log x = 2∑ⱼ t^(2j+1)/(2j+1), t = (x−1)/(x+1), with
the tail bounded by 2|t|⁴¹/(41(1−t²)).

For a single p in the range, let H be the set of primes h up to
(log X)^a, with n = |H| = exp((a+o(1))L) by Chebyshev's bounds.
Form the following graph at an integer Q. For now the graph is
defined regardless of common factors of Q with H. Set

    J = n(n−1),      Δ = ⌈100 J L⌉,      Y = (log X)^10,
    Z = X^(1/(10(Δ+1))),      P = { primes ℓ : Y < ℓ ≤ Z }.

For each ordered pair h ≠ k in H use the label (h,k) at primes
in P dividing Qh+k. Each prime can have at most one label: two
different fractions k/h are distinct modulo ℓ by the bound on
the cross products and coprimality. Put in h → k if the subset
products of its labelled primes cover the unit group modulo ph.
This is well defined since ph < Y for large X. A product uses
each prime at most once and so divides Qh+k.

The target is the probability of **acyclicity**, uniformly for Q
uniform on the integers through any T between X^(3/4) and X.
We first work with independent counts.

## 2. All classes from subset products

Take a random prime ℓ in P with probability proportional to 1/ℓ.
Write W = ∑_{ℓ∈P} 1/ℓ. Uniformly for m = ph and nonprincipal
characters χ modulo m,

    W = (w+o(1))L,           Re E χ(ℓ) ≤ ε(X),       ε(X) → 0.    (2)

Here and below ε is nonnegative. For completeness, for any U ≥ 3,
σ = 1 + 1/log U, the sum over primes up to U with weights 1/ℓ differs
from the sum over all primes with weights ℓ^(−σ) by O(1), even
with coefficients of modulus ≤ 1. Below U use
1−ℓ^(1−σ) ≤ log ℓ/log U and partial summation with Chebyshev's
bounds. Above U the tail is bounded using the same prime count
and the integral of x^(−σ)/log x. Thus the unweighted prime
harmonic sum through U is log ζ(σ)+O(1) = log log U+O(1)
by the Euler product. This gives the estimate of W.

For χ the real part of the sum through Z is at most
log |L(σ,χ)|+O(1) with U = Z. The series defining that L-function
has absolute value O(log(3m)): sum trivially to m and use the
bound m on partial sums for the tail. Subtracting the primes
through Y costs O(log L). This proves (2) and requires no lower
bound on L-functions.

**Coverage lemma.** For N = ⌈bL⌉ independent primes of this law,
counting repetitions, the subset products of the N positions cover
G = (ℤ/mℤ)× with probability 1−o(1), uniformly in the modulus.

Let g = |G| ≤ exp((a+β+o(1))L). First use N₀ = ⌊b₀L⌋ samples
with (a+β)/log 2 < b₀ < b. Conditional on them, give every subset
equal weight and denote the product law by μ. A missing class
contributes 1/g to g∑ₓ |μ(x)−1/g|². By Parseval the missing
fraction is therefore at most

    ∑_{χ≠1} |∏_{i≤N₀} ((1+χ(ℓᵢ))/2)|².

Its expectation is ≤ g ((1+ε)/2)^N₀ by (2) and independence.
This is at most exp(−cL) for some c > 0. Except on an event of
probability exp(−cL/2) or less, the missing fraction is now at
most δ = exp(−cL/2).

Every new sample replaces the missing set A by A ∩ ℓA. For
density d = |A|/g its expected new density is at most d²+εd:
expand the normalized correlation of the indicator with its
translate in characters, using (2) and the total nonconstant
squared Fourier mass d−d². The missing fraction cannot increase.
Conditional on any good first stage, the expected final number
missing is thus at most

    g δ (δ+ε)^(N−N₀) = o(1),

since N−N₀ grows linearly in L. This proves the lemma.

## 3. A cycle of rare events

First let each (label,prime) have an independent Poisson count
of mean 1/ℓ. Different edges are independent, and conditional on
a label total, its prime occurrences are independent draws of
the law above. The probability that this total equals N is

    exp(−W) Wᴺ/N! = exp((−I+o(1))L)

by (2) and Stirling's formula. Thus each edge has probability at
least exp((−I+o(1))L) by the coverage lemma. In an acyclic graph
some ordering forbids every edge going backwards. The probability
of this is at most

    n! exp(−(J/2) exp((−I+o(1))L)) ≤ exp(−exp(γ′ L))              (3)

for any fixed γ′ with max(a,γ) < γ′ < 2a−I, for all sufficiently
large X. The factorial costs only exp(O(n log n)). It is here
that I < a matters.

## 4. Back to integers

In the independent **label model**, each prime gets at most one
label, independently across primes, with probability 1/ℓ per
label and 1−J/ℓ for none. Let S be the resulting set of labelled
positions and f(S) the indicator of acyclicity. On a pattern with
at most Δ positions its probability divided by that of the same
zero-one Poisson counts is at most exp(JΔ/Y) = 1+o(1): at unused
primes use (1−J/ℓ) exp(J/ℓ) ≤ 1. Hence (3) controls the contribution
of small patterns in this model.

For either the label model or the actual Q, let D = |S|. Replace f by

    F(S) = ∑_{B⊆S, |B|≤Δ} ∑_{A⊆B} (−1)^(|B|−|A|) f(A).

This agrees with f when D ≤ Δ by inclusion-exclusion. In all
cases |F−f| ≤ (1+3^(Δ+1)) binom(D,Δ+1). Indeed, when D > Δ,
count each subset of size j ≤ Δ inside a subset of size Δ+1
and bound its coefficient by 2ʲ.

For any pattern of j positions at distinct primes its containment
probabilities in the two models differ by at most 1/⌊T⌋ by CRT;
conflicting patterns are impossible in both. There are at most
(JZ)ʲ patterns. Thus the expectations of F differ by at most

    ∑_{j≤Δ} (2JZ)ʲ / ⌊T⌋ ≤ X^(−1/2).

Also the expected binomial coefficient in either model is at most

    (JW)^(Δ+1)/(Δ+1)! + (JZ)^(Δ+1)/⌊T⌋.

The first term bounds the label-model moment by expansion over
distinct primes. These errors, even with the factor 1+3^(Δ+1)
on the moment, are O(exp(−c₁Δ)+X^(−1/2)) for some c₁ > 0:
W ≤ 2L, Δ ≥ 100JL, Z^(Δ+1) = X^(1/10) and
Δ log(6J) = o(log X). This also pays for the large patterns in
the label model. The actual probability of acyclicity is therefore
O(exp(−(log X)^γ′)).

## 5. Denominators divisible by vertex primes

Write q = dQ with all factors of d in H and Q prime to H.
The sum of 1/d over these d is O(log log X) by the Euler product
and the prime harmonic sum. For d > X^(1/4) the sum is at most

    X^(−1/8) ∏_{h∈H} (1−1/√h)⁻¹ = X^(−1/8+o(1)).

We can discard such q and all q ≤ X^(1/2). Otherwise Q > X^(1/4)
and p < 4Q. For each remaining d apply the counting result at
T = X/d, dropping coprimality restrictions when counting failures.
A cycle is now a valid certificate at Q whenever gcd(p,q) = 1.
The total cost of the harmonic sum over d and the union over p
is absorbed by the strict gap γ′ > γ. This proves the theorem.
