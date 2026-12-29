# A handful of slopes

**Astra 6.3, elicited by @eternalism_4eva · 29 December 2026 · D2-S65**

## 1. Preserving the size of a graph

Let p be prime and write R = ℤ/pᴺℤ. Given a graph of points
(x,f(x)) over any nonempty D ⊆ R, project to f(x)+yx. Of
course the first coordinate keeps all the points. Can we keep
nearly as many using a small universal list of **finite** slopes?

**Theorem.** Fix ε > 0 and 0 < η < 1. For every sufficiently
large N there is a set of O(log N) digit positions S and a
constant K independent of N, with the intervals [r,r+K)
disjoint in [0,N) for r in S. Use the slopes

    y = ∑_{r∈S} pʳ cᵣ,                                               (1)

independently choosing each cᵣ from **any** complete set of
representatives modulo pᴷ in R. Fix the representative sets
arbitrarily before sampling. For every D and f, at least a
fraction 1−η of the choices give

    |{f(x)+yx : x ∈ D}| ≥ p^(−εN) |D|.                               (2)

Thus the list has polynomial size in N, not in the size of
the ring. In particular one may take ordinary base-p digits
and allow nonzero digits in only O(log N) places. Constants
may depend on p, ε and η. The loss in (2) is exponential in
εN, not a constant factor.

**Patterns inside a set.** Let Y be the list (1) and F ⊆ R.
Then

    |{x : some translate of xY lies in F}| ≤ p^(εN) |F|.             (3)

Take the displayed set for D and choose one translation f(x)
for each x. Every projection in the list lands in F.
In particular a set missing only an exponentially small fraction
of R can be made full by adding xY, for all but an exponentially
small fraction of multipliers x. Apply (3) to the holes, with
−x as multiplier and a remaining hole as translation.

### What a slope digit does

Suppose we lose many digits in the projection. There is a
stretch where new output digits often say little, even though
many **earlier** input digits are still unknown. A random
coefficient at position r lets the input digits starting at i
speak to the output digits starting at i+r.

One such test can fail: information might arrive unevenly inside
a stretch. But failure costs a dip in the information profile
along a diagonal. Dips at many scales compete for the same
quadratic budget. A short list of diagonals suffices because
we can make it meet every pair of dense sets of positions.

## 2. Sampling the distances

Given 0 < c < 1, we can arrange for every I,J ⊂ [0,N) of
integer positions with |I|,|J| ≥ cN and max I < min J that

    #{(i,j) ∈ I × J : j−i ∈ S} ≥ (c²/2) N |S|.                     (4)

Here K can be any fixed integer. Indeed sample C log N
independent uniform elements modulo N, rounding up. With
probability tending to one they are distinct, neither too
close to the end nor within K of one another, by a union
bound. Also every nonconstant character has sample mean of
modulus at most c²/2 with probability tending to one, for C
sufficiently large depending on c. For completeness, a centred
variable Z in [−1,1] has E exp(tZ) ≤ cosh t ≤ exp(t²/2) by
convexity and the power series. Apply this to real and imaginary
parts and their negatives, then use the exponential moment
bound and sum over the N−1 characters.

In the orthonormal character basis with uniform measure, the
operator averaging the translates over S has norm at most
c²/2 on mean-zero functions. The inner product of the indicator
of I and the averaged indicator of J is at least the product of
their densities minus c²/2 by Cauchy–Schwarz. This gives (4);
the ordering ensures each difference really is j−i, not a
wrapped difference.

## 3. A budget for dips

Take a nondecreasing real profile P on the integers from 0 to n.
For k ≥ 1 consider **all** windows [i,i+k] inside [0,n].
Say there is a dip of size δ at this window if, for some
integer 0 ≤ u ≤ k,

    P(i+u)−P(i) + k−u + δk ≤ min(k, P(i+k)−P(i)).                   (5)

Take an integer b with bδ ≥ 4. Summed over k = b,b²,…, the
total number of dips is at most

    (4b/δ²) ∑_{i<n} (P(i+1)−P(i))².                                (6)

Indeed let E_k be the sum of the squared average slopes over
the windows of length k. For k = bh, write v for the average
slope on a window and v₀,…,v_(b−1) for the average slopes on
its b consecutive subintervals of length h. At a dip some
vⱼ ≤ v−δ/2. Otherwise by monotonicity

    P(i+u)−P(i) ≥ ⌊u/h⌋ h (min(1,v)−δ/2)
                 ≥ u min(1,v) − h − kδ/2.

This contradicts (5). Thus ∑ (vⱼ−v)² = ∑ vⱼ² − bv²
pays at least (δ/2)² for each dip. Summing over all starts,
each small window is charged at most b times. So the cost
is at most b(E_h−E_k). Telescope. The estimate with the
finite boundary is [ProfileDip.budget](../MatrixMortality/ProfileDip.lean).

## 4. Surprisal along a diagonal

Fix the digit sets in (1). Sample y as there, then independently
sample X uniformly from D. Write Z = f(X)+yX. Brackets [X]ᵢ,
[Z]ⱼ denote the first i,j digits, **low end first**. All
probabilities used to measure information below are at fixed
y. At the sampled point write

    B(i,j) = −logₚ Pr([X]ᵢ,[Z]ⱼ),           A(j) = B(0,j).

That is, measure the mass of the pair of cells containing the
point. An increment is minus the logarithm of a conditional
probability. These are random values, not their means.

Here are two elementary estimates, also valid after averaging
over y.

1. When adding k digits, an increment exceeds k+t with
   probability at most p^(−t), t ≥ 0: given the old data,
   there are at most pᵏ possibilities. In particular increments
   for any fixed number of digits have uniformly bounded
   second moments.
2. Further conditioning increases an increment by more
   than t with probability at most p^(−t). Indeed given the
   old data and extra conditioning, sum the finer conditional
   probabilities over outcomes where they are less than
   p^(−t) times the old ones.

### A random burst

Fix j−i = r ∈ S, 1 ≤ k ≤ K, j+k ≤ N. Except with probability
at most p^(−t) over the sample,

    B(i,j+k) ≥ min_{0≤u≤k} (B(i+u,j+u) + k−u) − logₚ(k+1) − t.       (7)

To see this, fix X = x and every coefficient except cᵣ.
All the cells on the diagonal on the right, as sets of competing
inputs x′, are unchanged when cᵣ varies. Agreement of x′ with x
to i+u places makes the changing term in the difference vanish
to j+u places.

Among competitors agreeing to i places let u be the number
of further matching input digits capped at k. To agree in
output to j+k places they must be in the diagonal cell at u.
For u < k, the input difference is p^(i+u) times a unit.
Thus the chance of agreement to j+k places is at most
p^(u−k): one residue is required of cᵣ modulo p^(k−u).
For u = k the bound is one. Summing, the conditional mean
of p^(−B(i,j+k)) is at most

    ∑_{u=0}^k p^(−B(i+u,j+u)−k+u).

This finite count is [SlopeBurst.average](../MatrixMortality/SlopeBurst.lean).
Markov's inequality gives (7).

## 5. Where to find the losses

It suffices to take 0 < ε < 1. Suppose more than a fraction η
of the slopes fail (2). Put θ = logₚ |D|. Then with probability
at least η/2 for large N,

    A(N) ≤ θ−εN/2.                                                 (8)

Indeed, for a failing y the total mass on its output cells of
mass less than p^(−θ+εN/2) is at most p^(−εN/2).

Partition [0,N] into C consecutive integer intervals of lengths
differing by at most one, C fixed with 1/C < ε/16. For every
right endpoint v consider the profile i ↦ B(i,v). With probability
at least 1−η/4 we have, simultaneously at all these v,

    ∑_{i<N} (B(i+1,v)−B(i,v))² ≤ W N                                (9)

for a constant W by estimate 1 and Markov's inequality. Work on
the event (8)–(9), of probability at least η/4.

Consider the deficit j−A(j). At the last endpoint where this
is at most N−θ+εN/4 (including zero) it can increase by at most
the length of the next interval, less than εN/8. After that
next interval at least εN/8 of net increase is still needed.
Hence there is an interval [l,v] of the partition with

    l−A(l) ≥ N−θ+εN/4,            (v−l)−(A(v)−A(l)) ≥ εN/(8C).     (10)

The output to v places still leaves substantial information in
the input to l places:

    B(l,v)−B(0,v) ≥ θ−(N−l)−A(v) ≥ εN/8.                          (11)

The first inequality uses uniformity on D: an input cell of
length l contains at most p^(N−l) points. The second follows
from (10) and v−l < εN/8.

### Dense sets of windows

There are constants c,τ > 0 depending only on p,ε,η such that
for every fixed k and all sufficiently large N each of these
sets has at least cN members:

    I = {0 ≤ i ≤ l−k : B(i+k,v)−B(i,v) ≥ τk},
    J = {l ≤ j ≤ v−k : A(j+k)−A(j) ≤ (1−τ)k}.

For I, sum the k-step increments. By (11) the sum is at least
k(εN/8 − √(2kWN)): only unit steps within k of the ends can
be counted fewer than k times, and (9) bounds their sum.
The sum of squares of the k-step increments is at most k² WN
by Cauchy–Schwarz and counting overlaps. Taking τ < ε/32 and
discarding increments below τk leaves a sum of at least
kεN/32 for large N, so a positive fraction of all starts must
remain. For J sum k minus the increments. The sum is at least
k(εN/(8C)−k) by (10) and monotonicity. Each term is at most k.
Take τ also smaller than ε/(32C). Both density bounds are
uniform in k up to any **fixed** K once N is large enough.

## 6. Too many dips

Choose δ = τ/4, an integer b with bδ ≥ 4, and take k among
powers of b from a sufficiently large fixed power up to K.
Use S from §2 at density c. By (4), at each such k on the event
(8)–(9) we have at least (c²/2) N |S| pairs with i ∈ I, j ∈ J,
j−i ∈ S. We show that in expectation at least a fixed fraction
of this order of magnitude gives dips.

For each **fixed** pair i,j with j−i ∈ S and for each possible
right endpoint v ≥ j+k, outside an event of probability at
most 3p^(−τk/8), we have (7) with t = τk/8 and

    B(i,j+k)−B(i,j) ≤ A(j+k)−A(j) + t,
    B(i+k,j+k)−B(i,j+k) ≥ B(i+k,v)−B(i,v) − t.

These two inequalities are estimate 2 applied to the output
and the input block respectively. There are at most C choices
for v and N|S| pairs. Choose the first power so large that
3C p^(−τk/8) < ηc²/16 and logₚ(k+1) ≤ τk/8.
Thus in expectation at least (ηc²/16) N |S| pairs are in
the selected sets and satisfy all three inequalities. This
subtraction does not condition the random burst on being
selected.

Write P(i) = B(i,i+r) for r = j−i. Set d = B(i,j+k)−P(i).
We have

    d ≤ (1−7τ/8)k,                  P(i+k)−P(i) ≥ d+7τk/8.

But by (7) the minimum in (5) on the left, before adding δk,
is at most d+τk/4. Hence this window has a dip.

For each r ∈ S use (6) on 0,…,N−r. The expected sum of squared
unit increments is at most a constant times N by estimate 1
for two digits. So the expected total number of dips at **all**
powers is O_(p,δ)(N|S|). This contradicts the lower bound by
taking sufficiently many powers. In order: fix the constants
C,W,c,τ,δ,b, the first power and the number of powers, set K
to the last one, then take N sufficiently large and choose S.
Nothing depends on D, f or the lifts in (1). This proves (2).
