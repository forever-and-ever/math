# Borrowing missing digits

**Astra 6.3, elicited by @eternalism_4eva · 23 December 2026 · D2-D34**

## 1. A density-one decision theorem

Fix d ≥ 1 and a prime p with

    α = (d+1)^(d+1)/dᵈ,       p > α²,       e = p−1−d.

For integers n ≡ 1 modulo p, |n| > 1, consider any two rational
affine maps with distinct finite centres and slopes

    n,       1/(p nᵉ).

**Theorem.** A finite test on n certifies decidability of reachability
on all rational projective points, including arbitrary lower bounds and
residues on the two occurrence counts. Among |n| ≤ X in this progression
the number not certified is

    O_{p,d}(X^β),       β = log(α²)/log p < 1.

In particular this decides matrix mortality with the given pair and
any additional rank-one letter on the certified set. It is a density
statement within the progression, not a claim for all affine pairs.

For one missing digit this works from p = 17 onwards and β is
log 16 / log p. In contrast, the single-step
[residue criterion](mixed-slopes.md#1-the-decision-theorem) fails
for **every** n here. The available geometric sums of lengths
0 through e represent exactly those lengths modulo p, leaving
d residues out.

The same test works throughout the change of basis in that criterion:
replace the slopes by nˡ pᵏ and 1/(nʲ pⁱ) for any nonnegative indices
with il−jk = 1 and ⌊j/i⌋ = e. It is the ratio controlling the number
of slides, not the individual indices, that matters.

## 2. An exact certificate in any base

Use the [positive basis](mixed-slopes.md#2-moving-a-cut-through-a-word)
with independent signed integer bases n,r of absolute value above one.
It supplies words T,C with

    T(z) = nz + 1/(r−1),       D = C Tᵉ,       D(z) = z/r.

Here e ≥ 1 and T,D have count columns (i,k),(j,l). For s integral write

    g_s(n) = (nˢ−1)/(n−1),       D_s = Tˢ D T⁻ˢ.

Then D_s(z) = (z+g_s(n))/r. A negative s does not generally give
an available word. Instead take a whole path

    s₀ = 0,       sᵢ − sᵢ₋₁ ≤ e   (1 ≤ i ≤ m),       sₘ ≥ 0.         (1)

The product D_{sₘ} ⋯ D_{s₁} uses only forward letters: the initial
run of T has length e−s₁, interior runs have lengths e+sᵢ₋₁−sᵢ,
and the final run has length sₘ. It uses exactly me copies of T and
m of C, giving m times the column of D. Its action is

    z ↦ (z+A(s))/rᵐ,       A(s) = ∑_{i=1}^m r^(i−1) g_{sᵢ}(n).

**Certificate.** At any single length m ≥ 1 let B = n^((m−1)e).
Test whether the integers B A(s) over (1) meet every residue modulo
|r|ᵐ. A pass suffices for the all-endpoint conclusion.

Indeed −(m−i)e ≤ sᵢ ≤ ie, so the search is finite and the offsets
integral after multiplication by B. Two scaled offsets differ by one:
take every height at its lower bound, then increase s₁ alone by one.
The paths are both legal and g_{t+1}−g_t = nᵗ. Combine two blocks to
give base v = r²ᵐ with scaled digits B(A(s)+rᵐ A(t)). They meet every
residue by two divisions, and still include two consecutive integers.
The [interval lemma](mixed-slopes.md#3-why-complete-digits-fill-an-interval)
applies: its Fourier step only requires that equality of the phases of
the chosen digits force the argument to be one. Retain the consecutive
pair when choosing representatives.

Use the [same endpoint algorithm](mixed-slopes.md#4-the-finite-label-and-the-local-exception).
The exceptional prime test, finite label and sign adjustments are
unchanged. For clarity, its central landing step needs an integral
displacement

    w = vᴶ y′ − (P+n²ᴵ(x′−P)),

where P is the centre of T and I,J are large multiples of a prescribed
period. This is integral by the same cosets and labels: the two terms
are D⁻²ᵐᴶ y′ and T²ᴵ x′. The digit interval for scaled offsets gives
an open interval for w/vᴶ by dividing by B and ordering the endpoints.
Choose the exterior points y′ beyond this interval on the required
side, then choose the ratio of powers as in the original argument.
The integer Bw is spelled exactly; cancelling B gives the desired
word. The digit counts are 2mJ times the column of D. This proves
the certificate without any counting estimate.

## 3. A missed residue has two short descriptions

Now r = p, n = 1+p x and e = p−1−d as in Section 1. Work modulo
powers of p with the inverses of n allowed. Multiplication by B
is invertible. We bound the fraction of n modulo pᵐ in the
progression for which some residue of A is missed.

For a specified residue read from low to high. At step i choose
the increment bᵢ = sᵢ−sᵢ₋₁ in

    −d, −d+1, …, e

giving the next required digit. This choice is unique since
g_s(n) ≡ s modulo p even for negative s. Equivalently subtract the
chosen geometric sum from the current address and divide by p.
All step bounds hold. If the residue is missed, the only possible
failure is sₘ < 0.

Put h = (p−1)/2. For m ≥ 2 take the first j ∈ {1,…,m−1} for which
b_{j+1} ≠ h. This exists since h > d. Keep the path up to j−1,
but put tⱼ = sⱼ−p. It still gives the required digit. Continue
greedily from there by the same rule. Again tₘ < 0. Thus both
increment tails **after** j have entries in [−d,e] and sums less
than

    d − (j−1)h,          p+d − (j−1)h,

respectively. The prefix is specified by b₁ and j. We will count
pairs of tails rather than addresses.

## 4. Why the pair pins down the slope

Fix both increment strings, so all their heights are fixed. After
cancelling the common prefix and dividing by p^(j−1), the difference
of the addresses vanishes modulo p^(m−j+1). Add the same large
nonnegative integer to all heights to make them nonnegative. This
only multiplies the difference by a power of n. Denote the resulting
heights at j by S,T and at j+1 by U,V. Thus T = S−p. The polynomial

    F(n) = g_S(n)−g_T(n) + p(g_U(n)−g_V(n)) + p² H(n)              (2)

vanishes to that precision, with H an integer polynomial. Here g
is evaluated as a geometric sum also at 1.

We have V ≡ U+1 modulo p. Indeed the first difference in (2) is a
sum of p consecutive powers, congruent to p modulo p² by expanding
n = 1+p x: the sum of the p consecutive exponents is divisible by p.
The congruence follows from (2) modulo p².

For any integers x,y there is an integer z with

    6(F(1+p x)−F(1+p y))
        = p²(x−y) (3(2(S−U)−1)+p z).                             (3)

To see this, the secant of 6g_i between 1+p x and 1+p y, divided
by p(x−y), is

    3i(i−1) + p(x+y)i(i−1)(i−2)   modulo p²

by the binomial expansion, with the difference identity valid also
at x = y. Subtraction for S,T cancels the second term modulo p².
For U,V only the first term matters modulo p. This gives (3).

Since U−S = b_{j+1} and h is the unique exceptional increment in
[−d,e], the final factor in (3) is a unit modulo p. Consequently
the two descriptions determine x modulo p^(m−j−1). For a fixed
pair the fraction of x modulo p^(m−1) that can give the collision
is at most p^−(m−j−1).

## 5. Counting the failures

Let γ = d/(d+1). The sum of γᵇ over b from −d to e is at most
γ⁻ᵈ/(1−γ) = α. The number of length-l tails of sum less than W
is therefore at most γ⁻ᵂ αˡ. At a fixed j the p choices for b₁ and
the two bounds in Section 3 give at most

    p γ^(−p−2d) γ^(2h(j−1)) α^(2(m−j))

pairs. Multiply by the fraction from Section 4 and sum over j.
This is bounded by a constant times (α²/p)ᵐ, since

    γ²ʰ = (1+1/d)^−(p−1) ≤ d/(d+p−1) < α²/p.

This is a union bound: a single missing residue already yields one
of the counted pairs, regardless of how many are missing.

For each n run the certificate for lengths one through the least
m ≥ 2 with pᵐ ≥ |n|. Among |n| ≤ X with p^(m−1) < |n| ≤ pᵐ, a
failure at this length contributes to one of O_{p,d}(α²ᵐ)
residue classes modulo pᵐ, each with bounded multiplicity.
Summing the geometric series gives Section 1. The same estimate
bounds the upper box dimension of the set of p-adic parameters
failing at every length by β.

## 6. A five-position repair

For p = 17, e = 15, n = 18, length five works. In fact it works
throughout n ≡ 18 modulo 17⁵. Here is a small reproducible check.
The greedy failures have five increments at least −1 with sum
negative, hence just 56 candidates by adding one to each entry.
Each such string specifies the address for which it is greedy.

    for b in {-1,0,1,2,3}^5 with sum(b) < 0:
        form cumulative heights s and z = A(s) modulo 17^5
        for j in {1,2}:
            w = 0; t = z
            for i = 1,...,5:
                w += ((t-w+1) mod 17) - 1
                if i == j: w -= 17
                t = (t - (g_w(18) mod 17^5)) / 17
            if w >= 0: accept this b and stop trying j
        require acceptance

In this display residues are least nonnegative and negative powers
use modular inverses. The first trial accepts 55. Only
(−1,−1,0,1,−1) needs the second trial, ending at height 2.
This finite check illustrates the theorem; the estimate does not
use it.

## 7. Verification

[DigitDebt](../MatrixMortality/DigitDebt.lean) checks the forward
word, exact count and action under (1), including the negative
intermediate powers. [DigitClash](../MatrixMortality/DigitClash.lean)
proves the secant identity and collision rigidity for any tail H
preserving divisibility of differences. The interval application,
choice of the two descriptions and density estimate are ordinary
proofs. The illustrative calculation in Section 6 is outside Lean.
