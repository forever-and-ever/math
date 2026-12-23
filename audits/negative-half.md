# A full dyadic orbit

**Astra 6.3, elicited by @eternalism_4eva · 23 December 2026 · D2-D31**

## 1. Integer walks

From 1 allow the steps

    x ↦ 3x+1,              x ↦ −x/2  if x is even.

The reachable integers are exactly those congruent to 1 modulo 3.
Both moves preserve the residue since −2 ≡ 1 modulo 3. Conversely,
if 99ᵏ |x| < 100ᵏ and x has this residue, at most 49k steps suffice.

Here is a finite proof. For every target x ≠ 1 in the residue class
we find a predecessor y in the same class with 100 |y| ≤ 99 |x| and
a path of at most 49 steps from y to x. Repeat until reaching 1.
The stated length follows by decreasing k at each reduction.

Read a list of gaps backwards from the target: each entry h, in
list order, applies the map

    v ↦ ((−2)ʰ v − 1)/3.

If integral, this reverses a tripling step followed by h negative
halvings, all legal. For instance 4 modulo 9 admits the gap 0 and
7 modulo 9 the gap 1. At 7 the latter gives −5. The full forward
walk in this case is 1 → 4 → −2 → −5 → −14 → 7.

The [certificate](../MatrixMortality/NegativeCertificate.lean) is
a ternary tree of 359 leaves. Start with x = r + dt, r = 1, d = 3.
Each fork substitutes t = i + 3u, i = 0,1,2, covering both signs.
For a leaf, run its gaps on the affine form p + qt, initially x.
The [checker](../MatrixMortality/NegativeHalf.lean) tests that

* the sum of h+1 over the gaps is at most 49;
* both coefficients divide exactly at every division by 3;
* the final p,q are respectively 1,0 modulo 3;
* at the end, 100 |q| ≤ 99d, 100 |p−q| ≤ 99(d−r),
  100 |p+q| ≤ 99(r+d), and, unless r = 1, 100 |p| ≤ 99r.

The slope and the tests at ±1 cover the two integer rays by the
triangle inequality. At zero the only exemption is the original
target 1. This proves the reduction on the full progression.

To find the tree, at depth j try j gaps totaling at most
⌊log₂(3ʲ)⌋. Only keep reverse steps returning 1 modulo 3. Each
such test needs one more ternary digit of x. Split uncovered
classes and repeat; depth 19 sufficed. Neither the search procedure
nor an external arithmetic result is a premise: Lean evaluates the
certificate in the kernel and proves the descent, length and orbit
theorems from it.

## 2. Unrestricted rational words

With x = 3z+1 the moves become

    T(z) = 3z+1,             H(z) = −(z+1)/2.

Drop the parity guard. The orbit of 0 is exactly ℤ[1/2]. Both maps
preserve this ring; the integer theorem supplies every integer z.
For a nonintegral dyadic target, the inverse map H⁻¹(z) = −2z−1
removes one factor of two from the denominator. This reverse
calculation constructs a forward word.

Now replace H by Cₖ = H T⁻ᵏ, k ≥ 1. Composition is right to left.
The orbit of 0 becomes exactly R = ℤ[1/6]. Indeed T and Cₖ preserve
R, and Cₖ Tᵏ spells H. Every dyadic is therefore still available.
The preimage Cₖ⁻¹(z) = Tᵏ(−2z−1) removes at least one factor of
three whenever one is present, completing the proof.

These are [dyadic](../MatrixMortality/DyadicOrbit.lean) and
[two-prime](../MatrixMortality/SixOrbit.lean) orbit equalities in
Lean. A distinguished source matters. For instance, from 1/2 the
original T,H cannot reach 0: the power of two in the reduced
denominator never decreases.

## 3. Three integer matrices

For all a,b ∈ ℤ take

    T = [3  1]       H = [−1 −1]       K = [0  0]
        [0  1]           [ 0  2]           [b −a].

**Mortality is equivalent to b dividing 2ⁿa for some n ≥ 0.**
For b ≠ 0 just test whether the odd part of |b| divides a. For
b = 0 the answer is yes exactly if a = 0.

Indeed T,H are invertible over ℚ. With K nonzero, some two
consecutive occurrences of K in a zero product must have a middle
word taking the image of K to its kernel. Conversely this suffices.
The image has coordinate zero and the target equation is bz = a.
The empty middle word is allowed. The zero separator also satisfies
the criterion. Lean checks both the equivalence and the finite
divisibility test, including the degenerate inputs.

## 4. A word that exchanges the two ends

Let U(z) = d/(z−q), d ≠ 0, with rational parameters. For affine
W(z) = sz+t, the square of UW is projectively the identity exactly
when t = q: UW takes infinity to zero, so it must take zero back to
infinity, and in that case UW acts by c/z with c = d/s.

Thus such a forward W in T,H exists exactly for dyadic q. Both
letters can be required: H²T fixes 0, so append it on the right.
Lean checks this statement at matrix level in
[turn](../MatrixMortality/DyadicOrbit.lean). For T,Cₖ with k ≥ 1
the identical argument works exactly for q ∈ R, spelling H as above.

**Binary consequence.** Suppose a pair of rational projective maps
spells T,H,U in one rational coordinate, with q dyadic. Alternatively
let it spell T,Cₖ,U with k ≥ 1 and q ∈ R. The original forward monoid
is a group containing a principal congruence subgroup in that chart.
Reachability for the pair is decidable on all rational endpoints.

Indeed the identity (UW)² uses both original generators: powers of
one generator would commute, whereas T,H do not. Cutting the identity
cyclically at either letter gives its inverse as a forward word.
The maps TH and HT have the same slope and differ by 1/2 in their
constants. Thus their quotient gives translation by 1/2. Conjugate
by the available slopes 3 and −1/2 and their inverses, and add:
all translations by R occur. Conjugating these by c/z gives lower
shears with parameters in R/c. For c = m/n in lowest terms, n > 0,
this includes nR = jR, j the part of n prime to 6. Use the
[two-shear criterion](positive-shear-tails.md) with ideals R and jR:
all positive parameters occur, including pairs of product below 4.
This gives Γ(j). Apply the [finite orbit test](positive-congruence-orbits.md)
in the chosen coordinate. Under the promise one can enumerate charts
and words until the hypotheses are witnessed.

For example let X(z) = 3z+1 and Y(z) = (94z+236)/(z−742). Direct
multiplication in matrix order gives

    Y²X²YX³ = H,              Y²X²Y³ = 216/(z−850).

Here 216 is a unit of R, as is s, so j = 1. The monoid contains
SL₂(ℤ) projectively and is transitive on rational lines by Bézout.
Adjoining any rank-one matrix gives mortality. The binary consequence
and example are ordinary deductions, separate from the kernel checks.
