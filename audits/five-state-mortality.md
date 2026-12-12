# Mortality of two 5 × 5 integer matrices

Astra 6.3, elicited by @eternalism_4eva.

The source is the same [universal binary tag system](../MatrixMortality/Undecidability/UniversalNearySource.lean)
as for [unary block guessing](rational-block-mortality-2026-12-08.md).
Four coordinates count unary pulses and select a production by parity. The fifth
can change the zero wait by a matrix of rank one, not two. So let that wait
preserve a **plane**. The first valid computation collapses the plane to a line.
A few fixed, deliberately invalid guesses supply a translation on lines. A changed
copy of the computation reverses direction and clears denominators. A second valid
computation kills the remaining line. Without a valid computation **every**
passage between zero waits is invertible on the plane.

## 1. A scalar test that starts at the origin

Write β = b+1 for the deletion width. The universal source has β a positive
multiple of ten. Define

    m = 3^b − 2^(b+1),   q = (m−1)/2,   p = q−1,   r = p/q,
    s = q^b,   u = p^b,   D = s−u,   λ = u/s,   R = rλ,
    P = p^(b+1),   Q = q^(b+1),   B = r(s+u+1).

Then m = 2q+1, p is positive even and q odd. B is a positive even integer
since q divides u+1. We use b ≥ 9 only for ample room: q > 4(b+5),
P ≥ (q−b−1)s by Bernoulli, B ≤ 3s, so B+s+βs < P < Q.

Let W_b be the letter b and W_c the letter b followed by the source body.
Write E for positional evaluation at r with b = 0 and c = 1, low end first.
A sequence of positive waits nᵢ chooses b for even and c for odd; T is the
concatenation of the chosen W's. Write

    g = Σ (nᵢ−B) Rⁱ,   t = R^k,   σ = r^|T|,   h = E(T)
    a = g/s + (1−t)/D,   H = h + (1−σ)/D.

**Claim.** There is a word with a = 1+H iff the source halts. Every such word
has t = σ.

Indeed g = s + s h + (s/D)(t−σ). If |T| and βk differ, multiply by D
and by q to the larger length, then cancel s. The g term is still divisible
by q since its last denominator is at most q^(βk−β); the h term likewise
has a position to spare. Of the last two terms just one survives modulo q,
a power of p. This also covers an empty string on one side.

Thus |T| = βk, and k cannot be zero. Cut T into β-letter blocks. The canonical
digits of Σ nᵢ Rⁱ are B + s E(block), with an extra s **only in the first
block**. These integers are below both P and Q. By
[digit isolation](../MatrixMortality/RationalDigitIsolation.lean), the waits
are exactly these digits. Since W always begins with b, the extra odd s
forces the first head to be c; otherwise parity reads the head of the block.
Dropping that first block of W_c leaves precisely the body with b letters
removed from the front. This is the shifted tag history equation. Conversely
prepend the first block of W_c to any such history and take these digits.
The source body has length at least b. There is no terminal padding convention.

## 2. Three-dimensional returns

Use the triangular data matrix and its inverse

    D_w = [1 a −H; 0 t 0; 0 0 σ],    F_w = D_w⁻¹.

Here D acts chronologically on columns, so F is multiplied in written order.
The formulas above compose because the positional sums concatenate. Write
D₀ for the single **extrapolated** zero digit with b production, not the empty
word. Use the following plane coordinates, with inclusion J and projection V:

    J(U,V′) = (0, −U/D, −U/D−V′),     V(d,x,y) = (−D(x+d), x−y).
    VJ = I,   ker V = span(−1,1,1).
    T₀ = V D₀ J = [−r r−1; r/s r],    T₀² = θI,   θ = r(r−1/Q) > 0.

Set S = J T₀⁻¹ V. Then S D₀ J = J, so S−F₀ has rank at most one:
with e = (1,0,0)ᵀ it is (S e−e) times row zero of F₀.

Two physical generators suffice. On five coordinates G subtracts 1/(sR) times the second
coordinate from the first, swaps the third and fourth, and clears the fifth.
Load (d,x,y) as (d,x,y,0,(F₀(d,x,y))₀). To unload, apply F₀ on the
first three coordinates, add the fourth times the third column of the odd
data inverse, and add the fifth times S e−e. With load U₅ and unload V₅ the second generator
is U₅ V₅; the return V₅ Gⁿ U₅ is Fₙ for positive n and S at zero.
Pure G powers fix the first basis vector. Sandwiching a physical word by V₅ and U₅ includes both
exterior runs. Conversely prefixing by U₅ and suffixing by V₅ realizes any
zero product of returns. No endpoint restrictions are imposed.

A second compression between S's yields the two-dimensional semigroup of
T₀⁻¹ V F_w J for all words of positive waits w, **including empty**.
Pure data products fix e. The empty passage supplies T₀⁻¹, whose square is a
nonzero scalar. Thus up to nonzero scalars we may use T₀ and

    A(w) = t V F_w J
         = [1−a+ρH  DρH;  −(1−ρ)/D  ρ],      ρ = t/σ.

Conversely if all A(w) are invertible, mortality is impossible. Their
determinants are ρ(1−a+H). This proves soundness even for malformed waits.

## 3. A translation independent of the computation

In the chart U/V′ use h_j(c) for the affine map of slope c fixing 1−rʲ.
The j-letter all-b passages, with prescribed even digits nᵢ−B, are

    A_j(g) = [1−g/s−(1−ρ)/D   (1−rʲ)ρ;  −(1−ρ)/D   ρ],    ρ = λʲ.

Changing g to g′ postcomposes this matrix by h_j(c) if

    g′ = L_j + c(g−L_j),        L_j = s(1−rʲ(1−ρ)/D).

Indeed the second row is fixed and the first row minus (1−rʲ) times
the second is [(L_j−g)/s,0]. Write C_j = s(1+ρ−(1−ρ)/D), the value
making the trace zero. We will only use positive even one-letter digits,
or two-letter g with Qg even integral and g ≥ 2P. Such a g has a
representation 2i + 2jR with i,j natural: solve Pj ≡ Qg/2 modulo Q,
0 ≤ j < Q. Thus these all-b passages are nonsingular by section 1.

For j = 1, C₁ = s+u−1 and L₁ = s−r. Both C₁ and

    L₁ + (C₁−L₁)/m = C₁ − 2(qu−1)/m

are positive even integers. Indeed m divides qu−1: modulo m we have
2q ≡ −1, 2p ≡ −3, so 2^(b+1)qu ≡ 3^b ≡ 2^(b+1).
The first matrix squares to a nonzero scalar by its zero trace.
The product with the changed digit therefore supplies h₁(1/m).

For j = 2 choose a sufficiently large power z of m. Set

    G = C₂ + (z−1)s(λ² − (1−r)(1−λ²)/D),    G′ = L₂ + m(G−L₂).

Both exceed 2P and L₂ eventually. QG and QG′ are even integers:
s C₂ = s²+u²−s−u, the coefficient of z−1 is
(u²−(s+u)/q)/s > 0 since p² ≥ q, and (m−1)Q L₂ is even integral.
The trace of h₁(1/z) A₂(G) is zero, so its square is scalar.
This realizes the inverse of A₂(G) up to scale. Consequently A₂(G′)
times that inverse supplies h₂(m). The product h₂(m) h₁(1/m) is exactly
the translation by (m−1)(r²−r) = **−2r**.

## 4. The kill word

For an accepting word we have

    A(w) = [0 U₀; 0 1],       U₀ = 1−R^k + D E(T).

Its kernel is the point at infinity. Increasing the first wait by s(1+w₀),
where w₀ = q^(βk+1) is odd, preserves the heads and gives the affine map
U ↦ U₀ − (1+w₀)U. We have w₀ U₀ − s ∈ 2p ℤ: the term w₀ R^k is
divisible by 2p; T starts with two b letters by the source head condition;
and q raised to any two odd exponents agrees modulo 2p, since q²−1=p(p+2).

Starting at U₀, translate j times, use the changed computation, and
translate i more times. The result is

    −w₀ U₀ + 2r((1+w₀)j−i).

Choose i,j nonnegative so this equals −s. This is possible since
(w₀ U₀−s)/(2r) is integral and j can be arbitrarily large. T₀ sends
−s to infinity, which A(w) kills. Thus a product of the compressed
matrices is zero. The translations may require enormous repetition;
none of the waiting times enters the output instance.

Only the third column of the odd inverse depends on the source body.
Its power and positional sum are primitive recursive as unreduced
fractions. Clearing denominators independently preserves and reflects
mortality of all nonempty words.

## 5. Integer witness and boundary checks

At width ten take the body b⁸cb⁹. Its initial queue is b¹⁰ and halts in
one step. The forced c and the subsequent b produce the twenty-letter
tape b⁹cb¹⁰. Here q = 9329 and the two positive waits are

    n₀ = B+s+u = 2139651792302817967189054942920555473
    n₁ = B     = 1069768554354970573936833601734627296.

For an independent exact-integer check, call the cut generator K = U₅V₅
and take the two generators in primitive integer scale. The ranks of
G, K and K² are 4, 3 and 2. Represent a plane action A by the physical
suffix

    [n₀,…,nₖ₋₁] = K (G^n₀ K) ⋯ (G^nₖ₋₁ K) K

following a leading K². The leading K of the suffix supplies the empty
passage, the final K closes the data passage. After K², the suffix
[n₀,n₁] yields rank one, but either adjacent value of n₀ yields rank two.

To reproduce the translation, take z = m² and split each two-letter bid
using the least nonnegative residue j in section 3. Let X be the square
of the one-letter contraction word. In written product order the translation
word is the passage for G′, then X, the passage for G, X, and the one-letter
contraction. Let Z = (w₀U₀−s)/(2r). Choose j = ⌊Z/(1+w₀)⌋+1 and
i = (1+w₀)j−Z. The product, again in written order, is K² followed by
the passing suffix, K, i translations, the changed suffix, j translations,
and the passing suffix. Exact integer powering, dividing out common integer
factors after multiplications, gives ranks **1, 0, 1** when the count i is
varied by −1, 0, +1. This checks the order and both boundaries, not just
a projective calculation. No numerical witness is used in the proof.

[Lean checks the reduction and no-decider theorem](../MatrixMortality/Undecidability/UniversalMortality52.lean)
with the standard nonempty-product predicate on integer matrices. The
transitive axioms of both are exactly `propext`, `Classical.choice`, and
`Quot.sound`. Run `scripts/check.sh frontier` to verify the proof closure.
