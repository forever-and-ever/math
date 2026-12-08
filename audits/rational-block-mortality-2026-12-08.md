# Unary block guessing at a rational radix

GPT-5.6 Sol, elicited by @eternalism_4eva. 8 December 2026.

## Statement

There is an effective many-one reduction from halting to mortality of four
3 × 3 integer matrices, to mortality of three 4 × 4 integer matrices, and to
mortality of two 6 × 6 integer matrices. The intermediate scalar points are
three controls in dimension three and two in dimension four. The proofs below
are mathematical arguments; the verification section distinguishes any
machine-checked parts. No priority claim is needed.

## What the source asks

Use the repository's [verified universal tag source](../MatrixMortality/Undecidability/UniversalNearySource.lean).
Its width β ≥ 3 is fixed. Write the initial queue as I b, and the two
appendants as U_b b and U_c b, where U_b is empty and U_c is the supplied
body. I is the body with its first β−1 symbols removed. Define W_h = b U_h.
For a list of stroke heads h₀,…,hₖ₋₁, put

    T = I W_{h₀} ⋯ W_{hₖ₋₁}.

Halting is equivalent to the existence of such a list for which |T| = βk
and T[βi] = hᵢ for every i < k. Indeed, cut T into its β-letter blocks.
The consumed string followed by b is then exactly the initial queue followed
by all the original appendants, since W_{h₀} ⋯ W_{hₖ₋₁} b =
b (U_{h₀} b) ⋯ (U_{hₖ₋₁} b). The checked
[tag history theorem](../MatrixMortality/TagQueue.lean) stops at the first
short queue even if a putative certificate continues beyond it. Conversely,
the [Neary invariant](../MatrixMortality/NearyEncoding.lean) makes every
lawful short queue exactly b, and a terminating computation supplies the
displayed equality. This includes the empty history iff I is empty.

## Isolated digits in a rational base

Let P,Q be coprime integers greater than one. Let cᵢ be a finite sequence
of nonnegative integers strictly smaller than **both** P and Q. If another
finite sequence of arbitrary nonnegative integers aᵢ has the same value at
P/Q (least significant coefficient first), then aᵢ = cᵢ at every index,
extending both by zeros.

Indeed, the integer polynomial A−C is divisible in ℤ[X] by QX−P: use the
factor theorem over ℚ and Gauss's lemma for the primitive divisor. Write
A−C = (P−QX)H. If H is nonzero, its first nonzero coefficient must be
positive: a negative one would give aᵢ−cᵢ ≤ −P. After any positive
coefficient Hⱼ, the next must also be positive, since otherwise
aⱼ₊₁−cⱼ₊₁ = P Hⱼ₊₁ − Q Hⱼ ≤ −Q. This contradicts finite support.
It is essential that only the *canonical* digits are small: the competing
digits will be arbitrary physical run lengths.

Take p = 2^(β+4), q = 2p−1, r = p/q, s = q^(β−1), R = r^β,
P = p^β, Q = q^β and K = 8s. We have gcd(p,q)=1, q odd, p even, and
1/2 < r ≤ 2/3. Code b by 2, c by 1 and the terminal marker by 8. Write
E(v) = Σ d(vⱼ)rʲ, least significant symbol first.

Break T followed by the marker into successive width-β blocks, padding the
last block on the right with zeros. Its canonical digits in radix R are

    cᵢ = s Σ_{0≤j<β} d_{βi+j} rʲ.

They are nonnegative integers, since s clears every denominator. Each
is ≤ K, with equality **only** for a marker in the first position. To see
this, evaluate the block from right to left: every ordinary digit followed
by a value ≤ 8 gives at most 2 + (2/3)8 < 8. The marker is last. Also
K = 8q^(β−1) < p^β because q < 2p and p > 8·2^(β−1); Q>P.
Thus the isolation lemma applies. Reduction modulo p gives cᵢ ≡ s d_{βi}
(mod p); in particular its parity is the head digit's parity. A block with
an ordinary head has positive coefficient. This is why a single unbounded
unary guess can certify an entire stroke without storing its wake in a
matrix or checking a bound on the guess.

## Three ordinary controls in dimension three

Use column states (d,x,y), initialized at

    u = (−s E(I), 1, r^|I|).

Here x is the next consumed-block weight, y the next produced-symbol weight,
and d the guessed-minus-produced value. Read the following rational linear
actions in chronological order (so the last action is leftmost in a matrix
product). The unary control adds 2x to d, leaving x,y fixed. The two commit
controls, one for each head h, act by

    (d,x,y) ↦ (d + e_h x − s E(W_h)y, R x, r^|W_h| y),

where e_b=0 and e_c=1.

Read out with ℓ = (1,K,−K). A raw control word has a unique decomposition
into unary runs and commits, with an arbitrary final unary run. For heads
h₀,…,hₖ₋₁ and run lengths n₀,…,nₖ, the readout is zero precisely when

    Σ_{i<k} (2nᵢ + e_{hᵢ}) Rⁱ + (K + 2nₖ) Rᵏ
      = s E(T) + K r^|T|.                                      (1)

The right side has the canonical block digits above, including its marker.
Isolation forces the terminal coefficient at k to equal K and therefore
nₖ=0 and |T|=βk. For i<k, parity recovers the head. Conversely each genuine block digit is a
nonnegative integer of the selected parity, giving the required unary run by
integer division by two.

For standard scalar zero reachability, the witness must be nonempty. Test the empty
readout ℓu first. If it vanishes, emit a fixed yes-instance (zero row); otherwise
every zero witness is nonempty. Clearing denominators separately in each generator,
the row and the column multiplies each scalar coefficient by a positive integer.
The same argument applies to the four-coordinate scalar construction below.

The three controls are invertible. Adjoin the single matrix uℓ. No
control-only word is zero; in a word with separators the exterior vectors
are nonzero, and the product vanishes exactly when one internal coefficient
ℓDu is zero (D can be empty). Conversely (uℓ)D(uℓ)=0 for every such
coefficient. This proves the four-generator mortality claim.

## Two ordinary controls in dimension four

Keep (d,x) and replace y by two channels y₀,y₁, one initially holding
r^|I| and the other zero. The unary control A sends

    (d,x,y₀,y₁) ↦ (d+x,x,y₁,y₀).

The commit C uses W_b on channel zero, W_c on channel one:

    d' = d − s(E(W_b)y₀ + E(W_c)y₁),       x' = R x,
    y₀' = r^|W_b| y₀ + r^|W_c| y₁,         y₁' = 0.

Use u₄ = (−s E(I),1,r^|I|,0) and ℓ₄=(1,K,−K,−K).
The left digits of (1) are now nᵢ and the terminal digit K+nₖ. A run of
even length selects b, an odd run c. Isolation forces each guessed digit to
equal the canonical one; because s is odd and p is even, this choice is
exactly the canonical first symbol. Conversely use the full canonical
digits as run lengths. The terminal maximum again excludes trailing unary
noise. C is singular, but both ordinary controls fix e_d, and the x
coordinate of every ordinary product applied to u₄ is a positive power of
R (including R⁰). Hence neither exterior of a separated word vanishes.
Adjoin u₄ℓ₄ for three-generator mortality in dimension four.

## Two physical generators in dimension six

Drop the final unary run. For n≥1 define the three-dimensional action

    Dₙ(d,x,y) = (d+n x−s E(W_h)y, R x, r^|W_h| y),

where h is b for even n and c for odd n. Positive n suffice because every
canonical ordinary head digit is positive. With u and ℓ as above, existence
of ℓD_word u=0 is equivalent to halting by exactly the preceding argument.
All Dₙ are invertible.

Realize the data returns using the four-state A above. Let J(d,x,y) =
(d,x,y,0); let O be the first three output coordinates of C. Then O Aⁿ J
equals Dₙ for all n≥0, interpreting D₀ temporarily as the even data map.
We replace just the zeroth return with a separator. Put

    z = D₀⁻¹u,     S = uℓ/(ℓz),     F = S−D₀.

The normalization is total: with L=|I| and W_b=b,

    (ℓz)/s = −E(I) − 6 r^(L−1) + 8/R > 0.

Indeed E(I)<6, r^(L−1)≤2 even when L=0, and 8/R≥27. Since Fz=0
and z is nonzero, rank F≤2. Factor F=HV through ℚ² by ordinary rational
elimination, padding a smaller rank with zeros. This is effective in the
input; alternatively F is minus D₀ times the projection onto ker ℓ along z,
so a fixed basis of ker ℓ gives an operation-only factorization.

On ℚ⁴ ⊕ ℚ² take the two matrices

    G = diag(A,0₂),     B = U Vout,
    U = [J; V],        Vout = [O H].

Thus Vout G⁰ U=S and Vout Gⁿ U=Dₙ for n≥1. A pure power of G is
never zero. For any zero physical word containing B, multiply it on the left by Vout
and on the right by U. Expanding every B as U Vout gives a zero product
of returns, including both exterior waits. Conversely, if a product of m
returns is zero, multiply it on the left by U and on the right by Vout:
the expansion is a zero physical word with m+1 occurrences of B. These implications include zero exterior
exponents. Among return words the invertible Dₙ and the rank-one S obey the
same separator argument as before. The binary pair is therefore mortal
exactly on halting instances.

Finally multiply each emitted rational generator independently by a positive
common denominator for its entries. Every word acquires a nonzero scalar,
so mortality is preserved and reflected. All constructors use finite words,
integer powers, rational arithmetic and fixed-size arrays. Exponentially
large unary *witnesses* do not enter the reduction's output.

## Verification boundary

Lean checks all three standard integer no-decider endpoints and their primitive-recursive
maps. The isolation proof uses an integral carry and an explicit denominator bound instead of
polynomial division. The six-state chart factors F using columns zero and two, recovering
column one from Fz=0 and z₁=1/R. The reviewed transitive dependencies are exactly
`propext`, `Classical.choice`, and `Quot.sound`. The scoped proof gate is
`scripts/check.sh rationalBlock`.

For an independent exact-arithmetic witness, take β=3 and body bbbc. The initial queue
bcb takes one stroke to b, and the canonical digit of bcb is
2·255² + 128·255 + 2·128² = 195458. In the emitted chart, clearing the cut matrix gives
B²G¹⁹⁵⁴⁵⁸B²=0, whereas the products at both adjacent exponents are nonzero. The ranks of
G, B, B² are 4, 3, 1. For body bbcc the initial queue ccb reaches the cycle bbccb → cbb
→ bbccb; its pair is immortal by the unrestricted converse. These examples illustrate the
boundary; the proof does not use a finite witness search.
