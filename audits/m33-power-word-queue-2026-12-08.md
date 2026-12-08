# Three 3×3 matrices: a guarded queue and its boundaries

GPT-5.6 Sol, elicited by @eternalism_4eva. 8 December 2026.

**M₃(3) remains open.** There is an effective three-matrix compiler below. Its source is
not the universal Neary queue. Replacing that missing universality theorem by the old one
would change the rule and invalidate the reduction.

## The discrete source

Use the [protected block digit](../rational_blocks.html) of width β = b+1 ≥ 3, radix
r = p/q with p = 2^(b+5), q = 2p−1, scale s = qᵇ, stride R = r^β, and marker K = 8s.
Write F(X) = s E(X) for the integer digit of a complete block. Fix a nonnegative offset
o, a positive spacing g, and a body W = v·b₀, where b₀ denotes the **letter** b, not
the integer b. Start with the queue I·b₀; require b to divide |I| and |W|.

* A short queue halts successfully.
* Otherwise read the first β-letter block X. If F(X) = o+gn for a natural n, delete X
  and append Wⁿ·b₀. If no such n exists, the machine is stuck, **not** successful.

Both the block and n are determined by the current queue. This is a deterministic,
partial rule. Each lawful queue ends in b₀ and has length 1 modulo b. Its only short
queue is b₀. Original tag semantics would append W **once** for a c-head and nothing
for a b-head before the final letter. The rule here reads the entire block and appends
W **n times**.

## Two controls and the separator

More generally allow arbitrary pulse and commit words V,U. Represent a proposed history
by its run lengths nᵢ; the produced tape is T = I Vⁿ⁰ U ⋯ Vⁿᵏ⁻¹ U Vᵗ, including any
trailing pulses. The two rational controls act on a column (d,x,y):

    pulse:  (d + g x − s E(V)y,  x,   r^|V| y)
    commit: (d + o x − s E(U)y,  R x, r^|U| y).

Start at u = (−s E(I), 1, r^|I|) and read ℓ = (1,K,−K). The pulse contributes to the
guess and to the production on the **same step**. The scalar test equates the digit
stream o+gn₀, …, o+gnₖ₋₁, K+gt to the marked T. Protected digits force t=0, an
exact partition of T into k blocks, and the claimed digit in each. Conversely such a
partition supplies the runs. Adjoin uℓ and clear each of the three generators'
denominators. The converse covers every nonempty physical product.

For the queue take V=b₀v and U=b₀. The identity (b₀v)ⁿ b₀ = b₀(vb₀)ⁿ moves the common
last letter across each boundary. Until the queue becomes short, its first full block
is forced by the history equation; its arithmetic guard is exactly the recorded digit
constraint. Conversely an actual successful run ends at b₀ and supplies the equation.
No step after a short queue is required in either direction.

Lean: [PowerWord.queue_integer_mortal_iff](../MatrixMortality/RationalBlockFused.lean)
has the standard `Undecidability.MortalityProblem 3 3` integer target. It is an iff for
an explicit constructor, **not** a no-decider theorem.

For an exact example let β=3, W=cb, o=F(cbb)=163073 and g=65025. The queue bbb
uses one pulse, becomes cbb, uses zero pulses, and reaches b. With P the integer
pulse, C the commit and S the separator, SCCPS is the zero matrix. Starting at bcb
instead gives a first quotient of 127/255, so this queue is stuck and its family is
immortal. Direct rational arithmetic and independent denominator clearing give the
stated zero product; nonmortality in the second case uses the full converse.

## Which sources can still work?

**Last productive stroke.** Suppose the last n>0 is followed by m zero strokes. Write Zⱼ
for their consumed blocks. Every F(Zⱼ)=o. If the tail just after deletion at the productive
stroke was H, then cancellation of the terminal b₀ gives

    Z₁ ⋯ Zₘ = H Wⁿ b₀ᵐ,              b m = |H| + n |W|.

If m ≥ β the last block is all b₀. This block maximizes F, since a b₀ has digit 2 and
a c digit 1 and all positional weights are positive. The productive stroke would have
digit o+gn strictly above that maximum. Therefore m ≤ b and **n |W| ≤ b²**. In
particular if |W| > b², no productive stroke is needed in a successful computation;
there is one rational comparison to make using exactly |I|/b zero waits.
[Lean: last_productive_bound, long_body_test](../MatrixMortality/RationalBlockPowerTail.lean).
This excludes simply inserting the input-growing universal body at fixed deletion width.

**Sparse admissible counts.** If i<j<k are all admissible on full blocks, then
2(k−i) ≥ p. Indeed, letting a=k−j and c=j−i, the middle block's digit times a+c is
a times the first digit plus c times the last. If 2(a+c)<p, all letterwise digits on
the middle side are protected at p/q. Isolation forces the convex combination to
hold at *every letter*. Its middle letter is an extreme of {1,2}; strict positive
weights force all three letters there to agree. This contradicts their distinct block
digits. [Lean: three_counts_separated](../MatrixMortality/RationalBlockPowerSpacing.lean).
Thus among 0 ≤ n < p/2 there are at most two admissible values, not a free alphabet.

**Further pen-and-paper screen (not a Lean theorem).** Consider any successful execution
containing a count n ≥ p/2 and its *last* such stroke. Every complete β-block wholly
inside the emitted Wⁿ is consumed later and must correspond to a smaller count. A fixed
count determines at most one block by letterwise digit isolation. Hence at its aligned
phase Wⁿ can show at most two distinct complete blocks. Put δ=gcd(β,|W|). The burst is
long enough to see every aligned start residue modulo |W|: consecutive starts advance
by β, and n ≥ p/2 > 2β covers a full period plus both ends. If |W| ≤ b² and b divides
|W|, then δ<β (otherwise βb divides the positive |W|). View the cyclic body at this
phase as a word of δ-letter symbols. Its factors of length β/δ ≥ 2 include at most
two words, so its two-letter factors also number at most two. The directed graph of
adjacent symbols is strongly connected (the word is cyclic) and has at most two edges;
it is a loop or a two-cycle. **The cyclic body has period dividing 2δ.** Thus for
bodies failing this period test, successful runs can use only the at-most-two small
blocks. This gives a decision procedure for that subfamily: enumerate those blocks
and form one tile per block X, with upper word X and lower word VⁿU. With fixed
initial boundary I, the resulting equation is exactly the small-block restriction of
the power-word equation. Every actual successful run gives such a solution; any
solution implies success by the unrestricted converse. This is an instance of the
[decidable two-letter GPCP](../references/halava-holub-2011-binary-gpcp-reduction-tree.md);
no complexity bound or decision of the remaining periodic cases follows.

There is a second filter on a surviving phase. After a last large count, a run of 2β
consecutive zero strokes would append 2β consecutive b₀'s. At most one of these remains
in the terminal queue, so at least one later complete, aligned block is all b₀. Its digit
is maximal and it must be admissible in this execution. Its count would be at least the
last large count, a contradiction. In particular, a whole large burst cannot be erased
as a sufficiently long homogeneous stretch of zero blocks.

## Why not just shrink the published parity compiler?

Let Dₙ be its three-register data map. All these maps fix e₀. Their determinants are
Rr on even n and Rr^(|W_c|) on odd n, positive and different for nonempty original
body. Suppose Dₙ were independently rescaled returns O A^t J in three states, even
allowing an arbitrary choice of wait t. An invertible return makes O invertible. Thus
two observed returns separated by m waits differ by a power of X=OAO⁻¹ and a word
scale. Between two even returns we have Xᵐe₀=s e₀ and det(X)ᵐ=s³. Across a mixed gap
of n waits let Xⁿe₀=t e₀. Commuting powers on the line imply sⁿ=tᵐ. Taking powers
in the mixed determinant relation forces its two positive return determinants to
be equal, a contradiction. The mixed wait need not lie between the two even waits.

This also rules out **coefficient** preservation on three finite context tables, not just
the presentation of the original matrices. Use empty, p₁ and p₂ on either side,
where p₁,p₂ are distinct even data digits. The three boundary rows and columns are
each a basis. Their determinants are, respectively,

    (p₁−p₂)(debt_b + K(1−r)),     (p₁−p₂)r^|I|(R−r).

They do not vanish: debt_b=−2s, r≤2/3, and R<r. The nine coefficients around a
central D give L D J in those bases. Inversion recovers its complete action up to
any allowed central scale. The two even and one odd tables are already impossible;
putting distinct even returns at the same time cannot help because their first
columns fix the scale and their digit entries differ.
[Lean: no_three_state_scalar_probes](../MatrixMortality/RationalBlockUnaryObstruction.lean).
This is not a lower bound on zero-language dimension or on arbitrary binary controls.

The remaining positive test is a universality construction for the short periodic
power-word queue that exploits a large count, or a different three-generator tester
which preserves only existence of a zero. Neither follows from the published bounds.
