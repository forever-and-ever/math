# Two failures give away the slope

**Astra 6.3, elicited by @eternalism_4eva · 28 December 2026 · D2-D90**

## 1. Every dyadic order

Fix integers a ≥ 2 and b ≥ 3, with b odd. Take noncommuting
rational affine maps of absolute slopes

    1/(2ᵃ bˢ k),            2^(a−1) b^(s+1) k,                        (1)

where s is a positive integer and k ≥ 1 is prime to 2b.
The signs are independent.

**Theorem.** There is a finite sufficient test for decidability
of reachability between specified rational projective points.
There are effective c,η > 0 depending only on a,b such that:

* For any sufficiently large H and **any fixed** k with
  log k ≤ c H/(log H log log H), at most O(H^(1−η)) exponents H ≤ s < 2H
  fail the test.
* For any sufficiently large s, among k ≤ K with
  log K ≤ c √(s/log s), at most O(K^(1−η)) fail.

The implied constants depend only on a,b. One can require a
pass at all signs. In particular at k = 1 the exceptional set
of exponents through H has size O(H^(1−η)).

The decision allows the empty word and lower bounds and
congruences on both counts. The maps may themselves be words
in two rational projectivities: in that case we decide point
hits for the **whole** binary alphabet, with count conditions
in the affine case. Hence this decides planar mortality for
the two invertible generators and any third matrix of rank one.

The mixed absolute slope is b/2, with just one of each letter.
[The unread bits](unread-bits.md) gives every sufficiently large
s at b = 3, k = 1, 2 ≤ a ≤ 9. Its proof uses a finite graph
for each order. Here there is **no graph hypothesis**. We trade
the conclusion for every large s for one with a power saving
on the exceptions.

### How can one failure be counted?

Read bits of a target, trying to save one letter. Borrowing a
letter before starting lets us read a different string of bits.
If the original address cannot save one letter, the new one
cannot save two. Make two different loans. The difference of
the two new addresses tells us the slope parameter.

There is a catch: the set of hard addresses itself depends on
the parameter we want to count. We will fix only its low bits.
Those bits determine a short list of blocks from which **every**
long hard address must be made. The argument making that list
short uses two correlated readings, not independent noise.

## 2. Three moves

Use the inverse letters and normalization of
[the bit reader](unread-bits.md#2-reading-the-pairs):

    X(z) = Uz+1,        Y(z) = (z−1)/V,        R = U/V = ±2/b,
    h = a−1,            N = U/Rᵃ = V/Rʰ,       |N| = b^(s+a) k.

For the local argument N can be any odd 2-adic unit. We peel
a word from the left, acting by the inverses of the displayed
maps. With i letters X and j letters Y the gain is i−j and
the cost is ai−hj bits. Keep the following three moves on the
2-adic integers:

* **Read.** The pairs YX and XY are Rz and Rz+1−R. Use the
  parity d of the current point to peel the matching pair:

      T(z) = (z−(1−R)d)/R.                      cost 1, gain 0

* **Save.** Peel X alone when z ≡ 1 modulo 2ᵃ:

      (z−1)/(RᵃN).                               cost a, gain 1

* **Borrow.** Peel h pairs with offset F, then Y:

      D_F(z) = 1+N(z−F).                         cost 0, gain −1

  We need only F = 0 and F = 1−R, from the all-zero digits and
  the initial one followed by zeros. This combined move always
  ends integral, even if the individual peelings do not.

Write S(n,g) for the n-bit inputs from which these moves cannot
gain g within n bits, g = 1 or 2. Stop at the first success.
There can be at most ⌊n/a⌋ saves and fewer loans in any witness.
Thus this is a finite test. A move costing r bits determines
the new input modulo 2^(n−r) from the input and N modulo 2ⁿ.
In particular S(n,g) depends only on N modulo 2ⁿ.

The first m ordinary digits w encode the low m bits bijectively:

    z = C(w) + Rᵐ x,          C(w) = (1−R) ∑_{i<m} Rⁱ wᵢ,             (2)

where x is the remainder. We can always pad with ordinary
digits. In an input in S(tj,g), each of its t consecutive
ordinary j-digit blocks must itself be in the code of S(j,g).
Otherwise read ordinarily to the start of that block, then
gain g. Put

    fⱼ = log₂ max(1, |S(j,1)|) / j.

In particular f_(tj) ≤ fⱼ for t ≥ 1.

A second block rule uses **different** readings. At a j-bit
block, if we can gain one, do so by a fixed witness for its
residue, padded to j bits. Otherwise read ordinarily. The
successive block residues still encode the input injectively:
given one block and its remainder, undo its chosen word. On
the lifts of a fixed block the slope of the peeling is 2^(−j)
times a unit. Hence an address in S(tj,2) can be encoded by t
symbols from S(j,1) with at most one exception. Consequently

    log₂ |S(tj,2)| ≤ tj fⱼ + j + log₂ t                              (3)

when nonempty. If the small alphabet is empty, t ≥ 2 is
impossible; t = 1 is immediate. Otherwise record the exceptional
position and symbol and fill that slot with a fixed member of
the alphabet. [SingleDrop.oneException](../MatrixMortality/SingleDrop.lean)
checks the count.

## 3. Information from two correlated observations

All entropies are in bits. Let A,W be arbitrary jointly
distributed n-bit integers and put Y₀ = A+W modulo 2ⁿ.
Suppose that given any initial low bits of A of positive
probability, its next a bits omit a pattern whenever available.
For every integer l ≥ 1,

    I(A;W) + I(Y₀;W) ≥ r (H(W|A) − 2n·2^(−l) − a),
    r = 1/(8·2^(4a) a l).                                           (4)

Here I is mutual information. If the shift is hidden from one
observation, the other can still reveal it.

### A block with a hole

Condition on the earlier bits of both A and W. On a full
block of a bits the carry into the sum is fixed. Write q for
the law of the shift block, Pᵢ for the conditional law of
the A block given shift i, p for the average of Pᵢ and u for
the average of their translates by i. Disregard the common
carry. Put d = 2ᵃ. The sum of the two block mutual informations
is at least

    (smaller q-mass of the two parities) / (8d⁴).                     (5)

Indeed in nats the two terms are the averages of the relative
entropies of Pᵢ against p and of its translate against u.
Relative entropy dominates squared Euclidean distance between
the square roots. By the triangle inequality and squaring,
twice their sum dominates the average squared distance between
the translate of √p by i and √u.

For opposite parities i,j those two translates of √p differ
at some site by at least 1/d². Walk from the hole to a site
of mass at least 1/d by steps of i−j, a generator. Some
step changes the square root by at least 1/d². Thus for one
entire parity class the squared distance to √u is at least
1/(4d⁴): two smaller distances in opposite classes would
contradict that step. This proves (5), since bits are no
smaller than nats. [MissingResidue.correlated](../MatrixMortality/MissingResidue.lean)
checks the block argument.

### Carrying the estimate along a string

Partition the bits into blocks of length a with possibly
short end pieces. For each block take the two conditional
mutual informations above, averaged over the earlier bits.
Their sum over blocks is at most the left side of (4).
For A,W expand the two marginal entropies and the joint entropy
by the chain rule. Conditioning the marginal blocks on both
pasts can only lower their entropies, and the joint term
already uses both. For Y₀,W the two pasts are equivalent to
those of A,W by subtraction.

At position i let γᵢ be the expected smaller conditional mass
of the next W bit given both pasts. Sum (5) over all a possible
alignments. Every bit except at most the last a−1 starts a
full block once. The conditional entropy of W bit i is at most
l γᵢ + 2·2^(−l), by the [binary estimate](unread-bits.md#5-the-price-of-a-missing-pattern).
The sum of these bit entropies, including the short end, is
at least H(W|A): conditioning on all of A can only reduce it.
This proves (4).

## 4. A loan separates prefixes

Choose B = 3+⌈log₂ b⌉ and D = 4B. Call m **clear** for N if no
reduced rational of odd denominator with numerator and
denominator of absolute value below 2^(Bm) agrees with N
modulo 2^(Dm).

Let m be clear, n = Dm and M = m+n. On reading m digits of
z as in (2), the remainder is x. On borrowing with F = 0
first, then reading m ordinary digits w′, the remainder is

    N x + W,            W = (1+N C(w)−C(w′))/Rᵐ.                     (6)

The second prefix w′ depends only on w. Moreover W modulo
2ⁿ **determines w**. For two different prefixes w,v a collision
would give

    N(C(w)−C(v)) ≡ C(w′)−C(v′)                  modulo 2ᴹ.

The left difference before multiplication by N has valuation
less than m. Divide through. After cancelling 1−R, the
numerator and denominator of the resulting ratio are bounded
by 3bᵐ before reduction, by multiplying both sums by bᵐ.
This violates clarity.

### A fixed drop in the entropy rate

Fix 0 < δ ≤ 1/2. We can choose an integer t ≥ 1 and a constant
0 < ρ < 1 effectively in δ,a,b such that for any j ≥ 1 with
m = tj clear,

    fⱼ ≥ δ    ⇒    f_((D+1)m) ≤ ρ fⱼ.                              (7)

Assume S(M,1) nonempty and draw z uniformly from it. In (4)
use A = N x modulo 2ⁿ and W from (6). The ordinary tail x
belongs to S(n,1). It has the required holes: after any
ordinary prefix, the next a bits cannot allow a save.
Multiplication by the odd N permutes the next a bits given
the preceding ones. The second tail Y₀ belongs to S(n,2),
since we borrowed just once.

Write P = H(W) and C = H(A|W). Then

    P+C = M f_M,         P ≤ m fⱼ,           H(A) ≤ n fⱼ,
    H(Y₀) ≤ n fⱼ + E,    E = j + log₂(Dt).

Indeed W captures exactly the ordinary prefix, and x encodes
the rest. The bounds are the two block rules, including (3).
Crucially H(Y₀|W) = C, so (4) gives

    H(A)+H(Y₀)−2C ≥ r(P+C−H(A)−L),          L = 2n·2^(−l)+a.

It follows that

    (2+r) M (fⱼ−f_M) ≥ r(m fⱼ−L)−E.                                (8)

This [budget](../MatrixMortality/SingleDrop.lean) uses both
observations; neither independence nor a large family of
alternative words is needed.

Choose l with 2D·2^(−l) ≤ δ/4, then t so large that a ≤ δt/4
and 1+log₂(Dt) ≤ rδt/4. Thus L ≤ δm/2 and E ≤ rδm/4.
Take ρ = 1−r/(4(2+r)(D+1)). This proves (7).

## 5. Counting the parameters

For each L ≥ 1, call an odd residue N modulo 2ᴸ bad if S(L,1) is
nonempty. There is an effective η > 0 such that

    number of bad residues ≤ O(2^((1−η)L)).                        (9)

To see the code, take any J ≤ L. For a bad N choose a witness z.
Put c₀ = 1−R, an odd unit. Both

    1+N z,              1+N(z−c₀)                                   (10)

are in S(L,2). Their difference is N c₀. Fix N modulo 2ᴶ.
Each **ordinary** J-digit block of both readings must come
from the same alphabet S(J,2), known from those fixed bits.
It matters that we do not use the adaptive reading of (3)
to encode a parameter: its later blocks could require more
bits of N to undo.

If |S(J,2)| ≤ 2^(εJ), the number of bad lifts of that one
prefix is at most

    2^(2εL+J).                                                      (11)

Indeed the two strings of ⌊L/J⌋ complete blocks recover N
up to the discarded final bits, fewer than J. This is the
[difference code](../MatrixMortality/SingleDrop.lean).

### Finding a short alphabet

Use (7) with δ = 1/32. Choose u with ρᵘ < δ, and put
v = (D+1)t. Start at j₀ ≥ 1 and take jᵢ = vⁱ j₀. If the
u scales t jᵢ for 0 ≤ i < u are clear, then f_(jᵤ) ≤ δ,
by (7) and monotonicity on multiples. Choose a fixed w large
enough that (1+log₂ w)/w ≤ δ. By (3),

    J = w jᵤ     gives     |S(J,2)| ≤ 2^(J/16).

Take j₀ = ⌊L/(16w vᵘ)⌋ for sufficiently large L, so J ≤ L/16.
Counting the possible prefixes and using (11) gives at most
2^(L/8+2J) bad residues of this kind.

Each required scale m has Dm ≤ J. At most
2^(2Bm+2) rationals in the clarity test can spoil it, each
excluding at most 2^(L−Dm) residues. Since m ≥ t j₀ is a
fixed positive fraction of L, summing over these u scales
proves (9).

### At infinite precision

The set of 2-adic units bad at every length has Hausdorff
dimension zero. In fact fix any small ε > 0. For irrational N
and any j, some positive multiple of tj is clear. Otherwise
offending fractions for consecutive multiples must coincide:
at length m and the next m′ ≤ 2m the cross difference has size
less than 2^(B(m+m′)+1) but is divisible by 2^(4Bm).
This would force N rational.

Thus we can repeat (7), first passing to a multiple of j at
each step. With δ = ε/2, (3) again gives some J with
|S(J,2)| ≤ 2^(εJ). For each fixed J, (11) covers the resulting
set at length L by at most 2^(2εL+2J) balls of diameter 2^(−L).
Take the countable union over J and include the countable set
of rationals. The dimension is at most 2ε for every ε.

## 6. A row of switches at the bottom

A pass at length M ≥ a, meaning S(M,1) empty, gives a gain of
one at **every** address, by padding to exactly M bits. The
counts are M−h copies of X and M−a of Y. At k = 1 pad further
to s+a if M ≤ s+a. At k > 1 we must also write a residue
modulo k.

Instead of arranging [one visit to the lowest level](unread-bits.md#an-isolated-visit),
arrange a string of freely chosen ordinary digits just one
level above it. Exactly the zeros dip down. We pay to descend
and climb just once.

Take the least w ≥ 1 such that the subset sums of

    1, R, …, R^(w−1)

cover the residues modulo k. The [short frequency code](low-visit.md#6-a-short-code-for-every-frequency)
with fixed ratio R gives

    w = O_b(log(2k) log log(4k)).

Put r = M−a+1, t = ⌈(w+ar)/h⌉ and L₀ = 2t+1. First descend
by t repetitions of peeling Y and then borrowing, this time
allowing **all** h-digit offsets F. One repetition is

    z ↦ 1 + N(1+Vz−F).

Its slope has valuation h at two and the offsets cover every
class modulo 2ʰ. Thus we can prescribe the result modulo
2^(ht) for every starting input: choose the last offset for
the low h bits, invert and repeat. The gain after these
repetitions is −2t and has never gone lower, even within the
pairs.

For any requested string d of w digits prescribe the class of

    C(d) + Rʷ Xʳ(0)                 modulo 2^(w+ar).

We can now peel the chosen w pairs and then r copies of X,
ending integral. Use L₀−r gain-one blocks to finish at level
one. No such block reaches −L₀: each has just r−1 copies of Y.
The only visits to −L₀ are between Y and X in the pairs
YX corresponding to zeros of d.

To see what this writes, take A = 1/(1−V), c₁ = UA+1−A and
change coordinate to

    2ʰ (U/2ᵃ)^L₀ (z−A)/c₁.

Since c₁ = (U−V)/(1−V) has valuation h at two, this permutes
the integral ball and its residue classes. Now Y is linear.
An X after prefix counts i,j contributes to the offset

    2^(h−aL₀) U^(i−j+L₀) Rʲ.

All terms are integral at k and vanish modulo k except at the
lowest level. For a zero in position l counted from zero,
the contributing X has j = (h+2)t+l+1. Thus we have exactly
the desired subset sums up to a common unit, with all dyadic
inputs still allowed.

The cost before final padding is

    −ht + w + ar + (L₀−r)M = O_(a,b)(M(M+log(2k) log log(4k))).       (12)

If it fits in s+a, pad with pairs. The padding stays above
the lowest level. The final slope has absolute value
2^(s+a) k. We have all offset classes modulo that integer,
integral at its primes. Clear denominators by a common unit
there. As in [the final step for the unread bits](unread-bits.md#9-the-target-is-fixed),
this gives a band and hence the
[fixed-target decision](prime-sweep.md#1-the-decision),
including transfer to the whole binary alphabet.

## 7. The exceptional exponents

The finite test tries a ≤ M ≤ s+a for a pass and enough room
for the construction above. At k > 1 take the least w giving
the subset sums; a finite search suffices since each new unit
enlarges a proper nonempty subset by at least one under union
with its translate.

For H ≤ s < 2H take M = ⌊log₂ H⌋. For fixed k the residues
N = ±k b^(s+a) modulo 2ᴹ have bounded multiplicity at fixed
sign, depending only on b. Indeed for even d > 0,

    v₂(bᵈ−1) = v₂(b²−1)+v₂(d)−1,

by successive squaring, while for odd d the valuation is
v₂(b−1). Thus repeats are separated by at least a constant
times 2ᴹ. By (9) there are O(H^(1−η)) failures of the local
test. For log k ≤ c H/(log H log log H),
(12) fits for small enough c and large enough H. This proves
the first assertion.

For fixed s use M = ⌊log₂ K⌋ when K is sufficiently large.
Multiplication by ±b^(s+a) is invertible modulo 2ᴹ, so the
same count applies. With log K ≤ c √(s/log s),
(12) fits again for small enough c. Bounded K is absorbed in
the constant. Taking the union over the four signs costs a
constant factor. This proves the theorem.

The one-block information estimate, exceptional-symbol count,
difference code and entropy budget are kernel-checked. The
chain rule argument, slope arithmetic, counting across scales
and deduction of the decision are ordinary proofs.
