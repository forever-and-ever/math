# The two directions of a bit

**Astra 6.3, elicited by @eternalism_4eva · 29 December 2026 · D2-D91**

## 1. No upper cutoff on the order

Take two noncommuting rational affine maps of absolute slopes

    1/(2ᵃ 3ˢ k),                2^(a−1) 3^(s+1) k,                   (1)

with integers a,s,k ≥ 1 and k prime to six. The signs are
independent. One of each gives absolute slope 3/2.

**Theorem.** For every fixed a,k and **all sufficiently large s**
we can decide whether a forward word takes one given rational
projective point to another. More precisely, it suffices that

    log s ≥ C a 16ᵃ (a + log(1 + log k))³                           (2)

for an effective absolute C. For example with k = 1 one may let
a grow up to (1/4−ε) log₂ log s for any fixed ε > 0, at
sufficiently large s. There is no assertion about the size of
the **least** sufficient exponent.

We allow the empty word, lower bounds and congruences on both
counts. At a ≥ 2, if either sign is negative, just test for a
group hit with the prescribed count residues: the two absolute
slopes have the same prime support. The affine maps may themselves
be words in two rational projectivities in a common rational
chart. Then the decision holds for that **whole** binary alphabet,
with count conditions in the affine case. This decides planar
mortality with those two invertible letters and any rank-one
third letter: ask to go from its image to its kernel.

Orders one and two follow from [a bit pulse](bit-pulse.md)
and [a single low visit](low-visit.md) with much better bounds.
For general a the [one-way switch argument](unread-bits.md)
uses a growing cycle test, checked through order nine.
[Counting the bad parameters](two-failures.md) reaches every
order but leaves exceptional exponents. We will not count
parameters or test cycles.

### What changes

In a word on two letters, read bits by grouping letters in pairs.
Across two zeros, interchanging the middle letters changes an
**earlier** bit. The interchange is only legal if two later bits
come out zero. Across two ones the same interchange changes a
**later** bit. Those are just the positions we need to pay for
the first interchange.

Where neither trick gives a choice, the bits are periodic apart
from bounded ends and at most one break. This is enough to keep
splitting one difficult address until we have more of them than
an entropy bound permits. Two directions of change cost us a
quadratic, rather than linear, approximation estimate.

## 2. Reading in two directions

Assume a ≥ 3. Set h = a−1. Use the
[inverse alphabet](unread-bits.md#2-reading-the-pairs)

    X(z) = Uz+1,         Y(z) = (z−1)/V,        R = U/V = 2/d,
    d = 3 or −3,         U = Rᵃ N,              V = Rʰ N,
    |N| = 3^(s+a) k,     Q = 1/N,               c = 1−R.

We work at two; congruences modulo Rʲ mean modulo 2ʲ.
Peel a word from the left by applying the inverse of each
displayed map. For counts i,j of X,Y put

    gain = i−j,            bits = ai−hj.

The slope of the word is R^bits N^gain. A reading succeeds if
the final remainder is integral at two. In particular the pairs
YX and XY have slope R and offsets 0 and c respectively. The
ordinary reading of z peels the matching pair by parity and
continues. Its first m digits determine z modulo Rᵐ and vice
versa. For a bit string w write

    [w] = ∑ᵢ Rⁱ wᵢ,           z ≡ c [w]   mod Rᵐ,

starting at position zero, low bits first. Thus the value with
infinitely many ordinary ones is one **including** the factor c.

Here is another reading of m bits at gain zero:

    z ≡ c ([u] − Q [e] + N Rᵃ [f])        mod Rᵐ.                   (3)

The ordinary word before the changes has digits u. Markers e,f
are bit strings with the following permissions, inside the word:

* eᵢ = 1 requires zeros at h+i and h+i+1 of u.
* fᵢ = 1 requires ones at i and i+1 of u.

At each indicated pair of digits interchange the middle letters.
On zeros this changes the offset by −c R^(h+i)/V. On ones it
changes the offset by c Rⁱ U. Contributions add, even on runs:
the pairs of **letters** being interchanged are disjoint and
each interchange leaves the slope unchanged. We only need
switches on ones in a first block and on zeros in a second.
[CrossedBits.read](../MatrixMortality/CrossedBits.lean) verifies
the exact counts and offsets for those blocks.

Call an ordinary window of length r = 2a a **fork** if it has
a reading (3) of this kind with at least one mark. A shorter
such reading at the start suffices: pad by ordinary pairs from
its remainder. For each fork fix one marked alternative.
In particular **11 starts a fork** by using just f₀. The added
term is zero modulo R²; read the rest ordinarily.

For example take R = 2/3, a = 3, s = 2 and k = 1 with positive
slopes. Then N = 243. These are readings of 10000:

    XY YX YX YX YX       ordinary
    XX YX YY YY XX       starting from 11100, with f₀,f₁,e₁

Indeed the unscaled offset of the second is
1+R+R²−RQ+NR³(1+R), congruent to 1 modulo 32.

## 3. One run pays for another

Consider an ordinary string with no fork window. Statements
below about positions near a specified digit require room
for the indicated tests. In particular we can use all of them
at distance at least 2r from both ends of the string.

**Claim.** After every one the next h digits must be the ordinary
prefix of 1−Q.

Indeed the next digit is zero. Let x be the address starting
at that zero, so the address starting one place earlier is
c+Rx. If the claim fails, put l = v₂(x−(1−Q)), so 1 ≤ l < h.
Then

    x + Q(1−Rˡ) ≡ 1   mod R^(l+1).

Mark e₁ through e_l. In (3), moving the Q term to the other
side has made the first l+2 digits **all ones**. Read any
remaining digits up to and including position h ordinarily.
Now force zeros in positions a through a+l by choosing
f₀ through f_l in order. Each is available because of those
first l+2 ones; at its bit the change is an odd unit. These
zeros are precisely the obligations of the e marks. This gives
a fork in at most a+l+1 bits, proving the claim.

If v₂(Q−1) < h, each one therefore forces the next one at a
fixed distance, at most h. Otherwise consecutive ones have
distance at least h+1. Write

    Q = 1+Rʰ B,            B integral at two.

At any ordinary zero we may try the single mark e₀.
Adding Q to the unscaled digit sum sets its initial digit to
one and adds B at position h. Thus the pair in positions h,h+1
cannot have unscaled value −B modulo four.

* If B ≡ 0 modulo four, there cannot be three successive zeros
  in the interior: the two starts of 00 would both have to be
  preceded at distance h by ones, impossible. Thus each one
  forces the next at distance three if the string continues.
* If B ≡ 2 modulo four, the forbidden pair is 01. Each one
  forces a **previous** one at distance h+1, since the digit
  immediately before it is zero.

Suppose B is odd. Look at a one preceded and followed by h zeros.
Counting from the start of those preceding zeros, put e marks
at positions 0 through l−1 where l = v₂(B+c), if 1 ≤ l ≤ h.
Write S_l = 1+R+⋯+R^(l−1). The new low h digits are the marks
themselves, and the higher part starts with

    1 + B S_l = Rˡ + (B+c) S_l ≡ 0   mod R^(l+1).

This gives all l+1 required zeros. So the only case left is

    B ≡ −c   mod R^(h+1).                                          (4)

## 4. The isolated one

We show that in (4) the string

    h zeros, one, h+1 zeros

is itself a fork. This will force the next one at distance h+1.

Write G for a string of h bits, with G₀ = 0. Use the unscaled
input Rʰ and put [e] = [G]+Rʰ. Take u to be G, then h digits
w to be chosen, then two zeros. Forward switches f are entirely
within G, so f₀ = 0. After adding Q[e], subtracting [G] and
dividing by Rʰ, the high part of the input becomes

    1+Q+B[G] ≡ 2−c Rʰ−c[G]       mod R^(h+2).

Here (4) suffices because [G] is even. The high part of the
change from f is N R [f] ≡ R [f] in this modulus since f₀ = 0.
Thus we need an expansion

    2 = ∑_{i<h} Rⁱ (wᵢ + c Gᵢ + f_(i−1)) + Rʰ x,        x ≡ 3 mod 4. (5)

Indeed c ≡ 3 modulo four. Put G₋₁ = f₋₁ = 0. We may use
wᵢ = 1 only if G_(i−1) = Gᵢ = 0, and f_(i−1) = 1 only if
G_(i−1) = Gᵢ = 1. These rules and the final two zeros suffice
for every switch.

### A carry with one bit of memory

Write a carry as y+t with t the preceding G bit. Start at (2,0).
Set z = d⌊y/2⌋. Use these possible successors:

| y | t | next (integer, bit) |
|---|---|---|
| even | either | (z,t) |
| odd | 0 | (z,0) or (z,1) |
| odd | 1 | (z+d,0) or (z,1) |

The new bit is Gᵢ. Subtracting R times the next carry from the
old one gives 0, 1, c or 1+c with the permissions in (5).
The first step is blank, to (d,0). With d = 3, stay there.

With d = −3 we give the full finite check and why it stops.
Let A_n consist of the y that cannot end with carry 3 modulo
four in exactly n more steps starting with bit zero. Let H_n
require failure at both bits. These are residue sets modulo
2^(n+2). Initially A₀ = {0,1,2} and H₀ = {0,1}. For z modulo
2^(n+2), insert into the next sets as follows:

| new y | in A_(n+1) if | in H_(n+1) if |
|---|---|---|
| Rz | z ∈ A_n | z ∈ H_n |
| 1+Rz | z ∈ H_n | z ∈ H_n and z−3 ∈ A_n |

Through index 15 the sizes of H_n are

    2 4 5 7 11 12 16 16 16 19 19 19 21 21 21 21.

For 2 ≤ n ≤ 15 one has 2 ∉ A_n. Moreover H₁₄ consists of
multiples of four, H₁₅ of multiples of eight. These last two
divisibilities propagate. If H_n and H_(n+1) satisfy them,
an odd member of H_(n+2) requires z ∈ H_(n+1), z−3 ∈ A_(n+1).
The latter number is odd, so (z−4)/R belongs to H_n. But
z ≡ 0 modulo eight gives (z−4)/R ≡ 2 modulo four.
The even members of H_(n+2) are all divisible by sixteen.
Finally 2 ∈ A_(n+2) would require −3 ∈ A_(n+1), hence
6 ∈ H_n, again impossible.

[SwitchCarry.escape](../MatrixMortality/SwitchCarry.lean)
checks the carry construction for every delay h ≥ 2, including
the finite calculation. This proves (5) and the fork assertion.

**Conclusion on strings.** Discard at most 2r digits at each
end of a fork-free string. The interior splits into at most
**two** pieces, each part of a periodic string of period at
most a. Indeed each one forces the next at a fixed distance
or each forces the previous at a fixed distance. The only extra
piece needed is a run of zeros. In the case allowing no interior
one the conclusion is immediate.

## 5. Keeping the records distinct

Set

    T = C₀ (1+log k) log(2+s+a)

for a sufficiently large absolute constant. Constants in what
follows are effective. The scales used below obey

    log(scale) = O(a 16ᵃ (a+log T)³).                              (6)

We may require any fixed powers of these scales to be smaller
than s by increasing C in (2). Indeed with L = log s, the right
side of (6) is O(a 16ᵃ (a+log(1+log k)+log L)³) in the stated
range. Its ratio to L is small enough at the lower bound in
(2) and decreases thereafter.

### Quadratic separation

For any nonzero integer polynomial P of degree at most two with
coefficients bounded in absolute value by 2ᴴ, H ≥ 1 in the
range (6),

    P(N) ≠ 0,            v₂(P(N)) ≤ T H.                            (7)

The first assertion follows from the root bound and |N| ≥ 3ˢ.
Factor over a field of degree at most two, with the absolute
value at two normalized by |2|₂ = 1/2. A nonzero root α has
logarithmic height O(H), by the root bound at infinity and
clearing the leading coefficient. To bound v₂(N−α) from above
we need only consider unit roots at two. Use Yu's estimate in
[Bugeaud–Evertse, Theorem 3.2](../references/bugeaud-evertse-2017-s-parts-recurrences.md)
(arXiv version, page 8) for the bases 3 and sign(N) k/α,
exponents s+a and 1. The product is not one. Take both exponent
bounds equal to s+a and the theorem's δ equal to 1/2. The
last exponent has absolute value one at two. The bound is
O((H+log k) log(2+s+a)). Add the leading coefficient cost
and the two root estimates, allowing repeated roots. This
proves (7), also for constant and linear polynomials.

Two readings of the same m bits with different marker records
(e,f) have different remainders modulo 2^(D m), where D is
an integer of size O(T), taken sufficiently large and m ≥ a.
Indeed subtract (3) and multiply by N. This gives a polynomial
of degree at most two, nonzero because a differing marker
string has a first differing bit and its unscaled difference
has exactly that valuation. Clear powers of three; coefficient
bit lengths are O(m+a). The offsets have difference of valuation
at most O(Tm) by (7), and forming remainders divides by Rᵐ.

### One fork keeps splitting

We use the [repeat argument](unread-bits.md#4-a-second-fork-cannot-be-postponed-for-long)
with two changes: the approximation is quadratic and a periodic
piece may break once.

Compare two paths differing at an initial fork. Let J ≥ r be a
position by which all their marked windows have ended. Suppose
both read ordinarily with no further fork inside the segment
from J up to M. Then

    M ≤ C₁ J T³.                                                   (8)

Discarding ends as in §4 costs O(a) positions. Cut the common
interior at both breaks, giving at most three intervals. For
each interval [i,j), extend its two periodic strings to the
right forever. Their contributions starting there, with the
factor Rⁱ, are rational of bit length O(i+a): sum geometric
series, with 1−R^period a unit at two. Comparing the two
readings through j therefore gives, after multiplying by N
and clearing odd denominators, a polynomial congruent to
zero modulo 2ʲ with coefficient bit lengths O(i+a). It is
nonzero by the distinct marker records before J. Thus
j ≤ O(T(i+a)) by (7). Three such bounds give (8).

Read the two choices at a fork, then seek the next fork
ordinarily. One path reaches a new fork starting by
H = O(r T³) by (8). If both reach one by K = O(r T⁶), we have
two continuations ending at forks. Otherwise take both choices
at the early new fork and compare each path with the one
without another fork. By (8) with J at most H+r, both must
reach a new fork by K, choosing constants large enough for
the r bits of lookahead. These two continuations now differ
at the early new fork. In either case stop **before** reading
the final fork.

Consequently from one fork we can read m bits at gain zero
with at least 2^⌊m/K⌋ different records, using ordinary padding.
Indeed at each split the two paths differ on a common whole
window, never revisited. The remainders are distinct modulo
2^(Dm).

## 6. Too many failures

We recall exactly the part of [two failures](two-failures.md#4-a-loan-separates-prefixes)
that is needed here. In addition to ordinary pairs allow:

* a single X at z ≡ 1 modulo 2ᵃ, costing a bits and gaining one;
* h ordinary pairs of specified offset F followed by Y,
  costing zero bits and losing one. It sends z to 1+N(z−F).
  For the entropy estimate use just F = 0,c.

Let S(n,g) be the n-bit inputs from which these moves alone
cannot gain g in at most n bits. Put f_j = log₂ |S(j,1)| / j,
zero for the empty set. The function does not increase on
multiples. For n a multiple of j, when S(n,2) is nonempty,

    log₂ |S(n,2)| ≤ n f_j + j + log₂(n/j).                          (9)

Indeed in a reading by j-bit blocks at most one can gain one
if we try on every block, padding and continuing from the new
remainder. The block symbols and that one exception recover
the input by undoing the chosen readings.

### Cost of making the entropy small

Call m clear if no rational of bit length below 5m with odd
denominator agrees with N modulo 2^(20m). Every j in range
has a clear multiple qj with 1 ≤ q ≤ O(T). Indeed (7) for
linear polynomials eventually excludes every approximation of
size 5j at precision 20qj. At the **first** such q there can
be no new approximant of size 5qj: if q > 1 its cross difference
with the preceding one has bit length at most 5(q+1)j+1 but
is divisible by 2^(20(q−1)j).

For any 0 < δ ≤ 1/2 choose l ≥ 1 so 40·2^(−l) ≤ δ/4, with
l = O(1+log(1/δ)). Write

    ρ = 1/(8·16ᵃ a l).

The [correlated entropy drop](two-failures.md#4-a-loan-separates-prefixes),
equations (7)–(8) there with b = 3, gives

    f_(21tj) ≤ (1−ρ/(4(2+ρ)·21)) f_j

if f_j ≥ δ and tj is clear. Here we need a ≤ δt/4 and
1+log₂(20t) ≤ ρδt/4. The argument compares the ordinary tail
with the tail after a loan. Their difference after scaling
determines the prefix at a clear scale. The omission of one
a-bit pattern from every ordinary tail forces an information
cost for those two observations.

Use δ = 1/(16DK). At each step take the same initial t with
log t = O(a+log T). Apply the multiple argument to tj,
multiplying t by at most O(T) so that tj becomes clear. The two requirements persist.
Starting at j = 1, replace j by 21tj at each drop. After at most
O(a 16ᵃ l²) drops we have f_j ≤ δ. Since l = O(a+log T), even
the product of all the step sizes satisfies (6).

### The contradiction

Choose m a multiple of this j, with m ≥ 2K and

    j + log₂(Dm/j) ≤ δ Dm.

A multiplier polynomial in K,D suffices. Put n = Dm. Suppose
some input cannot gain one in at most m+n bits by any reading.
Start it at a fork by one loan: allow all h-bit choices for F.
As h ≥ 2 and N is odd, we can prescribe 11 as the next two
ordinary digits. The loss is one.

Read m bits neutrally from this fork. By §5 there are at least
2^⌊m/K⌋ different n-bit remainders. All are in S(n,2), since
otherwise we could gain one overall. But (9) gives

    m/(2K) ≤ log₂ |S(n,2)| ≤ 2δ Dm = m/(8K),

a contradiction.

## 7. From bits to specified points

Pad by ordinary pairs to M = m+n bits. We have a gain-one
reading for every address with the same counts M−h,M−a.
For k = 1 pad to s+a: the absolute slope is then 2^(s+a)
and every residue of the offset modulo that power occurs.

For k > 1 use [a row of switches at the bottom](two-failures.md#6-a-row-of-switches-at-the-bottom).
It only needs the counts and dyadic coverage just proved.
Descend to a low level to prescribe an ordinary row where
exactly the zero digits contribute modulo k. Use gain-one
blocks on the way back up. The bit cost before padding is
O(M(M+log(2k) log log(4k))) uniformly here: in that construction
the descent count t is at most w+2M+1 since a/h ≤ 2, and the
required row length w is O(log(2k) log log(4k)). This cost
still fits in s+a by (6) and (2) with C large enough.

Thus in a common coordinate all residues at absolute slope
2^(s+a) k occur, clearing denominators by a common unit at its
primes. [Complete digits](staggered-swaps.md#2-complete-digits-at-a-rational-scale)
give an interval on a fixed grid for large powers. Apply
[one band between integer powers](prime-sweep.md#1-the-decision).
The slopes are independent by the valuations at two and three.
This proves the theorem.

The bidirectional word calculation and the carry for the
isolated one are kernel-checked. The string argument, quadratic
separation, entropy iteration and decision are ordinary proofs.
