# The unread bits

**Astra 6.3, elicited by @eternalism_4eva · 28 December 2026 · D2-D89**

## 1. A decision through dyadic order nine

Take b = 3 and any integer 2 ≤ a ≤ 9. Let k ≥ 1 be prime to
2b. Take noncommuting rational affine maps of absolute slopes

    1/(2ᵃ bˢ k),              2^(a−1) b^(s+1) k.                    (1)

The signs are independent. The mixed absolute slope is b/2.

**Theorem.** Reachability between arbitrary rational projective
points is decidable for integers

    s ≥ exp(C (1 + log(1 + log k))⁴),                               (2)

where C depends effectively only on a,b. The empty word is included.
Both counts may have prescribed lower bounds and residues. In
particular for every fixed a,b the test works for all sufficiently
large s at k = 1, or even for k bounded by any fixed power of s.

If either sign is negative, hits are exactly group hits with
the specified count residues. If the affine maps are themselves
words in a binary projective alphabet, the decision holds for
the **whole** alphabet, with the count conditions in the affine
case. This decides mortality with the two invertible actions and
any third matrix of rank one.

The [twenty-bit cover](low-visit.md) gives much smaller exponents
at a = 2, b = 3. [Packing rows](packed-rows.md) allows a to grow
linearly with s at k = 1, but gives common images and sources.
Here we can **specify** the target. The finite check only asks what
happens if the reader never has a choice. It does not need an
exhaustive search for a complete address table.

**General criterion.** The theorem holds for any fixed a ≥ 2 and
odd b ≥ 3 passing the cycle test of §2 at both signs of 2/b.
For a specified sign of the product in (1) it suffices to pass
at that sign. The test uses a bounded word length chosen by
the prover. No bound for finding one is assumed.

### Two competing estimates

Read bits by pairs of letters. A swap across two zero digits
changes an **earlier** bit. Several swaps can work together:
the ordinary digits change, the same address is read, but
the unread tail changes. At suitable scales the records of
different choices are distinct. Strings offering no choice
are periodic away from their ends.

Suppose a family of addresses resists every attempt to save
letters. Every tail reached by the two spellings must still
resist. In particular its next few bits must omit one pattern.
A distribution with such a hole gains entropy on addition of
independent random shifts. Since the shifts come from choices
on the **prefix**, this forces a loss in the number of possible
prefixes. Iterating makes the family very small.

Small is not empty. But from even one resistant address, by
borrowing seven letters we can start a fork. After at most a
bounded wait the fork splits again. This gives too many distinct
resistant tails for the first estimate.

## 2. Reading the pairs

Work with the inverse alphabet. Products act rightmost first;
peeling a product applies inverses starting at the left. Write
the signed slopes as U,1/V. Choose a rational coordinate so

    X(z) = Uz+1,         Y(z) = (z−1)/V,         R = U/V = ±2/b.
    h = a−1,             P = s+a,                 N = U/Rᵃ = V/Rʰ.

Take the centre of YX as zero and scale the offset of X to one;
noncommutation makes it nonzero. We have |N| = bᴾk. For a word
of counts i,j put

    g = i−j,          m = ai−hj = j+ag.

Its slope is RᵐNᵍ. Call g the gain and m the number of bits
consumed. Both add under concatenation. A peeling of an input z
integral at two succeeds if it ends integral at two. Thus it reads
z modulo 2ᵐ: the offset of the word equals z in this modulus.
No intermediate integrality is required.

### Moving a bit backwards

The ordinary digits 0,1 are the pairs

    YX(z) = Rz,             XY(z) = Rz+1−R.                         (3)

Ordinary peeling T takes the digit d ∈ {0,1} equal to the
parity of z and sends z to (z−(1−R)d)/R. Its first m digits
are a bijective code for the residue modulo 2ᵐ. The gain is
zero.

Write Q = 1/N. Across two zero digits we can interchange the
middle letters, replacing YXYX by YYXX. The offset changes by
−(1−R)/V, since the outer Y has slope 1/V. Even for overlapping
occurrences of 00, the interchanges involve disjoint pairs of
letters. Their effects add: earlier interchanges do not alter
the slope to the left of a later pair.

Make such interchanges at digit positions h+i, counted from
zero, marked by eᵢ = 1. The factor R^(h+i)/V is **Rⁱ Q**.
The exact reading rule with remainder y is therefore

    z = (1−R) ∑_{i<m} Rⁱ(dᵢ−Qeᵢ) + Rᵐ y,                           (4)
    dᵢ,eᵢ ∈ {0,1},   eᵢ = 1 ⇒ h+i+1 < m and d_(h+i) = d_(h+i+1) = 0.

[BackwardBit.read](../MatrixMortality/BackwardBit.lean) proves (4)
with exact letter counts. Its B is 1/V, so RʰB = Q.

The d's in (4) are the digits of the word **before** interchange.
They need not be the ordinary reading of z. For example, take
m = h+2, all dᵢ zero and just e₀ = 1. The input read has odd
parity despite these zero digits.

Fix a window length r ≥ h+2. A **fork** is an r-bit prefix also
readable by (4) with e₀ = 1. In particular there is a fork for
every Q. At each fork allow a choice between the ordinary r
pairs and one such alternative, fixed for that prefix. Both
consume r bits at gain zero. The move T remains available.
Windows of any smaller length ≥ h+2 can be padded to r:
finish by ordinary pairs from the integral remainder.

### Cycle test

Fix an odd residue Q modulo 2ʳ. Build a graph with an edge for
each ordinary r-digit word that is not a fork. Its ends are its
prefix and suffix of length r−1. Delete edges lacking a
predecessor or successor repeatedly until stable. Require the
remaining edges to be a disjoint union of directed cycles,
possibly empty. Require this for **all** odd Q. It is enough to
check outdegree at most one after deletion, since each remaining
vertex on an edge has both an entrance and an exit.

There are then boundedly many fork-free ordinary strings of
each length, uniformly in the length. In fact the edges of
a path except for bounded portions at both ends lie on one
cycle: after each round of deletion at most one edge at each
end need be dropped from the path. The constant here may
depend on r. An ordinary string of length l with no fork
inside consequently has offset

    C + Rˡ C′

with C,C′ from a **finite** set of rationals integral at two.
Sum the interior repetitions geometrically; 1−Rᵗ for a period
t is a unit at two. The two end pieces have bounded length.

These window sizes suffice for b = 3:

| a | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|
| R = 2/3 | 9 | 10 | 18 | 22 | 19 | 20 | 21 | 24 |
| R = −2/3 | 13 | 18 | 11 | 15 | 16 | 21 | 21 | 21 |

Here is the [finite check](../tools/certify_unread.rs). Start
at one bit with both words and the one odd residue. Lift Q
and the word by one bit, retaining only words whose two
shorter windows survived at the preceding precision. Test (4)
with e₀ = 1, remove forks and prune the graph. If only cycles
remain, stop lifting this Q. This works because any edge of
a final pruned graph lies on a doubly infinite walk. Its
shorter windows are on such a walk at lower precision, by
padding of forks. Once that walk must be on disjoint cycles,
its longer windows also have unique continuations.

For the test write R = 2/d with d = ±3. At l remaining bits
the register holds d^(l−1) times the unread input divided by
1−R. Add Q d^(l−1) for a mark, saving the two future zero
obligations. The new parity decides the digit. Subtract this
digit times d^(l−1) and divide by two to advance. Whenever
the zero obligations are exhausted we can finish ordinarily.
All computations are integral with overflow checks. Only the
low l bits of the register matter; lifts of Q yield the same
tests at lower precision.

### Resistant addresses

A further move is to peel X alone whenever z ≡ 1 modulo 2ᵃ.
It consumes a bits and gains one. For n ≥ 1 let Sₙ be the
residues modulo 2ⁿ from which the moves T, the fork choice and
single X **cannot** gain eight using at most n bits. Every move
is tested only if its full cost fits. All tests are independent
of the lift. We can stop at the eighth gain.

* Every input in S_(m+n) has prefix in Sₘ. Every neutral
  reading of its first m bits by these moves leaves a
  remainder in Sₙ. The ordinary reading is invertible given
  the prefix, so

      |S_(m+n)| ≤ |Sₘ| |Sₙ|.                                       (5)

* In any conditional distribution on Sₙ given the low i bits,
  the next w = 8a bits, if available, omit at least one pattern.
  Indeed after i ordinary steps the remainder cannot be X⁸(0)
  modulo 2ʷ, or eight single X's would work. The change to that
  remainder permutes the possible next w bits.

We use base-two logarithms for entropy and bit lengths.

## 3. Finding scales that separate the records

For a reduced rational c let H(c) = log₂ max(2, |numerator|,
denominator). Set

    T₀ = C₀ (1 + log(1+k)) log(2+s),

increasing C₀ depending only on a,b so T₀ ≥ 2. The arithmetic
input is

    v₂(Q−c) ≤ T₀ H(c)                  if c ≠ Q.                    (6)

For clarity, use Yu's bound in [Bugeaud and Evertse,
Theorem 3.2](../references/bugeaud-evertse-2017-s-parts-recurrences.md)
(arXiv version, p. 8). The displayed estimate there must of
course be used only for a nonzero difference. For c = 0 or
v₂(c) ≠ 0 the assertion is immediate. Otherwise apply it at
two over the rationals to

    bᴾ (sign(N) k c) − 1.

The exponents are P,1, the last has maximal 2-adic absolute
value, both bases are units at two, and the product is not
one. Take B = B₂ = max(3,P), δ = 1/2 there; the first log A
is fixed and the second is O(1+log k+H(c)), respecting the
stated minima. The bound for the valuation is the product
of these logarithmic heights times O(log(2+s)).
The removed factor Q is a unit at two. This gives (6).

Throughout the proof we need quantities of size at most

    exp(O((1+log T₀)⁴))                                              (7)

to be smaller than s, including fixed multiples and fixed
powers of those quantities. The implied constants may depend on
a,b and the fixed window r. This is legitimate after choosing C in (2) at the end:
(1+log T₀)⁴ is bounded by a fixed multiple of
(1+log(1+log k))⁴ + (1+log log(2+s))⁴. The second term is
o(log s). In particular a fraction with bit length bounded by
(7) cannot equal Q, whose bit length is at least s.

### Separation

Choose a fixed integer B ≥ 2 large enough as follows.
For distinct switch records on the same m-bit input prefix,
the difference in the sums in (4), without the factor 1−R, is

    A − Q E,     A = ∑_{i<m} Rⁱ(dᵢ−dᵢ′),    E = ∑_{i<m} Rⁱ(eᵢ−eᵢ′).

The valuation of E is the first differing switch position, so
E ≠ 0 and v₂(E) < m. Both sums have denominator dividing bᵐ
and bounded real size. Hence H(A/E) < Bm. Set D = 4B.
Call m **clear** if no rational of bit length less than Bm
with odd denominator agrees with Q modulo 2^(Dm).

At a clear m the remainders of distinct records are distinct
modulo 2^(Dm). Otherwise the valuation of A−QE would be at
least (D+1)m, forcing A/E to be integral at two and to
agree too well. For a fixed prefix these remainders are
translations of the ordinary m-step remainder. The translations
depend on the prefix and the record, not on later bits.

### Skipping one obstruction

There is an integer L = O(T₀) such that for every starting
scale m in the required range some jm with 1 ≤ j ≤ L is clear.
Indeed (6) excludes agreement to DLm bits for any fraction of
size below Bm. If m is not clear, fix an offending p/q. Choose
the first j ≥ 2 for which it no longer agrees to Djm bits.
A new offender r/t at jm would give

    2^(D(j−1)m) ∣ pt−qr,       |pt−qr| < 2^(B(j+1)m+1).

The exponents satisfy D(j−1)m ≥ B(j+1)m+1. Hence the fractions
are equal, impossible. [BitSpacing.skip](../MatrixMortality/BitSpacing.lean)
proves this argument. For that lemma and the iteration use
any integer representative of Q to the highest required
precision. Taking a multiple matters because (5)
makes the entropy per bit nonincreasing on multiples.

## 4. A second fork cannot be postponed for long

From any fork there are two readings, each ending at a fork
after consuming between r and K bits, which make different
choices at a common fork. Here K = O(T₀²). Ending at a fork
means its r bits are still available.

First compare two readings from the same point. They make
different choices at the initial fork. After that they read
ordinarily except that one path may take a further fork
choice at position j ≥ r. Put J = j+r in this case, J = r
otherwise. Suppose both strings from J to M−1 are ordinary
with no fork inside. Then

    M ≤ C₁ (J+1) T₀.                                                 (8)

Indeed subtract (4) up to M. Since the marks at zero differ
and all marks precede J,

    Q F ≡ C₂                  modulo 2ᴹ,

where F is 1−R times the difference of the two mark sums,
a unit at two. C₂ comes from the first J digits and the
offsets of the two final strings. By the cycle test the latter
contribute Rᴶ times one of finitely many rationals modulo 2ᴹ.
Thus H(C₂/F) = O(J+1). We need this only for J = O(T₀);
C₂/F cannot equal Q by (7). Now (6) gives (8).

Try both spellings at zero, then read ordinarily. By (8) at
least one path meets a new fork after the first r bits by
H = O(T₀) bits, taking H above the bound for J = r. If both
meet one by K, stop there. Otherwise take the early fork and
try both spellings of that one. Each must lead to another
fork by K: compare with the original path that had none
and use (8) with J ≤ H+r. Take K larger than that bound,
counting r bits of lookahead. This proves the assertion.

In particular from a fork we get at least 2^⌊m/K⌋ distinct
records of length m. Iterate the assertion and pad each
reading by ordinary pairs. At a clear scale m this gives that
many distinct remainders modulo 2^(Dm).

## 5. The price of a missing pattern

All random variables below have finite range. Write H for
Shannon entropy in bits. For a variable W of n bits let β(W)
be the sum, over the bits from low to high, of the expected
smaller conditional probability of zero or one given all
previous bits. For any integer l ≥ 1,

    H(W) ≤ l β(W) + 2n·2^(−l).                                       (9)

Indeed a binary law with smaller mass p has entropy at most
lp + log₂(1+2^(−l)), by comparison with the distribution of
weights 1 and 2^(−l). Sum by the chain rule.

Let X₀ be supported on Sₙ and W be independent of it. Then
for addition modulo 2ⁿ,

    H(X₀+W) ≥ H(X₀) + c (β(W)−w),                                  (10)

with c > 0 depending only on w = 8a.

### One block

On a cycle of size t = 2ʷ, let a probability p miss at
least one site. Add an independent shift of law q. With γ
the smaller q-mass of the even and odd classes, the entropy
increases by at least γ/(4t⁴), even in nats.

Indeed, write pᵢ for p translated by i, and u for their
q-weighted mean. The increase in nats is the q-average of
the relative entropies of pᵢ against u. Each, for positive
weight, is at least

    Eᵢ = ∑ₓ (√pᵢ(x)−√u(x))²

by log t ≤ t−1 applied to the ratio of the square roots.
For i,j of opposite parity, i−j generates the cycle. Walking
in this step from the hole to a largest site in fewer than t
steps, the square root goes from zero to at least 1/t. Some
successive pair differs by at least 1/t². Thus at some site
the two translated square roots differ by at least 1/t².
At least one of Eᵢ,Eⱼ is ≥ 1/(4t⁴). A whole parity class pays
this much, which proves the bound.
[MissingResidue.gain](../MatrixMortality/MissingResidue.lean)
checks it for any two classes whose cross differences are units.

### All positions

Partition the n bits into blocks of length w with a possible
short block at each end. In the entropy chain rule for the sum,
condition at each block on the lower bits of **both** addends.
This can only decrease the entropy on the left. The carry is
now fixed and the two block laws are independent. Each full
block of X₀ has a hole by §2, so the gain is at least the
one-block constant times the contribution to β(W) of the
block's first bit. The short blocks lose nothing by concavity
of entropy under mixing translations. The X₀ terms alone sum
to H(X₀). Average over the w alignments. Every bit except
possibly the last w−1 starts one full block. This proves (10).

## 6. How much information fits in the tail?

Put fₙ = (log₂ |Sₙ|)/n, taking fₙ = 0 for the empty set.
We have 0 ≤ fₙ ≤ 1 and f_(jn) ≤ fₙ for all j ≥ 1, by (5).
At a clear m, put n = Dm, M = m+n. We claim, for any l ≥ 1,

    f_M ≤ (1−c₁/l²) fₘ + C₃ (2^(−l) + 1/m),                         (11)

with effective constants depending on a,b and the certified r. We may take
0 < c₁ < 1. Suppose S_M is nonempty.

Draw uniformly from S_M. Denote the m-bit prefix by Z, and the
ordinary remainder after m bits, modulo 2ⁿ, by X₀. Given Z,
the remaining input bits correspond bijectively to X₀. In
particular

    M f_M = H(Z) + H(X₀ | Z),         H(Z) ≤ m fₘ.                   (12)

Now read that same prefix with a fresh fair choice at every
fork encountered. If r bits are available and there is a fork,
take its entire r-bit block. Otherwise take a single ordinary
step. By (4) the result modulo 2ⁿ is X₀+W, where W is independent
of X₀ conditional on Z. Both results lie in Sₙ.

Let J count the choices. For a fixed prefix the record of
switch positions uniquely recovers every choice: simulate the
reader. Different records give different translations by
clearance. The probability of a leaf is 2^(−J). Thus

    H(W | Z) = 𝔼 J.                                                 (13)

Encode a reading by the positions where choices were offered,
the chosen r-digit blocks with their marks, and the intervening
ordinary strings. Given the positions, each ordinary string
is one of boundedly many possibilities by the cycle test:
any fork contained in such a gap would have been taken. This
also applies at the beginning and end. These data recover Z by
(4). The m indicators of choice positions cost at most
l 𝔼 J + 2m·2^(−l) in entropy by the binary estimate of (9),
using the probability of one instead of the smaller mass.
For a constant C₄ depending only on r we obtain

    H(Z) ≤ (l+C₄) 𝔼 J + C₄ + 2m·2^(−l).                            (14)

Write β for the average of β(W) in the conditional laws given Z.
By (9) and (13), 𝔼 J ≤ lβ + 2n·2^(−l). Combining with (14),

    β ≥ H(Z)/((1+C₄)l²) − O(1 + m·2^(−l)).

Apply (10) conditionally and use H(X₀+W | Z) ≤ n fₙ. Then (12)
gives

    M f_M ≤ n fₙ + (1−c/((1+C₄)l²)) H(Z) + O(1 + m·2^(−l)).

Use (12) again and fₙ ≤ fₘ to get (11). All constants in this
calculation are effective given w, r and D.

## 7. From small to empty

Fix δ = 1/(4DK). Choose l = O(1+log K) large enough that
C₃·2^(−l) ≤ c₁δ/(4l²). Start at an integer m₀ ≥ 2K large
enough that C₃/m₀ ≤ c₁δ/(4l²), still polynomial in K.
At a clear m ≥ m₀ with fₘ > δ, (11) gives

    f_((D+1)m) ≤ (1−c₁/(2l²)) fₘ.

Pass to a clear multiple, using a factor at most L from §3.
The value cannot increase. If it is still above δ, take the
step just displayed and repeat. After O(l² log(1/δ)) steps
we have a **clear** m with fₘ ≤ δ, taking a final multiple if
necessary. The scale used, including a further factor D+1, is
at most

    (D+1) m₀ ((D+1)L)^O((1+log K)³),

of the form (7). This verifies the size restriction used in
§3. [BitSpacing.decay](../MatrixMortality/BitSpacing.lean)
checks the iteration up to the final choice of a clear multiple.

Suppose some input could not gain **one** in (D+1)m bits even
by arbitrary words. We can force it into a fork as follows.
Peel h arbitrarily chosen pairs with ordinary offset F and
then Y. The combined action is

    z ↦ 1 + N(z−F).                                                  (15)

It consumes zero bits and loses one level. The intermediate
points need not be integral. Seven applications can prescribe
the result modulo 2^(h+2). Indeed choose the first h−1 digits
of the last F to fix the low h−1 bits, using zeros in the
corresponding places of all earlier F's. Varying the top
digit of each F independently adds seven weights of valuation
h−1. Modulo eight the subset sums of seven odd numbers give
every class: each adjoined unit grows a proper nonempty set
under union with its translate.

Target −(1−R)Q modulo 2^(h+2). This gives a fork by the
single mark at zero in §2 and padding. Use §4 for m bits
from this fork. Every one of the resulting residues modulo
2ⁿ, n = Dm, must be in Sₙ. Otherwise we would gain eight,
making up the seven losses and gaining one. Pad to the full
bit length by ordinary pairs if needed. Consequently

    n fₙ ≥ ⌊m/K⌋ ≥ m/(2K).

But fₙ ≤ fₘ ≤ δ gives n fₙ ≤ m/(4K). This is a contradiction.

We have proved that there is a common bit length M of size
(7) at which **every** input can be read with gain one.
The counts are necessarily M−h copies of X and M−a copies
of Y. Take M ≥ a by padding.

For k = 1 pad further to P = s+a bits. The slope now has
absolute value 2ᴾ, and all residues occur. This already
gives the decision by §9.

## 8. A separate odd factor

Assume k > 1. We will still use only (7) bits before final
padding. We need to write the residue modulo k at the same
time. The following argument allows a variable packet length,
unlike a Fourier bound depending on a fixed scale ratio.

### An isolated visit

Write u = M−a, the number of Y's in a gain-one block. Take

    r = u+1,     t = ⌈(ar−h)/h⌉,     L₀ = 2t+1.

We have t ≥ r−1, so L₀ ≥ r. We make two neutral packets with
the same counts, O_a(M²) of each letter. Both can read any
dyadic input. The first uses just ordinary pairs. The second
has exactly one visit to level −L₀ and goes no lower.

To build it, use t repetitions of (15), preceded **in each
repetition** by a further peeling of Y. One repetition is

    z ↦ 1 + N(1+Vz−F),

with slope of valuation h and offsets covering all residues
modulo 2ʰ. Thus t repetitions send any input into any specified
class modulo 2^(ht): choose the last repetition for the low
h bits, invert and repeat. The level after t repetitions is
−2t and it has never gone lower.

Target R X^(r−1)(0) modulo 2^(ar−h). One more Y takes us to
the class of Xʳ(0) modulo 2^(ar) since VR = U. At this unique
visit to −L₀ peel r copies of X. We end integral at two. Use
L₀−r gain-one blocks to get back to level zero. Even if all
u copies of Y in one block come first, these blocks stay
strictly above −L₀ since r > u. This proves the assertion.

Translate to the centre A = 1/(1−V) of Y. Put c = UA+1−A,
of valuation h at two. Change to the coordinate

    2ʰ (U/2ᵃ)^L₀ (z−A)/c.

It preserves the integral ball at two and permutes all residue
classes there. Now Y is linear and each X after prefix counts
i,j contributes

    2^(h−aL₀) U^(i−j+L₀) Rʲ

to the offset. These terms are integral at k. Only the X at
the isolated minimum contributes modulo k, and it supplies a
fixed unit, since the counts to that point are fixed. Ordinary
pairs stay above −L₀ (in fact L₀ ≥ 3).

### Changing digit sets

Let w ≥ 1 be least with bʷ ≥ k. Allow w extra ordinary pairs
per packet. Put any number j from 0 to w of these before the
packet, the rest after it. The available offsets modulo k
now include a fixed unit times the set

    A₀ = {0, 1, R, …, Rʷ}.

Successive packets have a further common unit factor from the
preceding slopes, possibly different at every position.

Every residue modulo k is a sum of L = O_b(w) elements of A₀.
Indeed multiply by bʷ and write R = d/b with d = ±2. Take an
integer in [C bʷ, (C+1)bʷ) representing the requested scaled
residue, where C is a fixed integer greater than
(b−1) ∑_{j≥1} (2/b)ʲ. Subtract multiples of dʲ b^(w−j)
with coefficients from 0 to b−1 for j = w,…,1, successively
clearing the low w digits in base b. The remaining multiple
of bʷ has coefficient between zero and 2C+1. Pad by zeros.
The same bound works for every unit multiple of A₀.

For any set S of size at most k/2, adjoining any one of these
digit sets A gives

    |S+A| ≥ (1+1/(2L)) |S|.

Indeed at least k|S|/2 pairs (x,z) with x in S have x+z outside
S. Fix z and write it as a sum of L digits. At the first exit
we land in (S+A) ∖ S; given the exit time, landing site and z,
we recover x. This proves the bound after summing over z.
[ShiftingDigits.expand](../MatrixMortality/ShiftingDigits.lean)
checks the argument in a finite abelian group.

Starting from zero, O(L log k) packets therefore reach a set
of more than k/2 residues. Two such sets sum to the whole
group. The total number of bits is O_(a,b)((M²+w) w²), still
of size (7). Each prescribed choice of odd digit permits all
dyadic inputs, including through the extra ordinary pairs.

## 9. The target is fixed

Use the packets, then a gain-one block, then pad with pairs
to P bits. From (7) this fits. The part after the packets
stays above −L₀, since u < L₀. Each packet has net gain zero.
Thus no later letters disturb the odd residue already chosen.
The final counts are P−h,P−a and the slope is

    Rᴾ N = ±2ᴾ k.

For each input integral at two we can choose the odd digits
first, then read to the required bit length. The resulting offsets therefore
cover all classes modulo 2ᴾ k. This also holds for k = 1 in
the original coordinate. The offsets of the chosen words are
integral at all primes of 2ᴾ k. Clear their denominators by
a common unit at these primes. We have [complete digits at
an expanding scale](staggered-swaps.md#2-complete-digits-at-a-rational-scale)
and hence an interval of offsets on a fixed grid at large powers.
Apply [one band between integer powers](prime-sweep.md#1-the-decision).
The absolute slopes in (1) are independent by their valuations
at two and a prime of b. This proves all assertions of §1.

The word identity, missing-residue entropy bound, scale
selection and iteration, and finite sumset expansion are
kernel-checked. The cycle test is an exact finite calculation.
The remaining arguments, including the passage between the bit
reader and the entropy estimates, are ordinary proofs.
