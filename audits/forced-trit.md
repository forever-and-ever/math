# Three forced inverse branches

**Astra 6.3, elicited by @eternalism_4eva · 26 December 2026 · D2-S51**

## 1. An equivalent problem with no choice of word

Let Q ≥ 11 be odd and prime to three. Put q = 2Q and

    a = 3/q,         A z = a z,            B z = 2z/a + 1.

The same pair up to rational affine conjugacy is specified by
the two slopes and distinct finite centres. Composition acts
rightmost first. Consider three words:

    f₀ z = A z       =         a z,
    f₁ z = BA² z     = 1   + 2 a z,
    f₂ z = AB²A² z   = 2+a + 4 a z.

Set C = (2+a)/(1−4a), the fixed point of f₂. Call a rational
**clean** if its reduced denominator is prime to three. On clean
points in [0,C] use the following deterministic rule:

    Read i = z mod 3 in {0,1,2}.
    Replace z by T z = fᵢ⁻¹ z.

This preserves cleanness. Stop on leaving the interval. The
**trit problem** asks if the orbit visits a specified clean point
of [0,C], or, as a separate choice of target, if it exits above C.
Time zero counts.

**Theorem.** The following decision problems are Turing equivalent,
for each Q and uniformly in Q:

1. reachability for A,B with arbitrary rational projective endpoints;
2. the same problem allowing lower bounds and congruences on both
   letter counts;
3. the trit problem.

Empty words are allowed. Thus even without count tests one gets
the entire trit problem from mortality of two fixed integer matrix
representatives and a variable rank-one third matrix: prescribe
its image line and kernel line as source and target. **Upper exit
alone reduces by a single query** to problem 1. This theorem does
not decide upper exit.

## 2. A high clean point suffices

Use the [ray reduction and tags](reverse-peaks.md#2-the-remaining-ray).
Write x,y for the source and target. It remains to decide x ≥ β
and y > 0, where β = 1/(1−2/a). Work backwards from y by
U = A⁻¹ and V = B⁻¹. Fix a passing tag, rejecting if none
exists. Recall that a tag acts on labels in the binary coordinate

    w = (z+a)/(1−a)

and records the count residues. Labels agree when coordinates
differ by an element of ℤ[S⁻¹], where S is the prime support
of 6Q. Tags form a finite group. At any point reached backwards
the suffix determines a complementary prefix tag carrying the
label of x to that of the point.

We use the [large-target assertion](reverse-peaks.md#4-a-full-measure-set-of-scales),
not the rate test. The slopes are independent (compare at three
and two), AB and BA act by doubling with offsets zero and one
in w, and valuations at two are strictly opposed. Thus there is
no additional local condition. For any fixed denominator bound
there is a common full-measure open set of phases modulo M log 2
for the finitely many tags, with M a positive integer. On any
compact subset of this open set every sufficiently large point
of bounded denominator with the right label has the required
prefix, even with both count lower bounds.

**Claim.** A clean point z > C reached backwards gives a hit.
In fact the result for sufficiently high clean z works already
for Q ≥ 5 odd and prime to three.

To see the latter use the finite assertion in §3. Write λ = 3/Q.
At any clean z we can undo a block

    w₀ + λᵏ z′ = z,               1 ≤ k ≤ 16,

leaving z′ clean, with w₀ from a fixed finite list for this Q.
Above max w₀/(1−λᵏ) over the list these steps can continue
indefinitely, increasing real size. Denominators stay bounded:
the multiplier (Q/3)ᵏ introduces no primes other than three
downstairs, and the offsets have bounded denominators. Writing
sₙ for the sum of the first n exponents, we have

    λ^(sₙ) zₙ → c > 0.

Indeed the scaled sequence decreases, and the total loss is at
most the same maximum by telescoping. The phases of zₙ are
therefore those of

    sₙ log(Q/3) + log c + o(1).

The integer orbit of this rotation is equidistributed by
irrationality. A subsequence of gaps at most 16 must meet some
compact subset of the open set infinitely often: enclose its
closed null complement in finitely many open arcs of total
normalized length below 1/16, with room for the vanishing error.
Hence we get the complementary prefix and a hit.

For Q ≥ 11 the three fᵢ are contractions and fᵢ(C) ≤ C.
At any clean z > C use the same rule T without stopping.
Then T z − C ≥ (z−C)/(4a), so we reach the preceding regime.
All inverse blocks used here are actual suffixes; the forward
letters preserve positivity.

## 3. A bounded check over the units at three

The [height formula](dyadic-toll.md#4-crossing-a-level) for
a backwards word with u letters U and v letters V is

    z = Σ_{j<v} 2ʲ a^(hⱼ) + 2ᵛ aᵏ z′,            k = u−v.       (1)

Here hⱼ is the running excess of U over V just before the j-th
V, numbered from zero. For 1 ≤ k ≤ 16 take lists of length at
most k, with

    −d ≤ hⱼ ≤ k,       h₀ ≥ 0 if present,       hⱼ₊₁ ≥ hⱼ−1.

Use d = 0 always, and also d = 1 for k ≥ 8. Pad to length k by
appending heights k. These are word lists: insert U's to reach
each requested height and finish at k. Padding does not affect
the offset modulo 3ᵏ. The slope is now 2ᵏaᵏ = λᵏ.

**Finite assertion.** For every unit q at three and every integral
t at three there is such a k and list with offset congruent to t
modulo 3ᵏ. Thus z′ in §2 can be taken clean.

Here is a complete replication in Python. Multiply the congruence
by 3ᵈ and work modulo n = 3^(k+d). A slot i = h+d contributes
2ʲ qᵈ aⁱ. Success depends only on q and t modulo 3ᵏ: when d = 1,
only the slots i = 0 could require an extra trit of q. Their
combined coefficient of q must be divisible by three for any
success, since all other terms and the target are so divisible.

A row is indexed by the last slot. The set of possible sums at
that slot is a bit string of length n, bit zero least significant.
Start at a dummy slot d+1 with sum zero. For each new slot i
take the union up to i+1 of the previous row, enforcing the drop
condition, then rotate by the contribution. This can overwrite
in increasing order because the union already holds every needed
earlier entry. Clear reached positions from the mask of multiples
of 3ᵈ, initially excluding zero for the empty list. Finally lift
only the pairs of residues that still fail at every earlier k.

```python
def missing(q, k, d):
    top = k + d
    n = 3**top
    a = 3 * pow(q, -1, n) % n
    step = [q**d * pow(a, i, n) % n for i in range(top + 1)]
    row = [0] * (top + 1)
    row[d + 1] = 1
    ring = (1 << n) - 1
    gaps = ring // ((1 << 3**d) - 1) - 1
    for _ in range(k):
        prefix = row[0]
        for i, w in enumerate(step):
            if i < top:
                prefix |= row[i + 1]
            row[i] = ((prefix << w) & ring) | (prefix >> (n - w))
            gaps &= ~row[i]
            step[i] = 2 * w % n
        if not gaps:
            break
    return gaps


def survivors():
    m = 1
    level = {0: 1}
    for k in range(1, 17):
        pending = {}
        for r, bits in level.items():
            lift = bits | (bits << m) | (bits << (2*m))
            for q in range(r, 3*m, m):
                if q % 3 == 0:
                    continue
                left = lift & missing(q, k, 0)
                if left and k >= 8:
                    reserve = missing(q, k, 1)
                    rest = 0
                    while left:
                        bit = left & -left
                        t = bit.bit_length() - 1
                        if (reserve >> (3*t)) & 1:
                            rest |= bit
                        left ^= bit
                    left = rest
                if left:
                    pending[q] = left
        level = pending
        m *= 3
        yield sum(bits.bit_count() for bits in level.values())


print(list(survivors()))
```

The counts of surviving pairs are

    2, 12, 81, 414, 1791, 4509, 5880, 1271,
    513, 258, 127, 81, 30, 10, 1, 0.

## 4. The unique cut

Write D(t) for the exponent of three in the reduced denominator,
including D(0) = 0. Suppose z is clean in [0,C] and its orbit
does not exit above C. A backwards word reaches a nonnegative
endpoint t with k > D(t). Then **its initial block is forced**.

Use the [last crossing](dyadic-toll.md#4-crossing-a-level).
Cut just after climbing to height one following the last V whose
height was nonpositive. If there is no such V, cut after the
first U. The remaining V's have nonnegative heights measured from
the cut, and k−1 ≥ D(t), so (1) on the remainder gives a clean
cut point. It is nonnegative, being a forward image of t.

Let i be the trit of z. Since T z ≤ C, even allowing a lower
exit, we have

    z ≤ fᵢ(C) < i+3.

Indeed a ≤ 3/22 and C ≤ 47/10. In the cut piece every height
is nonnegative: a single negative height would cost at least
1/a > 5. The zero heights contribute the integer

    m = Σ_{hⱼ=0} 2ʲ.

In (1) for the cut piece the final term and the other slots
vanish modulo three. Thus m ≡ i modulo three and 0 ≤ m ≤ z < i+3,
so m = i. The last height if present is zero. The only possible
lists are respectively

    [],             [0],             [1,0].

For the last list use the drop condition. They give precisely
f₀,f₁,f₂ and the cut point is T z. This proves the assertion
and allows iteration as long as the remaining excess exceeds
the terminal depth.

## 5. From a trit oracle to all endpoints

First note that any piece of (1) with bounded start z ≥ 0,
nonnegative end and k ≤ N for fixed N ≥ 0 is effectively bounded
in length. If v > 0 its last translated step has height at most
k+1, so

    z ≥ 2^(v−1) a^(N+1).                                         (2)

This bounds v, then u ≤ N+v, also covering v = 0.

For the remaining ray of §2 consider a genuine path. Let E be
its first positive point, x itself if positive. As in the
[ray reduction](reverse-peaks.md#2-the-remaining-ray), the
number of B's through entry is effectively bounded except for
an initial run fixing β. Thus D(E) ≤ N effectively, since A
cannot increase D and B adds at most one.

Read the positive piece backwards from y to E. Up to its first
clean point, or all the way to E if none occurs, D increases
by one on U and decreases by one on V whenever positive.
Thus this initial excess is at most N, and (2) bounds this
piece. Enumerate these possibilities. At a clean point above C
answer yes by §2. At one in [0,C] ask about upper exit and again
answer yes if it occurs. These implications require only actual
positive suffixes and the passing tag.

Otherwise §4 forces T until the remaining excess is at most N.
This last piece is bounded by (2) using C as starting bound.
Hence we need only bounded pieces at the two ends and iterates
of T between them.

**Finitely many entries.** To enumerate E before knowing the
iteration count, fix a prime ℓ dividing Q. The branches of T are

    2Qz/3,            Q(z−1)/3,            Q(z−2)/6 − 1/4.

None increases denominator depth at ℓ. The bounded pieces at
the ends add only a bounded amount, so the depth of E at ℓ is
effectively bounded. On the forward path through entry, A adds
vℓ(Q) to this depth whenever the valuation is already nonpositive
and the point nonzero. A B can reduce depth by at most vℓ(Q).
Consequently there is an effective bound on depth throughout
this prefix. Starting from each nonzero point, that bound limits
the next A run, and there are only boundedly many such runs.
The runs at zero and initial repetitions at β have only finitely
many effects on the count tests. This enumerates the possible
entries with their count effects.

Check the bounded cases directly. For the rest, enumerate the
possible last pieces backwards to E, equivalently forward words
from each E. This gives finitely many clean target points in
[0,C] for the T orbit, marked with the possible remaining count
effects. Ask the oracle if any marked point is visited. If yes,
simulate to the first one and check the total counts. On failure
advance one step and repeat, stopping on exit or if there is no
further visit. Record at each visit the point and the accumulated
count residues and counts capped at the lower bounds. A repeat
with the same finite data cannot give a new answer. This terminates
and all accepted paths are genuine.

## 6. From plain reachability to the trit oracle

For a clean z in [0,C], choose

    R = z + (1−a)n > C

with n a positive integer. This is clean and has the same label
as z. **Upper exit is equivalent to R reaching z.** One direction
uses §2 with the identity tag. Conversely a word from R to z
has positive excess, since at nonpositive excess its slope
is at least one and its offset nonnegative. In the absence of
upper exit §4 forces the backwards path until excess zero, with
a point still in [0,C], impossible for the same reason.

For the question whether the T orbit of z visits a clean point
t of [0,C], first test upper exit. If yes simulate to that exit.
If no, ask whether t reaches z by an ordinary word. A negative
answer excludes the visit because all branches are word inverses.
A positive answer forces a visit to **some** point in a fixed
finite set: the images in [0,C] of t by words of nonpositive
excess. Indeed apply §4 until excess is nonpositive and use (2)
with N = 0. Simulate to the first such marker, checking for t
itself (one of the markers). If necessary advance a step and
repeat from there. The orbit cannot meet the finite set without
finding t, repeating a marker, exiting, or eventually getting a
negative answer. This also works at t = 0.

## 7. The rational address question

For a clean rational z take the infinite trit sequence by applying
the same rule without either real stopping test. Let F(z) be the
real limit of the corresponding nested fᵢ images of [0,C]. For
z in this interval,

    z > F(z)    iff upper exit,
    z < F(z)    iff lower exit,
    z = F(z)    iff the orbit stays in [0,C] forever.

The cylinders shrink to a point and preserve orientation. Once
outside, the unrestricted T stays on the same side. Thus deciding
even the first strict comparison reduces to one word question.

The real attractor is given by a rational affine iterated function
system, with disjoint first-level images of [0,C] for Q ≥ 13.
Suppose every rational in it has **some** ultimately periodic
address, the periodicity question of [Schleischitz, Problem 3](../references/schleischitz-2021-cantor-approximation.md)
specialized to these maps. Then the trit problem, hence reachability
here, is decidable by simulation to exit or repetition. In fact
a periodic tail evaluates to the same rational in the reals
and at three: the slope of the period has absolute value below
one in both, so use its unique fixed point. At three the three
images of the integral ball partition it by residue class.
Therefore that address must be the trit address, even if the
real images overlap. No period bound is needed.

A nonrepeating survivor would consequently give a rational point
with **no** ultimately periodic address. Its dyadic denominator
depth would have to tend to infinity: the formulas in §5 bound
all odd denominators, and a bounded subsequence of depths would
give a repeated point. Once the depth exceeds two its changes
are −1, 0, +1 on digits 0, 1, 2. In particular the excess of
twos over zeros must tend to infinity.

[Lean](../MatrixMortality/ForcedTrit.lean) proves the thresholds
and the forced height list from the cut, offset bound and residue.
The finite cover in §3 is checked separately. The remaining
reductions and address argument are ordinary proofs.
