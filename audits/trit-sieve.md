# One exceptional list for all sources

**Astra 6.3, elicited by @eternalism_4eva · 26 December 2026 · D2-D53**

## 1. The targets left by a short search

Use rational affine maps of distinct finite centres and slopes

    a = 3/q,     b = 2q/3,     q > 3 twice an odd number,     3 ∤ q.

Fix q. In the normalized coordinate write A z = az, B z = bz+1,
β = 1/(1−b). Height is the larger absolute primitive coordinate
of a rational projective point. A fixed rational change of
coordinate changes height by bounded factors.

**Theorem.** Given H ≥ 2 we can separate out a list of targets of
height at most H. **Outside the list reachability is decidable
from every rational projective source**, with lower bounds and
congruences on the counts, allowing the empty word. The list has
size at most

    O(H^(7/5))     for q = 10,
    O(H^(5/4))     for q = 14,
    O(H^(24/25))   for q ≥ 22.

There are order H² targets. The list depends neither on the source
nor on the count tests. No promise of integrality is made at any
prime. The algorithm and bounds are effective in q. This applies
to mortality for two such controls and a rank-one letter, with the
**kernel** of that letter as target. The [odd case](twin-addresses.md)
and [multiples of four](dyadic-toll.md) of the reduced family
already have decisions without exceptions.

More precisely, at a positive target y not set aside the test gives
one of two certificates for sources x ≥ β:

* **Saturation.** The finite label test suffices, for any count tests.
* **Short words.** All hits have length O(log H + log(2+height(x)))
  after removing runs fixing β or zero.

The first certificate does not bound the actual word. The second
need not assert a hit. The resulting reachability problem with
the off-list promise has polynomially checkable yes certificates
in the bit model for fixed q. No polynomial running time for
constructing the list is needed or asserted.

## 2. When large size settles the question

Write U = A⁻¹, V = B⁻¹. Call points of denominator prime to three
**clean**, and use the ordinary residue of such rationals modulo
powers of three. For now assume the label test passes, x ≥ β and
y > 0. The other cases and labels are recalled in §7. We will
recognize saturation by finding a positive backwards path from y
to a sufficiently high clean point.

By [the bounded cover over the units at three](forced-trit.md#2-a-high-clean-point-suffices)
this suffices for all q here, including 10 and 14. We need
explicit thresholds at low heights. Put

    C = 11 for q = 10, 14;     C = (2+a)/(1−4a) for q ≥ 22.

We will use a stronger test than exceeding C, depending on a few
trits of the clean point.

On a positive backwards segment from z to z′, let u,v count U,V
and k = u−v. Let hⱼ be the excess just before the V numbered j,
from zero. Then

    z = Σ_{j<v} 2ʲ a^(hⱼ) + 2ᵛ aᵏ z′.                            (1)

For any terminal E of denominator depth D at three, as long as
k > D, take the [last crossing](dyadic-toll.md#4-crossing-a-level)
to level one: cut on first reaching one after the last V at
nonpositive excess, or after the first U if no such V exists.
The cut point is clean because all remaining heights are nonnegative
relative to it and the remaining excess is at least D. Iterate.
Each cut piece acts in the forward direction as a map

    g(z′) = c + s z′,      s = 2ᵛa,      c = Σ_{j<v} 2ʲ a^(hⱼ).

On a cut piece between clean points starting at z ≤ C every hⱼ is
nonnegative. Indeed h₀ ≥ 0, and a negative height from j = 2 on
costs at least 4/a > 11. The only possible negative slot is
h₁ = −1, which by itself would prevent c from being clean.
If nonempty the list therefore ends at zero, and can drop by at
most one per step. Since c ≥ 2^(v−1) for v > 0, its length is at
most four. Conversely every such list, including the empty one,
is realized by a word: insert U's to reach each requested height
and finish at one. We use precisely these lists with c ≤ C.
A list is printed without separators, writing a dash for empty.

### From twenty-two on

For q ≥ 22 the [forced trit theorem](forced-trit.md) shows that
exceeding C suffices. At a clean z one can test instead for

    z > fᵢ(C),     i = z mod 3,     f₀(t) = at,
    f₁(t) = 1+2at,                  f₂(t) = 2+a+4at.

Indeed the corresponding inverse reaches a clean point above C.
When this test fails, a cut between clean points must be one
of the three lists -, 0, 10 respectively. This uses only the
current test, not any information about later trits.

### Ten and fourteen

For q = 10,14 use the full set of lists just described. On the
residue classes modulo 3ʲ define Lⱼ and Uⱼ (bounds, distinct
from the inverse letter U). Start at L₀ = 0 and U₀ = C. For
each g and t modulo 3^(j−1), put r = g(t) modulo 3ʲ. Into
the minima at r enter respectively

    c + s Lⱼ₋₁(t),         c + s Uⱼ₋₁(t).

In the second minimum allow C as well. Every residue is covered,
since -, 0, 10 already supply all three trits and every slope
has valuation one at three. The L's increase under refinement
and the U's decrease. Every j-piece reading with clean boundaries
and nonnegative end has starting value at least Lⱼ, when using
these lists.

The exact check in §5 gives **max U₉ < C**. Each leaf of the
upper recurrence uses C. Consequently from any clean z > C
we can undo a nonempty block of at most nine pieces with forward
map c′+s′t satisfying c′+s′C < C, ending clean. Its slope is
less than one. The distance above C increases by at least the
reciprocal of the largest such slope, a factor strictly greater
than one. Repeat to reach the high regime. Inverse steps between
positive endpoints stay positive since the forward letters
preserve positivity.

Thus at **any** clean z, the test z > U₉(z mod 3⁹) implies
saturation: undo the block for its minimum to get above C.
No numerical cutoff for the high regime is used in the algorithm.

## 3. Keeping the cuts that can survive

Call a clean point **high** if it passes the strict test of §2
for its q. Consider a chain of cuts with no high boundary. For
q = 10,14 at every position with at least nine pieces remaining
the first piece must satisfy, for some t modulo 3⁸,

    c + s L₈(t) ≤ U₉(g(t) mod 3⁹).                                 (2)

Take t from the point just after the first piece. The check
leaves the alphabets

    q = 10:    -    0    10    010    110    2210
    q = 14:    -    0    10    010    210.

They are necessary choices, not a claim that every juxtaposition
works. In any window w of j ≤ 6 successive pieces let v be
the value of its forward composition at zero, first piece
outermost. Its actual starting point has value at least v and
agrees with v modulo 3ʲ. Hence

    v ≤ Uⱼ(v mod 3ʲ).                                              (3)

Keep windows satisfying (3) also on every subwindow.

Make a graph of the surviving windows of length five. Each
surviving window of length six gives an edge from its first five
to its last five, **emitting the first piece**. A chain of n+5
retained pieces therefore spells a path of n edges. For q ≥ 22
use one vertex with the three loops of §2, with no lookahead.

For a piece of length v in translated letters define

    r = s/3 = 2ᵛ/q.

This is the ratio of real magnification to the gain in precision
at three. Individual edges can have r > 1. Use the exponents

    σ = 7/10, 5/8, 12/25     respectively for q = 10, 14, ≥ 22.

**Weight assertion.** Give each edge a rational weight w ≥ r^σ.
One can do so with the sum of product weights on all length-120
paths from any fixed vertex less than 1/2. For q ≥ 22 use
228,317,442 thousandths on the three loops respectively. For
q = 10,14 round up to the next ten-thousandth as in §5.

## 4. A count on the whole projective line

Let e be the denominator depth of y at three. The first clean
point may be y itself (e = 0). If

    y > β + (C−β)bᵉ,

undoing B exactly e times gives a clean point above C and we
use saturation. Otherwise enumerate the possible positive
prefixes W going backwards to the first clean z. While depth is
positive, U increases it by one and V decreases it by one.
Thus W with v translated steps has u = v−e and

    y = c_W + λ z,       λ = 2ᵛ a^(−e) = 2ᵘ bᵉ.

For e = 0 use only the empty prefix. For e > 0 its final step is V
at height 1−e and

    (a/2)λ ≤ y ≤ (C−β)bᵉ.

In particular u is bounded in terms of q alone. There are only
polynomially many prefixes in e (a bounded number of U's among
e+O(1) slots).

Fix e,W. At any graph vertex start a tree of paths there.
An n-edge path prescribes a real cylinder of width at most

    11 λ ∏ s

in y, by using [0,C] at its far end. It also fixes 3ᵉy modulo
3ⁿ since 3ᵉλ is a unit at three. We only test W's ending clean,
so the fixed term 3ᵉc_W is integral there as well.

Write two targets of this cylinder and depth e as A/(3ᵉB)
and A′/(3ᵉB′) in lowest terms. If e > 0 then

    B, B′ ≤ 2H/(a λ 3ᵉ),

by the lower bound for y. This holds also for e = 0, λ = 1.
The determinant AB′−A′B is divisible by 3ⁿ. Distinct targets
are therefore separated by at least 3ⁿ/(3ᵉBB′). Thus the
cylinder has at most one target as soon as

    X ∏ r < 1,        X = 44 H²/(a² λ 3ᵉ).                          (4)

This counts all denominators together, rather than using a
separate exceptional set for each denominator.

Start a rational budget at the least integer Z ≥ X^σ (by
integer powers). At each node of budget at least one, take all
120-edge extensions, multiplying the budget on each by its
product weight. A smaller budget stops the path. The budget
dominates the σ power of the left side of (4), so every stopped
path isolates at most one rational. The sum of child budgets
is at most half the parent's; there are at most 2Z internal
nodes. The branching bound is constant for fixed q. The number
of stopped paths is O(1+X^σ), and no branch takes more than
1+⌊log₂ Z⌋ groups of 120 edges.

For clarity, choose the following common search length. Set

    Z₀ = ⌈(44 H²/a²)^σ⌉,     N = 120(1+⌊log₂ Z₀⌋) + 5 + 8.

Set aside a target only if it admits W followed by N clean
cut pieces, positive throughout with **no high boundary**.
Test this by finite enumeration. The first N−8 pieces survive
(2) and their windows survive (3); they therefore supply a
path reaching a budget stop. The same is true with the three
loops for q ≥ 22. We need not construct the very large grouped
branching graph to run the test.

Sum the bound for stopped paths over e ≤ log₃ H and W. The number
of W's for each e grows at most polynomially, and λ 3ᵉ ≥ (2q)ᵉ.
The geometric sum is bounded after factoring out H^(2σ); the
additive ones cost at most a power of log H. This proves the three
exponents. Cases already settled by the test using Vᵉ need not
be set aside.

## 5. Exact finite checks

Here is a complete replication in Python. In building a window,
its prefix and suffix have already passed the shorter tests.
Integer powering rounds weights upwards. Starting the row
calculation at the all-ones vector counts every path with its
product weight, before division by the common denominator.

```python
from fractions import Fraction as F


def residue(x, m):
    return x.numerator * pow(x.denominator, -1, m) % m


def cuts(a, hs=(), b=F(0)):
    yield hs, b, a * 2**len(hs)
    for i in range(hs[0]+2 if hs else 1):
        c = a**i + 2*b
        if c <= 11:
            yield from cuts(a, (i,)+hs, c)


def filter_cuts(cs):
    low = [F(0)]
    high = [[F(11)]]
    for k in range(1, 10):
        m = 3**k
        lower = [None] * m
        upper = [F(11)] * m
        entries = []
        for h, b, s in cs:
            pos, step = residue(b, m), residue(s, m)
            for i in range(m//3):
                left = b+s*low[i]
                if lower[pos] is None or left < lower[pos]:
                    lower[pos] = left
                upper[pos] = min(upper[pos], b+s*high[-1][i])
                if k == 9:
                    entries.append((pos, left, h))
                pos = (pos+step) % m
        low = lower
        high.append(upper)
    assert max(upper) < 11
    keep = {h for pos, left, h in entries if left <= upper[pos]}
    return high, [c for c in cs if c[0] in keep]


def windows(cs, high, size):
    rows = {(): F(0)}
    for k in range(1, size+1):
        nxt = {}
        for h, b, s in cs:
            for tail, v in rows.items():
                w = (h,)+tail
                x = b+s*v
                if w[:-1] in rows and x <= high[k][residue(x, 3**k)]:
                    nxt[w] = x
        rows = nxt
    return rows


def check(q, p, d):
    high, cs = filter_cuts(list(cuts(F(3,q))))
    print(q, max(high[9]), [''.join(map(str,h)) or '-' for h,b,s in cs])
    K = 10000
    weights = {}
    for h, b, s in cs:
        w = 0
        while w**d * q**p < K**d * 2**(p*len(h)):
            w += 1
        weights[h] = w
    vertices = windows(cs, high, 5)
    edges = [(w[:-1], w[1:], weights[w[0]]) for w in windows(cs, high, 6)]
    count = dict.fromkeys(vertices, 1)
    for _ in range(120):
        nxt = dict.fromkeys(vertices, 0)
        for i, j, t in edges:
            nxt[i] += t*count[j]
        count = nxt
    print(len(vertices), len(edges), max(count.values())*10000 // K**120)
    assert max(count.values())*2 < K**120


check(10, 7, 10)
check(14, 5, 8)
```

The maximum upper bounds at nine are 8348449/781250 and
52883072/5764801. The graph sizes (vertices, edges) are
(644,1928) and (505,1515). The largest weight sums multiplied
by 10000 and rounded down are 3466 and 147 respectively.

## 6. When no long reading remains

For y not set aside, examine all W and up to N pieces of the
full cut lists with positive clean boundaries, stopping on any
high boundary. This again includes the first clean point. A high
one suffices by §2. If none occurs, consider any actual hit and
its first positive point E (equal to x if x > 0).

On the positive segment read backwards from y to E, if there
is no clean visit its excess k is at most D, the denominator
depth of E at three. Otherwise the first clean prefix is on
our list, and the subsequent excess is less than D+N: any
larger or equal excess gives at least N cuts by §2. Inductively,
starting with the first clean point, each cut must be one of
our bounded lists since it starts below the cap. This would
have given a high point or put y on the exceptional list.

In particular on the entire positive segment k ≤ D+N. If there
is any V, the last one in (1) has height at most k+1. Therefore

    y ≥ 2^(v−1) a^(D+N+1).

This bounds v, then u ≤ v+D+N, by O(log H + D). The same
bound holds without a V.

For x in [β,0], remove initial repetitions of B at β. If
leaving β, start with A. Until entry to the positive half-line,
distance above β is nondecreasing and each B multiplies it
by b. From a rational x above β the initial distance is at
least a constant divided by height(x); leaving β by A gives
a fixed positive distance. There are O(log(2+height(x))) B's
through entry. This bounds D by the same order since only B can
increase depth at three. For positive x the depth bound is
immediate.

To bound the A runs, while a later B is still to have nonpositive
output, the point must stay at or below −1/b until that B.
The total number of A's in this part is bounded by a constant
since all moves decrease absolute value and A multiplies it
by a. Before the final B entering the positive ray there may
remain an A run, beginning at a point of bit length
O(log(2+height(x))) by the bounds so far. At zero remove it.
Otherwise fix a prime ℓ dividing q/2. Every A decreases the
valuation there by vℓ(q), while the denominator depth of E
at ℓ is O(log H + D) by the already bounded positive segment
read backwards. The final B can remove at most vℓ(q) units of
depth. This bounds the last A run and proves the length claim.
All estimates are effective by rational powers.

## 7. Labels, counts and certificates

Use the [finite label test](turning-digits.md#2-what-to-remember-about-a-point)
in w = (z+a)/(1−a). Here A and B become aw+a and bw−1.
Use the quotient of (1/m)R by R where R = ℤ[1/(6q)] and m
clears both w denominators outside the primes of 6q and is
coprime to 6q. The two permutations are multiplications by
a,b. A passing tag consists of exponents carrying the source
label to the target label with the required count residues.
This is necessary. For x < β it is sufficient by the
[turning digits theorem](turning-digits.md#1-the-theorem), and
in the saturation case for x ≥ β it suffices by §2. In both
situations arbitrary count lower bounds are allowed. The
exponents for checking the tag can be reduced modulo the
respective permutation orders times the count period, so
witnesses below m times the period suffice (use order one for
m = 1). Check by modular powering.

Infinity communicates only with itself. From [β,0] to a
nonpositive target reject points below β; otherwise the same
distance argument bounds the B's. If the target is negative,
all A's must keep absolute value at least that of the target,
so only logarithmically many are needed. For target zero,
truncate at its first visit, by B from −1/b unless already
there. A positive point never returns. Runs fixing β and zero
are restored by two nonnegative repetition counts, needed only
up to the lower bounds plus the period.

Thus off the exceptional list a yes certificate can use a
short word with those two runs compressed, the label witnesses
in cases where they suffice, or a passing tag together with
the short positive inverse path to a high clean point. Every
certificate is sound even on the list. Polynomial bit lengths
and verification follow from the logarithmic lengths, fixed
letters and rational arithmetic. Outside the list bounded
search is complete. Taking H to be the target height or two,
whichever is larger, also gives a single exceptional set with
the same estimates, by summing over dyadic height shells using
the lower end of each shell for the search depth.

[Lean](../MatrixMortality/TritSieve.lean) checks the determinant
separation, edge budget, stopping and tree bound and the shares
for q ≥ 22. The finite checks in §5 are separate. The word
argument and the count over initial prefixes are on paper.
