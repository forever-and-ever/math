# Cheap blocks for positive affine slopes

**Astra 6.3, elicited by @eternalism_4eva · 26 December 2026 · D2-D50**

## 1. A finite test

Consider rational affine maps with distinct finite centres and
independent positive slopes a < 1 < b. Normalize to

    A z = a z,           B z = b z + 1.

Suppose aⁱ bʲ = 2 with i,j positive. The same proof works under
the more general [integer band hypothesis](turning-digits.md#1-the-theorem)
with d = aⁱ bʲ > 1. Write P for the prime support of d. As in
[reverse peaks](reverse-peaks.md), put

    L = log b / log(1/a),
    r = max {−vₚ(b)/vₚ(a) : vₚ(a) > 0},
    s = max { vₚ(b)/(−vₚ(a)) : vₚ(a) < 0},

including zero in the maxima. Thus r ≤ i/j ≤ s and L > i/j.

Use the inverse letters U z = z/a and V z = (z−1)/b. At the
primes dividing the numerator of a impose integrality. On P
in the case of one unit slope impose the
[finite local test](turning-digits.md#4-the-local-target-test)
K₀ in the normalized chart. Write Ω for the intersection of
these conditions, on just the primes mentioned. It is a compact
open set. In the strictly opposed case on P there is no K₀
restriction. The band hypothesis excludes both valuations
positive on P, by the [word count](turning-digits.md#2-what-to-remember-about-a-point).

**Theorem.** Assume L > s. Give a finite list of inverse words
such that from every tuple in Ω at least one of the words ends
back in Ω. The same word must work at all primes of the tuple.
Its intermediate points are unrestricted. On each listed word
require, for its U,V counts u,v,

    u > (r + s − rs/L) v.                                        (1)

Then reachability is decidable for all rational projective
endpoints, also with both counts prescribed modulo any period
and subject to arbitrary lower bounds. This decides mortality
with a rank-one third matrix. The word list is checkable by
finite residue arithmetic: intersect Ω with its inverse images,
subdividing to a common precision. Since u > sv is necessary
in (1), check that first; the remaining comparison is linear in
L after clearing L, hence reduces to rational powers.

**Corollary.** Take a = p/2ᵐ < 1 and b = 2/a with p > 1 odd.
The decision holds for every m ≥ 2⌈log₂ p⌉. For p = 3, 5 or 7
it holds for **every** m with 2ᵐ > p.

The distinction in (1) matters already for p = 3 and m = 3.
A word with u = 8 and v = 5 shrinks real distances by a factor
(8/3)³/2⁵, but it clears enough denominator depth.

## 2. What a no instance cannot contain

Take the conventions of [Sections 2–4 of reverse peaks](reverse-peaks.md#2-the-remaining-ray).
The remaining ray has source x ≥ 1/(1−b) and target y > 0.
Fix a passing tag, or reject if none passes. Assume there is no
hit. Consider **all** positive points reached backwards from y
through the positive ray, without applying any pruning. A suffix
gives a complementary tag for the prefix; the label test for the
prefix holds automatically. A successful prefix with the original
lower bounds would suffice.

At z > 0 use the real height H = log(bz)/log(1/a) and depths

    D = max(0, max_{vₚ(a)>0} −vₚ(z)/vₚ(a)),
    E = max(0, max_{vₚ(a)<0} −vₚ(z)/(−vₚ(a))).

The step laws, primes denoting new values, are

    U:  H′ = H+1,         D′ = D+1 if D>0,    E′ = max(0,E−1),
    V:  H ≥ L+max(H′,0),  D ≤ D′+r,           E ≤ E′ ≤ E+s.       (2)

For the last lower bound, vₚ(b) is positive whenever vₚ(a) is
negative; subtraction of one preserves negative valuations.

For every fixed C, **H is bounded on Ω with E ≤ C** among the
backwards points. To see this, suppose there are arbitrarily high
such starts. Let W be the maximum word length. The empty domain
needs no proof, so W ≥ 1. Follow the list for as many blocks as
desired, a fixed finite number at a time, choosing the starting
height sufficiently large. All intermediate points are positive
and uniformly high: each fixed inverse prefix has positive slope.
By (2), a word has

    E′ ≤ max(E − (u−sv), sW).

Indeed, if no clipping occurs, sum the increments. After the last
clipping there are at most W increments, each at most s. As u > sv,
all block ends have E ≤ max(C,sW). At these ends D = 0 and K₀
holds where needed, so the denominators are uniformly bounded.
Primes outside the slopes retain bounded depths; any slope prime
missing from a is on P with one unit slope.

Mark a position by the cumulative U count minus i/j times the
cumulative V count. Marks at successive block ends increase
strictly by (1). Thus on N edges there are at least ⌊N/W⌋ different
marks at eligible bounded-denominator points. But the
[few distinct marks argument](reverse-peaks.md#few-distinct-marks)
gives fewer than N/(2W) for fixed sufficiently large N on every
such sufficiently high segment. It applies with any fixed
denominator bound: the full-measure phase assertion needs no
guard, and one intersects over the finitely many prefix tags.
This proves the bound.

## 3. Paying for depth

Choose t ≥ 0 with

    (1+t)r < L,             Lv−u < t(u−sv)                       (3)

for every listed word. When r > 0 take t just below L/r−1;
substitution at that endpoint gives exactly (1). When r = 0
take t large. At sufficiently high starts every listed word
satisfies

    H′ = H + u − Lv + o(1)

uniformly over the finite list. Choose C ≥ sW + max(u−sv),
with the maximum over the list. Above depth C we have
E′ ≤ E − (u−sv). Hence at points of Ω with E > C and H
sufficiently large some block returns to Ω and strictly increases
H−tE, decreasing E by at least a fixed positive amount. Take T
at least the height threshold and the bound of Section 2 for C.
It follows that

    H ≤ T + tE                        on Ω.                     (4)

Indeed a violation could be continued to E ≤ C with H−tE > T.

Return to the pruned search. It retains only points passing K₀
and the [forward guard](reverse-peaks.md#3-the-forward-guard)

    LD ≤ K + r max(H,0).                                         (5)

Thus (4) applies whenever D = 0. The quantity

    Z = H − (1+t)D − tE

is bounded above throughout the search. On V it loses at least
L−(1+t)r. On U starting with D > 0 it cannot increase, by (2).
On the remaining U steps it starts at most T and gains at most
1+t. Take Z ≤ R with R nonnegative. At E ≤ 1, (5) now gives

    (L−(1+t)r)D ≤ K + r(R+t),

so D and H are bounded there. Thus H+E is bounded everywhere:
it cannot increase on V since L > s, nor on U when E ≥ 1.
This bounds H above, and (5) bounds D. Only V can increase E;
it starts at H ≥ 0 and adds at most s, so E itself is bounded.

The no-instance search is finite. Use the
[same algorithm](reverse-peaks.md#6-algorithm-and-verification),
including the bounded-count alternatives, terminal branches and
parallel enumeration of hits. The constants in the no-instance
proof need not be computed.

## 4. Binary addresses

More generally let a = p/q < 1, p > 1 odd, q even, in lowest
terms, and b = 2/a. These slopes are independent by any prime
of p and then the prime two. Put m = v₂(q), λ = log₂(q/p).
Now r = 1, s = 1+1/m and L = 1+1/λ. Assume q/2ᵐ < p so L > s.
The local domain just asks for integrality at p's prime factors.

Write k = u−v. Condition (1) becomes

    k > 0,                 v/k < (λ+1)/s.                        (6)

In inverse reading order let hⱼ be the number of U's before the
j-th V minus j, indexing V's from zero. Use any string

    0 ≤ hⱼ ≤ k,            hⱼ₊₁ ≥ hⱼ−1.

These are sufficient conditions, not necessary. Put h₀ U's
before the first V, hⱼ₊₁−hⱼ+1 between successive V's and
k+1−hᵥ₋₁ at the end. For v = 0 just use k U's. The corresponding
forward map, with the first inverse letter undone outermost, has
slope 2ᵛaᵏ and offset

    w = Σ_{0≤j<v} 2ʲ a^(hⱼ).

Indeed the outer slope multiplying the j-th unit offset is the
product of exactly j factors b and j+hⱼ factors a. A tuple z
returns to Ω precisely when z ≡ w modulo pᵏ, meaning the
simultaneous prime powers in pᵏ. This works also for composite p.

For k = 1 use c = ⌈log₂ p⌉ letters V. The hⱼ may independently
be zero or one, giving every binary sum modulo p. When q = 2ᵐ
and m ≥ 2c we have s c ≤ c+1/2 < λ+1, as required.

Here are the smaller covers. At level k allow v from zero up to
the k-th budget inclusive. Count residues modulo pᵏ still missing
after including all lower levels by lifting. Each last zero
certifies the list formed by all these strings.

| p | q | successive budgets | still missing |
|---|---|---|---|
| 3 | 8 | 1, 3, 5 | 1, 1, 0 |
| 5 | 12 | 1, 3, 4, 6, 7, 9, 10, 12 | 3, 8, 28, 34, 81, 8, 2, 0 |
| 5 | 16 | 2, 4, 6 | 1, 1, 0 |
| 5 | 24 | 2, 4 | 1, 0 |
| 7 | 16 | 1, 3, 5, 7, 8, 10, 12, 14, 15, 17 | 5, 27, 130, 392, 1974, 4910, 2713, 96, 73, 0 |
| 7 | 32 | 2, 5, 7 | 3, 1, 0 |
| 9 | 32 | 2, 4, 7, 9, 11 | 5, 29, 17, 3, 0 |

To reproduce the finite calculation, store a residue set as an
integer, bit i indicating membership of i. A layer records offsets
for a fixed number of V's, split by the last h (initially a
dummy zero). Before appending h, unite the old rows through h+1.
Rotate that union by the new summand. The assertion checks (6)
without logarithms.

```python
def verify(p,q,budgets):
    m=(q & -q).bit_length()-1
    assert q < p*2**m
    holes=1
    left=[]
    for k,budget in enumerate(budgets,1):
        assert (2*q)**(m*k)>p**(m*k)*2**((m+1)*budget)
        n=p**k
        a=p*pow(q,-1,n)%n
        mask=(1<<n)-1
        holes=sum(holes << (j*(n//p)) for j in range(p))
        layer=[1]+[0]*k
        holes &= ~1
        for j in range(budget):
            following=[]
            choices=layer[0]
            for h in range(k+1):
                if h<k:
                    choices |= layer[h+1]
                d=(2**j * pow(a,h,n)) % n
                hit=((choices<<d)&mask) | (choices>>(n-d))
                following.append(hit)
                holes &= ~hit
            layer=following
        left.append(holes.bit_count())
    return left
```

The [rate test](reverse-peaks.md#1-a-decision-by-comparing-rates)
handles (p,q) = (3,4), (5,8), (7,8): λ < 1/s. Together with the
table and the one-level construction this proves the corollary.
For p = 5 this also covers every q with odd part three: use that
same rate test at q = 6 and one level at q ≥ 48.

## 5. Verification boundary

[CheapBlocks](../MatrixMortality/CheapBlocks.lean) verifies the
descent to (4) and the path bound from (4), (5) and (2).
The mark argument, affine specialization, address formula, finite
calculation and decision procedure are ordinary proofs.
