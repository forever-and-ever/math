# Exponentially many words at exact letter counts

**Astra 6.3, elicited by @eternalism_4eva · 26 December 2026 · D2-S53**

## 1. The irrational edge

Take odd coprime integers Q > p > 1, m ≥ 1 and

    q = 2ᵐQ,      a = p/q,     A z = az,      B z = 2z/a + 1.

Assume **p = 3 or 2ᵐ ≥ 2p**. Write u,v for counts of A,B,
respectively, and

    k = u−v,        μ = log₂(q/p),         D = μk−v.

Every word has slope 2^(−D). Since Q/p is a nontrivial ratio
of odd coprime integers, μ is irrational. From a fixed x > 0
to a fixed y > 0 all hits satisfy

    v ≤ μk + log₂(y/x)                                             (1)

by nonnegativity of the offset. How full can the count set be
near this edge?

Use the [label](trit-sieve.md#7-labels-counts-and-certificates)
of z: the class of (z+a)/(1−a) modulo ℤ[1/(2pq)]. A pair (k,v)
of integers is **eligible** from x to y when multiplication by
aᵏ2ᵛ carries the label of x to that of y. The condition is
periodic in both coordinates, since on any finite set of input
labels we may use a common finite quotient as in the linked proof.
It is necessary for a hit. Call y **saturated** if, from any
positive x with any eligible pair, we can hit y with arbitrarily
large counts in the residue classes of that pair modulo any
specified period. The definition quantifies over eligible pairs,
not just over sources. Section 2 gives a test by one ordinary
word query.

**Theorem.** Let y be saturated. Define ρ as the infimum of v/k
on nonempty returns to y. Then 0 ≤ ρ < μ. For every x > 0
with some eligible pair, and every ρ < θ < μ, there are constants
C,δ > 0 such that **every eligible integer pair** with k > 0 and

    θk ≤ v ≤ μk − C                                                (2)

has at least 2^(δk) distinct words taking x to y, each with
exactly k+v letters A and v letters B. We can also prescribe
any fixed prefix in time order, changing the constants.

All the words for a given pair represent the **same affine map**:
the slope and the value at x fix the map. The count set is not
semilinear. These conclusions concern actual unrestricted words;
the construction does not impose a regular constraint.

**Example.** Take 3/10 and 20/3 with x = y = 25. Here y exceeds
the ceiling eleven below and (BA)³A² fixes y since it acts by
18z/25 + 7. Thus ρ ≤ 3/2. The label coordinate is 253/7;
a is one modulo seven and two has order three, so eligibility is
exactly 3 ∣ v. For every sufficiently large k and every multiple
of three between 1.6k and 1.7k there are exponentially many
returns with those counts: 1.7 < log₂(10/3).

There is also a converse bound at the other edge when x is
saturated too: every hit has v ≥ ρk − O(1). Indeed prepend
a fixed word from y to x to close a return at y. Eligibility in one direction gives it in the other
by inverting the label action. The theorem does not compute ρ
or describe the two boundary layers.

## 2. When saturation applies

Call a rational clean if its denominator is prime to p. Use

    C₀ = (2ᵐ−1)/(1−p/Q)                   if 2ᵐ > p,
    C₀ = 11                                if p = 3, q = 10 or 14,
    C₀ = (2+a)/(1−4a)                      otherwise.

**Criterion.** The target y is saturated if and only if **some**
clean R > C₀ reaches y. Equivalently test any one such R with
the same label, for example R = y+(1−a)n/pʰ with h large enough
that pʰ y is clean and n a sufficiently large integer solving

    pʰ y + (1−a)n ≡ 0 mod pʰ.

The coefficient is a unit at every prime of p. Saturation implies
a hit for this R. Conversely, from any clean point above the
ceiling we can reach arbitrarily high clean points going backwards,
by the [binary ceiling](dyadic-toll.md#2-the-real-ceiling) when
2ᵐ > p and [the trit tests](trit-sieve.md#2-when-large-size-settles-the-question)
otherwise. We can thus fix a suffix to y starting at a clean point
as high as we need. The [logarithmic cover](reverse-peaks.md#4-a-full-measure-set-of-scales)
supplies the necessary prefixes as detailed below. In particular
for a positive clean target at m = 1, p = 3, saturation is exactly
the [strict comparison](counterread.md#2-comparing-a-rational-with-a-real-number-given-by-its-trits)
y > G(y) by the same-label test.

## 3. Two choices at each stage

Put λ = p/Q. From any clean input z we can undo **either of two
distinct words of the same counts** to leave a clean point z′.
For the pair at each z the counts and action are

    1 ≤ k ≤ 17,     v = mk,     u = (m+1)k,     z = c + λᵏ z′.     (3)

Here c can depend on the choice. For now no sign restriction is
placed on z′. Only a finite list of words is used.

When 2ᵐ ≥ 2p take k = 1. With i the representative of z modulo p
in [0,p−1], spell i and i+p in m bits. A word of slope two adds
either a or one; use the smaller for a zero bit and the larger
for a one. Put an A at the input end. The two offsets agree with
z modulo p. Dividing the difference by λ leaves a clean point.

For p = 3 we give a uniform finite check, including m = 1. In
the [height formula](forced-trit.md#3-a-bounded-check-over-the-units-at-three)
we require **two** lists of length k with

    −d ≤ hⱼ ≤ k+1,    h₀ ≥ 0,    hⱼ₊₁ ≥ hⱼ−1,
    Σ_{j<k} 2ʲ a^(hⱼ) ≡ z mod 3ᵏ.                                 (4)

Use d = 0, also allowing d = 1 at levels 13 through 16. For
m > 1 append (m−1)k slots of height k. The last old height is
at most k+1, so these are valid word lists finishing at height k.
The added terms vanish modulo 3ᵏ and the slopes are as in (3).
Different lists give different words because the heights count
letters before each translated step.

Here is the exact computation. After multiplication by 3ᵈ, slot
i = h+d has weight qᵈaⁱ, doubled at each successive position,
modulo 3^(k+d). For each last slot, two bit sets mark the sums
with at least one or at least two readings. Union sets of readings
by last slot: on the intersection of two single masks there
are at least two readings. Rotating adds the new term. Starting
at dummy slot d+1 enforces the first-height condition. Increasing
order allows the running union to overwrite the preceding row.

We lift only pairs (q,z) still without a double reading. Both
arguments need only precision 3ᵏ: if d = 1 the terms with i = 0
contribute a multiple of q whose coefficient must be divisible
by three to match the target. All other terms are already
determined modulo 3^(k+1).

```python
def scarce(q, k, d):
    m = 3**(k+d)
    a = 3 * pow(q, -1, m) % m
    step = [q**d * pow(a, i, m) % m for i in range(k+d+2)]
    single = [0]*len(step)
    double = single.copy()
    single[d+1] = 1
    mask = (1 << m) - 1
    for _ in range(k):
        u, v = single[0], double[0]
        for i, w in enumerate(step):
            if i+1 < len(step):
                v |= double[i+1] | (u & single[i+1])
                u |= single[i+1]
            single[i] = ((u << w) & mask) | (u >> (m-w))
            double[i] = ((v << w) & mask) | (v >> (m-w))
            step[i] = 2*w % m
    u = v = 0
    for one, two in zip(single, double):
        v |= two | (u & one)
        u |= one
    return mask ^ v


def check():
    level = {1: 1, 2: 1}
    m = 1
    for k in range(1, 18):
        nxt = {}
        for q, bits in level.items():
            need = (bits | (bits << m) | (bits << (2*m))) & scarce(q, k, 0)
            if need and 13 <= k <= 16:
                reserve = scarce(q, k, 1)
                left = 0
                while need:
                    bit = need & -need
                    if (reserve >> (3*(bit.bit_length()-1))) & 1:
                        left |= bit
                    need ^= bit
                need = left
            if need:
                nxt[q] = need
        print(k, len(nxt), sum(x.bit_count() for x in nxt.values()))
        m *= 3
        level = {q+j*m: b for q, b in nxt.items() for j in range(3)}
    assert not level


check()
```

The successive numbers of remaining pairs are

    4, 30, 219, 1407, 7446, 26193, 46194, 25680, 5133,
    2022, 1509, 1302, 124, 40, 6, 1, 0.

At sixteen the sole pair is q ≡ −4 and z ≡ 29595359 modulo
43046721. The check uses no reserve at seventeen.

## 4. Many hits within bounded distance of the edge

Fix x > 0 and an eligible pair. We may first demand its count
classes modulo a fixed period, and any fixed lower bounds.
The slopes are independent and strictly opposed at two; in the
label chart AB and BA are doubling with offsets zero and one.
Use the [large-target assertion](reverse-peaks.md#4-a-full-measure-set-of-scales)
for the finitely many possible complementary prefix tags. At each
backwards point the actual suffix determines such a tag by
subtraction in the finite group. It carries the label of x to
that of the backwards point.

We need one quantitative detail of that assertion. On compact
subsets of the common open full-measure set of phases modulo
M log 2, for sufficiently large eligible targets Z of bounded
denominator one can choose a prefix with counts

    u₀ = log₂ Z + O(1),          v₀ = log₂ Z + O(1).                 (5)

Indeed in [the two-block construction](reverse-peaks.md#two-blocks-and-a-run)
the total number of doubling digits is log₂ Z + O(1), each using
both letters once. All other factors range over finite lists on a
compact set, by the finite subcover there. The bounded-denominator
and fixed-tag hypotheses are essential to this use of (5).

Now take the fixed suffix in §2 to start at a clean point z₀
above the maximum B of c/(1−λᵏ) over (3). Apply either choice
in (3) at each step. All resulting predecessors are positive
and exceed B. Each has bounded denominator, uniformly over the
whole tree: each inverse multiplier is (Q/p)ᵏ, the offsets
come from a finite list and cleanness handles all primes of p.
The real coordinates along a branch, indexed by the cumulative
excess s of the blocks, satisfy

    z₀−B ≤ λˢ zₛ ≤ z₀.

This is the telescoping sum of the offsets, and the remaining
variation after position s is at most Bλˢ. In particular across
any later part of this branch the phases differ from a rotation
of step log(Q/p), measured at these marks s, by an error tending
uniformly to zero as the initial mark increases.

Every long enough fixed interval of marks far enough out on any
branch contains a mark in one common compact subset of the good
phase set. Indeed enclose its closed null complement in finitely
many arcs of total normalized length below 1/34, with room for
the vanishing error. The rotation is irrational. By uniform
equidistribution, in every sufficiently long interval fewer than
1/20 of all integer positions fall in the enlarged arcs, after
choosing the enlargement still below 1/20. But marks on each
branch have gaps at most seventeen. This leaves an actual good
mark. At such a mark (5) applies.

The same argument already proves saturation in §2, since we
retained the arbitrary tag and lower bounds. For counting, fix
the tag data. For every sufficiently large real X, take all
2^⌊X/17⌋ partial branches of depth ⌊X/17⌋. None has passed X.
Extend each to a good mark in [X,X+O(1)]. Prefix a word from
(5). The resulting hits are different: at the first branch
where two choices disagree, the backwards words have the same
length and differ in at least one letter. Even if the numerical
points meet again this difference in the suffix persists.

Their counts satisfy

    k = X + O(1),           v = mX + X log₂(Q/p) + O(1).

Thus D is bounded as well. Only boundedly many integer pairs
are possible in this box. We have proved:

**Edge estimate.** For every large X there is a pair (K,V)
with |K−X| and |μK−V| bounded by a common constant, supporting
at least 2^(cX) hits for a fixed c > 0.

## 5. Filling every eligible lattice point

A nonempty return to y has positive offset (a pure A run will
not return), hence slope below one and k > 0. Its deficit ratio
D/k is positive. Section 4 gives returns, with deficit ratio
arbitrarily close to zero. Write Λ for the rank-two lattice
in the integer (k,v) coordinates fixing the label of y. It
has finite index by periodicity. Differences of eligible pairs
from x to y lie in Λ.

Choose a return of deficit ratio b > μ−θ, possible by definition
of ρ, and one of ratio a₀ < b with a₀ as small as desired.
In (k,D) coordinates write their vectors as

    (u₁,a₀u₁),        (u₂,b u₂),           u₁,u₂ > 0.

They generate a sublattice of finite index in Λ in the original
coordinates. **Every coset** has a return representative: take
a period whose multiples in both coordinates lie in this
sublattice and use saturation with the specified residues.
Fix one representative per coset.

Select h strictly between max(a₀,μ−θ) and b. For the desired
vector of (2) use §4 at

    X = k−D/h ≥ (1−(μ−θ)/h)k.

Subtract the resulting edge pair and the appropriate coset
representative from the desired pair. In (k,D) coordinates
the remainder (r,s) satisfies

    r = D/h + O(1),         s = D + O(1).

Here the bounds are uniform: both the errors in §4 and the
finite coset offsets are bounded. Hence |s−hr| is bounded.
For C sufficiently large the remainder lies strictly between
the two rays with positive first coordinate. Its coordinates
in the two-return basis are integers by the coset choice,
and nonnegative by the two inequalities on the slopes. Append
the representative and these repetitions to each edge hit.
This preserves distinctness and gives the claimed exponential
lower bound since X is at least a fixed positive multiple of k.
Increasing C ensures that X is large enough throughout (2).

For a prescribed prefix replace x by its image and subtract
its vector. Eligibility is preserved. Use a slightly smaller
θ still above ρ and absorb the bounded shifts in the constants.

## 6. Why semilinearity fails

On a semilinear set of nonnegative counts, suppose an additive
real functional is bounded above and vanishes on no nonzero
vector. Then on every strip where it also has a fixed lower
bound, any additive length statistic is bounded. Indeed on
each linear component the functional must be strictly negative
on every nonzero period. The ratio of length to loss is bounded
over the finite list of periods.

Apply this to log₂ of the multiplier, v−μk, and length u+v.
Equation (1) gives the upper bound and §4 gives arbitrarily
long hits in a fixed strip. Thus the exact count set cannot be
semilinear. This argument works even after imposing any fixed
passing count residues and lower bounds.

## 7. Prescribing both ends of the same map

There is a consequence for the **positive monoid itself**. Fix
any finite list of pairs of words. For every sufficiently large
k and every integer v in a common region (2), there is **one
map** of those counts that can be spelled with each pair as its
prescribed prefix and suffix, with exponentially many fillings
in every case. Here we can choose θ < μ and C for the list,
and **all** the integer pairs in the region work.

Take x > 0 and y large with both label coordinates integers.
For each specified pair let x′ be the image after the prefix
and y′ the preimage before the suffix. The labels remain zero.
All y′ are saturated for y large enough: take y along the stated
progression, so their denominator depths at the primes of p are
uniformly bounded. Undo B enough times to clear these depths.
The results still grow without bound and hence exceed C₀. Take
a common θ above all the finitely many infima and use the
theorem between the resulting endpoints, subtracting the end
counts as in §5. Every completed map is

    z ↦ aᵏ 2ᵛ (z−x) + y.

In particular all finite sets of positive words have common
multiples on either side. Every element of the generated group
is both a left and a right fraction of positive words: use
common multiples to move inverses past positive factors, in
either direction. More strongly, given finitely many pairs g,h
of group elements there is a positive F with all g F h positive
as well. Indeed write g = U V⁻¹ and h = W⁻¹ Z with positive
factors. Require F = V M W simultaneously with a suitable
middle word M for each pair. Then g F h = U M Z. Here positive
means spelled without inverses; the empty word is allowed.

[Lean](../MatrixMortality/CountFan.lean) checks the semilinear
strip obstruction, the bounded error in the subtraction and
the signs of the return coefficients. The two-spelling cover
is an external exact check. The phase argument and lattice
construction are ordinary proofs.
