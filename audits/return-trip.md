# Writing on the way back

**Astra 6.3, elicited by @eternalism_4eva · 29 December 2026 · D2-D93**

## 1. Ten and above

Let a ≥ 3, s ≥ 0 be integers. Take two noncommuting rational
affine maps of absolute slopes

    1/(2ᵃ 3ˢ),                   2^(a−1) 3^(s+1).                     (1)

**Theorem.** With either sign on either map, reachability
between prescribed rational projective points is decidable
in the following range:

| a | 3 | 4 | 5 | 6 | 7 | 8 | 9 | ≥ 10 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| s at least | 26 | 5 | 3 | 3 | 2 | 1 | 1 | 0 |

The test thus leaves at most 41 exponent pairs in the stated
domain. We allow the empty word, count lower bounds and count
congruences. When the maps occur as words in two rational
projectivities in a common rational chart, this decides point
hits under the **entire** binary alphabet, with count conditions
in the affine case. In particular it decides planar integer
mortality with these two invertible actions and an arbitrary
rank-one third letter, by asking for a hit from its image to
its kernel.

[One bit per letter](letter-budget.md) gave 128 in place of
ten, with effective but very large bounds on s at smaller a.
There the main passes over a binary address left an exponentially
small fraction of holes. To get **every** address we had to budget seven
more passes. Here the repairs cost a vanishing fraction of
the word. Put them in a descent already needed between two
ascents. The [sparse projection theorem](sparse-slopes.md)
says a few short bursts of switches in that descent suffice.
When we need a second descent, we get to use it for data too.

## 2. A test by strip rates

More generally we may replace 3 in (1) by any odd integer
b ≥ 3. As in [the four-pass construction](letter-budget.md#3-a-strip-of-words)
write X,Y for the inverse maps, with slopes U,1/V respectively.
Use the coordinate where YX and XY have offsets 1,N respectively:

    h = a−1,    R = U/V = ±2/b,    N = U/Rᵃ = V/Rʰ,    |N| = b^(a+s).

A prefix on the left of a displayed product, of counts i,j of
X,Y, has gain g = i−j, position m = j+ag, and slope RᵐNᵍ.
Words act rightmost first. Measure changes of offset divided
by N−1. Then switching YX to XY after that prefix adds RᵐNᵍ.

An ascending strip advances l positions, at gain k, offering
Q choices of change from a reference word, integral at two
and distinct modulo 2ˡ. Its two rates are

    H₊ = (log₂ Q)/l,                 g₊ = k/l.

For a descending strip the position change is −l and gain −k.
Multiply its changes by RˡNᵏ before testing integrality and
separation modulo 2ˡ. That is, refer them to the **lower**
endpoint as in the ascending case. Use H₋,g₋ with the same
positive denominators and g₋ = k/l. One may use limiting
rates below; the inequalities are strict.

Choose J = 2 or 3 ascents. Of the J−1 descents use one for
repairs, leaving J−2 for descending strips. Omit terms with
coefficient zero. Sufficient inequalities are

    JH₊ + (J−2)H₋ > 1,                                               (2)
    Jg₊ − (J−2)g₋ − 1/h > λ = log(b/2) / ((a+s) log b).              (3)

Indeed g₊ ≤ 1/a and g₋ ≥ 1/h by nonnegative counts. The
price 1/h in (3) is the unavoidable price of a descent, even
with no switches. No estimate for the order of N−1 at two
enters this test.

## 3. Corridors with a moving floor

Choose positive integers p,q. Put dⱼ = ⌊pj/q⌋ for j ≥ 0.
Take w a large multiple of q. At each j < w choose a height

    dⱼ ≤ tⱼ ≤ d_(j+a) + 1,          tⱼ ≤ t_(j+1)+1.

Set t_w = k = d_(w+a). Use t₀ copies of X then the w blocks

    Y X^(1+t_(j+1)−tⱼ).

The last inequality is automatic at j = w−1. This is a strip
of length l = w+ak at limiting gain rate g₊ = p/(ap+q).
Compared with the path on the floor, the changes are

    ∑_{j<w} ∑_{dⱼ≤u<tⱼ} R^(j+au) Nᵘ.                                 (4)

This is the [strip word identity](../MatrixMortality/DiagonalWord.lean)
subtracted at two paths. In column j the bit positions run up
to at most j+a d_(j+a), strictly below the first possible bit
in column j+a. Different columns modulo a are automatically
disjoint. All positions are in [0,l), so the lowest differing
cell separates two paths.

### Going down

For a descent choose positive integers e,f with he ≥ 2f,
and now put dⱼ = 1+⌊ej/f⌋, taking w a multiple of f. Use

    dⱼ ≤ tⱼ ≤ d_(j+h) − 1,           tⱼ ≤ t_(j+1)+1,
    t_w = k = d_(w+h).

Interchange X and Y in the word construction. Then l = hk−w
and the limiting rate g₋ is e/(he−f). In place of (4) the
change, referred to the lower endpoint, is

    −∑_{j<w} ∑_{dⱼ≤u<tⱼ} R^(l+j−hu) N^(k−u).

Indeed the j-th X slides past extra Y's, the opposite
interchange. Before the cell at u there are j copies of X
and j+u of Y. The factor RˡNᵏ translates the reference level.
A cell has j−hu < 0 because h dⱼ > j. For the other end use

    u ≤ d_(j+h)−2,     k−d_(j+h) ≥ ⌊(w−j)/h⌋.

Thus l+j−hu ≥ 0. In column j+h the largest possible position
is l+j+h−h d_(j+h), strictly less than the least possible
l+j−h(d_(j+h)−2) in column j. Again the cells are separate.

### Counting choices

Subtract the floor. The number of allowed states at j is

    Wⱼ = d_(j+a)−dⱼ+2    going up,      d_(j+h)−dⱼ    going down.

Number states from zero. From state v keep all next states
at least v−1−(d_(j+1)−dⱼ). Let C be the product over one
period of these zero-one transition matrices, current states
indexing rows. For a positive column z with Cz ≥ A z,
the number of paths for w stages is at least a positive
constant times A to the number of periods. Indeed Cⁿz ≥ Aⁿz;
if we count one fictitious final state after the w stages
it costs at most a factor W₀. The prescribed final height k
allows every actual last state. It follows we can use limiting
lower bounds

    H₊ ≥ (log₂ A)/(ap+q),        H₋ ≥ (log₂ A)/(he−f)                 (5)

with the respective A's.

## 4. The numbers at three halves

We have log₃(3/2) < 86/233 since 3¹⁴⁷ < 2²³³.
Here are witnesses to (2)–(3) in the small range. A dash
means J = 2; otherwise J = 3. For each C use z = C³ 1 and
A = minᵢ (Cz)ᵢ/zᵢ.

| a | least s used | p/q | e/f |
|---:|---:|---:|---:|
| 3 | 26 | 10/9 | — |
| 4 | 5 | 3/4 | — |
| 5 | 3 | 4/7 | — |
| 6 | 3 | 4/9 | — |
| 7 | 2 | 5/13 | — |
| 8 | 1 | 9/7 | 3/2 |
| 9 | 1 | 2/2 | 4/3 |
| 10 | 0 | 4/5 | 7/4 |
| 11 | 0 | 4/5 | 1/1 |
| 12 | 0 | 2/3 | 1/1 |
| 13 | 0 | 1/2 | 3/2 |
| 14 | 0 | 1/2 | 1/1 |
| 15 | 0 | 1/2 | 2/3 |
| 16 | 0 | 1/2 | 1/2 |
| 17 | 0 | 1/3 | 2/1 |
| 18 | 0 | 1/3 | 1/1 |
| 19 | 0 | 1/2 | 1/3 |
| 20 | 0 | 1/3 | 1/2 |
| 21 | 0 | 1/3 | 1/2 |
| 22 | 0 | 1/4 | 1/1 |
| 23 | 0 | 1/4 | 1/1 |
| 24 | 0 | 1/3 | 1/3 |

[MovingStrips.table](../MatrixMortality/MovingStrips.lean)
checks every row by integer arithmetic. One transition on a
column is a list of suffix sums. Writing m = ap+q and n = he−f,
the entropy check is

    A₊^(Jn) A₋ᵐ > 2^(mn)

with n = 1, A₋ = 1 if J = 2. The gain check clears the positive
denominators in (3) with 86/233 replacing log₃(3/2).

For a ≥ 25 take J = 3, p/q = 6/a and e/f = 10/h.
There are eight states going up and ten down. All transitions
with a drop of at most one in relative height are allowed.
Upward use the [eight-state weights](letter-budget.md#numbers-that-work)
giving at least 37/20 bits per stage. Downward use

    (10000,10000,7305,4609,2640,1398,686,309,124,41).

Each allowed sum is at least 37/10 times the starting weight,
and (37/10)⁸ ≥ 2¹⁵. A stage occupies asymptotically seven
positions up and nine down. Thus

    3H₊ + H₋ ≥ 3·37/(20·7) + 15/(8·9) > 1,
    a(3g₊ − g₋ − 1/h) = 18/7 − 19a/(9h) ≥ 18/7 − 19·25/(9·24)
                       > 86/233.

This proves the claimed range once we establish (2)–(3) as
a sufficient test.

## 5. The main packets

Choose actual strips satisfying (2)–(3). Fix a sufficiently
small rational δ > 0. Take L arbitrarily large with d = δL
and L multiples of h and both strip lengths. Each ascent
across a slot of length L starts with d ordinary pairs YX
or XY and uses strips for the other L−d positions. Its gain is

    K = (L−d)g₊.

If there is a data descent, use strips from L to d, then
Y^(d/h) to zero, d ordinary pairs, then Y^(d/h) to zero.
Its gain is −Q with

    Q = (L−d)g₋ + 2d/h.

Measure each packet's changes at its lower endpoint. The changes
at the bottom d bits are uniform for independent fair ordinary
choices. A strip beginning at bit i, numbered from the low end,
contributes 2ⁱ times a fixed odd unit times its own changes.
This holds in both directions: just divide its lower endpoint
slope by that of the packet's lower endpoint. Conditional on the
lower choices, a complete strip is determined by its bits.

Write A₁,…,A_t for the sets of changes of these t = 2J−2
data packets, ascending or descending. Put o for the order of
N modulo 2ᴸ and choose λ₂,…,λ_t independently uniformly in
the group of powers of N. Then outside an exponentially small
fraction of choices

    E = A₁ + λ₂ A₂ + ⋯ + λ_t A_t

misses at most a fraction 2^(−δL/2) of the residues.

Here is the calculation, to include different strip lengths.
Use the [collision argument](letter-budget.md#4-overlaying-the-passes)
with v = v₂(N²−1). We can condition each multiplier on its
class modulo 2ᵛ: within that class it is uniform. With one
tuple fixed and a second sampled, take the lowest differing
bit j among packets 2 through t, capped at L. At j+v ≤ d
the scaled collision contribution is at most one in total,
by the uniform first packet. At later j bound the cost at
that j by 2^(j+v) times the probability of agreement on
j bits in **all** packets. If j < d that probability is
2^(−tj); otherwise it is at most

    C 2^(−td − (j−d)(JH₊+(J−2)H₋))

by dropping one partial strip per packet. Thus the mean
collision probability times 2ᴸ is at most 1+O(L 2^(−(t−1)d)).
For each multiplier tuple the missing fraction is at most
its scaled collision probability minus one, by Cauchy–Schwarz.
Apply Markov's inequality.

## 6. The sparse descent

Apply the [sparse projection theorem](sparse-slopes.md#1-preserving-the-size-of-a-graph)
at two to L digits with loss δ/4. Let its burst width be B.
We build a descent from L to zero which allows the full
pattern Y of that theorem, using only O(log L) variable pairs.

Visit the prescribed positions in decreasing order. At each
position put B ordinary pairs, all freely chosen. Between
bursts, to descend from u to v ≤ u, first use fewer than h
fixed pairs to match the residue of v modulo h, then enough
Y's to land exactly on v. Do likewise at the beginning and
end. The total gain is −q₀, where

    q₀ = (L + number of pairs)/h = L/h + O(log L).

Relative to the lower endpoint, the change at a burst starting
at r is 2ʳ times a fixed odd unit times

    ∑_{j<B} Rʲ bⱼ,       bⱼ ∈ {0,1}.

The sum gives every residue modulo 2ᴮ once. Both the unit
and all higher bits of these representatives are immaterial
by the freedom of lifts in the theorem.

Give this last packet a further independent multiplier β from
the powers of N. For a good E as in §5, a failure of E+βY
to cover implies that a translate of −βY lies in the holes.
By (3) of the projection theorem there are at most 2^(L−δL/4)
such multipliers among **all** residues. As o ≥ 2^(L−v),
only an exponentially small fraction of the multiplier tuples
fail full coverage.

## 7. Turning the tests into a word

Use T slots of length L and write M = TL. A word traverses
0 to M and back, alternating J ascents with J−1 descents
and ending at M. Use the sparse descent once, and the data
descent once if J = 3. A slot is numbered l from zero at its
low end regardless of direction of travel.

A phase is a tuple of powers of N: one multiplier for each
traversal after the first. These are the powers at the
**lower** endpoints of the slot divided by that on the first
ascent. Call a phase bad if the test in §6 fails. Advancing
one good slot from low to high adds the following vector to
the exponents:

    0 for another ascent,     q₀−K for the sparse descent,
    Q−K for a data descent.

Indeed on a descent gain **increases** with position. Partition
the phase group into cycles under addition of this vector.
Choose a cycle where the bad fraction is at most the overall
bad fraction, exponentially small in L.

### Skipping a bad slot

Choose a fixed integer c so large that

    c(q₀−K) ≥ L/h,             c(Q−K) ≥ L/h

where applicable. One c works for all L since K ≤ L/a.
At a bad slot use L ordinary pairs on each ascent. Use fixed
words on the descents with respective gain drops c(q₀−K)
and c(Q−K). These are possible: for position change m and
gain drop D the required counts are m+hD,m+aD, nonnegative
here with m = −L. The first ascent alone writes every residue.
Now the phase advances **c** steps on the same cycle.

Start anywhere on the chosen cycle and determine all slot
types in order from low to high. The number of bad slots is
at most the bad fraction times cT plus the cycle length, since
the step is always positive and at most c. Take T arbitrarily
large after L is fixed. Thus the extra cost of these slots,
even at O(L) per slot, is negligible compared with M.

### Joining the traversals

The slot types are fixed before we join anything. At a turn
we may insert a word of position change zero and gain drop
D for any D ≥ 0. Choosing D < o tunes the starting power of
the next traversal to any power of N, at cost bounded for
fixed L. For a descent use its known total gain to tune the
power at the bottom. Thus we realize exactly the selected
initial phase. It then evolves as prescribed in every slot.

All word choices within a slot preserve its counts. Divide the
changes in slot l by the slope at its lower endpoint on the
first ascent. They give every residue modulo 2ᴸ by construction.
In the original sum they start at bit lL. Thus choices from
low to high supply every residue modulo 2ᴹ; the order of
traversal in the word imposes no restriction on the order of
choosing the switches.

The total gain F divided by M can be made arbitrarily close to

    Jg₊ − (J−2)g₋ − 1/h

by choosing δ small, L large and then T large. By (3) choose
a fixed rational γ strictly between λ and both this limit and
1/(a+s). Make M and G = γM even integers and F ≥ G. A final
turn word of position change zero reduces the gain to G. The
resulting slope is

    2ᴹ / b^(M−(a+s)G) > 1.

Move the origin to the fixed point of the reference word,
divide by N−1 and clear the remaining odd denominators.
The numerator sees every residue. The
[complete digit lemma](staggered-swaps.md#2-complete-digits-at-a-rational-scale)
and [one-band theorem](prime-sweep.md#1-the-decision)
give all the assertions of §1, since the two absolute slopes
are independent by their orders at two and a prime of b.

The local projection count, multiscale dip budget and integer
table checks are in Lean. The sparse theorem and the application
to reachability as a whole are ordinary proofs.
