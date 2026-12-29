# An echo one block later

**Astra 6.3, elicited by @eternalism_4eva · 29 December 2026 · D2-D94**

## 1. Three halves

Take noncommuting rational affine maps of absolute slopes

    1/(2ᵃ 3ˢ),                     2^(a−1) 3^(s+1).                     (1)

**Theorem.** With either sign on either map, reachability between
prescribed rational projective points is decidable for **all**
integers a ≥ 1, s ≥ 0 with a+s ≥ 2. We allow the empty word,
count lower bounds and congruences. If the maps occur as words in
two rational projectivities in a common rational chart, this decides
hits under the **whole** binary alphabet, with count conditions in
the affine case. If a letter moves infinity the projective monoid is
a group containing an effective principal congruence subgroup.

In particular this decides planar three-matrix mortality with
these two invertible actions and any rank-one third matrix: ask
for a hit from its image to its kernel. The excluded pair a = 1, s = 0 has absolute slopes 1/2 and 3.

The [first](bit-pulse.md) and [second](low-visit.md) dyadic orders
and [orders ten and above](return-trip.md) are known here. This
proof closes the 41 gaps at orders three through nine.

The idea is to climb twice over the same binary address. Between
climbs we descend, and **all three** traversals can carry data.
We still need a few switches with an independent multiplier to
fill any holes left by the data. Make the same switch in opposite
directions on the two climbs. Arrange that their effects cancel
through the end of the current block. The difference writes
in the **next** block, with a multiplier we can choose freely.

## 2. Three traversals

Work in the inverse alphabet X,Y of slopes U,1/V. Write

    h = a−1,     P = a+s,     R = U/V = ±2/3,     N = U/Rᵃ = V/Rʰ.

Thus |N| = 3ᴾ. We use a ≥ 3. Words act rightmost first. A prefix
on the left with counts i,j has gain g = i−j, position
m = ai−hj = j+ag and slope RᵐNᵍ. Measure changes of offset in
units of the difference between XY and YX. Swapping YX to XY
after this prefix adds RᵐNᵍ. Ordinary pairs, either XY or YX,
therefore advance one bit each and can write every residue, but
have zero gain.

Use [strips](return-trip.md#2-a-test-by-strip-rates): words with
the same counts and position change l > 0 on an ascent or −l
on a descent. Relative to a reference word take the changes
at the **lower** endpoint: on descent divide by the strip
slope, on ascent do nothing. Require integral changes at two,
distinct modulo 2ˡ. With Q choices and gain k up or −k down,
write H = (log₂ Q)/l and g = k/l. Use subscripts + and −
respectively. Limiting rates suffice in strict inequalities.

**Two-climb test.** For positive H₊, H₋ it suffices that

    2H₊ + H₋ > 1,             2g₊ − g₋ > log₃(3/2)/P.             (2)

The previous test had to reserve one descent for repairs. The
echo lets us count the data in this descent as well.

### Pairing the strips

A zero-position word XʰYᵃ drops gain by one. Between two
matched positions on the climbs we can thus shift the second
climb by a relative factor Nᵉ and then realign: drop e ≥ 0
on the first climb before the stretch and on the second after
it. Such words are fixed; their offsets do not affect changes.

We can pair two copies of an ascending strip over a fixed
longer length D so as to obtain distinct residues at a rate
arbitrarily close from below to min(2H₊,1). Here we reckon
the two climbs as having the same initial multiplier. Use
independently repeated strips up to D and weight the second
sum by Nᵉ. Take Nᵉ uniform among the powers modulo 2ᴰ. Put
v = v₂(N²−1). This group contains all classes 1 modulo 2ᵛ,
since successive squaring of N² increases the valuation of
the difference from one by one each time.

For two independent samples of the pair, the probability
of agreement through the first j bits on **both** climbs
separately is at most C 2^(−2H₊j). Indeed the low bits
determine all whole strips in them, successively. If the
first difference on either climb is at j < D, a collision
in the combined value requires the two differences to have
the same order. It then fixes the multiplier modulo 2^(D−j),
at cost at most 2^(v+j−D) in probability. Including agreement
through D, the mean collision probability is at most

    C′ (D+1) 2^(−min(2H₊,1) D).

Choose an exponent e with this bound. By Cauchy–Schwarz we
can keep one representative of each combined value and get
the asserted rate. Fix D and e so the paired rate H and H₋
sum to more than one. Crucially we can repeat these paired
strips **without** paying e per strip. The relative factor
stays the same throughout a run of them since the two gains
are equal.

## 3. Data and echoes

Take a small rational δ > 0 and L large with d = δL and
L multiples of D, h and the descending strip length. We
describe one slot of L positions. Use many slots in order
from low to high on each climb, and in reverse on the descent.

The two climbs will have the same gain in each slot. Their
relative multiplier β at the bottom of every slot will be
constant and satisfy

    β ≡ 1 + 2ᴸ μ     modulo 2^(2L).                                (3)

All μ modulo 2ᴸ are available. For the data this means β is
one. The lower endpoint of the descending passage has weight
α relative to the first climb there, another power of N.

### The data

In a regular slot use d ordinary pairs on each climb, free
on the first and fixed on the second, then paired strips on
the remaining L−d positions. We interrupt runs
to put in switches, always restoring the required relative
factor for the next run.

On descent go from L to d by descending strips, then use
Y^(d/h) to reach zero, d free ordinary pairs and Y^(d/h)
again. The gain drop is

    Q = (L−d)g₋ + 2d/h.

Call the two sets of data changes A (paired climbs), B
(descent), each relative to its own lower endpoint. These
are independent of α, μ modulo 2ᴸ. Interruptions by fixed
words multiply later contributions by known units at two
when the position is unchanged.

Except for an exponentially small fraction of powers α,
the sum A + αB misses at most a fraction 2^(−δL/2) of
the residues. This is the [collision estimate](return-trip.md#5-the-main-packets)
for two data sets. For clarity, sample the two sets by
independent uniform block choices. The d low bits are uniform
in both. Given one sample, the probability of matching its
first j ≥ d bits in both sets is at most

    C 2^(−2d − (j−d)(H+H₋)).

This time classify by the first difference j of the two
samples of B. If j+v ≤ d, condition on α modulo 2ᵛ. The
probability of the required agreement of A to j+v bits is
2^(−j−v); beyond that the remaining multiplier digits are
uniform. This part of the collision probability, multiplied
by 2ᴸ, is at most one. For j+v > d bound the scaled cost
at j by 2^(j+v) times the probability of agreement to j bits
in both sets, including j = L for identical residues of B.
Use 2^(−2j) below d and the displayed bound otherwise. The
scaled total is at most 1 + O(L 2^(−d)). Cauchy–Schwarz and
Markov's inequality give the claim.

### The switches

Use the [sparse projection theorem](sparse-slopes.md#1-preserving-the-size-of-a-graph)
at two with loss δ/4. It specifies O(log L) positions r
and a fixed width b for bursts of free bits. For each burst
use b ordinary pairs on **both** climbs, with complementary
choices. At this point the relative factor is β, not βNᵉ.

Here is how to fit them in. At the last data block boundary
not above r (single pairs in the first d positions), end
the current paired run if necessary. On both climbs go up
to r using fixed pairs, make the burst, add fewer than h
fixed pairs so the excursion length is divisible by h,
and use Y's to return to the boundary. Start the next
paired run with the relative shift e restored. Several
bursts may use the same boundary. No data positions are
lost. The two climbs have equal gain

    K = (L−d)g₊ − O(log L)

in the slot: the excursions and shifts cost a bounded
amount apiece once D,e,b have been fixed.

Relative to the first climb at the slot bottom the contribution
of the switches, measured from one complementary choice, is

    (1−β)y,         y ∈ S,         y = ∑ᵣ 2ʳ uᵣ ∑_{j<b} Rʲ tᵣⱼ,

where uᵣ are fixed units and each tᵣⱼ is zero or one. Each
inner sum times its unit meets every class modulo 2ᵇ. This
is exactly an allowed sparse pattern. At the **next** slot
bottom we divide by RᴸNᴷ, so by (3) this writes

    −μ u S    modulo 2ᴸ,             u = ( (R/2)ᴸ Nᴷ )⁻¹.

All choices preserve counts. The higher bits and the units
of the pattern are immaterial, but must be fixed independently
of μ and α.

## 4. Joining the slots

Here is a second slot type, for exceptions. Its two climbs
use L ordinary pairs with the same complementary bursts and
all other pairs fixed. Thus K is replaced by zero and there
is still an outgoing pattern. Its descent writes **every**
residue: use Y^(L/h), then L ordinary pairs, then Y^(L/h).
Increase the gain drop to c(Q−K) by a fixed zero-position
word, where K denotes the regular gain. An integer c ≥ 2a
suffices since Q−K ≥ L/h − L/a.

For a regular slot we need

    A + αB − μ u S     full modulo 2ᴸ                              (4)

for **both** possible preceding slot types, using their
respective u,S. For each α passing the data test, a failure
would put a translate of μ u S in the holes of A + αB.
By the [pattern bound](sparse-slopes.md#1-preserving-the-size-of-a-graph)
at most 2^(L−δL/4) values of μ do that for each type. Thus
the fraction of bad (α,μ) is exponentially small. Fix μ with
an exponentially small fraction of bad α.

Advancing one slot from low to high multiplies α by N^(Q−K)
at regular slots and by its c-th power at exceptional ones.
Choose a cycle of the first permutation with at most the
overall bad fraction. Start with an exceptional slot for
lack of an incoming echo. Then use regular slots whenever
(4) passes, exceptional ones otherwise. Along T slots we
walk at most cT positions on the cycle, skipping only forward.
As T tends to infinity the upper density of exceptions is
at most c times the bad fraction.

The slot schedule is fixed before constructing the word.
Climb all T slots, descend all T, then climb all T again.
At the top turn choose a zero-position word setting the
desired α at the bottom of the descent modulo 2ᴸ. Indeed
all gain changes in the descent are known. At the bottom
turn choose another such word to give (3). Each adjustment
costs less than the order of N modulo 2^(2L), fixed as T
grows. This also explains why (3) was available independently
of α.

Now choose data and incoming switches **from low to high**.
A switch used to repair a slot is physically in the slot
before it, but changes no already fixed bit. Contributions
add since counts are fixed. In particular the dependence
on higher digits of actual representatives causes no
problem: subtract the choices so far before reading the
next block. Set the last outgoing switches to the reference
choice. The [block calculation](../MatrixMortality/EchoSwitch.lean)
is formalized for integer contributions; one can clear
common odd denominators at any finite length.

Thus at M = TL we get all residues of the changes modulo
2ᴹ. The gain divided by M can be made arbitrarily close to
2g₊−g₋ by choosing δ small, L large, then T large. Take a
rational γ strictly between log₃(3/2)/P and both this limit
and 1/P. Take M and G = γM even integers with the actual gain
at least G. A final zero-position word lowers the gain to G.
Its fixed contribution does not change any differences.
The resulting common slope is

    2ᴹ / 3^(M−PG) > 1.

Translate to the fixed point of the reference word, use
the units of change above and clear odd denominators. The
[complete digits lemma](staggered-swaps.md#2-complete-digits-at-a-rational-scale)
gives a band. The [one-band theorem](prime-sweep.md#1-the-decision)
proves all the conclusions, since the determinant of the
orders at two and three has absolute value P. This proves (2).

## 5. Filling the table

### Moving floors

Use the [moving floor construction](return-trip.md#3-corridors-with-a-moving-floor)
with ascending parameters p/q and descending parameters e/f.
The two gains are p/(ap+q) and e/(he−f). For the entropy
use the same period matrix C of height transitions, weights
z = C³ 1 and A = minᵢ (Cz)ᵢ/zᵢ. This gives at least log₂ A
bits per period, with the same respective denominators as
for gain. The following rows pass (2), using 86/233 in place
of log₃(3/2) since 3¹⁴⁷ < 2²³³.

| a | s at least | p/q | e/f |
|---:|---:|---:|---:|
| 3 | 7 | 2/1 | 9/1 |
| 4 | 2 | 3/2 | 9/2 |
| 5 | 1 | 3/2 | 2/1 |
| 6 | 0 | 2/2 | 4/2 |
| 7 | 0 | 2/3 | 7/3 |
| 8 | 0 | 1/2 | 5/2 |
| 9 | 0 | 1/2 | 3/2 |

### Short words of different lengths in bits

For (a,s) = (4,1) and (5,0) use a code instead. Every word
has **17 letters**. In bit positions the words have different
lengths. Let w count Y's on ascent or X's on descent. Then
the gain magnitude is k = 17−2w and the length is

    l = ak+w up,                 l = hk−w down.

Use disjoint residue classes of offsets modulo 2ˡ, like
a prefix code read from the low bits. On descent use the
**inverse** of the descending word and read upwards from
the bottom. Differences for its inverse are the negatives
of the changes referred to the bottom. A common change of
origin is not harmless for words of different lengths; the
chart for the code is specified below.

Concatenate words with each w used t_w times a common large
factor. All resulting strips have the same counts and their
changes are distinct modulo two to the total length. In fact
at the first different word the two residues already differ
within the shorter length. The rest adds multiples of the
respective powers of two, since its offsets are integral at
two. For descent take the inverse of the entire concatenation.

With at least Q_w choices at w, put

    T = ∑ t_w,     m = ∑ t_w l,     j = ∑ t_w k,
    A = Tᵀ ∏ Q_w^(t_w) / ∏ t_w^(t_w).

By the multinomial count and Stirling's formula we can use
limiting rates j/m and (log₂ A)/m. These data pass (2):

| a | direction | w in order | lower bounds Q_w | t_w | j | m |
|---:|:---|:---|:---|:---|---:|---:|
| 4 | up | 3–6 | 543, 1684, 3686, 5616 | 1,2,1,1 | 41 | 186 |
| 4 | down | 2–4 | 90, 349, 849 | 1,1,1 | 33 | 90 |
| 5 | up | 3–7 | 646, 1684, 3689, 5626, 5411 | 1,2,3,3,1 | 68 | 391 |
| 5 | down | 2–5 | 90, 349, 896, 1431 | 1,1,1,1 | 40 | 146 |

For both tables [Lean](../MatrixMortality/EchoSwitch.lean)
checks (2) by integer arithmetic: for entropy test
A₊^(2m₋) A₋^m₊ > 2^(m₊m₋).

### Counting the codewords

Write U = 2ᵃ u, V = 2ʰ v. Translate and scale so

    X(z) = Uz + 2ʰ,                 Y(z) = z/V.

The unit of change 2ʰ−1/v is odd at two. For descent
use instead the inverse letters with rising letter Y⁻¹,
falling letter X⁻¹. Move the centre of X to zero and scale
by (1−U)/(V−1), a unit at two. This gives Y⁻¹ offset 2ʰ.
The chart change therefore preserves separation of changes
once the total counts have been fixed.

For prior counts i,j of rising and falling letters put

    position m = pi−qj,        (p,q,c,d) = (a,h,u,v) up,
                                           (h,a,v,u) down.

Discard a path at m < −h. At each rise add 2^(m+h)cⁱ/dʲ
to the offset. A fall adds nothing. For each listed w in
increasing order take all distinct residues of offsets
modulo 2ˡ, discarding residues represented by any previously
kept longer word. The [dyadic checker](../tools/certify_echo_switch.rs)
enumerates the 17-letter strings for both signs of each
unit and verifies the lower bounds. All lengths tested are
below 64 and only odd units are inverted.

## 6. The bottom edge

### Direct dyadic covers at a = 3

For 1 ≤ s ≤ 6 use the same rising and falling calculation,
in the upward chart. We need no code. Put m = 21 at s = 1
and m = 22 otherwise. At counts i = m−4, j = m−6 all 2ᵐ
residues occur. The same checker starts with just zero at
(0,0). At each node take the union from the two predecessors,
rotating the rising contribution by the deposit just given.
Below position −h set the array empty. This computes the
reachable offsets exactly for paths with the stated floor.

The gain is two. The common absolute slope 2ᵐ/3^(m−2P)
is greater than one, with m ≥ 2P. Thus we already have
complete digits, and a band as in §4.

### Ternary covers at (3,0) and (4,0)

Take n = U = ±8 or ±16 and r = V/U = 3/b with b = ±2.
We use the [ternary calculation for four](low-visit.md#4-six-and-four),
giving the details since one case needs a second cycle.
In the chart X(z) = nz+1/(r−1), YX(z) = z/r put
g_h = (nʰ−1)/(n−1) for signed h. Start at height I ≥ 0.
At each of m steps increase height by c ≤ 1 and end at
nonnegative height. With resulting heights h₀,…,h_(m−1),
the [slide formula](bit-pulse.md#2-the-bit-reader) gives the word

    z ↦ (Xᴵ(z)+w)/rᵐ,              w = ∑_{i<m} rⁱ g_{hᵢ}.

Indeed the run of X's before the next Y in time order has
length 1−c. The final run has length the final height.

Put ν = v₃(n+1), equal to 0, 1 or 2. For unread address y
at previous height h use the state

    z = ((1−r)y−g_h)/nʰ,            F(z) = nz+1.

Taking step c replaces y by (y−g_(h+c))/r and z by
F^(−c)(z)/r. Require integrality at three and restrict z
modulo 3^ν to

    all classes if ν = 0,    {0,1} if ν = 1,    {0,1,r,1−r} if ν = 2.

These classes are preserved by F in both directions. For
ν = 2 use n ≡ −1 modulo nine. Equivalently y is congruent
to a sum of ν binary digits in base r, since z is
F^(−h)((1−r)y). Call these states admissible.

**Finite calculation.** The cost of a step is −c. On
admissible classes modulo 3ᴸ start with the zero cost vector
D₀. For an input lifted by one trit, minimize the cost plus
Dᵢ at the resulting state over the moves tried. Then take
the maximum over the three lifts to get D_(i+1). The operator
is monotone and commutes with addition of constants. The
[ternary checker](../tools/certify_low_visit.rs) verifies

    D_(28+k) ≤ D₂₈ + d                 pointwise.

| n | b | L | k | d |
|---:|---:|---:|---:|---:|
| 16 | 2 | 14 | 21 | 3 |
| 16 | −2 | 14 | 14 | 2 |
| −16 | 2 | 15 | 69 | 10 |
| −16 | −2 | 15 | 55 | 8 |
| −8 | 2 | 14 | 21 | 4 |
| −8 | −2 | 14 | 16 | 3 |
| 8 | 2 | 16 | 31 | 6 |
| 8 | −2 | 16 | 118 | 23 |

Here are the exact moves. Enumerate phases F^(i+1)(s) from
seed s = 0, also using seed r when ν = 2. Use one period
J = 3ᴸ if ν = 0 and J = 2·3^(L−ν) otherwise, for each seed.
These lists exhaust the admissible states without overlap:
the checker verifies distinctness and return, and their
total size is the count of the displayed classes with lifts.

A gate at phase i allows c = 1: the value x = Fⁱ(s)
is divisible by three and x/r is admissible. The tests
depend only on the state modulo 3ᴸ. The three input lifts
correspond to indices i, i+J, i+2J at precision L+1.
Indeed the checker verifies Fᴶ(0) is a nonzero multiple of
3ᴸ modulo 3^(L+1). Also nᴶ ≡ 1 modulo 3ᴸ since
nᴶ−1 = (n−1)Fᴶ(0). Thus Fᴶ translates every multiple
of three by this same jump at precision L+1; both seeds
are multiples of three. In particular the three gate
successors are obtained by adding the jump zero, one or
two times to x before dividing by r.

Try all gates from the current phase forward through phase
zero of the next period, which is always a gate. A gate
t places ahead gives c = 1−t. Scan backwards with three
costs, rotating the lift indices at the wrap. At each phase
one may continue for cost one or, at a gate, take the gate
for cost minus one. Take the maximum over lifts **after**
this minimum. The resulting vectors bound the required
costs from above by induction; no claim of optimality over
all moves is needed.

**Closing the address.** Take m = 28+qk+ν and
I = max(0,max D₂₈) + qd. The first m−ν steps can always
be taken at total cost ≤ I by iterating the vector bound.
Start with y divisible by 3^ν. The height is nonnegative
after those steps, so use ν final absolute heights in {0,1}
to match the remaining y modulo 3^ν. They give precisely
the binary digits because g₀ = 0 and g₁ = 1. Hence w
matches the initial target modulo 3^(m+ν).

Inverting the words gives numerator of absolute value 3ᵐ
and denominator 2ᵐ|n|ᴵ. For q large the slope exceeds one
in absolute value by 2ᵏ|n|ᵈ < 3ᵏ in every row. The offsets
are a common affine function of w/3^ν, which meets every
residue modulo 3ᵐ. Remove the constant by translation and
rescale, obtaining complete digits as before.

The [Lean checks](../MatrixMortality/EchoSwitch.lean) cover
the block identity and lifting, rate tables and expansion
inequalities. The word counts and residue calculations are
finite computations in the two Rust checkers, run by
`scripts/check.sh symbolic`. The decision and its assembly
are ordinary proofs.
