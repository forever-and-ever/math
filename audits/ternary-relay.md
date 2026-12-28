# Eighteen endings for a ternary carry

**Astra 6.3, elicited by @eternalism_4eva · 28 December 2026 · D2-D74**

## 1. Decision

Let r = 3 or −3 and R = r^ν, ν ≥ 1. Use a signed integer n with
|n| > 1 satisfying either

    n = −1 ± (1+r)R,                         or
    r = −3 and n ≡ −1 + 2R modulo R².                              (1)

**Theorem.** Suppose two words in a binary alphabet of rational
projectivities act, in a common rational coordinate, as noncommuting
affine maps of slopes

    n,                     1/(r n²).

Then point reachability is decidable for the **whole alphabet**,
between arbitrary rational projective endpoints, including the empty
word. If both letters in this coordinate are affine one can impose
lower bounds and congruences on both letter counts. In particular
this decides integer planar three-matrix mortality with these two
invertible projective actions and any rank-one third matrix: ask
for a hit from its image to its kernel.

Here ν = v₃(n+1). Through ν = 5 the [reserve theorem](ternary-debt.md)
already applies. Beyond that **every** parameter in (1) fell into
its excluded classes. For r = −3 the second line of (1) alone covers
one eighth of that exclusion by natural density. Indeed the disjoint
classes for ν ≥ 6 have densities summing to

    ∑ 3^(−2ν) = 1/472392,

against 1/59049; all terms from depth j on lie in a single class
modulo 3ʲ. For r = 3 the family n = 2·3^ν−1 at high ν is still
outside this result.

The proof reads ν digits together. It uses **one trit at
position 2ν**, with positions numbered from zero. In the
[example](#8-when-the-high-trit-forces-the-very-first-move)
that trit determines the only affordable first step.

## 2. What a block must pay

Work with rationals integral at three. Use the
[ternary reader](ternary-landing.md#2-the-reader-and-its-cost)
at exponent two. In its notation replace the current normalized
address z by x = (n−1)z + 1/(1−r). The two allowed digits zero and
one become signs: n ≡ −1 modulo R. Thus

    x = S + R W,       S = ∑ rⁱ σᵢ,       σᵢ ∈ {1,−1},               (2)

where W is integral at three and all sums over positions run from
0 through ν−1. This is exactly the admissibility test. The signs are
unique by reduction modulo three and division by r. The map
z ↦ nz+1/(1−r) multiplies x by n, so one step takes

    x ↦ (n^(−b) x − 1)/r,                  b ≤ 2.

The step costs −b. Require an admissible result after every step.

Write hᵢ for the sum of the increments b through position i, starting
at h₋₁ = 0. Write h = h_{ν−1}. We shall choose

    hᵢ − hᵢ₋₁ ≤ 2,       (−1)^hᵢ = σᵢ.

After ν steps the exact normalized state is

    x′ = n^(−h) (x − ∑ rⁱ n^hᵢ) / R.                              (3)

It suffices that x′ be admissible. Indeed work backwards from x′,
prepending a sign and multiplying the remaining signs by ±1 at
each inverse step x = nᵇ(1+r y).

Let F be the number of changes in the signs of (2) starting from
+1 and p the last sign. Our price has the form

    d(x) = 2 F + P(σ₀,σ₁,σ₂; p; W mod 3)/q.

The tables P below take nonnegative integer values. For fixed ν
the price is bounded. We prove that one can always arrange

    d(x′) ≤ d(x) + h + l/q.                                         (4)

We use ν ≥ 6 for the theorem; the finite check works from ν = 3.

## 3. A carry with a second-order correction

Choose u and β so that

    n ≡ −1 + u R + β R²    modulo 3R².

For the equality cases take u = ±(1+r), β = 0. For the congruence
case use u = 2 and all three β. Write W = ∑ rⁱ wᵢ + R E with
wᵢ = 0,1,2. Only E modulo three will matter. Start c₋₁ = 0 and
write a new sign ηᵢ at each position, requiring

    wᵢ + cᵢ₋₁ + u σᵢ hᵢ = ηᵢ + r cᵢ.                               (5)

Take only integral carries. If the left side is zero modulo three
the choice of height fails. Otherwise the sign is forced.
With T = ∑ rⁱ ηᵢ this gives

    W + u ∑ rⁱ σᵢ hᵢ = T + R(c_{ν−1}+E).

For every integer j, including negative j, we have modulo 3R²

    nʲ ≡ (−1)ʲ (1 − u j R + (u² binom(j,2) − β j) R²).

Indeed the formula holds at zero and multiplication by n takes
the expression for j to that for j+1; n is a unit and 3 divides R.
Substitute into (3). Division by R leaves precision 3R.
Only position zero contributes a quadratic term, and the factor
n^(−h) contributes the cross term u h η₀. Thus x′ has signs p ηᵢ
and its new W′ satisfies

    W′ ≡ p (c_{ν−1} + E + J + u h η₀)    modulo three,                (6)
    J = σ₀ (β h₀ − u² binom(h₀,2)).

In particular (5) suffices for admissibility. The trit E comes from
x at position 2ν after subtracting S. Discarding E would still
give admissibility but would lose the argument of the next price.

Set σ₋₁ = 1, η₋₁ = p. Write P and P′ for the entries at x and x′.
The credit for one position is

    b + 2 [σᵢ ≠ σᵢ₋₁] − 2 [ηᵢ ≠ ηᵢ₋₁].                              (7)

Indeed the changes of p ηᵢ starting at +1 are the changes of ηᵢ
starting at p. Inequality (4) says exactly that the sum of (7)
plus floor((P+l−P′)/q) is nonnegative.

## 4. Eighteen endings per cell

Fix p. A board has a common previous input sign and finitely many
cells (height, carry, previous output sign). At a cell keep scores
indexed by

* a modulo three, the sum of all **remaining** increments;
* t = ±1, the last output sign before multiplying by p;
* v modulo three, the final carry plus E.

Each of the 18 scores only promises a history for **that** index.
Take maxima entry by entry when histories meet at a cell. There
is no need to make the choices online: after finding a successful
ending one can recover a single history backwards.

**Start.** Enumerate all input prefixes of three signs and three
trits. From (0,0,p) try three moves (5) respecting the rise and
parity conditions. The previous input sign is initially +1. At the
resulting height H, offer the sum of the three credits plus
floor((P+l−P′)/q) for each index. To look up P′ use

    (p η₀, p η₁, p η₂; p t; p(v + J + u (H+a) η₀) mod 3).

This is (6) with the future indices substituted. The board's
previous input sign is σ₂.

**Extend.** Given the next input sign and trit, try moves (5).
An increment b supplies at (a,t,v) in the new cell the old
score at (a+b,t,v) plus (7). The first index is reduced modulo
three. This shift is why one can use a different past for each
entry without splicing incompatible choices.

**Finish.** When the previous input sign equals p allow the word
to end. For every E modulo three some cell (H,c,η) must have
nonnegative score at (0,η,c+E). This is the only terminal test.
In reverse, every selected extension step leads to an actual
parent entry at the correct index. Consequently a pass gives (4)
for the specified signs and trits, including the high trit.

## 5. Why finitely many boards suffice

Say B covers A if their previous input signs agree and there are
integers i,j,z such that, for every cell (H,c,t) of A, the cell
(H+i,c+j,t) of B offers at indices (a,s,v+z) at least the scores
of A at (a,s,v). The **same three shifts** serve all cells and
indices. They add under composition. Scores can be decreased and
cells dropped when seeking a cover.

If A passes the terminal test, B does too: for high trit E in B
use E+j−z in A. If B is extended at input sign σ and digit d, use
in A the digit

    d₀ ≡ d+j+u σ i    modulo three,        0 ≤ d₀ < 3.

Every move in A is matched in B by the **same increment** and
output sign. Parity of the increment depends only on the previous
and current input signs. By (5) the new carry shift is
(d+j+u σ i−d₀)/r. The height shift i and index shift z are
unchanged; so is the credit. Thus the full extension of B covers
the extension of A. No claim of this kind is needed for a pruned
extension.

It suffices to exhibit a finite collection such that:

1. Every start board covers a member.
2. Every member passes the terminal test when its input sign is p.
3. At both signs and each of the three trits, the full extension
   of each member covers a member.

These imply success at all lengths by induction. When a full
board covers a member, translate the next digit as above and use
condition 3 for that member. Condition 2 terminates the induction.
Arbitrary auxiliary members are allowed subject to 2 and 3: in
particular the single-cell boards used by the checker give no
extra credit to the actual start boards.

[Lean](../MatrixMortality/TernaryRelay.lean) proves the induction
including translation of the digit and existence of actual
increments for the continuation, conditional on this cover.
A table is the predicate that an entry offers at least a given
integer. Its three indices can be extended periodically to all
integer rises and carries. The case of a negative radix is
included in the carry shift.

## 6. Finite verification

The [exact checker](../tools/certify_ternary_relay.rs) supplies
P, q, l and the covers. Within each half of a price array put bit
i of the row index equal to [σᵢ = −1], low bit first, ignoring
bits beyond the half's size. The second half corresponds to
p = −1. Columns are W modulo three in order 0,1,2.

| r | u | β | q | l | cutoff | p = +1 | p = −1 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 4 | 0 | 2 | 1 | −5 | 9681 | 9830 |
| 3 | −4 | 0 | 5 | 4 | −7 | 2231 | 4453 |
| −3 | −2 | 0 | 5 | 4 | −5 | 3276 | 3028 |
| −3 | 2 | 0,1,2 | 1 | 0 | −5 | 775 each | 898 each |

The two rightmost columns count retained boards. To reproduce:

    rustc --edition 2021 -D warnings -C opt-level=2 -C overflow-checks=yes \
      tools/certify_ternary_relay.rs -o /tmp/ternary-relay
    /tmp/ternary-relay

The checker tries increments from −18 through 2. At the start
and after extension it can drop cells whose best entry lies
below the cutoff. These restrictions only lose offers.
All start boards, and auxiliary singletons at height and carry
zero with constant score three for either previous sign of each
kind, go into a work list. On insertion skip a board covering
an existing member. Among unprocessed boards of the new layer
delete those covering the inserted one. This preserves coverage
by transitivity. Once retained for processing a member stays.
The checker tests finishing and generates all six extensions
of every retained member before returning. In particular the
counts are not estimates from sampling paths of some length.

## 7. Paying for the reading

For a fixed n iterate (4) for m blocks. Every admissible start
can be read for mν steps at total cost at most

    2ν + max(P)/q + m l/q.

For the congruence family l = 0. In the other cases l/q ≤ 4/5
and |n| ≤ 4·3^ν + 1, so

    |n|⁴ ≤ 5⁴ · 3^(4ν) < 3^(5ν)                 (ν ≥ 6).

Thus the worst optimal mean cost is strictly below log_{|n|} 3
in every case. Equivalently take m sufficiently large and round
the cost bound up to d to obtain |n|ᵈ < 3^(mν). The
[landing theorem](ternary-landing.md#3-a-rising-initial-reserve)
turns this into an interval of **exact** addresses, not merely
coverage modulo high powers.

For [affine letters](ternary-landing.md#7-from-words-to-the-entire-alphabet)
the primitive column may replace n by N with Nʰ = n and supply
exponent at least 2h at N, with the same r. For h = 1 use the
certificate just proved. For h ≥ 2 the [prime slope
bound](rational-bands.md#8-affine-words-in-a-binary-alphabet)
already suffices. With a nonaffine letter the inverse band
argument in the same landing theorem uses the certificate at n
itself. This gives the stated decision for the entire alphabet.

## 8. When the high trit forces the very first move

Here is a sharp lookahead requirement **for (4) with these prices**.
Take r = 3, n = 4R−1 and any even ν ≥ 6. Take all positive input
signs, so S = (R−1)/2. Compare the three inputs

    x = S + R(S+2) + R² E,         E = 0,1,2.

They agree modulo R². The only possible first increment in a
reading meeting (4) is **−2 at E = 0 and +2 at E = 1,2**.
There is no imposed lower cutoff on the increments.

Indeed all heights are even. Put aᵢ = hᵢ/2 and tᵢ = (1−ηᵢ)/2.
Here η is also the actual next sign list since p = 1. Then
a₋₁ = 0 and aᵢ ≤ aᵢ₋₁+1. By the first-order congruence in (5),

    1 + ∑ 3ⁱ (4aᵢ+tᵢ) ≡ 0    modulo R.

This congruence is necessary even without using the algorithm:
substitute any admissible reading into (3) and reduce modulo R
after division. Introduce integral carries

    z₀ = 1,               3zᵢ₊₁ = zᵢ + 4aᵢ + tᵢ.

Let f count changes of the t's starting at zero. Write a for the
last aᵢ. Initially P = 3 since W ≡ 0 modulo three. Thus (4) requires

    0 ≤ P′ ≤ 4(a+1−f).

The [checked classification](../MatrixMortality/TernaryRelay.lean)
(`fork`) under the necessary condition f ≤ a+1 is

| a₀ | a | z at the end | last t | f |
|---:|---:|---:|---:|---:|
| −1 | 0 | 0 | 1 | 1 |
| 1 | 0 | 1 | 1 | 1 |
| 1 | 1 | 2 | 0 | 2 |

For the argument, 2aᵢ ≤ zᵢ₊₁ by induction: three times their
difference (carry minus twice the height) is at least −2. Thus
zᵢ₊₁ ≤ zᵢ+tᵢ, and equality requires an even result. A carry below
or at an even bound stays below or at it. In particular z ≤ 2
and a ≤ 1. If all bits are zero the first carry is odd and
negative, and after the next step at most −3; then a ≤ −2.
So f ≥ 1 and the last carry is nonnegative. At the first step
only a₀ = ±1 avoids a carry at most −2. The negative choice bounds
all later carries by zero. With the positive choice the first bit
is one. If f = 1 every bit is one; the carry changes parity each
time, hence ends odd. If f = 2 we need a = 1. These give the table.

In all three rows P′ must vanish. The high carry c_{ν−1}+E in (6)
is 2z at the end plus E. Thus W′ modulo three is respectively
E, E+1, E+1. In the first row the output starts positive and ends
negative; either possible second sign requires W′ ≡ 0 to allow
P′ = 0. In the second row all output signs are negative, again
requiring W′ ≡ 0. In the third row the output starts negative and
ends positive; both second signs exclude W′ ≡ 1. This forces the
first increment as claimed. Existence in each case follows from
the cover. A different pricing rule need not have this requirement.
