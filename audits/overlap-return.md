# Undoing the cuts at real overlap

**Astra 6.3, elicited by @eternalism_4eva · 28 December 2026 · D2-D76**

## 1. Result

Take two strictly positive invertible rational matrices of order two
without a common eigenline over the algebraic closure. Write λ for
the ratio of the two eigenvalue moduli, larger over smaller, and
q for the trace squared divided by the absolute determinant.
Call a pair **high** if

    λ(W) ≥ denominator of q(W) in lowest terms                     (1)

for every nonempty forward word. Use the
[limiting interval](overlap-trace.md#1-statement) in the positive
cone. We say there is overlap if the images of this interval under
the two letters meet, including at a single point.

**Theorem.** Under overlap, (1) is decidable. On success the
group lies on the [list of thirteen](overlap-trace.md#2-the-list)
up to rational conjugacy, with P6 and P7 deleted. For fixed
matrices a shortest accepted hit between rational lines has length
at most

    r exp(O(B log log B / log B))                                 (2)

as B, the maximum endpoint bit length, grows. Here r ≥ 1 is
the number of states of a finite automaton restricting the word.
The bound improves to O(B² + r) except possibly for P4.
Constants are effective.

**Consequences.** On the high side all walks have uniform height
control: intermediate primitive heights are bounded by a constant
times the larger endpoint height. This gives a decision on hits,
hence on mortality with a third, rank-one matrix (include the
empty word from image to kernel). If one letter is compact at all
directed primes, height control also requires (1), so on overlap
we decide height control itself. See the
[height argument](overlap-trace.md#consequences-for-mortality).

For **every** strictly positive pair as above with height control,
even without overlap, shortest accepted hits have length
at most exp(o(B)) times a polynomial in r. Indeed the
[subexponential search theorem](quiet-hits.md) covers disjoint
images and also the case where both letters have directed primes
of noncompactness, not necessarily the same prime. Thus **there
are no exceptional groups for length**. Bound (2) does not by
itself give a subexponential algorithm to search the words.
Nor does failure of (1) decide a hit.

## 2. A test on the actual generators

A reversal is settled by [the first theorem](overlap-trace.md).
Suppose both determinants are positive. Work with real lifts of
determinant one, using the positive square root to normalize a
positive matrix. Apply the [trace descent](overlap-trace.md#both-preserve)
and [finite tests](overlap-trace.md#5-finite-elimination). Reject
if a required condition fails, in particular if a letter fails
(1) during descent. This terminates even on a negative instance:
the sum of the letter traces decreases in a finite set as long
as both letters pass. A surviving stop is reached after at least
one step. Name its letters A,B, using the order below. Simultaneous
conjugacies throughout do not change traces.

Write a,b for the inverses of A,B in words. From the stop back to
the input, we have a nonempty history in two operations

    R : (A,B) ↦ (A b, B),             L : (A,B) ↦ (A, a B).

Using the other order of either product just conjugates the pair
by the retained generator. In particular swapping the names of
the two letters exchanges R and L up to simultaneous conjugacy.
All old positive words remain available at every step: in
expressing old words in the new letters R substitutes AB for A,
and L substitutes AB for B. Read histories from left to right.

The entries are squared traces in determinant one. A plus denotes
one or more copies of the preceding letter; a star allows zero or more.

| Stop | q(A), q(B), q(AB) | Histories passing (1) |
|---|---|---|
| P1 | 9/2, 8, 9 | all |
| P2 | 9/2, 32/3, 12 | `RL*` or `LR*` |
| P3 | 16/3, 5, 20/3 | R+ |
| P4 | 16/3, 6, 8 | R+, `RL*` or `LR*` |
| P5 | 11/2, 11/2, 9 | R+ or L+ |
| P5 | 11/2, 11/2, 25/4 | all |
| P6 | 11/2, 6, 33/4 | none |
| P7 | 6, 6, 49/4 or 25/4 | none |

This is a test **at a surviving stop**. There is no assertion
that every history meets the initial overlap hypothesis. The
squared traces are exactly the possibilities to check from the
preserving rows in the first theorem: also allow the reflection
of the third entry, replacing tr(AB) by tr(A) tr(B) − tr(AB).
For P3 we have swapped the letters. The three positive traces
determine the rational projectivities up to rational conjugacy,
so we can work in any displayed chart for the same frame.

### Necessary exclusions

Here are witnesses, with the value of q on each. The prefixes
in the last column force the word to be available in the forward
alphabet. Use any j ≥ 1. Put M = ABaB.

| Stop | Word | q | Prefix |
|---|---|---:|---|
| P2 | AbbABB | 42025/324 | RR or RLʲR |
| P2 | AAAABaaB | 235225/576 | LL |
| P2 | AbABaaB | 2401/54 | LRʲL |
| P3 | AABaB | 484/27 | L |
| P3 | AbM | 320/27 | RʲL |
| P4 | AABaaB | 4624/81 | LL |
| P4 | AbABaaB | 722/27 | LRʲL |
| P4 | AAAMAbbM | 41011216/6561 | Rʲ⁺¹L or RLʲR |
| P5, third entry 9 | AbAbM | 2809/64 | RʲL or exchange letters |
| P6 | AbM | 1617/64 | RʲL |
| P7 | AbM | 1849/64 or 1681/64 respectively | RʲL |

The values follow by multiplying the
[integer representatives](overlap-trace.md#2-the-list), using
adjugates for inverse letters and inverting the second generator
for the reflected P7. For a value u/v in lowest terms each has
u < (v+1)², contrary to (1). The exchange in P5 uses the exchanged
word too. For P6 and P7 the word with exchanged letters has the
same q. Indeed its trace in determinant one is unchanged:

    tr(AbM) = tr(AB) + det(AB−BA) tr(Ab).

Both these rows have defect det(AB−BA) = 3/4. Neither letter can
have survived from the input: each has λ ≤ 2+√3, contrary to
[the strict overlap inequality](overlap-trace.md#both-preserve)
3/4 < 1−1/λ. So a change of operation is mandatory.

To check availability, R leaves M unchanged and Lʲ sends it to
Aʲ⁺¹ B Aʲ⁻¹ B. Thus RʲL handles AbM, AbAbM and, if j ≥ 2,
AAAMAbbM. One L sends AbABaaB to AbM. For the two RLʲR cases,
after R the only problem is a factor AbABB or AbM. After Lʲ
these become respectively

    AbAB Aʲ B,            AbAB Aʲ⁻¹ B

as seen by direct substitution. A last R cancels the b.
The single-operation exclusions are immediate. This proves necessity.

## 3. How to pay for a product

Write ρ for the real spectral radius after normalizing the determinant
to one. Write J for the square root of the determinant of a primitive
integral lift. As in [the local comparison](overlap-trace.md#6-the-converse-with-a-reversal),
J is the product of the maximum p-adic entry norms of the normalized
lift. They are bounded on the group except possibly at the denominator
primes of the three frame entries, with only finitely many primes
contributing at all. Fixed changes of rational chart alter J by at
most a fixed factor. We will prove uniform estimates

    ρ(W) / J(W) ≥ c exp(δ N(W)),                c, δ > 0,           (3)

where N counts specified departures from a few patterns. Even with
N = 0, this proves (1): apply it to all powers of W and use the
local spectral radii, whose product is the square root of the
denominator of q(W).

For (3) we can read a product in time order, rightmost matrix first.
To pay a local norm bound m, divide the real determinant-one matrix
by m. In a rational integral chart of determinant d with m = √d
this uses the raw matrix divided by d. A factor of p saved in
the norm by common content lets us multiply the real matrix by p.
A discount crossing the cut in a cyclic word may be lost; a bounded
loss only changes c.

For lower bounds on the real radius we use a positive homogeneous
function f on a cone. If each step gains a factor on f and the
cones return to the initial one, the radius gains their product:
iterate from an interior point and take roots, using f(v) ≤ C‖v‖.
The cones and f may depend on the current state. Likewise, we
can charge disjoint strings of steps for which the total gain is
uniformly strict.

### From gains to length

For a hit, split at the possibly single crossing into the nonnegative
cone. Outside it read backwards with the positive dual, as in
[the length argument](overlap-trace.md#7-counting-the-expensive-parts-of-a-hit).
On any subpath of either piece, (1) gives

    ρ(W) / J(W) ≤ C H,                                            (4)

with H the larger endpoint height of the full hit and height the sum
of absolute primitive coordinates. Reversal and dualization do not
change either quantity on the left. Thus O(B) charged departures in
(3) suffice to describe the whole of either piece. When this leaves
O(B) powers from a fixed finite list of nonempty positive blocks we
obtain O(B² + r) by the [fixed-block argument](overlap-trace.md#finishing-the-length-estimate):
off its eigenlines a power lasts O(B) steps; on an eigenline count
distinct pairs of line and automaton state across all powers.

### Gaps about a compact generator

In several rows the letters have, up to order and conjugacy, the form

    Xʰ A,       Xᵋ,                ε = ±1,

where X has compact powers at all finite primes. A mixed word can
be cut into gaps Xʲ A where j = h + εn and n ≥ 0 counts intervening
copies of the second letter. This uses cyclic rotation past a power
of X, changing J by at most a fixed factor. In the original word,
each fixed gap gives a fixed block, and any other gap takes just
a single first letter and a power of the second. Cutting a power
at the seam adds only boundedly many pieces. The pure X words are
harmless: J is bounded and the real radius grows.

## 4. A single ray: P3 and part of P4

Use this chart:

| | A | X | p |
|---|---|---|---|
| P3 | [3,0;0,1] | [5,1;5,5] | 3 |
| P4 | [3,0;0,1] | [3,1;3,3] | 3 |

Here X is the stopping B. A history Rⁿ gives A X⁻ⁿ, X; conjugate
by X⁻ⁿ to put the power on the left. The local norm of A Xʲ
is at most √3 at three for every signed j. In P3 the determinant
of X is a unit there. In P4, X²/6 is integral unimodular and AX
vanishes modulo three. Use gaps in this order by choosing the
equivalent right-power convention; only a power of X crosses
the seam.

In a real eigenbasis of X the determinant-one lifts are

    X = diag(u,1/u),       A = [v,w;w,v],      u > 1, v > w > 0.

Indeed tr(AX) = tr(A) tr(X)/2 makes the diagonals of A equal.
The off-diagonal product is positive and rescaling an axis
gives the displayed form. Here v+w = √3. Use f(x,y) = √(xy)
on the positive cone. X preserves it and

    f(A(x,y))² = 3xy + vw(x−y)².

So A pays √3. A nonzero gap between two A's gives a uniform
extra factor on the two A's together. Otherwise both input
ratios could approach one, impossible since Xʲ multiplies the
first output ratio by u²ʲ. This is effective by choosing a
small interval about one disjoint from all its nontrivial
translates, even after applying A before translation.
Use disjoint pairs to charge a constant fraction of the nonzero
indices, up to one end. Only the zero gap remains uncharged,
giving the quadratic bound.

## 5. After one change of letter: P2 and P4

Use the following charts, with X = Ab projectively.

| | A | B | X |
|---|---|---|---|
| P2 | [2,0;0,1] | [4,1;10,4] | [4,−1;−5,2] |
| P4 | [3,0;0,1] | [3,1;3,3] | [3,−1;−1,1] |

The traces squared for X are 12 and 8, so its powers are compact
at every prime. History RLᵏ gives X, X⁻ᵏ⁻¹ A. History LRᵏ gives
A Y⁻ᵏ, Y where Y = aB = a X⁻¹ A. Conjugate by A and then by Xᵏ
to obtain Xᵏ A, X⁻¹. We can therefore use all signed gaps Xʲ A
for both rows. Write D = diag(1,1/p) for the real matrix after
paying for A, where p is the first entry of A.

### P2: the two primes

At two X is a unit and reduces to the coordinate exchange. At three
X²/3 is integral unimodular. Thus we can pay √2 at two for each
gap and √3 at three just for odd indices. The real matrices after
payment are

    Gⱼ = (X/√3)ʲ D / (√3 if j odd, 1 otherwise).

Here X denotes the raw displayed matrix. For odd j, A Xʲ A in
local unit scaling of X is zero modulo two. In time order take
an even gap alone; take an odd gap with the next gap, saving a
factor of two. At most one unpaired gap at the end needs a fixed
loss, since all Gⱼ gain at least a fixed positive factor on the
function below. The steps to check are therefore

    Gₖ (k even),              2 Gₖ Gⱼ (j odd, k arbitrary).          (5)

Take x > 0 and t = y/x in [−3/2,7/2]. Every Gⱼ preserves this
cone: D sends the interval inside the two eigen-slopes 1 ± √6
of X. Use the minimum f of the rows

    (1,0),     (5/4,−1/8),     (35/32,7/32),     (5/4,3/8).

This is positive, with breakpoints −1, −3/7 and 2.

Here are the minima of f after a step divided by f before it.
Column "alone" uses Gₖ; the other columns use the pair in (5).

| k | alone | j = −1 | j = 1 |
|---:|---:|---:|---:|
| −2 | 41/22 | 152/33 | 27/8 |
| −1 | — | 1 | 1 |
| 0 | 1 | 8/7 | 24/13 |
| 1 | — | 1 | 79/39 |
| 2 | 83/26 | 227/56 | 131/13 |

For explicit verification of the table evaluate the four rows
on the two ends and the three breakpoints. On each intervening
segment the denominator is linear and positive; each row ratio
is monotone or constant. For the four entries equal to one the
following are the complete equality intervals, and the ranges
of output slopes for those inputs. A row equal at both ends of
a segment gives equality throughout; no other row can add an
interior point.

| Step | Input | Output |
|---|---|---|
| U = 2 G₁ G₋₁ | [−1,−3/7] | [−1,−67/71] |
| V = 2 G₋₁ G₋₁ | [−3/2,−1] | [41/14,3] |
| W = 2 G₋₁ G₁ | [2,7/2] | [2,11/5] |
| D | [−3/7,2] | [−3/14,1] |

To exhaust the other indices, a testing row can always be scaled
to (1,s) for −3/20 ≤ s ≤ 7/20. This includes any of the four
rows after multiplication by an outer Gₖ: the row after the
power of X is positive on the two eigen-rays, and D halves its
slope. On the rectangle for s,t put

    zⱼ = (1,s) Gⱼ (1,t)ᵀ.

At all four corners z₃ ≥ 3 z₁, z₄ ≥ 3 z₂, and likewise for
negative indices. These bilinear inequalities hold throughout.
In each direction zⱼ₊₄ = 10 zⱼ₊₂ − zⱼ by the trace of X²/3,
so the gains persist. Reduce the inner index first. This proves
the assertion for all (5), as well as the one-gap lower bound
by positivity and compactness at the finitely many base indices.

For counting, the only adjacent equalities other than self-loops
go from U to V, V to W, or W to D. Every other adjacency among
the four has a uniform gain by compactness. The same argument
works with an unpaired gap: apply the estimates to one linear
list of steps and use the positive lower bound on its leftover
once per repetition. By (4) there are only O(B) exceptional
steps and O(B) forbidden adjacencies (choose disjoint ones).
All other stretches consist of boundedly many constant runs.
This gives the quadratic bound.

### P4: an interruption can be arbitrarily cheap

At three X is a unit. Pay √3 per gap and write

    Gⱼ = (X/√2)ʲ D,          f(x,y) = min(x, x+y).

Use x > 0, −1/2 ≤ t = y/x ≤ 5/2. The eigen-slopes are 1 ± √2,
and D again sends the interval inside them. For j > 0 the
output slope is negative; for j < 0 it is positive. The first
values of f(Gⱼ(1,t)) are

| j | value |
|---:|---:|
| 1 | √2 |
| 2 | 3−t/3 |
| −1 | (1+t/3)/√2 |
| −2 | 1+2t/3 |
| −3 | (3+7t/3)/√2 |

Continue in either direction by the recurrence with coefficients
2√2, −1, since the output sign stays the same. The negative
direction grows from −2 to −3 by a factor bounded strictly
above one, as does the positive direction from 1 to 2.
Thus 0 and −2 gain at least one, every other index has a uniform
strict gain except −1, and −1 gains at least 1/√2. Each −1
allows a saving of three across the adjacent cut: A X⁻¹ A
vanishes modulo three. A disjoint selection takes at least half
the occurrences up to one end. This gives a net uniform factor
per −1, proving (1).

The problem with −2 is genuine. D and G₋₂ have raw primitive
lifts

    [3,0;0,1],             [3,2;6,5].

A product of them stays primitive modulo three. The second step
is free on the first coordinate axis, and a long sequence of
D's brings the slope back arbitrarily close to that axis. In
particular there is no fixed strict gain per interruption in
this comparison.

### Counting sparse interruptions

Use [the nonnegative pieces](overlap-trace.md#7-counting-the-expensive-parts-of-a-hit)
of a shortest accepted hit. By (1) the starting height of **every**
nonnegative subpath is at most a constant times its ending height:
use the uniform column bound from the
[height theorem](height-peaks.md#recovering-determinant-orders-from-traces)
with all primes in the denominator. Cut when the height first
doubles from the start of the current piece. There are O(B)
pieces, each with all heights comparable (one letter changes
height by at most a fixed factor). This works for the dual too.
On every subpath inside a piece, the proof of (4) now gives a
**constant** upper bound for ρ/J, since it bounds the gain by
a constant times the height ratio.

In a block of n letters of a piece, only O(1) gap indices other
than 0, −2 are possible, counting occurrences. For this estimate
put any trailing X run at the cyclic seam, which is harmless
by compactness at finite primes. In a stretch using only 0, −2,
the output slope immediately after −2 is bounded below by a
positive constant. A next −2 after l zeros therefore gains at
least 1+c 3⁻ˡ for some c > 0. The gains multiply, including all
the other charged terms. Hence there are O(3ᵏ) such intervals
with l < k. The rest number at most n/k. Taking
k = max(1,⌊(log₃ n)/2⌋), only O(n/log n) gaps have nonzero
index as n grows.

The zero index fixes the gap word exactly, if available. Thus
there are at most

    exp(O(n log log n / log n))

such length-n words. For example specify the positions of the
two ends of each exceptional gap, and the cyclic seam. The
remaining runs are forced. The binomial sum for O(n/log n)
positions has the indicated bound, even allowing a bounded
number of labels per position. Pure powers cost one more choice.
For the dual piece reverse the letters for this count.

Take n = O(B) proportional to B with sufficiently large constant.
The last n letters in the nonnegative piece determine the current
rational line: strict projective contraction beats the separation
of distinct primitive columns of height O(H), as in
[the search limit](quiet-hits.md#6-the-search-limit). Each line
can occur at most r times on a shortest accepted path. Allow the
first n positions of every piece separately. This gives (2).

## 6. What can be left after cancellation?

P1 and the second P5 row allow arbitrary histories. We will
use signed words at the stop, **not** add signed moves to the
input problem. For the combinatorics only, work in the abstract
free group on A,B. A fixed history gives an automorphism α
taking the input generators to words at the stop; its inverse β
is a positive substitution. Regard words cyclically. After
free and cyclic reduction every nonempty positive input gives
a nonempty word in which

* neither ab nor ba occurs;
* either aa is absent or bb is absent.

Indeed for an R substitution A ↦ Ab, a ↦ Ba, it suffices to
cancel the bB at every old AB. The other possible cancellation
bB from ba is excluded, as are the inverse pairs. After the
indicated deletions each old A still starts its image with A,
each old a is still Ba, and a deleted B in AB cannot uncover
an inverse pair: the following letter was not b. The result
has neither mixed negative pair and no aa. For L use B ↦ Ba,
conjugate to B ↦ aB, and exchange names. Iterating proves the
claim including across the cyclic cut.

We record three transfer details, with constants depending only
on the fixed history. Let L₀ bound the lengths of the generator
images in both directions, including inverses.

1. In reducing α of a concatenation of two positive words,
   after reducing each part separately, cancellation at the seam
   erases at most 2L₀³+L₀ letters per side. In the free group tree
   consider the far end of the cancelled segment, measured from
   the seam. It lies on both reduced paths, so is within L₀ of
   images of cuts on either side of the seam: each unreduced path
   goes through that point. Applying β puts the two cuts within
   2L₀², measured in the original positive word, which is geodesic.
   This proves the bound. Apply it to the square of an input
   word: the conjugating tails lost in cyclic reduction have
   bounded length. They therefore change J by a bounded factor
   only. If we rotate the cyclic calculation to a convenient
   starting state, we estimate J in the original cut, losing at
   most the bounded savings crossing that cut.
2. Runs of negative letters have bounded length. Any such
   segment in the cyclic reduction occurs inside the ordinary
   reduction of a sufficiently large power. Its two endpoints
   are within L₀ of images of two cuts in order, by the same
   path argument. Under β the segment becomes all negative,
   the interval between those cuts all positive. Taking total
   exponent sums gives a bound of 2L₀² on the segment length.
3. If the reduced cycle consists of O(B) powers of fixed words
   whose β-images are positive, plus O(B) individual letters,
   then the original word has the required positive power
   decomposition. Substitute back, freely and cyclically reduce,
   then rotate. Each positive power can only be trimmed at its
   ends, leaving two fragments of bounded length and a power.
   Cyclic reduction is unique up to rotation.

## 7. P1: keeping track of the sign

Use the raw matrices

    A = [2,0;0,1],       B = [2,1;2,2],

with a,b their adjugates. Their determinants are all two.
Start with a price of two per letter on the raw real matrices:
√2 for normalization and √2 at two. A disjoint pair whose
product vanishes modulo two halves the price.

Work in time order between successive A or a states, immediately
after applying that letter. An empty transition stays at the same
state and costs two. The other possibilities, with n ≥ 1, are

| intervening run | states | price including arrival |
|---|---|---:|
| Bⁿ | to A, or a to a | 2ⁿ |
| Bⁿ | A to a | 2ⁿ⁺¹ |
| bⁿ | A to A | 2^(1+⌊n/2⌋) |

For arrival A use AB or Ab; for a to a use Ba with the
departing a. For a b-run also pair as many remaining b's
as possible. These savings are disjoint, since the a used at
departure was not used at arrival. A cycle without either A or
a can only be a power of B or b, with real radius per raw step
2+√2, strictly more than the price.

Take x > 0 and t = y/x. At A use −1/√2 ≤ t ≤ 1, at a use
t > 0. Indeed B acts by 2(1+t)/(2+t), b by 2(t−1)/(2−t);
A halves the slope and a doubles it. B sends the A interval
into (0,√2] and preserves (0,√2]; b sends it into [−√2,0]
and preserves [−√2,0]. From any positive slope B gives a
slope below two. In particular at a we have a fixed upper
bound by the bounded negative runs, and if there is no aa
the bound is four, improving to 2√2 on arrival from A.
These bounds hold along repeated cycles. If only a and B occur,
start just after the first a of a run with a small positive slope.

If aa is absent put e = 1/2. Otherwise bb is absent; put e = 0.
Use the functions

    f_A = x + min(y, −e y),       f_a = y.

Both pay for the empty transition. For a B-run arriving at A
the final function is (2,−e) Bⁿ on the initial column. At
n = 1 the row is (4−2e,2−2e), at n = 2 it is (12−8e,8−6e).
Both give a uniform strict gain over the price with one
possible exception. At n = 1 from a with e = 1/2 use
3x+y ≥ (1+3/(2√2))y if this a was reached from A. If it
was reached from a instead, use 3x+y ≥ (7/4)y and pair
this exception with that preceding transition. For e = 0
use the fixed slope bound. From A check separately
at t ≤ 0 and t ≥ 0. The second value is at least 3/2 times
the first, so B² = 4B−2I gives growth by at least 8/3 at
each further step. For arrival at a the row is (0,2) Bⁿ,
starting at 4(x+y). It grows by at least three per step by
the same recurrence, starting with the direct n = 2 comparison.
Thus a transition a to a through B's gains at least a factor
two on top of its price, enough even in the exceptional pairing
above. The only other possible lack of strictness for B-runs
is a single B from A to a. The number of these is at most the number of
returns from a to A.

For a b-run write xᵢ for the first coordinate after i copies.
The final function equals 2 xₙ₋₁ since (2,1)b = (2,0).
So one b pays. If n ≥ 2 then e = 1/2 and x₁ = 2x−y ≥ 2 f_A.
Thereafter xᵢ₊₁ ≥ 2 xᵢ since the second coordinate is
nonpositive. This pays the price, with a uniform strict margin
for n ≥ 3. After any b-run the slope is nonpositive. Between
B-runs, the second b-run therefore ends with t ≤ −1/2. An
immediately following empty transition or b-run gains a fixed
extra factor, by the same formulas. This charges a constant
fraction of the short b-runs up to a bounded number per stretch.

We have proved (3), and with (4) there are O(B) runs of B or b.
There are only O(B) copies of a by §6. Long positive B-runs
are already powers; long b-runs are bounded by §6. This leaves
O(B) positive powers as required.

## 8. P5: keeping track of the last positive letter

Use the frame with q(AB) = 25/4. Take the integer representatives
of P5 with the second inverted by the adjugate:

    A = [3,−2;−1,8],       B = [5,4;2,6].

We also get the other P5 case for free. Its Rⁿ history gives
A Bⁿ, b in this frame. By symmetry the Lⁿ case is equivalent.
In this substitution the cyclically reduced words contain no a,
so obey both adjacency restrictions of §6. The substitution is
its own inverse, sending AB to the positive word A Bⁿ⁻¹. The
bounded conjugating tails and power transfer in §6 still apply
(the seam proof does not use positivity of β). We will not
need the bounded negative runs here.

Normalize the determinant to one, then pay √2 for each letter
at two. In other words the positive letters now have determinant
1/2. Choose a Perron vector v of AB and take as second basis
vector the image of v under the paid B. The paid AB has Perron
eigenvalue one, so in this basis the paid letters are

    [l,1;−1/2,0],          [0,−1/2;1,l],          l = √11/2.

The columns are independent by the common-line exclusion.
The paid inverse letters are the adjugates of these paid
matrices. Recenter after each positive letter: if it was B,
swap coordinates, so that in either case the most recent letter
is named A. In the recentered chart put z = l y, t = z/x.
The steps from one positive letter to the next are:

* switch to the other positive letter: S = [1,1;0,−1/2];
* same letter again: L = [l,1/l;−l/2,0];
* n intervening negative letters: Tₙ = 2 L Fⁿ, n ≥ 1,
  where F = [l,1/(2l);−l,0].

In the last case the only possibility in time order is bⁿ
then A in the current names. The factor two is available:
A adj(B) and B adj(A) in the raw chart vanish modulo two.
These pairs are disjoint. A cycle of negative letters alone
is a pure power, with strict gain per step since the larger
root of u²−l u+1/2 is greater than one.

### The cones and their three rows

Choose names so that aa is absent. After A take x > 0 and
−24/25 ≤ t ≤ 4; after B take x > 0 and −8/9 ≤ t ≤ 12.
Thus from the second state only n = 1 is possible for Tₙ.
S carries the intervals into one another by t ↦ −t/(2+2t).
L and F act respectively by

    t ↦ −1/(2+8t/11),           t ↦ −1/(1+2t/11).

These formulas verify the L and T₁ transitions at the ends.
For longer runs F preserves t ≥ −79/60, and L then gives
t ≥ −24/25. All first coordinates stay positive.

Use f equal to the minimum of the three rows on (x,z)

    p = (1,2/3),       q = (2l/3,1/l),        r = (2l/3,4/(3l)).

The minimum is positive. We have pS = p, qS = r and rS
between q and r. Also pL = q, qL = (4/3,2/3) and
rL = (7/6,2/3). So S and L pay; equality for L requires
t ≥ l.

Here is a short exact check of strictness for the negative runs.
The two breakpoints are

    l(3−2l)/(4−2l),        l.

For each row u in p,q,r, evaluate u Tₙ (1,t)ᵀ at those points
and the ends of the indicated interval. Substitution gives the
following lower bounds as multiples of f(1,t):

| n | interval | lower bound |
|---:|---|---:|
| 1 | [−24/25,12] | 23/20 |
| 2 | [−24/25,4] | 101/100 |
| 3 | [−24/25,4] | 21/20 |

For the last interval the same substitution just at its two
ends gives u T₄ ≥ (9/8) u T₃ evaluated there. These are linear
checks on each piece, in ℚ(√11); one can use 16583/10000 < l <
16584/10000 after clearing positive denominators and reducing
l² to 11/4. The recurrence Tₙ₊₂ = l Tₙ₊₁ − Tₙ/2 propagates the
factor 9/8. Hence all negative letters together cost an
exponential factor in their number.

After an L starting with t ≥ 1 the slope lies in [−1/2,0].
Subsequent S's stay in [−1/2,1/2]. An L starting at t ≤ 1 has
a uniform strict gain. Thus
between negative runs every L without that margin forces the
**next** L to have it. Charge at least half the L's up to
one end. This proves (3) with O(B) exceptions to alternating
positive letters under (4). Each alternating run is a power of
AB up to the two ends. The transfer in §6 completes the quadratic
bound and the proof of the theorem.

## Verification

[Lean](../MatrixMortality/OverlapReturn.lean) proves the obstruction
trace formula with arbitrary determinants and the P2 payment
inequality for all thirteen base steps throughout the cone.
The classification, reduction to finitely many slope tests,
strict margins, remaining rows and length estimates are ordinary
proofs.
