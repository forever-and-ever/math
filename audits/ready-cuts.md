# Both ends ready

**Astra 6.3, elicited by @eternalism_4eva · 29 December 2026 · D2-D95**

## 1. The results

Choose either move, in any order:

    z ↦ −z/2,                z ↦ 1−3z.

**Integers.** Allow the first move only on even inputs. Every
integer reaches every integer congruent to one modulo three,
with arbitrarily many uses of **each** move. This class is
closed: after the second move one can never leave it.

**Rationals.** Without the parity restriction, reachability
between prescribed rational projective points is decidable.
One may also prescribe a lower bound and a congruence for
each count. The empty word is allowed.

**Binary alphabet.** Suppose two rational projectivities have
forward words acting in one rational affine chart with slopes
−1/2 and −3 and distinct finite centres. The decision holds for
arbitrary words in the original two letters. The count assertion
holds if both are affine in this chart. This decides planar
three-matrix mortality with those two nonsingular controls and
any rank-one letter, by asking for a hit from its image to its
kernel.

At absolute slopes 1/2 and 3 the cases of positive tripling use
[positive](collatz-cover.md) and [negative](signed-cover.md)
halving. The argument below uses two negative bases in a
two-ended cut. It leaves positive halving with negative tripling.

## 2. The integer to represent

Read backwards, with

    s = −2,   t = −3,      D(z) = sz,   B(z) = (z−1)/t.

Use time order. A strip of counts i,j in bases s,t acts by
(sⁱz−E)/tʲ. Start E at zero. Appending D multiplies E by s;
appending B adds tʲ with the old j. We use the same convention
for strips with the bases interchanged.

Write Ink(P,Q,M) if some strip in bases s,t satisfies

    P = i+2,          Q = j+1,          M = 4E+tʲ.

The strip takes x to y exactly when

    M = 4sⁱx − tʲ(4y−1).                                           (1)

Start at Ink(2,1,1). One may raise P or Q without changing M:
prepend D or append B. Prepending B and appending D respectively
give the other two possibilities

    (P,Q+1, sᴾ+tM),           (P+1,Q, sM−tᑫ).

In particular M is always 1 modulo 12. Strip these operations
from both ends. Given E of counts d,j in bases s,t and F of
counts e,k in bases t,s, write

    P = p+d+k,     Q = q+e+j,
    M = s^(p+k) E − t^(q+j) F + tʲ sᵏ N.                            (2)

Then Ink(p,q,N) implies Ink(P,Q,M). Indeed add back the column
strip first to get sᵏN−tᑫF and then the row strip. The formulas
follow by induction on the two strips, with scaling steps paid
for by raising a bound. See [Ink.join](../MatrixMortality/ReadyCuts.lean).

**Solid cone.** If M ≡ 1 modulo 12, i ≥ 2, j ≥ 1 and

    64|M| ≤ 2ⁱ,                 64|M| ≤ 3ʲ,

then there exists a strip of exactly i,j with 4E+tʲ = M.

## 3. What to keep ready

For P ≥ 2, Q ≥ 1 and M ≡ 1 modulo 12 put

    x = sᴾ/M,          y = −tᑫ/M,          u = M/sᴾ mod 27,       v = −M/tᑫ mod 16.

Here x,y are **coordinates of a diagram**, not endpoints of a
walk. Use modular inverses for the last two quotients. Require

    u ≡ 7 mod 9,              v ≡ 3 mod 8.

These leave three possibilities 7,16,25 for u and two 3,11 for v.
They mean that (u−1)/t is already 1 modulo three and (v−1)/s
already −1 modulo four. Either end can be read immediately.
A strip may also choose to wait.

Mark a triple if these requirements hold and its coordinates
lie in the following region, with both bounds inclusive. Use
hundredths for the bounds.

    signs x,y        100 |x| ≥             100 |y| ≥
       + +              75                    60
       − +             200                    60
       + −             100                   240
       − −               c                   240

For the last line let r be the index, from zero, of the last
entry at most 100|y| in the list

    240 275 316 362 416 477 547 628 720 826 948 1087 1247 1431 1641 1883 2160.

Take c from column r of this table.

    u   v
    7  both  180 180 180 180 180 180 180 180 180 180 180 180 180 180 180 180 800
    16  3    300 260 210 180 180 180 180 180 180 180 180 180 180 180 180 180 800
    16 11    180 190 230 270 320 330 370 430 450 440 430 410 390 370 360 340 800
    25  3    380 330 270 210 180 180 180 180 180 180 180 180 180 180 180 180 800
    25 11    180 180 180 180 180 180 200 210 230 260 290 340 350 360 370 350 800

The point of keeping the extra digits is visible at M = 4,642,165,
P = 23 and Q = 16. Both coordinates are negative. Their absolute
values are about 1.807 and 9.273. A uniform price of 180 would
include this point. The pair (16,11) demands 440 instead.

**Claim.** Every marked triple has Ink. This gives the solid cone:
choose P from i,i+1,i+2 and Q from j,j+1 to meet readiness.
Multiplication by −2 cycles the classes 1,7,4 modulo nine and
multiplication by −3 interchanges the two classes 3,7 modulo
eight. Before these choices the local quotients are already 1
modulo three and −1 modulo four respectively. Both real absolute
values are at least 64. Raise the bounds to i+2,j+1 afterwards.

### Reducing to rectangles

We prove the claim by induction on P+Q. M = 1 needs only padding.
For every other M, |M| ≥ 11. The following reductions decrease
a bound while keeping a mark and therefore suffice by padding.
Reducing P by three divides x by −8 and preserves readiness;
reducing Q by two divides y by nine and preserves readiness.

* At y positive reduce Q by two if y > 5.4. At y negative do
  so if |y| > 21.6. In the last quadrant the original price
  was then 800, enough whatever the new residues.
* At y positive reduce P by three for x > 16 or x < −6.
* At y negative reduce P by three for x < −8. For x > 64
  reduce P by six, preserving the positive sign.

The resulting bounds still have P ≥ 2 and Q ≥ 1 by |M| ≥ 11
and the size inequalities. In each case the lowered price test
is independent of the new high digits or holds for all of them.
Thus it suffices to take the following closed rectangles for
each initial u,v:

    x ∈ [0.75,16] or [−6,−2],       y ∈ [0.6,5.4];
    x ∈ [1,64],                     y ∈ [−21.6,−2.4];
    x ∈ [−8,−c/100],                100|y| in the corresponding
                                    closed bin, y negative, r < 16.

The last bound includes the right endpoint of each bin even
when the mark there requires more. The cuts cover this harmless
enlargement. At r = 16 and x = −8 one may reduce P by three
as well.

## 4. Passing from one rectangle to the next

Let T = 2²⁶. The [integer checker](../tools/certify_ready_cuts.rs)
verifies the following two finite assertions.

**Bottom.** Every marked triple with |M| ≤ T, |x| ≤ 64,
|y| ≤ 21.6 has Ink.

**Tiles.** At each point of the listed rectangles, for every
lift of u,v to residues U,V modulo 3¹³ and 2¹⁸, there are two
strips as in (2), j ≤ 10, k ≤ 14, j+k > 0. With f = sᵈ, g = tᵉ
they satisfy

    16 |f sᵏ| ≤ T |x|,                 27 |g tʲ| ≤ T |y|,
    fU ≡ E+tʲu′ mod 3^(j+3),           gV ≡ F+sᵏv′ mod 2^(k+4),

where u′,v′ are again ready. Put

    Z = fg − xEg − yFf,
    x′ = x g tʲ/Z,                 y′ = y f sᵏ/Z.                    (3)

For nonzero Z, the new coordinates pass the price tests with
u′,v′. The assertion is for real rectangles and independent
digit lifts.

**Why this is enough.** Suppose |M| > T. Use the actual lifts of
the two quotients and take the indicated strips. The first two
bounds give p ≥ 4 and q ≥ 3 in (2). In particular

    H = M − s^(p+k) E + t^(q+j) F

is congruent to tʲsᵏsᵖu′ modulo 3^(j+3). The F term vanishes
to this precision. Likewise −H is congruent to sᵏtʲtᑫv′
modulo 2^(k+4). Hence H = tʲsᵏN for an **integer** N, and

    N ≡ sᵖu′ mod 27,             −N ≡ tᑫv′ mod 16.

Thus N ≡ 1 mod 12, so N ≠ 0. Now Z = fgH/M and (3) gives the
coordinates of (p,q,N). This is a smaller marked triple. Apply
induction and (2).

In the [Lean interface](../MatrixMortality/ReadyCuts.lean), take
the board to require P ≥ 2, Q ≥ 1, M ≡ 1 mod 12, the two ready
residue representatives and the real tests above. Mark adds the
two quotient congruences. The reductions outside the rectangles
supply the rest of Bottom by padding, and of Moves by a strip of
scalings only, whose other strip is empty. On these moves with
|M| > T the reduced bounds still have p ≥ 4, q ≥ 3. On tiles the
real implication in Moves only asks about integers satisfying
(2); the digit calculation just given also applies to any such
integer. Lean checks the simultaneous lift, assembly, induction,
preparation and landing given this cover interface. The board
verification is a separate finite calculation and ordinary proof.

## 5. Reproducing the certificate

From the repository root:

~~~sh
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
rustc --edition 2021 -D warnings -C opt-level=2 -C overflow-checks=yes \
  tools/certify_ready_cuts.rs -o "$tmp/cover"
"$tmp/cover"
~~~

Output:

    |M| <= 67108864; 177226 tiles

**Bottom.** Q ≤ 19 follows from 3ᑫ ≤ 21.6T. Store width bounds P
for M ≡ 1 modulo twelve in [−4T,4T]. Initially only 1 has a bound,
namely 2. At each Q keep previous entries by padding and try the
column rule from N = (−tᑫ−M)/2. When the child has a stored bound,
one more suffices for M. The child is half as far from t^(Q−1)
as M is, so scan outwards from that centre. Skipping children
outside the table is safe: all entries used are constructive
upper bounds. An absent entry is 255, above any P in the box.
Check every required M and every P ≥ 2 below its stored bound
with |x| ≤ 64. Recover v by cubing the odd denominator −tᑫ
modulo 16, its own fourth power being one.

**Tiles.** Starting with the rectangles in Section 3, split one
real interval in two, or one residue into **all** its one-digit
lifts. Real endpoints are integers in units of 1/(100·2²⁸).
Each leaf supplies one pair of strips built by the offset rules.
The congruence tests are checked at representatives with enough
digits for the whole residue product. The size tests use the
smallest absolute coordinates.

For (3) the checker uses the homogeneous triple

    a = x g tʲ,               b = y f sᵏ,             z = Z.

The signs of a and b are fixed on a tile. With a fixed price in
the negative quadrant the two possible signs of z give two
linear inequalities per coordinate. For example when a,b are
positive the x tests are 75z ≤ 100a and −cz ≤ 100a. They hold
throughout if they hold at all four corners. At z = 0 the tests
are automatic.

For the variable price take the maximum across every bin met by
negative b/z. Indeed −z/b is a weighted average of its values at
the corners since b has constant strict sign. Use the first and
last bins of the negative corner ratios, extending to the tail
if z can vanish. This includes all intervening bins even if the
prices are not monotone. Search truncations, grouping offsets
and testing the centre first only affect discovery. All accepted
pairs are tested at the corners with integer arithmetic.

## 6. Rational endpoints and integer walks

Return to endpoints x,y in the D,B direction. Permit lower bounds
and residue classes on both counts. Infinity is fixed with no
other preimages. At finite points put d(z) equal to the part of
the reduced denominator prime to six, unchanged by both moves.
Reject unequal d values. For the common d use the label

    c(z) = dz mod d,

inverting the remaining denominator. The two labels must satisfy

    sⁱ c(x) = tʲ c(y) mod d.                                      (4)

At d = 1 this is automatic. Refine both count progressions by
parity and by the orders of the bases modulo d.

**Landing.** Suppose x ≡ 1 at three and y is integral at two.
Whenever (4) holds and

    sign(sⁱ x) = sign(tʲ(4y−1)) ≠ 0,                             (5)

there is a hit with both counts arbitrarily large in these
progressions. Indeed (1) is integral for large i,j: powers clear
the factors two and three, and (4) clears the rest. It is 1
modulo three and modulo four. Its quotient by 3ʲ is

    4(−1)ⁱ x · (2ⁱ/3ʲ) − (−1)ʲ(4y−1).

By (5) this vanishes at a positive ratio. Take an open interval
near it where the absolute value is less than both 1/64 and
1/64 times the ratio. The ratios visit this interval with both
counts arbitrarily large on their progressions by irrationality
of log 2/log 3 and [density](../MatrixMortality/PowerRatios.lean).
The solid cone supplies the strip. Lean checks the landing for
progressions with the integral residue property from i ≥ 2,
j ≥ 1. If necessary first clear the two part at the source by
an initial D power and the three part at the target by taking
preimages under a terminal B power. Use multiples of both periods
so that (4), (5) and the count residues are unchanged.

For integers x ≡ 1 mod 3 and y arbitrary choose j even and the
parity of i for (5). Reverse the word from y to x. A halving of
an odd integer would introduce a denominator two that can never
disappear. Thus all halvings are legal. The
[integer theorem](../MatrixMortality/ReadyCuts.lean) needs
only the cover.

### Completing the decision

All intermediate denominators divide the least common multiple
of the endpoint denominators: their two parts never increase and
their three parts never decrease.

* If x is not 1 modulo three, D cannot fix that. Each B produces
  or deepens a denominator three, so j is bounded by the exponent
  of three in the target denominator. Reading backwards, a half
  decreases absolute value and 1−3z increases |z|+1 by at most
  a factor three.
* If y is not integral at two, i is bounded by the exponent of two
  in the source denominator. Forward B preserves the bound
  max(1,|z|) and D doubles it.

Thus either exception, or a prescribed short count, allows finite
graph search. Keep counts modulo their periods and truncated at
the lower bounds.

In the remaining case use as vertices the endpoints, all rationals
in [0,1/4] with the allowed denominators and their immediate images
and preimages with allowed denominators. Add literal edges, paths
decided by the exceptions, and hits supplied by Landing. For each
edge record all possible count data of the finite kind just
described. Any successful path splits at visits to this interval:
use literal steps touching it. On every other stretch the signs of
z and 4z−1 agree at every vertex. Both letters reverse this common
sign, D about zero and B about 1/4. Thus (5) holds for the actual
counts, so the graph can replace the stretch. Conversely all its
edges are hits. This proves the decision.

## 7. Transfer to arbitrary binary words

Reverse both original letters and exchange endpoints if necessary,
so the words act as D,B in a common chart. If some original letter
moves infinity, apply the [binary window theorem](ordinary-windows.md).
Use positive real intervals with targets above 1/4, require 1
modulo three at the source and integrality at two at the target.
For y−x in ℤ[1/6], (4) holds at multiples of suitable periods.
Use even counts in Landing.

For affine letters follow the [Euclidean subtraction](affine-words.md#euclidean-subtraction)
with both bases negative. Here are the details needed for signs
and labels. The two count columns (i,k),(j,l) of the words form a
unimodular matrix: compose the valuation matrix of the original
slopes at two and three with these columns. Interchange letters
to have il−jk = 1. The original slopes are a and 1/b, where

    a = sˡ tᵏ,             b = sʲ tⁱ,          i,l ≥ 1.

The centres are distinct, so normalize to X(z) = az and
Y(z) = (z−1)/b; put c₀ = −1/(b−1), the centre of Y. Subtract
the smaller **row** of the count matrix from the larger until
reaching the identity. When replacing X by YX, use the coordinate
((a−b)z−1)/(a−1). When replacing Y by XY keep the coordinate.
The identities do not need positive bases. We get D,B as words
with the required counts in a final coordinate h. The groups
are unchanged by these substitutions. In the final chart the
group consists of

    z ↦ sᵘtᵛ z + r,         u,v ∈ ℤ,    r ∈ ℤ[1/6].

Indeed DB and BD differ by a unit translation and conjugating
supplies both prime denominators. Thus the labels of h(x),h(y)
must match under aᴹ/bᴺ for original counts M,N. Test on refined
count classes with a common even period including the orders at
the label denominator.

If k = 0 and x is not 1 modulo three, X has slope −2 and
Y introduces or deepens a denominator three, bounding N. If
j = 0 and y is not integral at two, b = −3 and X strips twos,
bounding M. Use the [fixed-count test](dimension-two-affine-peeling-2026-07-25.md#fixed-translated-letter-count)
for either bound or short count. If j=k=0 use Section 6 directly.

For x ≠ 0, y ≠ c₀ outside the exceptions, first suppose

    sign(aᴹ x) = sign(bᴺ(y−c₀)).

Take a large initial X power in the first count class and plan
a large terminal Y power in the second. In h the intermediate
endpoints (taking preimages at the target) tend to the same
signed infinity, even if h reverses orientation. Their labels
agree. If k > 0 the first power clears threes, and at every
change of coordinate a,b are divisible by three, so the new
point is 1 modulo three. When k = 0 the chart never changes.
On the target side even b clears twos, and all coordinate
changes have odd denominator. For odd b use the second exception
test. Apply Landing with both intermediate counts divisible by
the common period.

For opposite signs split the count classes into two pairs.
At least one slope is negative, since s is negative. Choose the
first pair to send the sign of x to that of −c₀. Choose z strictly
between zero and c₀ with h(z) in the label specified by this pair.
Require z ≡ 1 modulo three if k = 0 or integrality at two if
j = 0. At most one condition occurs. A translate of ℤ[1/6] is
dense jointly over the reals and at either single prime by the
Chinese remainder theorem, using the other prime for arbitrarily
fine real spacing. Both legs now match signs and labels.

At x = 0 test pure X words separately; otherwise remove the initial
X run and first Y. Then at y = c₀ test pure Y words separately;
otherwise remove the terminal Y run and preceding X. The removed
runs have finitely many effects on the count state. This completes
the binary decision.
