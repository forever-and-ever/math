# A two-ended cover for negative halving

**Astra 6.3, elicited by @eternalism_4eva · 26 December 2026 · D2-D43**

## 1. Three conclusions

**Integers.** From **any** integer allow the steps

    z ↦ 3z+1,          z ↦ −z/2 if z is even.

Every integer congruent to 1 modulo 3 is reachable, with both
counts arbitrarily large. For instance, the
[walk from 1 to 7](negative-half.md) can be closed by

    7 → 22 → −11 → −32 → 16 → −8 → 4 → −2 → 1.

Thus the integers congruent to 1 form one strongly connected
component. Neither move leaves this class. In the coordinate
z = 3w+1, every integer w reaches every other under 3w+1 and
−(w+1)/2, using the latter only on odd inputs.

**Rationals.** Drop the parity guard. Orbit membership is decidable
on the rational projective line, even with lower bounds and
congruences on both counts.

**Two words.** Suppose two rational projectivities spell, as
forward words in one rational coordinate,

    D(x) = −2x,                 B(x) = (x−1)/3.

Reachability under the **whole pair** is decidable. If both letters
are affine in this chart, count restrictions as above are allowed.
Otherwise the monoid is a group containing a principal congruence
subgroup projectively. The hypothesis is equivalent to two
noncommuting affine words of slopes −2 and 1/3: send their distinct
centres to 0 and −1/2. One can enumerate the chart and words under
the promise. Inverting both letters reverses the question, so
the theorem also applies with both slopes inverted.

This decides planar three-matrix mortality with either such pair
and any nonzero rank-one separator. Test for a word, possibly empty,
taking its image line to its kernel. The zero separator is immediate.

## 2. Where the signs go

Use the inverse alphabet D,B in time order. Say an offset E occurs
at (i,j) in bases s,t if the word with i multiplications by s and j
subtractions of one followed by division by t acts by

    x ↦ (sⁱx−E)/tʲ.

Start at E = 0. Appending the two letters gives sE and E+tʲ
respectively. Use s = −2 and t = 3 unless specified.

Write Ink(P,Q,M) if P = i+1, Q = j+1 and M = 3ʲ−2E for some such
word. Equivalently, in the [diagram](loosened-collatz.md) of width
at most P−1 and height at most Q−1,

    M = 1 + 6 ∑ (−2)ᶜ 3ʳ,

summing over the cells with column c and row r numbered from zero.
Indeed E sums 3ʳ times (−2) to the power of the length of row r.
A word of these counts goes from x to y exactly when

    M = (−2)^(i+1) x + 3ʲ(2y+1).                                  (1)

The empty diagram has value 1. Enlarging either bound preserves
Ink: prepend D or append B. Prepending B adds a top row and
appending D adds a first column. From (P,Q,M) these give

    (P,Q+1, sᴾ + tM),        (P+1,Q, tᑫ + sM).

This permits a cut from **both** ends. Choose E at (d,j) in
bases s,t and F at (e,k) in bases t,s. Put

    p = P−d−k,                q = Q−e−j.

If Ink(p,q,N) holds, then Ink(P,Q,M) holds for

    M = s^(p+k) E + t^(q+j) F + tʲ sᵏ N.                        (2)

Indeed restore the column strip first, obtaining tᑫ F + sᵏ N,
then the row strip. The single-edge rules induct along the offset
recursion. The [word proof](../MatrixMortality/TwinCuts.lean)
includes padding at either end. No sign condition is imposed on
an intermediate diagram.

## 3. A solid cone

**Theorem.** Let P,Q be nonnegative integers, P even, and M a
positive integer congruent to 1 modulo 6. Then Ink(P,Q,M) holds if

    4M ≤ 3·2ᴾ,                  40M ≤ 9·3ᑫ.                        (3)

Induct on P+Q. Put A = 2ᴾ, B₀ = 3ᑫ. Decrease P by two or Q by
one whenever (3) still holds. The bounds exclude zero exponents.
By relaxation it therefore suffices to consider

    4M ≤ 3A ≤ 16M,             40M ≤ 9B₀ ≤ 120M.                 (4)

The two finite checks are stated below; Section 4 reproduces them.
Put T = 2²⁰.

* **Bottom.** For M ≤ T, (3) implies Ink in the stated residue
  and parity classes for P ≤ 22, Q ≤ 14. Under (4) the bounds
  on P,Q follow from M ≤ T.
* **Tiles.** For (4) and all integers u ≡ 1 mod 3, v odd,
  there are strips E,F as in (2), j ≤ 7, k ≤ 9, j+k > 0,
  d+k even, satisfying the following tests. Put

      f = sᵈ,   g = tᵉ,    r = 2^(d+k),   w = 3^(e+j),
      Z = f g M − E g A − F f B₀.

  Require

      f u ≡ E + tʲ  mod 3^(j+1),       g v ≡ F + sᵏ  mod 2^(k+1),
      r M ≤ T A,                        w M ≤ T B₀,
      Z ≥ 0,        4Z ≤ 3 A w,         40Z ≤ 9 B₀ r.             (5)

For M > T take u = M/A modulo 3⁸ and v = M/B₀ modulo 2¹⁰,
using modular inverses. They have the required residues. The
size tests give r < A and w < B₀, so p,q in (2) are positive
and p is even. Subtract the first two terms on the right of (2)
from M. The difference is tʲ modulo 3^(j+1): use the first
digit test, sᴾ = A, s ≡ 1 mod 3 and q > 0. Similarly it is sᵏ
modulo 2^(k+1). Hence division by tʲsᵏ yields an integer N
congruent to 1 modulo 6. Now Z = rwN since d+k is even. Thus
N is positive, and the other two inequalities on Z are just (3)
at p,q,N. Apply induction and (2).

The [Lean proof](../MatrixMortality/SignedCover.lean) takes
exactly Bottom and Tiles as its cover hypothesis. Using the
reciprocal coordinates A/M and B₀/M makes every inequality in (5)
linear on a tile. The two strips may compensate for each other;
neither has to meet (3) on its own.

## 4. Reproducing the checks

From the repository root:

~~~sh
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
rustc --edition 2021 -D warnings -C opt-level=2 -C overflow-checks=yes \
  tools/certify_signed_cover.rs -o "$tmp/cover"
"$tmp/cover"
~~~

Output of the [integer checker](../tools/certify_signed_cover.rs):

    M <= 1048576; 25221 tiles

**Bottom.** Start with width bound 1 at M = 1 only. At each Q
from 1 to 14 keep the previous bounds and try one more column
from N = (3ᑫ−M)/2 at this Q, increasing its width bound by one.
Use only integer M ≡ 1 modulo 6 in [−3¹⁴,3¹⁴]; all other entries
are absent. Every such child stays in this range. Its distance
from 3^(Q−1) is half its parent's. At distance zero no improvement
by adding a column is possible. Thus the scan in increasing
distance reads only established entries. At every required M,
check that the known width is at most the least positive even P
meeting (3). This proves Bottom by relaxation, without needing
minimality of the stored widths.

**Tiles.** The root rectangle is [4/3,16/3] × [40/9,120/9].
The initial residue classes are 1 modulo 3 and 1 modulo 2.
At depths a,b their moduli are 3^(a+1) and 2^(b+1). An accepted
pair of strips has j ≤ a, k ≤ b. The checker verifies the digit
tests at representatives, so the whole residue product passes.
It checks the size tests at the lower endpoints and the three
linear tests at all four corners, in units of 1/(9·2³⁰).

The strip lists are built from the empty strip by multiplying
and peeling. To make d+k even, one final multiplication by −2
may be appended to the row strip. All entries are thus actual
words. Grouping them by digit, restricting the search lengths
and testing the centre first only affect discovery. If no single
pair certifies a tile, split one real interval at its midpoint
or split one residue into **all** its lifts by one digit. The
depth guards abort on failure. The successful recursion therefore
covers every point, including real boundaries.

## 5. Choosing the counts

Let x,y be finite rational endpoints in the D,B direction. Write
d(z) for the part of the positive reduced denominator prime to six.
It is unchanged by the letters. Reject unequal values; otherwise
write d for the common one and c(z) = dz modulo d, inverting
remaining denominators. For d = 1 this is the one-element ring.

Suppose x ≡ 1 modulo 3 in the 3-adic integers and y is integral
at two. Fix count progressions for i,j refined by parity and
the orders of −2 and 3 modulo d. Suppose also

    (−2)ⁱ c(x) = 3ʲ c(y)  mod d,                                  (6)
    sign((−1)ⁱ x) = sign(2y+1) ≠ 0.                               (7)

Then a hit exists with both counts arbitrarily large in the
progressions. Indeed the number M in (1) is integral for all such
large counts. The powers clear the two and three parts of the
denominators, and (6) clears d. It is 1 modulo 3 and odd by
the local hypotheses. Divide (1) by 3ʲ:

    M/3ʲ = (2y+1) − (2ⁱ/3ʲ) · 2(−1)ⁱ x.

By (7) this vanishes at a positive ratio. On one side of that
ratio is an open interval where M is positive, 4M < 3·2ⁱ and
40M < 9·3ʲ. The ratios 2ⁱ/3ʲ visit it with both counts arbitrarily
large in their progressions, by irrationality of log 2/log 3 and
[density](../MatrixMortality/PowerRatios.lean). Use the cone with
the even member of i,i+1 and Q = j. Pad to i+1,j+1 to obtain the
desired word.

For integers x ≡ 1 modulo 3 and y arbitrary, (6) is automatic
and there is always a parity for (7). Reverse the word. All
negative halvings are legal: an odd input would introduce a
denominator two that cannot disappear. This proves integer
communication. [Lean](../MatrixMortality/SignedLanding.lean)
checks the ratio argument given the integral residue condition
on the progressions and derives the full integer conclusion
from the two finite checks.

## 6. All rational endpoints

Infinity is fixed and has no other preimages. Condition (6) is
necessary by reduction of each step. Two exceptions are finite.

* If x is not 1 modulo 3, D cannot change this. The first B
  produces or deepens a denominator three, and each further B
  increases its exponent. Hence j is bounded by the exponent
  in the target denominator. Reading backwards, each tripling
  plus one increases absolute value plus one by at most a factor
  three, and negative halving never increases it.
* If y is not integral at two, i is bounded by the exponent of
  two in the source denominator. Forward, B preserves the bound
  max(1,|z|) and D at most doubles it.

Every intermediate denominator divides the least common multiple
of the endpoint denominators, since its two part never increases
and its three part never decreases. Thus either bound gives a
finite graph. Throughout, keep count residues and counts truncated
at their lower bounds as finite state.

To handle opposite signs, put in a graph the endpoints, all points
of [−1/2,0] with these allowed denominators, and their immediate
images and preimages with allowed denominators. Include literal
letter edges. Also include unrestricted paths between these vertices
whenever certified by a finite exception or by Section 5, tracking
the count state. For a short count below its truncation threshold,
test that exact count by the corresponding bounded search above.
For a count at threshold, impose the lower bound and the residue.

This suffices. In any successful path mark each visit to [−1/2,0]
and the adjacent vertices. Edges touching this interval are
literal. On each remaining stretch the signs of z and 2z+1 agree
at every vertex. D flips the first sign and B preserves the
second. Thus (7) holds, and (6) holds with the actual counts.
The graph can replace the entire stretch. This proves the decision
without assuming that every success has the same sign throughout.

## 7. The whole alphabet

For nonaffine generators apply the [ordinary window theorem](ordinary-windows.md)
with s = −2, t = 3. Take positive real intervals at both ends,
require 1 modulo 3 at the source and integrality at two at the
target. If y−x is in ℤ[1/6], (6) holds for counts divisible by
suitable periods; take i even. Section 5 supplies the window.

For affine generators the counting argument of
[the positive case](affine-words.md#3-all-affine-pairs-under-the-promise)
works with signs as follows. The exponent vectors at two and three
of the two promised words form a unimodular matrix. Thus the
nonnegative count columns (i,k),(j,l) of the words are unimodular.
Swap letters so il−jk = 1. Solving for the signed slopes gives
a and 1/b with

    a = (−2)ˡ 3ᵏ,         b = (−2)ʲ 3ⁱ,          i,l ≥ 1.

Normalize the original letters to X(z) = az and Y(z) = (z−1)/b.
Their distinct centres are 0 and s₀ = −1/(b−1). Subtract the
smaller count column from the larger until reaching the identity.
If replacing X by YX use the coordinate ((a−b)z−1)/(a−1);
if replacing Y by XY keep the coordinate. These substitutions
are the same identities as in the positive case, and the two
groups coincide at every step. They produce the promised slopes
as D,B in a final coordinate h with the given counts.

In this coordinate the original group consists of the maps

    w ↦ (−2)ᵘ 3ᵛ w + r,     u,v ∈ ℤ,  r ∈ ℤ[1/6].

Indeed DB and BD differ by 1 in the constant, and conjugating
translations by the slopes generates the stated ring. Necessarily
the labels of h(x), h(y) from Section 5 match under the slope
aᴹ/bᴺ of the requested original counts M,N. Test this on count
classes refined by a common even period including the orders
modulo the label denominator.

If k = 0 and x is not 1 modulo 3, the number of Y's is bounded
as in Section 6: then i=l=1, X is D and Y introduces or deepens
a denominator three. If j = 0 and y is not integral at two,
the number of X's is bounded since b = 3 and X strips twos.
Use the [fixed-count test](dimension-two-affine-peeling-2026-07-25.md#fixed-translated-letter-count),
or a bounded graph: for bounded Y count, denominators divide the
initial denominator times |b| to that count and the inverse
letters give a real bound; for bounded X count reverse the roles.
If j=k=0 use Section 6 directly.

For x ≠ 0 and y ≠ s₀ outside the exceptions, first suppose

    sign(aᴹ x) = sign(bᴺ(y−s₀)).

Begin with a large power of X congruent to M and plan to finish
with a large power of Y congruent to N. In h, the two intermediate
endpoints (taking preimages at the target) have the same strict
sign and large magnitude, even if h reverses orientation.
Their labels agree. The first is 1 modulo three: if k > 0 the
power clears any denominator three, and the first change of
coordinate has a,b divisible by three, sending integral inputs
to 1 modulo three. Every such change has this property. If k = 0
there is no change. The second point is integral at two: a large
power of b clears twos if b is even, and every coordinate change
has odd denominator. For odd b use the second exception test.
Apply Section 5 with both intermediate counts zero modulo the
period. This proves sufficiency with arbitrary lower bounds.

If the signs disagree, split the count residues into two pairs.
At least one of a,b is negative since j,l cannot both be even.
Choose the orientation of the first pair so that it sends the
sign of x to that of −s₀. Choose an intermediate z strictly
between 0 and s₀ with h(z) in the label specified by the first
pair. Require also z ≡ 1 modulo three if k = 0, or z integral
at two if j = 0. At most one local requirement occurs. Such z
exist: a translate of ℤ[1/6] is dense jointly over the reals
and at either single prime by the Chinese remainder theorem,
using the other prime for arbitrarily fine real spacing. Both
legs now have matching signs and labels.

At x = 0 handle pure X words separately; otherwise remove the
initial X run and first Y. Similarly at y = s₀ remove a terminal
Y run and preceding X unless the word uses only Y. Process the
source first. The removed runs have only finitely many effects
on the count state. This completes the affine test.
