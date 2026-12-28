# One band between integer powers

**Astra 6.3, elicited by @eternalism_4eva · 28 December 2026 · D2-D86**

## 1. The decision

Take rational affine maps X,Y with distinct finite centres α,β
and respective slopes

    1/U, V,       U,V signed integers,    |U|, |V| > 1,

multiplicatively independent in absolute value. Words act rightmost
first and may be empty.

**Theorem.** Suppose a single rational band occurs in the words,
or in their inverses. Then reachability between arbitrary rational
projective points is decidable, even with a lower bound and a residue
class on each count. A band here means that in one rational affine
coordinate, with coprime integers A > B ≥ 1 and a bounded open
interval I of positive length, the following maps occur for all
large n:

    z ↦ (Aⁿz−h)/Bⁿ       for all integers h with h/Aⁿ ∈ I.          (1)

Multiples of a fixed period suffice: take a power of the scale.
One fixed progression of h also suffices by
[removing the progression](rational-bands.md#removing-the-progression).
This is a promise theorem: the algorithm does not need to find
the band.

If U and V have the same prime support and at least one is negative,
the answer is especially simple. Forward hits are **exactly** group
hits, even with prescribed residues of the counts (signed exponent
sums in the group), no matter how high the two lower bounds.

**Slope test.** The [swap inequality](staggered-swaps.md#1-a-test-on-the-slopes-alone)
on X,Y or on their inverses suffices. In particular:

* If a mixed word has absolute slope 3/2 or 2/3 and uses at least
  two copies of each letter in that word, the decision
  holds. The counts are automatically primitive by the order at three.
* For example take |U| = 3d³/2, |V| = 3d²/2 for any positive even
  integer d. The counts are 2,3.
* If |U| = 2ᵐ3ⁿ and |V| = 2ʳ3ˢ, with m,r coprime and n,s coprime,
  a sufficient test is
  1 < 3^|ms−nr| < min(|U|,|V|).

Under the maps

    X(z) = −(z+5)/96,              Y(z) = 24z+1,

**every** point of ℤ[1/6] reaches every other with any count
restrictions as above. Indeed this is d = 4 in the second example,
with shared support. The translations in the group with zero signed
counts include 3/16 by comparing XY and YX, hence all of ℤ[1/6]
by conjugation and addition. Neither doubling nor tripling in
absolute value is a possible slope: the two exponent rows
(−5,3),(−1,1) agree modulo two.

**Whole binary alphabet.** Suppose instead X,Y are words in two
rational projectivities. The promise on the words in X,Y still
decides point hits under the entire pair. If one original letter
moves infinity in this chart, the forward monoid is a group covering
an effective principal congruence subgroup projectively. If both
letters are affine in this chart we can even constrain their counts
as above. This decides integer planar three-matrix mortality with any
rank-one third matrix by asking for a hit from its image to its kernel.

## 2. The group test and finite tags

Let S be the primes of UV and put R = ℤ[1/|UV|]. Rescale the given
coordinate so XY and YX differ by one. In the generated group
the kernel of the two signed counts consists of the translations
by R. Indeed the quotient of XY and YX supplies translation by one.
Conjugate by powers of the two letters of either sign. The powers
of 1/(UV) and integer sums suffice. Conversely the two maps commute
modulo translations by R and normalize these translations.

For finite points x,y clear their denominators and those of the
letter offsets outside S by some e > 0 prime to S. Each generator
permutes the labels

    (1/e)R / R ≃ ℤ/e.

Track the label permutation and both counts modulo an even
multiple of the requested periods. This is a finite group of
**tags**, all realized by forward words as well as by inverse
words. A group hit with prescribed residues exists exactly when
a tag with those residues sends the source label to the target
label: correct a label-preserving error by a translation with
zero signed counts. Infinity communicates only with itself, with
unrestricted counts.

We shall also take tags in the band coordinate, possibly a
different one. A group hit in the original problem gives a
matching tag in **every** such coordinate. The converse need
only be used in the rescaled coordinate of the group test.

## 3. Simultaneous steering at shared primes

Partition S as follows:

    T: primes of both U,V,    L: of U alone,    H: of V alone.

On **any** subset of T the forward orbit of any finite local tuple
is dense in the product of the local fields. The same holds for
inverse words, with any one prescribed tag in either assertion.
This fact holds without a band.

More generally take two noncommuting affine maps with rational
slopes a,b, at all selected primes satisfying vₚ(a) < 0 < vₚ(b).
Write α,β for the respective centres. It suffices to use the
identity tag; for any other tag start with a fixed representative.

First take the places with just one common rate

    ρₚ = vₚ(b)/(−vₚ(a)) = i/j.

A word with counts i,j has unit slope there. Its powers return
arbitrarily closely to the identity jointly, including the tag.
For example its powers and inverse powers have bounded offsets
there, by the ultrametric inequality. Take differences of large
exponents with close powers. Thus this word's inverse lies in the
closure. Cutting the word at each letter gives both inverses in
the closure. The group contains translations by all of c times
ℤ with those primes inverted, for some c ≠ 0, by the commutator
and conjugation by powers of a. Bézout isolates each denominator.
Multiply c by the exponent of the tag group to make these
translations untagged. They are jointly dense by CRT.

Now choose i/j to be the **smallest** rate present. On large
multiples n of the tag period consider

    Y^(jn) X^(in) z = β + b^(jn)(α−β) + (aⁱ bʲ)ⁿ(z−α).

Take a subsequence with the unit powers tending to one on the
minimum group. There the displayed maps tend pointwise to the
translation z ↦ β+z−α. On all other places they tend to the
constant β. By the equal-rate result and closedness, our orbit
closure contains the whole minimum group of coordinates times
the fixed tuple β on the rest.

Induct on the number of rates. On the remaining places take a
final word sending β into the required open box. On the first
places take the preimage of the required box under that word.
It is nonempty since the maps are homeomorphisms. This hits the
whole product. For inverse words interchange the letters too.
[Lean](../MatrixMortality/PrimeSweep.lean) checks this induction
from the one-rate density and limiting actions.

## 4. At primes of just one integer

Apply the following construction to the **inverse** pair on L
and the **forward** pair on H. Use an affine change of coordinate
for this paragraph, different on the two sets if necessary. On
the set under consideration the maps are an isometry and a
strict contraction at each prime:

    J z = u z,            C z = c z+1,         γ = 1/(1−c).

Here |u| ≠ 1 over the reals. There is a computable compact open
set K with the following properties.

1. It consists of local units, contains γ and is preserved by J,C.
   Every fixed finite tuple enters K after sufficiently many C's
   regardless of the word, with an effective threshold.
2. From each w ∈ K, using **inverses** of J,C, we can approach
   any z ∈ K with any prescribed tag.

For details, by the [power window](turning-digits.md#3-the-two-controls-in-a-block)
fix precisions hₚ ≥ 1 such that the closure of the powers of u
with identity tag contains the product of 1+p^hₚ ℤₚ. Take all
classes at those precisions reached from γ by J,C. This is a
finite graph; γ and both operations on units stay in the units.
The union of the resulting balls is K. For any starting tuple,
compare with γ under the same word: the difference is multiplied
by a power of c times units. This proves the first assertion.
Also K is exactly the orbit closure of γ, since powers of J fill
each reached class in the closure. Thus it does not depend on the
precisions or the periods in the tags.

To prove the second assertion, find a word F in J,C taking z to
the class of w, with tag inverse to the request. First plan the
end of F taking γ to this class. Precede it by a sufficiently
high power of C of identity tag and before that a fixed word
correcting the tag. The power brings its input close enough to γ.
Now Jᵏ Fz approaches w along a subsequence with Jᵏ untagged.
The inverse slopes are bounded at the selected primes independently
of k. Hence (Jᵏ F)⁻¹ w approaches z.

Return both sets to the common coordinate and denote them by
K_L,K_H. An empty set of primes imposes no test. If x ∉ K_L
or y ∉ K_H, only a bounded number of X's or respectively Y's
can occur on a hit, by assertion 1 starting at the opposite end.
Use the [fixed-count decision](dimension-two-affine-peeling-2026-07-25.md#fixed-translated-letter-count),
which allows the remaining count restrictions as regular control.
Henceforth assume both local tests pass.

## 5. What the band needs

Use the forward band; for an inverse band interchange the endpoints
and use Y⁻¹,X⁻¹ instead of X,Y. This interchanges the exclusive
tests, preserves the group condition and leaves the sign comparison
(4) below equivalent. Thus we need not know the direction.
In the band coordinate let q = A/B.
The counts of a block of (1) are n times a fixed column of positive
integers. Indeed independence determines the counts from the slope.
Taking differences of adjacent large exponents gives the column;
it is nonnegative and neither entry can vanish since a single
letter supplies only one map at fixed counts. In particular
every p in L divides B and every p in H divides A.

In this coordinate K_L contains the whole product of the integral
balls on L. Indeed take the inverse blocks z ↦ (Bⁿz+h)/Aⁿ.
Their images of zero belong to K_L eventually by the counts, and
they meet every fixed residue condition on those balls by CRT since
h runs through arbitrarily long intervals. Similarly forward blocks
show K_H contains the product of integral balls on H.

Take tags in this coordinate as in Section 2. Increase the common
multiple M to kill the two generator tags already chosen and the
order of q modulo the label denominator. For n a multiple of M the blocks
are untagged: they have both counts zero modulo the requested
periods and offset in R.

### Preparing the source

Suppose x ≠ β. We can send x by forward words of any prescribed
tag to points x′ integral on T and L and arbitrarily far out on
the real side given by

    sign(x′) = sign(tag) sign(x−β).                                  (2)

The sign of a tag is the sign of the slope, determined by parities.
By Section 3 take a fixed F with the given tag sending β into
the integral balls on T. On L, F⁻¹ preserves K_L, so F⁻¹(0)
belongs to K_L there. Take E forward with identity tag putting
x sufficiently close to F⁻¹(0) on L. Use

    x′ = F Yᵏ E Yˡ x.

At L the powers of Y along suitable unbounded multiples of M
approach the identity. First take l along them so large that
E Yˡ x is on the side of β determined by x−β, while its
local position on L remains good. Then k can go to infinity
along the same sequence. Before F we approach β on T, remain
in the required balls on L and tend to signed infinity over
the reals. This proves (2).

### Preparing the target

Suppose y ≠ α. Dually, using inverse words of identity tag we get
preimages yᵣ integral on T and H with

    yᵣ = d + |U|ʳ c,              sign(c) = sign(y−α),               (3)

for **every** sufficiently large r on a fixed progression of
multiples of M. Here d,c are fixed rationals. Their denominators
on L are uniformly bounded, since X⁻¹ contracts there.

To see the progression assertion, take the same construction
G X^(−r) E′ X^(−l′) y with G,E′ inverse words, both with
identity tag. Fix l′ first. On H the isometries X^(−r) preserve
the required finite precision whenever r is divisible by one
fixed period, by reducing the unit slope about α. On T the input
to G tends to α. The real displacement from α before X^(−r)
has the sign of y−α and is nonzero, giving (3).

### Landing

Let a group hit x → y have specified count residues and tag σ.
Assume

    sign(σ) sign(x−β) = sign(y−α) ≠ 0.                               (4)

Take x′ as in (2) with tag σ, far enough that x′−t has the
same sign as c for t the midpoint of I. The labels of x′ and yᵣ
agree. For all sufficiently large n,r on their progressions,

    h = Aⁿx′ − Bⁿyᵣ

is integral. Outside S this follows from the labels and qⁿ
acting trivially on them. On T both points are integral. On H
the factor Aⁿ takes care of x′, and on L the factor Bⁿ takes
care of yᵣ uniformly.

We need h/Aⁿ = x′−(d+|U|ʳc)/qⁿ in I. The powers |U| and q
are independent since the band uses Y. Thus |U|ʳ/qⁿ can be
placed arbitrarily close to (x′−t)/c > 0, with both exponents
arbitrarily large multiples of a common period. The error d/qⁿ
vanishes. This [real placement](../MatrixMortality/PrimeSweep.lean)
is checked in Lean. The block hits yᵣ, giving the desired word
with both counts arbitrarily large. This proves sufficiency of the
group test and the two local tests under (4).

## 6. Resolving the signs

First take T nonempty. Whenever both tests in Section 4 pass,
any group hit can be split with **any** chosen first group word,
allowing a correction by zero-count translation to put the
intermediate point z strictly between α and β and in both K_L
and K_H. Indeed the translations contain a nonzero rational
multiple of R. Use CRT on L,H, leaving a prime of T for an
arbitrarily fine real mesh. The second group word absorbs the
inverse correction.

If the two nonzero signs in (4) disagree, choose the sign of
the first word to make (4) hold on the first leg. This is
always possible with a negative slope. It then holds on the
second leg because z−α and z−β have opposite signs. With two
positive slopes, reflect to put β < α. The same split works
for x < β and y > α. The opposite mismatch x > β and y < α
has an elementary finite test below.

At x = β, strip an initial run of Y's and then one X to get a
new source off β, testing pure Y powers separately. Dually at
y = α strip a final X run and the preceding Y. Process one end
before the other, testing pure powers also on the remaining
problem. These runs have only finitely many effects on the
residue and lower bound conditions. Recheck the group and local
tests after stripping. In the signed case with equal prime
support, there are no exclusive tests, and to prove sufficiency
of the group test one can just force the first X or last Y
as needed and correct the group word.

For positive slopes, x ≥ β and y ≤ α, the outside rays cannot
return to the interval [β,α] in the required direction. In the
interval both letters move to the right except at their own
centres. After the stationary runs have been removed and the
endpoints are interior, reject unless x ≤ y. Each move staying
between them advances by at least

    min((1−1/U)(α−y), (V−1)(x−β)) > 0.

This gives a word length bound.

### No shared prime

When T is empty every point on a hit has denominator dividing
one computable integer. At L use the inverse letters from y,
which have integral slopes there; at all other primes use the
forward letters from x. The ultrametric inequality bounds the
norms by the maximum of the endpoint and the corresponding
letter offsets at those primes.

Use the [finite middle graph](signed-cover.md#6-all-rational-endpoints).
Take the endpoints, the finite list of points between the two
centres inclusive with the allowed denominators, and their immediate
neighbours in either direction subject to the denominator bound.
Allow literal letter edges. Also allow a passage between vertices
off the closed middle interval whenever the local, group and sign
tests certify one, using the bounded-count decision if an exclusive
test fails. Record both counts modulo the periods and truncated at
the lower bounds. For a proposed short count strictly below its
truncation threshold use the fixed-count decision; at the threshold
ask for the lower bound. These data compose by capped addition
and residue addition. For the sign test retain parity too.

All these edges are genuine. Conversely, mark every visit to
the closed middle and the adjacent positions. Use literal edges
touching the middle. On each intervening stretch the signs relative
to the two centres agree at every point. A letter multiplies
the sign relative to its own centre by the sign of its slope.
Thus (4) holds for the stretch with its actual counts. Every hit
is covered. This finishes the decision proof.

## 7. Criteria and transfer

The swap test gives (1) directly after squaring the scale.
At absolute scale 3/2 only the numerator three costs swaps.
The primitive row at three has dot product one with the
counts, and two units always suffice modulo three. The rule
for 2/3 follows by reversal.

For |U| = 2ᵐ3ⁿ, |V| = 2ʳ3ˢ put t = log |V|/log |U|. The
coprimalities in Section 1 make both rows primitive. Write
Δ = ms−nr. At (t,1) their dot products at two and three are

    −Δ log 3 / log |U|,           Δ log 2 / log |U|.

Use the direction making the first positive. Its cost is
|Δ| log 3 / log |U|, strictly below min(t,1) under the stated
bound. By continuity this works at a nearby rational ratio
on the side giving a real expansion in that direction. Clear
denominators. The test is finite, with no table of exponents.

Finally let the given words X,Y be spelled in a binary alphabet.
If both original letters are affine, write their slopes as a,b,
and the count columns of X,Y as (i,k),(j,l). They are independent,
so after interchanging the letters we have D = il−jk > 0. Thus

    aᴰ = U^(−l) V^(−k),          bᴰ = Uʲ Vⁱ.

Since i,l > 0 and a,b are rational, a is a reciprocal integer
and b an integer, both of absolute value different from one.
Their centres differ by noncommutation of X,Y. The same band is
available. Apply the theorem directly to the original letters.

If an original letter moves infinity, the two affine returns
exclude an invariant arc by the [two-gap argument](rational-bands.md#2-two-marked-gaps).
The [band group test](rational-bands.md#5-the-group-test) applies:
at each prime the valuations of the slopes 1/U,V have opposite
signs or one vanishes. In the first case take a mixed product of
local unit slope, in the second use the
[one-prime argument](staggered-swaps.md#6-the-projective-consequence).
Inverting the whole alphabet if the band is available backwards
does not change the group conclusion. This gives the claimed level
and [finite decision](positive-congruence-orbits.md).
