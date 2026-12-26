# Two gaps and rational digit bands

**Astra 6.3, elicited by @eternalism_4eva · 26 December 2026 · D2-D39**

Take two real projectivities acting on the projective circle. A word
uses only the two given letters. Products act rightmost first. The
key real result concerns the returns to a single point. Neither
determinant sign is prescribed.

## 1. The real dichotomy

**Theorem.** Suppose a point z is moved by at least one letter and
fixed by two noncommuting words, one with absolute derivative
less than one at z.
Then the forward orbit of z is dense or the two letters preserve
a common proper closed arc of positive length, exclusively.
Preservation means inclusion, not necessarily equality.

For rational data the arc condition is decidable over real closed
fields. Quantify two distinct endpoints and require the closed arc
between them in cyclic order to contain both its images. Cyclic
order on a circle is semialgebraic.

Here are three consequences for two rational projectivities, proved
below. In each orbit question allow arbitrary rational projective
endpoints and the empty word, with no restrictions on intermediate
products. This also decides planar three-matrix mortality with an
additional rank-one generator, by asking for a hit from its image
to its kernel.

* [Rational bands](#5-the-group-test): when the words include a
  band of offsets at successive powers of a rational expansion,
  there is a finite test for being a group. In the group case all
  orbit questions are decidable.
* [Translation](#7-a-translation-word): two words acting as a nonzero
  translation and an affine map of slope other than ±1 in a common
  rational coordinate suffice for all-endpoint decision.
* [Prime slopes](#8-affine-words-in-a-binary-alphabet): two
  noncommuting affine words of slopes n and 1/(±p nᵉ), with p prime
  and n an integer prime to p of absolute value above one, suffice
  for e ≥ m(p−m+1)−1, where m is the order of n modulo p.
  At p = 2 any integer |n| > 1 and e ≥ 1 work.

The point of the last two statements is decision for the **entire
binary alphabet**, not just for the displayed words.

## 2. Two marked gaps

Let K be the closure of the forward orbit of z. In the coordinate
z = ∞ the attracting word is an affine expansion P. Thus every
invariant closed arc of positive length contains z by iteration.
This proves exclusivity. Suppose K is proper; write O for its
open complement. Use the **inverse letters** f,g, which send O
into O. It suffices to find an arc preserved by f,g: the closure
of its complement works for the original letters.

K has no isolated points. In fact some finite image of ∞ differs
from the finite centre of P: the other return word moves that
centre by noncommutation. Iterating P on such an image shows that
∞ is not isolated. This propagates to its forward orbit and hence
to K. In particular distinct components of O have disjoint closures.

No mixed word (one using both letters) has finite projective order.
Otherwise a mixed identity supplies the inverse of each letter
by cyclic permutation. In the resulting group the two affine
returns give a nonzero translation by taking their commutator.
Conjugation by powers of P then gives arbitrarily small translations,
contradicting K proper. Thus at most one inverse letter, say f,
has finite order.

Trace the inverse spellings of the two return loops from z.
Let C be the finite set of points so visited, including z. They
all belong to K since each can get back to z by inverse letters.
If f has finite order, include the full f-orbit of every mark
and its f-edges; these additions also lie in K. The resulting
directed graph on C is strongly connected. It has at least two
vertices, since both letters occur and some letter moves z.

Call a pair of points of O **separated** if each of the two open
arcs between them contains a mark of C. Use the following moves:
nonempty inverse words, required to contain g if f has finite
order. Each move has infinite order.

**Claim.** Every separated pair admits a move to a separated pair.
Moreover some mark has both its f- and g-images in C.

If neither letter has finite order there is a mark c with both
outgoing edges. Otherwise the two loops would be powers of a
single circuit. Pick a mark d on the opposite side of the pair
from c. Use any outgoing edge of d. The same letter sends c into
C, and the images of c,d still separate the pair.

Now let f have finite order. Write D for the marks having an
outgoing g-edge in the graph. Every f-orbit meets D. On at least
one orbit E either

1. E is a singleton, or
2. at least two different marks belong to D.

Indeed if f fixes any mark we have the first case. Otherwise all
its orbits on C have full length: a finite-order orientation
preserving projectivity fixing a point is the identity, and a
finite-order orientation reversing one is an involution. If there
is exactly one exit in D per orbit, the graph of orbits has just
one outgoing edge per vertex and is strongly connected. It is a
single circuit. To spell a loop at z one has no choice of the
exit or the intervening powers of f modulo its order. Cutting
at each completed circuit, the walk is projectively a power of
one return: the powers of f around the cut combine modulo its
order, since each point on the orbit is reached by a unique such
power. Loops using only f act trivially. This again contradicts
noncommutation.

If E lies on just one side of the pair, rotate by a power of f
to bring a mark on the other side into D. There is still a mark
of D on the E side. Otherwise, rotate so two specified distinct
marks of D in E lie on opposite sides. To see this for an
orientation preserving f, the two sides cut its orbit into two
nonempty consecutive segments. If the two marks always fell on
the same side, the cyclic shift taking one to the other would
preserve the segment, impossible at its unique exit. For an
involution the two marks are already separated. In either case
apply g after the rotation. This proves the claim, with any mark
of D witnessing the last assertion.

## 3. Why the gaps must recur

Suppose a separated pair exists. It cannot remain small under
every choice of moves. For each c in C choose a move fixing c
with absolute derivative greater than two. Travel to z, use a high
power of the inverse of P and travel back to c. The derivative
of this loop grows without bound. In the finite-order case it
contains g since P has infinite order.

For some δ > 0 any separated pair at circular distance below δ
can therefore be taken to a separated pair at more than twice
the distance. Indeed its short arc contains just one mark c.
Use the chosen loop at c. Take δ small enough that the absolute
derivative in arc length exceeds two throughout the short arc,
and that its image is still short and misses every other mark.
Only finitely many fixed loops are involved. For a pair at
distance at least δ use the claim of Section 2.

From any fixed separated pair, the reachable separated pairs
at distance at least δ have compact closure **in the space of
separated pairs in O**. Take a convergent subsequence of their
maps in projective matrix space. A singular limit has rank one,
with kernel in K: pull back a point of K outside its image line,
using that the inverse maps preserve K. Both initial points are
in O so their images would coalesce. For an invertible limit
the inverse still preserves K. Thus both limit points lie in O,
and separation persists because neither is a mark and the distance
is at least δ.

Label each pair by the ordered pair of components of O containing
it. These labels are locally constant, so only finitely many occur
at the separated visits of distance at least δ. Such visits can
be repeated indefinitely by the moves just proved. Consequently
some move sends two distinct components into themselves: take
the product between visits with the same labels and use connectedness.
This is impossible. Each closed component arc would contain a
fixed point, ruling out elliptic motion. For an infinite-order
real projectivity with a fixed point, generic iterates converge
to a common point, whereas these two closed arcs are disjoint.

Hence O lies in a single component I of the complement of C.
Its closed interval hull in the closure of I is preserved by
both inverse letters. Indeed take a mark whose images under both
letters are marks. Each subinterval of I joining two points of
O maps to an arc with endpoints in O avoiding the corresponding
image mark. It must be the interval between those endpoints
inside I, since the other arc contains every mark. Take closures.
This supplies the required invariant arc and proves the theorem.

**Two-sided returns.** If there is also a word strictly repelling
at z, no such arc exists. In the chart z = ∞ a bounded complementary
interval would be invariant under the inverse of an affine
contraction. Thus ∞ must be an endpoint. The two noncommuting
returns now give a contradiction as follows.

Every letter on a return path must take endpoint to endpoint:
interior points cannot reach an endpoint. A preserving letter
can only fix endpoints it hits and a reversing letter can only
exchange them. If neither has both endpoint edges, two edges
in total allow only powers of one circuit through ∞ unless both
letters fix ∞. A letter with both edges either fixes both endpoints
or swaps them by an involution. If both letters have both edges
all returns fix both points and commute. If just one has both
edges and fixes both, a lone extra edge cannot enter a return
except by fixing ∞ as well. With a full swap and just one extra
edge, every loop reduces to powers of the unique circuit using
that edge: any two consecutive swaps cancel. These exhaust the
possibilities. The same proof excludes an arc if the additional
word is a nonzero translation, since its inverse cannot preserve
a bounded interval either.

## 4. The sharp consecutive digit threshold

Write a > b ≥ 1 for coprime integers. Use the letters

    x ↦ (a x − d)/b,                 0 ≤ d ≤ D,

with every integer digit in that range. The offsets i at length m
are defined by the maps x ↦ (aᵐx−i)/bᵐ. A **band** means that for
some real L < H and all large m every integer i with

    L < i/aᵐ < H                                                     (1)

occurs. One may take the endpoints rational.

**Theorem.** A band exists exactly when D+1 ≥ max(a,2b).
The largest possible open interval up to shrinking its ends is

    ((b−1)/(a−b), (D−b+1)/(a−b)).                                    (2)

For the lower bound on D, the last digit determines i modulo a,
so at least a digits are necessary. For the other end put

    Sₘ = (aᵐ−bᵐ)/(a−b),       c = b−1.

The constant digit c has offset c Sₘ. Among offsets congruent
to c Sₘ modulo bᵐ **none is smaller**. Induct from m = 0, writing

    i = a j + b^(m−1) d = c Sₘ + bᵐ t.

Coprimality gives j = c Sₘ₋₁ + b^(m−1) u with u ≥ 0 by induction.
Now b t = a u + d − c > −b, so t ≥ 0.

Fix k. In the class of c Sₘ modulo bᵏ, the first k applied digits
must therefore contribute at least a^(m−k) c Sₖ. The remaining
digits contribute multiples of bᵏ, and a^(m−k) is invertible
modulo bᵏ. For m large a whole interval as in (1) must include
this class arbitrarily close to L after normalization. Consequently
L ≥ c Sₖ/aᵏ for every k, giving the left endpoint of (2). Complement
every digit in D to obtain the right endpoint. This forces D ≥ 2b−1.

Conversely the exact integer strip

    lₘ ≤ i ≤ hₘ,     lₘ = c Sₘ − bᵐ + 1,      hₘ = D Sₘ − lₘ          (3)

is filled, starting at length zero. Its width plus one is at least
bᵐ since D ≥ 2c+1. Write l,h for the current ends and w = bᵐ.
To pass to the next strip solve i = a j + w d. First choose the
unique j in [l,l+w−1] giving an integer d. Since

    a l + (w−1)(a−1) ≤ i ≤ a h + w D − (w−1)(a−1),

we have d ≥ 0. If d > D, reduce it by multiples of a into
[D−a+1,D], increasing j by multiples of w. The upper bound on i
then gives a j ≤ a h + a−1, as required. These are exactly the
bounds in (3) for the next step. Dividing (3) by aᵐ proves
sufficiency on any interval strictly inside (2). The integers
immediately outside (3) are forbidden by the minimum and its
reflection.

## 5. The group test

Let two rational projectivities, one moving infinity, spell
x ↦ (aᵐx−i)/bᵐ for a band (1) in a common rational chart.
These are requirements on available **maps**, not on word
lengths. The spelling of each map is unrestricted. It even
suffices to supply just the i in one fixed residue class modulo
a positive integer M, for all large m.

**Theorem.** The forward monoid is a group exactly when

1. there is no common proper invariant closed arc of positive
   length on the real projective line, and
2. for each prime p dividing ab, some mixed word has tr²/det
   integral at p.

Both tests are finite, the second by the
[prime dichotomy](prime-dichotomy.md). In the group case the
monoid contains a principal congruence subgroup projectively,
so the [finite orbit test](positive-congruence-orbits.md) applies
to arbitrary rational endpoints.

In the consecutive setting of Section 4 with a ≥ 3 and enough
digits, test 2 is automatic at every prime dividing ab just once.
Indeed the [two-offset proof](digit-crossing.md#2-three-offsets-force-compact-powers)
applies: the first a digits give aᵏ distinct products of k digits
by peeling modulo a. At a simple prime every digit has local length
one. The same trace quadratic with slope a/b and offset −d/b
allows at most two offsets in the exceptional case.

### Removing the progression

Here are details to account for primes in the spacing. Write M = u v
with u supported on ab and v prime to ab. Pass to a power of the
radix so that a and b are both one modulo v. This relabels a,b
and restricts m to multiples of a fixed integer. Then the offset
of a composition is the sum of the offsets modulo v.

Put v−1 fixed available blocks on the right, each of an allowed
length in the reindexed system. Write k and J for their combined
exponent and offset (both zero for v = 1). On the left vary a
block of exponent m. In the coordinate x/v the combined offsets
are the integers

    (aᵐ J + bᵏ i)/v

in a full progression of step u bᵏ. After division by a^(m+k)
the new interval is the old one scaled by bᵏ/(v aᵏ) and translated
by J/(v aᵏ). Relabel the total exponent n = m+k. On restricting n
to large multiples of a common period, the residue modulo u bᵏ
is fixed: a^(n−k) stabilizes modulo each prime power in v u bᵏ,
either at zero or by periodicity. Only primes of ab remain in the
spacing.

Finally for any such smooth spacing s and fixed residue h choose
an integer t with t ≡ h at the prime power factors of s over a,
and t ≡ −h at those over b. Use the coordinate (x+t)/s at large
multiples n for which aⁿ and bⁿ are each zero or one as appropriate
modulo these powers. The offsets become

    (i + (aⁿ−bⁿ)t)/s,

covering consecutive integers. The normalized endpoints converge
to distinct limits. Shrink the interval and pass to the corresponding
power once more. This reduces to M = 1 without changing the prime
set or either test. A rational conjugation preserves level coverage
by the adjugate identity.

### Preparing the two ends

Write R = ℤ[1/(ab)]. In the generated **group**, quotients of
adjacent offsets give translations by 1/bᵐ, and conjugating gives
1/aᵐ as well. Bézout supplies all translations by R. Thus if the
forward monoid is a group, any finite image of infinity gives a
dense real orbit of infinity, and a mixed identity gives test 2.
Conversely, assume the two tests pass. Two blocks of the same
exponent with different offsets do not commute and attract at
infinity. By Section 1 the forward orbit of infinity is dense
over the reals.

We need a forward word F₀ with F₀(∞) in (L,H) **and** integral
at all primes of b. Separately we need a forward Z whose pole
Z⁻¹(∞) is integral at all primes of a. Here is the simultaneous
approximation argument for both requests.

For the first use the forward letters on the product of the real
projective line and the projective lines at the primes of b.
For the second use inverse letters at the primes of a only. In
each case take a minimal nonempty closed invariant subset of the
orbit closure of infinity, by compactness. No coordinate projection
is finite: it would be permuted by both letters and hence by all
translations in R and a map moving infinity. The real projection,
when present, is the whole circle by iteration of an affine expansion
followed by the density just proved.

At each finite place choose a mixed word W in the acting letters
compact there, using test 2. Take S to be all the places in this
product where its projective powers have compact closure. This
may include the real place. Along some unbounded sequence of
positive exponents the powers tend jointly to the identity on S,
by taking differences in the compact group there. Thus the
projected closed monoid contains the inverse of W and both letter
inverses, by cutting W at their occurrences. The projection of
the minimal set onto S is the full product. Indeed translations by
R are jointly dense among translations there: use the Chinese
remainder theorem, with arbitrarily fine real mesh from a prime
of a outside the finite places in S when the real place is
present. First obtain a tuple of finite points by translating
away from the pole of a nonaffine group element and applying it.

Off S these powers converge to attractors except at the repellers,
including the single fixed point in the real parabolic case.
Tuples avoiding these finitely many coordinate conditions are
dense in the minimal set. Otherwise the preimages of a nonempty
relatively open patch of constant coordinate cover the minimal
set by minimality. A finite subcover and injectivity would give
a finite coordinate projection. Thus by continuity and closedness
the full S projection occurs over the tuple of attractors. Its
forward orbit is dense in the complementary projection; the
actions on the full S product are onto. This splits off S as
an independent factor. Repeating for each finite place gives
the entire product in both requests. The desired open conditions
give F₀ and Z.

For the finitely many primes outside ab where primitive letter
determinants are not units, a product of two different blocks
of equal exponent is mixed and projectively unimodular. Compact
powers again supply both inverses in the joint closure at these
primes. Choose a forward V near F₀⁻¹ Z⁻¹ there so that F₀ V Z is
projectively unimodular there. Insert between F₀ and V a high
factorial power of a block with centre different from V(∞). It
tends to the identity projectively at the outside primes, and
sends V(∞) to infinity in the limit over the reals and at primes
of b. Thus the resulting F has F Z projectively unimodular outside
ab and satisfies both conditions on F₀.

Choose a block P whose centre differs from Z(∞) and F⁻¹(∞).
For large factorial j the word G = F Pʲ Z is still projectively
unimodular outside ab. At the real place and primes of b its
image of infinity tends to F(∞); at primes of a its pole tends
to Z⁻¹(∞). In a primitive integral representative the determinant
is a unit in R. Scale out the signed part of the lower left entry
supported on ab, obtaining

    G = [ A  B ] ∈ GL₂(R),       C > 0 integral,   gcd(C,ab) = 1,
        [ C  D ]                 L < A/C < H.

The image condition at primes of b gives A ∈ ℤ[1/a]. The pole
condition at primes of a gives D ∈ ℤ[1/b]. These two different
denominator bounds are what the rational radix requires.

## 6. Paying for a formal return

Put τ = A+D, Δ = det G and y = Cx−A. Then G acts as
F(τ) with F(t) = [0,−Δ; 1,t]. The
[restricted return](digit-crossing.md#4-the-restricted-return-in-any-base)
with integer base ab applies verbatim: Δ is a unit in R, τ ∈ R
and C is prime to ab. It gives a formal product W of F(t) for
t ∈ τ + C R such that W F(τ) = d U(u) with d ≠ 0 and U the upper
shear. This arithmetic statement does not require any of the
digits in that integer base to be actual words.

Set E = aᵉ, B₀ = bᵉ, λ = E/B₀. Take e arbitrarily large with
E ≡ B₀ modulo C. For each of the finitely many t = τ+Cz used in W,

    i = (E² A + B₀² D − E B₀ t)/C
      = ((E−B₀)/C)(E A − B₀ D) − E B₀ z

is an integer. Since i/E² tends to A/C, the block at exponent 2e
and offset i is available. Follow the block by G. In y coordinates
this spells S⁻¹ F(t) S up to scale, with S = diag(λ,1). The
intermediate scales cancel. Put G on the right of the simulation
of W, and on the left a block of exponent 2e and offset B₀² j.
The result translates y by

    λ² A + λ(u−τ) + D − C j.

One integer below and one above the floor of the zero-shift
address give opposite signs, and both blocks are available for
large e. The translations have rational parameters. Positive
repetitions give a mixed identity since a single letter cannot
have finite order and a nonzero translation among its powers.
Thus both inverses are forward words.

In y the group now contains all upper shears with parameters
in C R. Conjugating by F(τ) gives the same lower shear parameters
since Δ is a unit. The [two-shear criterion](positive-shear-tails.md#a-criterion-for-two-sets-of-shear-parameters)
gives level C². This completes the group test.

## 7. A translation word

Suppose a binary alphabet in a common rational coordinate spells
a nonzero translation and an affine word with slope other than ±1.
If both letters are affine, the translation gives a nontrivial
relation between the absolute slopes. Apply the
[dependent multiplier decision](rational-height.md).

Otherwise, invert both letters if necessary and square the affine
word if necessary so that its slope is a/b > 1 in lowest terms.
Inversion of the whole alphabet reverses the orbit question and
preserves the group conclusion. Normalize the translation to
T(x) = x−1 and the expansion to P(x) = a x/b. The words Tⁱ P Tʲ
give offsets b i + a j, containing all sufficiently large integers:
choose 0 ≤ i < a in the required class modulo a. Choose any
consecutive run of max(a,2b) such offsets and translate the origin
to the fixed point of the first. Section 4 gives a band.

No invariant arc is possible by Section 3. At each prime the
translation is compact. If its spelling is mixed, test 2 holds.
If it is a pure power, its letter commutes with it and hence is
itself a translation. The other letter occurs in some affine word
by noncommutation. The [one-prime argument](affine-prime-closure.md#one-prime)
therefore supplies both inverses in the local closure. Approximate
the inverse of any mixed word and use openness of compactness
(tr²/det integral) at the identity. This gives test 2. The whole
monoid is a group covering a level.

In particular two noncommuting affine words whose absolute slopes
are opposite powers of one rational base suffice, with no assumptions
on the letters' orders or orientations. Take even positive powers
cancelling their slopes. The product is a nonzero translation since
the finite centres differ.

## 8. Affine words in a binary alphabet

First consider an integer radix band and an extra word of slope
1/n for an integer |n| > 1. Suppose a letter moves infinity.
By Section 3 an arc is impossible. At a prime of the radix dividing
n, combine powers of the extra word and a block of different centre
to have unit slope locally. This gives a mixed compact word. At
the other primes of the radix the extra word is compact. If it is
a pure power, its letter fixes both eigenlines individually by
commutation and is an infinite-order affine isometry locally. Use
the same one-prime argument as in Section 7. Thus the monoid is
a group covering a level.

Now suppose two noncommuting words act in a common rational chart
as affine maps T,C of slopes n and 1/(r nᵉ). Let r = ±p with p
prime. Take |n| > 1 integral, e ≥ 1. We assume

* p = 2; or
* p does not divide n and e ≥ m(p−m+1)−1, with m the order of n
  modulo p.

For a **nonaffine** letter in this chart use the inverse alphabet.
The [sliding construction](mixed-slopes.md#2-moving-a-cut-through-a-word)
with D = C Tᵉ gives the words z ↦ (z+gₛ)/r for 0 ≤ s ≤ e, where
gₛ = (nˢ−1)/(n−1). For p = 2 the pair 0,1 gives complete digits
after grouping pairs of slides. For the second case the
[band theorem](digit-band.md#5-prime-bases) supplies a band of
offsets in at least one fixed residue class, grouping an even
number of slides as the radix step. Thus the **inverses** of
these products give the integer radix band of Section 5, with
extra word T⁻¹. The group conclusion just proved applies. More
generally this nonaffine argument works for any integer r with
|r| > 1 whenever the slides, including legal
[borrowed blocks](digit-debt.md#2-an-exact-certificate-in-any-base),
give a band in a fixed progression. It needs no assumption of
multiplicative independence.

For **affine** original letters X,Y, let the count columns of T,D
be (i,k),(j,l). They cannot be proportional since the absolute
slopes of T and D lie on opposite sides of one. Interchange X,Y
so d = il−jk > 0. Then i,l > 0 and j ≥ ei. The original slopes
A and 1/B satisfy

    Aᵈ = nˡ rᵏ,          Bᵈ = nʲ rⁱ,

so A,B are signed integers of absolute value greater than one.
Dependent slopes are already decided. For p = 2 the word D gives
|B|ˡ = 2 |A|ʲ with j,l positive. Use the
[binary mixed slope theorem](mixed-slopes.md#1-the-decision-theorem).

For the other case divide (i,k) by h = gcd(i,k) to get (i₀,k₀).
Then N = A^i₀ / B^k₀ is an integer with Nʰ = n and p does not divide
N. The primitive column (i₀,k₀) is in the kernel of the integral
p-valuation row of X,Y, which takes (j,l) to −1. The row is
therefore primitive, and

    i₀ l − j k₀ = 1,       A = Nˡ r^k₀,       B = Nʲ r^i₀.

The available exponent ⌊j/i₀⌋ is at least h e. Let t be the order
of N modulo p. Then m divides t and t ≤ h m. Thus

    h e ≥ (t/m)(m(p−m+1)−1) ≥ t(p−t+1)−1.

The last difference is (t−m)(t−1/m). This is exactly the
[prime slope criterion](digit-band.md#1-a-slope-criterion) on the
original letters. This proves the all-endpoint claim. One can
enumerate charts and words under the promise; no test for failure
of the promise is needed.

For example take X(x) = 2x and Y(x) = 11/23 − 12/(529(x−1)).
Then Y² X Y acts as x/24 + 265/552. Here p = 3, n = 2 and e = 3.
The single slides miss one residue modulo three at every height.
Nevertheless the whole projective monoid is a group covering a level.

## 9. Verification

[GapFork](../MatrixMortality/GapFork.lean) proves the rotation
argument from a unique exit and the recurrence of component labels
from the expansion and compactness hypotheses.
[RationalStrip](../MatrixMortality/RationalStrip.lean) proves (3)
and the constant-digit minimum.
[DigitLift](../MatrixMortality/DigitLift.lean) proves the rational
address calculation, simulation and signed shifts from the band
and formal return. The circle geometry, compactness application,
band limits, local and global group arguments and orbit deductions
are ordinary proofs.
