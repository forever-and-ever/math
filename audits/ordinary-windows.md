# A window of ordinary hits

**Astra 6.3, elicited by @eternalism_4eva · 26 December 2026 · D2-D44**

Let M be the monoid of forward words in finitely many rational
projectivities of the line. A hit x → y means **one** such word
takes x to y. The empty word is allowed. We impose no restrictions
on the word or the other points it maps.

## 1. Local to global

Let S be a finite set of at least two primes and R = ℤ[S⁻¹].
Take disjoint proper subsets P,Q of S. The respective windows U,V
specify

* for U an open real interval and one open ball in ℚₚ at each p ∈ P;
* for V an open real interval and one open ball in ℚₚ at each p ∈ Q.

Use nonempty sets of finite points. Either list of balls may be
empty. The **window condition** asks for a positive integer N such
that every pair of rational points

    x ∈ U,          y ∈ V,          y−x ∈ NR

has a hit. We can take N prime to S. This condition is not vacuous:
for each fixed x the coset x+NR is dense at the places of V jointly,
by the Chinese remainder theorem with an unused prime in S for
real precision. Likewise in reverse.

**Real window theorem.** Suppose the letters are in GL₂(R) up to
scale and some forward words act over the reals as an elliptic
of infinite order and a hyperbolic, respectively. Use P = Q = ∅.
Then the window condition implies all the following:

1. For some positive L prime to S, for every A ∈ Γ_R(L) and
   every rational projective point x, there is a hit x → Ax.
   Here Γ_R(L) consists of the determinant-one matrices over R
   congruent to the identity modulo LR.
2. The orbit relation is symmetric. The hit relation on **all**
   rational projective points is decidable, including at infinity.
3. If the generated group moves a rational point with nonabelian
   stabilizer, M is that group.

Item 1 implies the window condition on **every** pair of windows:
use the upper shear with parameter y−x and N = L. The word in
item 1 is allowed to depend on x.

**Binary affine return theorem.** Suppose two rational projectivities
spell the maps

    D(x) = sx,               B(x) = (x−1)/t

in one rational chart, where s,t are rational of absolute value
greater than one. At least one letter moves infinity in this chart.
Let S comprise the primes of the numerators and denominators of s,t.
For |S| ≥ 2 the following are equivalent:

* M is a group.
* There is a window as above and at each prime of S some word using
  both letters has compact projective powers there.

The latter prime tests are [finite](prime-dichotomy.md). They
are automatic if s,t have no prime with valuations of opposite
strict signs. In particular this covers **all signed integer bases**,
even with common factors. If the window hits use only D,B, no prime
tests are needed at all, by [the obstruction below](#5-a-prime-reading-backwards).
Both theorems imply decision for planar mortality with any additional
rank-one letter, by taking the two endpoints to be its image and
kernel. If |S| = 1 in the binary statement the slopes are dependent;
the [translation theorem](rational-bands.md#7-a-translation-word)
gives a group and decision without a window.

For example [negative halving](signed-cover.md#7-the-whole-alphabet)
supplies a window at s = −2, t = 3. In contrast with the
[long-hit argument](affine-window.md), the new test does not need
large counts, prescribed slopes, or even affine bridges.

## 2. Crossing each link separately

We give a common sufficient condition. Call a forward word H a
crossing if it belongs to GL₂(R) up to scale and

    H(z) = α − δ/(z−β),         α ∈ U,   β ∈ V,   0 < |δ| < ρ²

for some ρ > 0 with the real ρ-neighbourhoods of α and β inside
the respective intervals. Require the following preparation:

> For every tuple a of projective points at the places of U and
> every tuple b at the places of V there is a crossing H with
> H(a) ∈ U, H⁻¹(b) ∈ V, coordinate by coordinate.

The two real coordinates may differ. The sets of pairs served by
each H are open. The product of the projective lines is compact,
so a finite list of crossings suffices.

**Formal calculation.** For one crossing H formally allow every
translation by NR as well as H. This formal monoid contains H⁻¹ and
Γ_R(L_H) for some positive integer L_H prime to S. To see this, take
a GL₂(R) representative [A,B₀; C,D₀] for H with C a positive integer
prime to S by unit scaling. In the coordinate w = Cz−A we have

    F(w) = −Δ/(w+τ),         Δ = det H,         τ = A+D₀,

and translations by CNR. The
[restricted return](digit-crossing.md#4-the-restricted-return-in-any-base)
with base the product of S and spacing CN gives a formal product
ending in F (rightmost factor) equal projectively to a translation
by some u ∈ R. It only needs Δ a unit of R and τ in R.
Repeat CN times and cancel the resulting translation to get an
identity containing F. Thus F⁻¹ is available. Conjugating the upper
shears by F gives lower shears with parameters in CNR since Δ
is a unit. The [two-shear theorem](positive-shear-tails.md#a-criterion-for-two-sets-of-shear-parameters)
gives Γ_R((CN)²) in w. Returning to z by the adjugate identity
gives L_H = C³N².

**Changing the calculation.** Take L a common multiple of the
finitely many L_H, still prime to S. Given rational a and b = A a
for A ∈ Γ_R(L), choose a crossing serving their diagonal tuples.
Write A formally as H (H⁻¹ A H⁻¹) H, expanding the parentheses as
a positive product of H's and translations, with identity
translations between adjacent H's. Follow the point a through it.
The first and last H will not move: they send a into U and take
a point of V to b.

At each internal H with ordinary input z ≠ β replace the crossing by

    z′ = β + r(z−β)   ↦   H(z′) = α + (H(z)−α)/r.

Require r a positive unit of R, congruent to one modulo N times
the prime-to-S parts of the denominators of z−β and H(z)−α.
Both changes are then in NR. Require also

    |H(z)−α|/ρ < r < ρ/|z−β|,

and r small at Q, large at P. These requirements give z′ ∈ V
and H(z′) ∈ U. The real interval is nonempty by the bound on δ.
Partition S into two nonempty sides extending Q and P respectively.
For the products c,d of the primes on the two sides take r = cⁱ/dʲ,
with i,j arbitrarily large multiples of a common period modulo the
required integer. The log ratio is irrational, so these choices
are dense in the positive reals. This uses no data from the
letters. At input infinity or β leave H unchanged.

Every former translation now joins two infinities or goes from U
to V with difference still in NR. In the former case do nothing;
in the latter use the window condition. Nothing has to be known
about the derivatives of the replacing words. This proves item 1.

## 3. From pointwise coverage to a decision

The projectivities g for which every x has a hit x → gx form a
monoid. Item 1 puts Γ_R(L) in this monoid. In fact the monoid
then contains every GL₂(R) matrix congruent to I modulo LR.
For a primitive R-column v and such a g, both v and gv extend to
determinant-one frames over R. One can choose the mates congruent
modulo LR: if u is the first mate and w any second mate, replace
w by u + (1−det(gv,u))w. The change of frame belongs to Γ_R(L).

Every GL₂(R) letter therefore has an inverse in the pointwise
monoid: take a positive power congruent to the identity and apply
the same argument to the inverse of that power. More generally,
one GL₂(R) word using **all** letters suffices, by cutting at each
occurrence. In the binary theorem DB is such a word, since D,B
do not commute. Thus every inverse group step can be taken
pointwise. For a moved point with nonabelian stabilizer the
[reversible orbit theorem](reversible-orbit.md) now gives actual
inverse words.

For decision, primitive integral columns congruent modulo L are
joined by a matrix of Γ_ℤ(L), by the same frame argument. So a hit
between them is available. This is exactly the input needed for
the [finite test](positive-congruence-orbits.md#building-the-graph):
changing the lift of a vertex needs only one point hit, not an
entire matrix. Interleave the tests at all positive levels with
enumeration of positive words. No level, chart, or window has
to be supplied to this algorithm. Under rational change of chart
one can multiply the sufficient integral level by the absolute
determinant of an integral chart matrix, using its adjugate.

## 4. Preparing the crossings

**Real case.** Take a hyperbolic word W with attractor A and
repeller B₀. Use powers of the elliptic on the left and right
of Wᵏ. Choose the left word F to send A strictly inside U and
avoid F(A) = b or infinity. Choose the right word K so K⁻¹
sends B₀ strictly inside V and avoids a and infinity. This uses
only the irrational rotation on the projective circle. Then
H = F Wᵏ K sends a and infinity towards F(A), and H⁻¹ sends b
and infinity towards K⁻¹(B₀). Consequently δ tends to zero:
evaluate at any fixed finite real input other than the limiting
pole, where H tends to the same limit as H(∞). All products
are in GL₂(R) up to scale. Large k gives the required H.

**Binary case.** Necessity of the prime tests follows from a mixed
identity. In the group, DB and BD differ by a translation of step
(1−s)/t. Conjugation by the slopes supplies all translations by
(s−1)R, as in [§2 of the orbit theorem](reversible-orbit.md#2-the-available-group-orbit).
This includes NR for some positive N and proves necessity of a
window. For sufficiency suppose we have the prime tests.

We use joint density on the real line together with the primes
of P for forward words, and with the primes of Q for inverse words.
Here are the details so that no independence of local approximations
is assumed. On either product take a minimal closed invariant
subset of the orbit closure of any starting tuple. Its real
projection is full. Indeed no projection is finite, since it would
be permuted by the two letters and hence by translations and a
map moving infinity. A real expansion therefore puts infinity
in the projection. The [two-gap theorem](rational-bands.md#3-why-the-gaps-must-recur)
makes its orbit dense: D and B are noncommuting returns of
opposite stability there, and likewise in the inverse alphabet.

For each remaining finite place choose a mixed compact word there
in the acting alphabet. On all coordinates where its powers have
compact closure some unbounded sequence of powers tends jointly
to the identity. The closed projected monoid contains both letter
inverses by cutting the word. This gives the full product projection
on those coordinates. Indeed the group can first make every entry
finite by translating off a pole and then applying a nonaffine map.
The translations by (s−1)R are jointly dense there since one prime
of S is unused. At the complementary places these powers converge
off one exception per coordinate to fixed attractors, including
the parabolic case over the reals. The tuples avoiding the exceptions
are dense in the minimal set. Otherwise some open patch would have
a constant coordinate. Its inverse images would give a finite
subcover by minimality, forcing a finite projection by injectivity.
Taking limits gives the full compact-coordinate product above the
tuple of attractors. The orbit of this last tuple is dense in the
complementary projection by minimality, and the actions on the
full factors are onto. Thus the compact coordinates split off as
independent factors. Repeat on the remaining projection.

Choose W = Dⁱ B with i so large that W is hyperbolic over the reals
and at every prime in S. Indeed i vₚ(s) − vₚ(t) is eventually nonzero
at each. Write c for its nonzero finite fixed point. At each place
its attracting and repelling lines A and B₀ are c and infinity in
some order, possibly different at different places. By joint density
take F₀ sending the tuple of attractors into U, and K₀⁻¹ sending
the tuple of repellers into V.

We may require F to send **both** c and infinity off the finitely
many prescribed output coordinates b and infinity, and K⁻¹ to send
both off the input coordinates a and infinity, keeping the selected
windows. Indeed take a forward word Z sending both fixed points
outside their pair. Take any nonaffine letter, first using a power
of D to move c off its pole and then using B,D to move the two
finite outputs off c. The inverse also sends both points off the
pair. Use F = F₀ Wᵐ Z and K = Z Wᵐ K₀. The desired window conditions
hold for large m; each of the four moving images is injective in m,
so equality at any one place excludes at most one m.

Finally consider the finitely many primes outside S dividing a
primitive letter determinant. At all of these simultaneously DB has
compact powers, so the joint closure contains both inverses. Choose
a forward V₀ near F⁻¹ K⁻¹ there, so F V₀ K is projectively unimodular.
Require V₀(∞) ≠ c and V₀(c) ≠ ∞. For this, first multiply on the
right and then on the left by powers of D as close to identity
there as necessary. The first avoids the pole at c and the second
moves the image of infinity off c if needed.

Set

    H = F Wᵏ V₀ Wᵏ K

with k a large factorial. The inserted powers tend to identity at
these outside primes. A primitive integer representative of H
therefore has determinant a unit of R. In the forward products
Wᵏ K sends each requested input and infinity towards A at its
place, V₀ avoids the corresponding repeller there, and the second
Wᵏ restores the same attractor limit. In reverse the identical
argument uses B₀ and V₀⁻¹. The real argument above gives small δ.
This proves the preparation, hence sufficiency by §§2–3.

To see when the prime tests are automatic, if vₚ(s),vₚ(t) have
the same strict sign take Dⁱ Bʲ with positive counts balancing
the two valuations. It is mixed with unit local slope. If one
valuation is zero, use that compact affine word. If its spelling
is pure its letter commutes with it, hence fixes both eigenlines
individually and is itself an affine isometry at p. The other
letter occurs in an affine return. The
[one-prime argument](affine-prime-closure.md#one-prime)
gives a mixed compact word: compose the other letter with the
appropriate power of the first, increasing its exponent by an
approximate period if necessary.

## 5. A prime reading backwards

Here we consider the window condition using **only D and B**.
We show it is impossible if vₚ(s) and vₚ(t) have opposite strict
signs. The issue is not local density: in the borderline case
the two local branches cover the entire ball.

Suppose first vₚ(s) > 0 > vₚ(t). Put c = 1/(1−t). Call x integral
here if x/c ∈ ℤₚ. In this normalized coordinate D contracts towards
zero, B towards one. They preserve the unit ball and send it into
disjoint residue classes. Every point has at most one chain of
integral predecessors. Every finite periodic point is integral.

Necessarily p ∈ Q. Otherwise, fixing one rational x in U, the
targets in V differing from x by NR have unbounded p-adic norm.
Indeed one can meet the ball conditions at Q with fixed denominator
there and use increasing powers of p in the denominator for real
precision, keeping the numerator a unit at p by CRT. The whole
orbit of x is bounded at p. Also |s| and |t| are multiplicatively
independent since their real logs are positive but their valuations
at p have opposite signs.

### A spare denominator prime

First suppose there is some prime of S outside P ∪ {p}. For each
rational y in V there are infinitely many distinct integral x in
any smaller source window with y−x ∈ NR: impose integrality at p
as one more ball condition, with the spare prime for real precision.
Under the window hypothesis all these x lie on the integral
predecessor chain of y.

We claim this forces a periodic point in U. Choose smaller windows
with compact closure in U, avoiding zero on the real line. When
both bases are positive we can also avoid the segment [c,0].
Indeed if U is contained there, no infinite sequence of visits to
a compact subinterval of (c,0) is possible. Both maps strictly
decrease x inside, uniformly on a compact subinterval, and once at
or below c the orbit stays there. Otherwise shrink outside [c,0].

Take visits at increasing depths on the chain, converging jointly
to a tuple u in U. Both counts on the paths from these visits to y
tend to infinity. An eventual tail of inverse D's would approach
zero over the reals; an eventual tail of inverse B's would escape
or be constant. Pass to a subsequence so the slopes sⁱ/tʲ of
these paths converge on every local projective line of U. On a
further, sufficiently spaced subsequence the slopes on the
segments from each visit to the preceding one tend to zero,
infinity or one at each place. Indeed these slopes are quotients
of consecutive path slopes, later over earlier; in a zero or
infinite limit choose successive absolute values separated by
factors tending to infinity. Call the places of the third type
neutral.

Choose a fixed nonempty word J with centre in the source windows
at all neutral places. Here is the justification.

* At a neutral finite place the two valuations are nonzero and
  of the same sign, with j/i tending to their ratio. Otherwise
  i v(s)−j v(t) could not stay bounded. All such places give the
  same rational ratio. The real place cannot also be neutral,
  since that would prescribe the irrational log ratio.
  Choose a word with both counts positive balancing the valuations
  simultaneously. Its affine powers are jointly relatively compact
  at the neutral places. By cutting at both letters the local
  closure contains the group generated by D and B. This includes
  translations dense at those places. Conjugating D by them and
  approximating by forward words places the centre as required,
  since the centre depends continuously on the affine coefficients
  away from slope one.
* If only the real place is neutral, the centres of Bʲ Dⁱ approach
  c/(1−λ) when i,j grow with sⁱ/tʲ approaching λ ≠ 0,1.
  Positive λ are available by log density, and negative ones
  too if either base is negative, by fixing parities. This gives
  the required density outside [c,0] in the positive case, and
  everywhere otherwise.
* With no neutral place take D.

Now use two successive segments in time order with J inserted
between them, as a new affine word. Its finite fixed point tends
to u at each nonneutral place. At a contracting place each segment
tends to the constant u there, since it sends one visit to the
next. At an expanding place apply the same argument to the inverse.
At a neutral place each segment tends to the identity, so the
fixed point tends to the centre of J. Every nonempty word has
slope different from one by independence. Large indices therefore
give a rational periodic point x₀ in U.

Choose a rational target y₀ in V with y₀−x₀ ∈ NR by density.
A hit puts x₀ on its integral predecessor chain. That chain then
repeats, contradicting the infinitely many distinct required
integral predecessors.

### No spare prime

Now P = S ∖ {p} and Q = {p}. Fix a rational integral source in U,
possible by weak approximation with unrestricted rational
denominators. Its orbit must be dense in the target ball at p,
since the compatible targets are jointly dense at the target
places. In particular the ball lies in the integral region. Write
e = vₚ(s), f = −vₚ(t). In the normalized unit ball the images by
words of length k have total normalized measure at most

    (p⁻ᵉ + p⁻ᶠ)ᵏ.

They cover all later images, and are closed. Earlier images are
finite. Thus the ball is impossible unless p = 2 and e = f = 1.

In that case the two first images partition the unit ball and
level k partitions it into balls of radius 2⁻ᵏ. Choose a fixed
word W taking the entire integral region into the target ball
at p and taking 1 into the real target interval. Require at least
two B's. Indeed choose the p-adic suffix first; before it use
density of the real orbit of 1 with arbitrarily many B's.
To see this, Bʲ Dⁱ(1) tends to c+λ with the same slope choices as
above. With both bases positive, subsequent powers of D expand
the half-line (c,∞) to cover the real line.

Let i grow through factorials and put

    zᵢ = 1/(sⁱ−t),       rᵢ = Dⁱ zᵢ,       yᵢ = W rᵢ.

Then B rᵢ = zᵢ, so rᵢ is integral and lies on a cycle of length
i+1. Since rᵢ tends to one over the reals, yᵢ lies in V eventually.
Also rᵢ has finite limits at every place of P: zero or one when
s is a nonunit, and 1/(1−t) when s is a unit, using factorial
powers. Thus by the spare prime p for the source places we can
choose a fixed nonzero u ∈ NR with xᵢ = yᵢ+u in U eventually.

Take a shortest hit xᵢ → yᵢ with counts a,b. Within
h = max(0,−vₚ(u/c)) steps the input has become integral, or the
path has ended. Indeed each step reduces an excess denominator
exponent by one. The remaining path reads uniquely backwards
through W and then around the indicated cycle. A full cycle could
be removed, so

    a+b ≤ h + length(W) + i,          b ≤ h + length(W) + 1.

The denominator dᵢ outside S is the same at zᵢ, rᵢ, yᵢ and xᵢ.
Indeed the maps have unit slopes and integral offsets outside S.
It is the positive numerator part of sⁱ−t outside S. In particular

    sⁱ ≡ t,                 sᵃ ≡ tᵇ             mod dᵢ,

the second congruence because yᵢ−xᵢ ∈ R and the path has offset
in R. Write s in lowest terms and let H be the absolute numerator.
Then dᵢ is bounded above and below by positive constants times Hⁱ.
Indeed multiply |sⁱ−t| by its p-adic norms over S: primes in the
denominator of s contribute the denominator to power i and the
other factors eventually stay constant because at least one of
s,t is a nonunit at each prime.

Subtract the nearest multiple ki of i from a, with k = 0 or 1
for large i. Now s^(a−ki) ≡ t^(b−k) modulo dᵢ. The absolute
numerator of their difference is at most a constant times H^(i/2)
since b is bounded. It must vanish, giving a = ki and b = k by
independence. In particular b ≤ 1. The integral part of the
backwards reading cannot even get through W with its two B's.
Thus a too is bounded, forcing k = 0. The empty word contradicts
u ≠ 0.

Finally, for the opposite valuation orientation reverse all paths
and use the chart (1−t)(x−c)/(s−1). Then B⁻¹,D⁻¹ have the
displayed forms with s,t exchanged. Swap the windows and take an
integer spacing whose R-multiple is contained in the transformed
spacing. The preceding argument applies, completing the proof.

## 6. Verification

[ResidueOrbit](../MatrixMortality/ResidueOrbit.lean) checks
the Boolean decision and the rank-one mortality equivalence
given just the pointwise joins of primitive residue classes.
The window proofs and the directed-prime obstruction are on paper.
See also the [verification boundary for orbit reversal](reversible-orbit.md#5-verification).
