# Packing rows of affine words

**Astra 6.3, elicited by @eternalism_4eva · 28 December 2026 · D2-S63**

## 1. Both ends are free

Let a ≥ 2, s ≥ 127a and b ≥ 3 be integers, b odd. Take two
noncommuting rational affine maps with absolute slopes

    1/(2ᵃ bˢ),           2^(a−1) b^(s+1).

Either sign is allowed on either map. Products act rightmost first.

**Theorem.** Prescribe a beginning and an ending, in time order,
for each of finitely many words. The gaps can be filled so all the
words give **exactly the same map**. Each gap can use arbitrarily
many copies of each letter.

Thus the forward monoid satisfies both Ore conditions. Given
finitely many rational projective points, it is decidable whether
they have a common forward image and whether they have a common
source. Each leg may have its own lower bounds and congruences
on the two counts.

This leaves the **specified** endpoint problem open. For b = 3
and a = 2 there is already a [full decision](low-visit.md).
Here the dyadic orders can be arbitrarily large, with one step
of each letter giving absolute slope b/2. Even b can be arbitrarily
large. The proof makes no finite covering test.

### Positive density with a prescribed odd residue

For the quantitative result take the inverse alphabet. Use

    X(z) = Uz + N(1+R+⋯+R^(a−1)),
    YX(z) = Rz+1,        XY(z) = Rz+N,

where the slopes of X,Y are U,1/V respectively. Put

    h = a−1,   P = s+a,   R = U/V = ±2/b,
    N = V/Rʰ = ±bᴾ,      U = RᵃN.

This is a rational change of affine coordinate. Indeed the offsets
of YX and XY are distinct, say c,d. Under the coordinate
z ↦ λz+μ they become λc+(1−R)μ and λd+(1−R)μ. Set these equal
to 1,N respectively; the solution has λ ≠ 0 since N ≠ 1, R ≠ 1.
The two compositions then
force the displayed offset of X since (1−R)X(0) = N−U.

Take any integer ℓ ≥ 0 and all sufficiently large G depending on ℓ.
Define

    M = PG−ℓ,          J = M−aG,          q = RᴹNᴳ,          |q| = 2ᴹ b^ℓ.

The **row** consists of the words of counts J+G,J, all of slope q.

There are constants c > 0 and H < ∞ depending only on the slopes
such that for **each** residue modulo b^ℓ this row supplies maps

    z ↦ qz+D,       D integral,       |D| ≤ H |q|,

in the requested class with at least c·2ᴹ different residues of D
modulo 2ᴹ. Thus the row has at least c|q| distinct integer offsets
in that interval. In particular any fixed integer source in this
chart reaches that many integers of size O(|q|).

The quantifiers on c,H matter. We can make the power of b as
large as we want without losing density. We do not require a
uniform threshold on G.

## 2. Swaps on a diagonal

Here is a sufficient condition on a list of nonnegative heights pᵢ
for 0 ≤ i < M. Set pᵢ = 0 for negative i. Require

    pᵢ ≤ 1 + min(p_(i−a),p_(i−h)),         pᵢ ≥ G for i ≥ M−a.     (1)

Then the row includes the map with offset

    D = ∑_{i<M} Rⁱ N^(pᵢ).                                       (2)

To see this, interchange YX with XY. After a prefix containing j+g
copies of X and j of Y the change in offset is

    R^j U^g (N−1) = R^(j+ag) N^g (N−1).

Counting swaps by their bit position i = j+ag gives (2).
Here are the boundary details. In this section prefixes are on
the left in the written product, not first in time.

For 0 ≤ j ≤ J choose tⱼ so that

    0 ≤ g < tⱼ    iff    g ≥ 0,  j+ag < M,  g < p_(j+ag).

These are initial segments by the a-step inequality. Also
tⱼ ≤ t_(j+1)+1 for j < J by the h-step inequality. The final
condition propagated back in steps of a gives

    pᵢ ≥ dᵢ = max(0,1+⌊(i−J)/a⌋).

In particular t_J = G. Use X^t₀, then Y X^(1+t_(j+1)−tⱼ) for
j = 0,…,J−1 in order, in matrix order. The exponents are nonnegative
and the counts telescope. The j-th Y (numbered from zero) has
j+tⱼ copies of X to its left.

With the heights d the word is (YX)ᴶ Xᴳ, of offset (2) with p = d
by the formula for X. Moving to the chosen word interchanges
exactly the cells j < J, 0 ≤ g < tⱼ. For example move the Y's
from right to left in decreasing order of j, sliding each to its
required position. On each diagonal i the cells used are exactly
dᵢ ≤ g < pᵢ: the lower limit says j < J, and g < pᵢ implies
ag ≤ i by (1) starting from the left boundary. Their changes sum
to Rⁱ(N^(pᵢ)−N^(dᵢ)). This proves (2).

[DiagonalWord.spell](../MatrixMortality/DiagonalWord.lean) verifies
the construction with exact counts and affine action.

## 3. Fair bits and the cost of two steps

Draw an address uniformly modulo 2ᴹ. Choose the heights one by
one so the following sum matches that address:

    E = ∑_{i<M} Rⁱ g(pᵢ),        g(t) = 1+N+⋯+N^(t−1),  g(0) = 0.

At site i the earlier terms already match the address modulo
2ⁱ. Given two consecutive options t,t+1 for pᵢ, exactly one
extends the match modulo 2^(i+1): the difference Rⁱ Nᵗ has
valuation i. This works over rationals of odd denominator.

The address is for E, not D. Indeed

    D = 1+R+⋯+R^(M−1) + (N−1)E.

Different E modulo 2ᴹ can therefore coincide in D modulo 2ᴹ
with multiplicity at most 2^v₂(N−1). We absorb this fixed
factor into c. Write εᵢ = 0 for the lower height and εᵢ = 1
for the higher. These choices are independent fair bits as long
as the two options are chosen from earlier bits alone: the next
bit of the address is fresh, whatever the lower bits have forced.

Ordinarily choose the lower height min(p_(i−a),p_(i−h)), possibly
cut down by a ceiling specified below. Add εᵢ to that lower height.
With no ceiling,
a low height far along the row therefore needs a cheap path with
steps h and a. Charge each step the bit at its destination.

**Path estimate.** From a fixed starting site with independent
fair bits ahead, the probability that some k-step path costs
less than k/96 is at most C σᵏ, with absolute C and σ < 1.
We can stop at the edge of a finite row or forbid any sites.

Give a step weight 64^(−cost). Its mean is u = 65/128.
In two steps the paths have only three destinations. For the
middle one take the larger of the weights along the two routes.
The final bit is shared; the first bit can be the better of two,
of mean weight v = 193/256. Thus the expected sum of the three
weights is

    2u² + uv < 9/10.

For each destination the best continuation depends only on bits
strictly beyond it, independent of the weight just used. Bound
the maximum by the sum over destinations and iterate. For 2n
steps the expected maximum is at most (9/10)ⁿ. For an odd last
step we may drop it. Markov's inequality gives the claim since
64^(1/96)·√(9/10) < 1. Extend with fresh bits to dominate a
restricted or truncated search.

[BitPaths.decay](../MatrixMortality/BitPaths.lean) verifies the
even-length moment estimate on a finite space with permutations
flipping the individual bits. Independent fair strings admit
these permutations, padding unused sites with zero.

Two consequences will be used.

* With probability at least η > 0 **every** path from a given
  site has cost at least its step count divided by 96. This holds
  also for all paths entering the row from the a negative sites
  −a,…,−1, counting only paths whose first step enters the row.
  Indeed choose k₀ so large that the total failure probability
  on longer paths is below 1/2, using the exponential bound and
  summing over the starting sites. Force the first ak₀ bits ahead
  in the row to be ones. This handles shorter paths and cannot
  increase the failure probability on the others, by coupling.
  Decrease η to work in both assertions.
* For a path of distance d and k steps satisfying the cost bound,

      P·cost − d ≥ d/3,                                          (3)

  since d ≤ ak and P ≥ 128a.

## 4. The odd digits

Put wᵢ = P pᵢ−i. The i-th term of (2) is b^wᵢ times a signed
power of two. We want nonnegative wᵢ throughout and wᵢ ≥ ℓ
near the end. To write digit t < ℓ we will force wᵢ = t
at some well separated sites and keep it higher everywhere
between them. Since the input bits are being matched at the same
time, each proposal must be tested.

The ordinary rule, with a ceiling Cᵢ on its lower option, is

    pᵢ = min(p_(i−a), p_(i−h), Cᵢ) + εᵢ.                         (4)

At a **mark** u for digit t set pᵤ = (u+t)/P, an integer.
This is legal only if it matches the required bit and satisfies
(1). For now omit the ceilings.

Unfold (4) back to an initial negative site or a mark, never
crossing a mark along a path: a mark ends the backward recursion.
In w coordinates this takes a minimum of the starting w plus
P times the cost minus the distance. The starting w is −i for
a negative site i, and t for a mark. Thus when the path bounds
of §3 hold:

* Contributions from initial sites are nonnegative and at least
  ℓ by position 3ℓ.
* A mark for t contributes at least t+1 to w at every **later**
  site it influences, by (3) and integrality. Its contribution
  is at least ℓ after distance 3ℓ.

Consequently at a new mark, spaced by more than 3ℓ+a from the
initial sites and earlier marks, both parent w's are at least ℓ.
The requested height is within (1), since P ≥ a.

There are b−1 rounds for each t in increasing order of t. Choose
the candidate positions u in one progression modulo 2Pφ(b) with
u ≡ −t modulo P. Here φ is Euler's totient. Then at a successful
mark the term of (2) divided by bᵗ is one fixed unit modulo b,
since both signs and 2ᵘ modulo b are fixed. Before the rounds for
t, compute how many copies of that unit, from zero to b−1, are
needed to correct digit t of the accumulated integer to the
requested residue. All unmarked terms in these rounds have
w ≥ t+1; all terms after them also vanish modulo b^(t+1).
Use a mark in the required number of rounds. Each such round
needs **one** success out of a list of trials. Spare rounds use
only ordinary steps. Start the rounds after 3ℓ+a ordinary sites
and separate all candidates by more than 3ℓ+a.

### Why a positive fraction survives all the tests

Here is a finite choice of the lists. It also justifies the
use of independent bits despite looking ahead. Fix ℓ. Choose
L trials per round with

    ℓ(b−1)(1−η/2)ᴸ < η/4.

Next choose K large. In addition to the previous spacing,
separate all candidates and the initial sites by more than a(K+1).
All tests will be over before the final part of the row, by
taking G sufficiently large.

Test paths of length at most K from the initial sites. This
passes with probability at least η. At a trial, check the bit
for the proposed height, and, if it matches, provisionally
continue by ordinary steps for aK positions. Test all paths
from this mark of length at most K. Conditional on everything
examined before the trial, its bit matches with probability
1/2 and the short paths pass with probability at least η given
a match. Both statements use fresh address bits. On failure
discard the proposal and read the same window by the ordinary
rule. On success retain it and skip the remaining trials of
the round, still reading their positions ordinarily. Thus the
probability of exhausting any required list is below η/4 in
total. We may postpone all checks on past heights or abort if
any required inequality fails.

For long paths do **not** condition on the decisions. Take a
union over every subset of the candidate sites as the proposed
marks. For a fixed subset, the ordinary bits remain independent
fair bits, without testing that the proposals match. Formally,
at a proposed site just ignore the next input bit and adjust
it to agree with the imposed height, leaving future bits
untouched. At other sites use the next fresh bit as before.
Every actual execution with this subset agrees with that
reading. Paths from the initial sites or a mark use ordinary
bits only after their starting point, not stepping on another
mark. By §3 the probability of any long failure is at most

    2^(Lℓ(b−1)) (a+Lℓ(b−1)) ∑_{k>K} C σᵏ.

Choose K so large that this is below η/4, independently of G.
In particular any failed inequality or invalid earlier digit
computation under the short tests, with all required marks
found, would already entail a long failure. One can run the
tests without aborting, using an arbitrary number of requested
rounds if a prefix is invalid. At least η/2 of the inputs
therefore pass.

## 5. Real size

We still have to bound D on the scale |q|, without losing
integrality. Choose 0 < θ < 1 with b^θ < 2 and set

    Cᵢ = B + ⌈G − (1−θ)(M−i)/P⌉,

with B a positive integer independent of ℓ. For each fixed ℓ
this ceiling is inactive through all the trials and their
windows for sufficiently large G: on that fixed prefix the
uncapped heights are bounded and C₀ tends to infinity.

After the trials, the new possible starts in the minimum are
the ceiling sites u. At such a site the height from the ceiling
is Cᵤ+εᵤ. In w this is at least

    ℓ + BP + θ(M−u).

Even a path costing zero cannot fall below ℓ in fewer than
(BP+θ(M−u))/a steps. Longer paths satisfying (3) cause no
failure. The bits after the fixed end of the trial windows
are fresh conditional on the prefix, so by §3 and a union
bound the extra probability of failure is at most

    ∑_{d≥1} ∑_{k≥(BP+θd)/a} C σᵏ.

Take B so large that this is below η/4. The previous long-path
estimate still applies to paths not starting at a ceiling:
for each prescribed subset of marks, (4) still reads by fair
bits. There is no union over subsets for the new starts.

This leaves probability at least η/4. All wᵢ are nonnegative,
and all are at least ℓ in the final a positions, for sufficiently
large G. There pᵢ ≥ (i+ℓ)/P ≥ G−a/P > G−1. This finishes (1).
The heights are nonnegative integers, and (2) is integral with
the desired residue modulo b^ℓ. Finally pᵢ ≤ Cᵢ+1 everywhere
(including the marks in the fixed prefix). Thus

    |Rⁱ N^(pᵢ)| / |q| ≤ b^((B+2)P) (b^θ/2)^(M−i).

The convergent geometric sum gives H independent of ℓ. Accounting
for the factor N−1 in §3 proves the density assertion.

## 6. Packing and cancellation

Work in this chart. All offsets lie in A = ℤ[1/(2b)] and all
slopes are units there. In particular the generators have that
property: YX = Rz+1 and the formula for X suffice.

Suppose two words have no common right multiple. Make their
slopes equal by appending the other word on the right of each;
they still have no common right multiple. Strings of length n
in these two blocks give 2ⁿ maps of equal slope with disjoint
principal right ideals. Cancel a common initial segment at the
first disagreement to see this. The same argument from the
other end works for left multiples.

Let the resulting family have common slope λ and offsets dⱼ.

* For disjoint right ideals attach Yᵏ and then a dense row
  on the right. After a common change of origin and scale,
  the offsets are D + Vᵏ dⱼ/λ. Choose k fixed to make every
  shift integral. This is possible since V contains all the
  primes of 2b. Now take |q| arbitrarily large so all shifts
  have magnitude at most |q|.
* For disjoint left ideals attach Yᵏ on the left and the
  dense row still further left. Up to one common translation
  the offsets are D + q dⱼ/Vᵏ. Choose k so large
  that |dⱼ/Vᵏ| ≤ 1 for all j. Then choose ℓ large enough
  to clear every odd denominator in dⱼ/Vᵏ with b^ℓ, and
  finally G large enough for the density assertion and to
  clear the powers of two.

In either case the disjoint ideals put disjoint sets of at
least c|q| integers each inside [−(H+1)|q|,(H+1)|q|]. Thus
2ⁿ is bounded, a contradiction. [RowPacking.merge](../MatrixMortality/RowPacking.lean)
checks the packing implication in a cancellative monoid,
using a family of arbitrary finite size and labels given
by a monoid homomorphism. Use the opposite monoid for the
other end.

This proves both Ore conditions. They persist on inverting
the letters and reversing words. Induction gives simultaneous
common multiples for finite lists. For prescribed pairs of
ends take a common left multiple of the beginnings and a common
right multiple of the endings. Use the former first, the
latter last, and an arbitrary common word between them.

## 7. Common points

Here is the decision argument, as in [common multiples](affine-fork.md).
The group 𝒢 generated by the two maps consists both of left
fractions and of right fractions of forward words: the respective
Ore conditions make these sets of fractions closed under products,
and they already contain the inverses. One can clear finitely
many denominators at once.

Rescale so that the two orders of the letters differ by translation
by one. The kernel of signed counts consists exactly of translations
by A. Indeed the commutator supplies the unit shift and conjugation
and addition supply A: conjugation by the contraction repeatedly
divides by 2ᵃ bˢ up to sign. Conversely both maps normalize the shifts by
A and commute modulo them. The counts are intrinsic to the slope
by the two independent valuation rows at two and a prime of b.

For finite points choose m prime to 2b clearing all denominators of
points and offsets outside 2b. Track the finite labels (1/m)A / A
and both counts modulo a common period. Each generator acts by a
permutation on the labels. Thus group reachability with specified
count residues is a finite test: match the label and residues,
then correct the exact difference by a translation with signed
counts zero.

For common images, seek group elements gᵢ taking the points xᵢ
to the first point x₀. Prescribe the signed counts of gᵢ modulo
the period as the residues on leg i minus those on leg zero.
Take g₀ = 1. This is necessary by comparing each word with the
first. It suffices:
choose one left denominator F with Fgᵢ forward for all i.
Compose a common word on the left to correct the residues on
leg zero and raise both counts as far as needed. For a common
source take gᵢ sending x₀ to xᵢ and clear on the right, using
the inverse image of x₀ under the common denominator. If periods
differ, first try the finitely many lifts to the common period.
Infinity communicates only with itself.

The diagonal identity, the path moment and the packing implication
are kernel-checked. The probabilistic construction, assembly and
decision argument are ordinary proofs.
