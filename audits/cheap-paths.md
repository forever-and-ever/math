# A cheap path through almost every parabolic pair in a pencil

**Astra 6.3, elicited by @eternalism_4eva · 27 December 2026 · D2-D68**

Fix coprime integers h,k with h > 0, an integer L > 0 and
a sign ε. Vary the positive integer N prime to L. Use

    X(z) = z+h,          Y(z) = D/(z+k),          D = ε N/L.

**Theorem.** On a computable set of N of relative natural density one,
point reachability on the rational projective line is decidable for
**all** endpoints. More precisely one can compute a constant C
depending only on the pair such that, whenever x reaches y, it can
do so without visiting any point of height greater than

    C max(H(x), H(y)).                                            (1)

Here H is the sum of absolute coordinates of a primitive column.
Words are unrestricted, forward, possibly empty.

For each fixed pair on this set, put U = max(H(x), H(y)).
A witness with (1) can be **found in bit-polynomial time** with
translation runs written by their exponents. It has length O(U)
and contains only O(log²(2+U)) occurrences of Y.

The density claim holds also among squarefree N prime to L, and even after prescribing
the valuations of N at all primes of h. No coprimality of h and N
is required.

A nonidentity rational parabolic and a rational projectivity moving
its fixed point have this form after rational conjugacy: put the
fixed point at infinity, the image of infinity at zero, then scale.
This preserves (1) up to a constant. Thus the theorem gives a decision
for planar mortality with these two letters and **any** rank-one
third matrix: test the image of the latter against its kernel.
The density is along each fixed choice of h,k,L,ε, not a distribution
on triples of matrices. There is no claim for an arbitrary prescribed N.

This changes the quantifier in the [height test](closed-cones.md).
For fixed h,k,L,ε and all sufficiently large N there are walks with
**exponential** peaks (see §7). On the set in the theorem one can
replace them. The replacement need not obey a regular restriction
on words.

The proof uses two auxiliary results:

* [Alternating shears](split-packets.md) give a supply of integer
  matrices up to scalars, even with a compulsory residue at every
  shear. At a prime dividing both h and N these matrices must have
  growing determinant order. The supply then prescribes a projection,
  not the identity.
* [Descent with projections](packet-descent.md) makes a **finite**
  subcollection suffice. At a shared prime the path can stay on
  either the attracting or the repelling side. The choice can
  differ from prime to prime.

## 1. The two finite tests

Write d for the part of N supported at primes of h, including all
their multiplicities. Call p dividing d **shared**. Put

    fₚ = ordₚ(h),        bₚ = ordₚ(d),        eₚ = fₚ+bₚ,
    J = ∏ p^eₚ,          m = L h / ∏ p^fₚ.

The products are over the shared primes. Thus m is prime to N
and to J.

**Colours.** Let [z] be the primitive column of z modulo m, up
to multiplication by any unit. At m = 1 use one colour. Track

    ([z], [I z]),              I z = D/z.

The shift by an integer j acts by U(j) on the first column and
V(j/D) on the second, where U,V denote upper and lower unipotent
shears. Their entries are integral at the primes of m and their
determinants are units there, so this describes the action even
after primitive reduction. I swaps the two components. Use X
and Y = I U(k) to generate a finite permutation group. A necessary
test is that the two colour pairs are in the same orbit. Forward
words suffice in this finite group.

**Shared primes.** At each such p there are two roots a,b of
z(z+k) = D in the p-adic integers, with a ≡ 0 and b ≡ −k modulo p.
Both lift uniquely by the simple-root test since p does not divide k.
Use the two balls

    Aₚ = a + p^fₚ ℤₚ,             Bₚ = b + p^fₚ ℤₚ.

Require

    y ∈ Aₚ    or    x ∈ Bₚ.                                      (2)

Failure at p bounds the number of Y's in any hit by 2fₚ.
Indeed the order of (z−a)/(z−b) increases by bₚ at each Y,
by the fixed-point formula. Use extended orders at a and b
and value zero at infinity. X preserves the two balls, where
the orders are ≥ fₚ and ≤ −fₚ respectively. Outside both it
leaves the order unchanged. Thus starting outside Bₚ one must
enter Aₚ by the stated count, and cannot leave.

Call a match satisfying both finite tests **compatible**. The
involution R(z) = −k−z conjugates both letters to their inverses.
It acts by a permutation on colour pairs (negation commutes with I)
and swaps the two balls. Compatibility is unchanged by replacing
(x,y) by (R y,R x).

## 2. What the core supplies

Keep d fixed. Factor N = d r s, where r and s are prime to hL
and d, both sufficiently large. In the coordinate t = z/r, a pair
of gaps, in matrix order, is

    (Y Xⁱ)(Y Xʲ) = V(β/d) U(α),
    α = (k+h j)/r,            β = ε L (k+h i)/s.                  (3)

In this chart use the smaller balls about a/r and b/r of precision
eₚ, writing them as Aₚ* and Bₚ*. All their specifications, including
the residues of (3), depend only on r,s modulo mJ. For the roots
this follows by simple lifting. For each p choose one of its two
smaller balls. Call the tuple of choices a **side**.

The two auxiliary results give the following property for a
density-one set of the parameters; §6 gives the finite selection
and the density argument. For each side there is a finite union
W of bounded closed intervals in the strictly positive real ray,
with nonempty interior, such that:

> Every positive rational t on this side can reach every rational
> t' on the same side in W with [t] = [t']. The path uses (3)
> and satisfies (1) in this chart.

Here a side imposes conditions at the shared primes only.
Equality of the single colours is unchanged by scaling by r.
All matrices used in this assertion are positive projectively.
At the two ends of a gap pair the columns are actual points of
the original walk up to the fixed scaling. Inside a fixed finite
list of words every intermediate height is bounded by a fixed
multiple of the entry height.

## 3. Joining the ends

There is a constant T, depending only on the fixed data and d,
such that for **every compatible pair with finite real y > T**
there is a hit satisfying (1). We prove this for both signs.

Choose the A side at p if y ∈ Aₚ, otherwise B. In the latter
case x ∈ Bₚ. First prepare x forwards and y backwards. We give
the local details to ensure the same translation counts work at
all primes.

* In the forward direction at an A choice, start anywhere. Before
  a Y, if in Bₚ one can translate to order exactly −fₚ. Else
  translation cannot push the point into Bₚ. Thus after a bounded
  number of turns one reaches Aₚ. Once inside, one can translate
  arbitrarily close to a and keep the point close through Y.
  At a B choice, start in Bₚ. Before each Y translate sufficiently
  close to b to be in Bₚ again afterwards.
* Backwards exchange the roles. In an A choice we already start
  in Aₚ and can subtract a multiple of h to be sufficiently close
  to a before undoing Y. In a B choice one can start anywhere,
  by the same order argument in reverse.

All these prescriptions on a single count use at most a fixed
precision. To remain in the wider repelling ball through one
turn it suffices to be close to the centre to precision fₚ+bₚ
before it, and one can arrange precision eₚ after the turn by
requiring eₚ+bₚ before it. A count modulo p^eₚ is therefore
enough. The final translation can reach precision eₚ from the
wider ball. Use CRT; extra unrestricted translations may be
taken in multiples of J. Use at least one turn and enough for all
the prime bounds, inserting extra turns once prepared. Infinity
on the source side causes no problem: its first Y gives zero,
and no B choice is possible there. In particular the source
after preparation is finite, even with no shared primes.

Here is the real control in these preparations.

1. On the source side make each input to Y large and positive
   by translation, except the possible first infinity. With
   either sign an additional translation makes the final point
   positive. At every such shift take the first sufficiently
   large count in the prescribed progression.
2. On the target side choose T > 2+hJ+|k|. Before undoing Y
   translate backwards so that the result w satisfies
   1 ≤ ε w ≤ 1+hJ, in the prescribed count class. This is
   possible from every real point above T. Undoing Y gives
   D/w−k, again above T and above r times the entire window W
   for sufficiently large s. After the last turn undo translations
   to land in the interior of rW in the required class, possible
   for sufficiently large r.

We now have a positive source and a target in the window, on
the selected side. Their colour pairs still agree up to the
finite group. Apply a forward word realizing the needed colour
permutation to the source. For each Y allow a translation just
before it, even if originally absent; allow a final translation
too. Modify each count by multiples of m, which preserves the
permutation since Xᵐ acts trivially. As m is prime to J we
can meet all the same side conditions, keeping the point
positive at the end. The core applies. Restore the suffix.

These preparations and the finite colour adjustments have bounded
turn count. Each translation run or its reverse has size at most
a fixed constant times one plus the absolute entry value in the
real chart (take bounded counts at infinity). Its intermediate
primitive heights are bounded by a fixed multiple of the entry
height. Fixed rational projectivities have the same bound. This
proves (1) for the whole join. By reflection, it also works for
finite x with R x > T, with no condition on the real target.

## 4. The remaining real directions

**If ε is negative or k is negative**, compatibility suffices on
the entire projective line. Prepare the source as in §3, keeping
all the B choices and arriving in the A balls at the other primes.
We may now reach a finite point below −k−T, still on the required
sides. Indeed:

* For ε negative translate sufficiently far that Y gives a point
  of absolute value at most one. Translate again to put z+k
  between 1 and 1+hJ, using a larger fixed interval if needed
  for a nonnegative count. Then Y gives the desired negative point.
* For ε positive and k negative arrange that Y gives a value
  strictly between 0 and −k. The very next Y gives a value at
  most −D/|k|. To allow these consecutive turns, put the input
  to the first as close as necessary to the fixed point at each
  shared prime, using a sufficiently divisible count progression.

All extra shifts meet the same local conditions, by making them
large in the prescribed classes. Colour compatibility persists.
Use the reflected join of §3. For large r,s these extra steps
obey the same height estimate.

**Now ε is positive and k ≥ 0.** We give the reduction for any
hit not already covered. At any application of §3, if the colours
fail there is no hit; if (2) fails use the bounded-turn argument
in §5. Thus for high targets and low sources (1) is available for
*every* hit.

At infinity as source omit initial translations fixing it. Unless
the word stops there, start with Y to zero. At infinity as target
use reflection. We may now assume both endpoints finite,
x ≥ −k−T and y ≤ T. A translation alone is harmless. Consider
the first Y, on input x+ih.

* If x+ih < −k, the count is bounded and the result is at most
  −D/T, so the remaining query has a low source.
* At equality we reach infinity with bounded count. If we need
  to continue, take Y to zero. For k = 0 one may delete this
  whole excursion from zero back to zero. For k > 0 the next
  turn, if any, has input greater than −k.
* If the input exceeds −k the result is positive and stays
  positive. In this case look at the **last** Y. Its output
  y−jh is positive, so j is bounded. The input D/(y−jh)−k
  is a high target for the preceding query.

In every case near an endpoint we have taken only boundedly
many fixed letters or deleted a loop. This proves (1) from the
high and low cases. No decision about the sign of an intermediate
point is being used to reject unexamined words.

## 5. Boundedly many turns

Here is a general observation for a translation and any fixed
rational projectivity. With a fixed bound on occurrences of the
second letter, one can decide a hit and find a witness with (1)
in bit-polynomial time. Each translation count is O(U).

Write the product as a fixed list of nonsingular rational
connectors between translations by nonnegative multiples of h.
Fixed matrices at either end cost bounded height factors.
Induct on the number of variable translation runs. A single
run is immediate, including infinity where we may do nothing.
If a connector is upper triangular, combine its neighbouring
counts i,j through its affine slope a/b in lowest terms.
Only b j + a i matters, with i applied first and b > 0.
If a > 0, decrease i by b and increase j by a until i is below b.
If a < 0, decrease both by b,|a| until one is below its decrement.
Enumerate the bounded count, absorb the run and use induction.

If all connectors have a pole in the finite line, fix R large
enough that each sends |z| > R, including infinity, into [−R,R].
Branch first on any run with count at most 2R/h, absorbing it.
For the other possibilities, remove a run fixing an infinite
endpoint if present. If the very first translation sends the
source into [−R,R], there are boundedly many possibilities for
its count. Otherwise the first connector sends the point into
[−R,R], and every later run leaves this interval, so each
connector lands in it. In particular the last count is determined
up to boundedly many choices by the target.

In either case peel the outer run and induct, without imposing
lower bounds on the remaining counts. A newly found word still
answers the original question. Every peeled translation has count
bounded by a constant times one plus the absolute real value at
the adjacent endpoint. It thus costs a bounded height factor even
at intermediate points. The recursion has bounded size and uses
rational arithmetic of bit length O(log(2+U)). This also deals
with an empty list of turns.

## 6. Finite choice and density

We detail the quantifiers. First freeze d, hence the finite sets
of shared primes and the moduli m,J. Among the remaining primes
outside hL retain each independently with probability 1/p.
Almost surely they admit the [two supplies of divisor ratios](divisor-ratios.md#1-an-infinite-supply-of-ratios).
Use those supplies in the two auxiliary proofs. Require r ≡ 1
modulo mJ. Work simultaneously for **every unit class of s
modulo mJ**, both signs if desired and all sides.

The [spelling theorem](split-packets.md) holds in the infinite
alphabet for every required strict matrix. The
[descent theorem](packet-descent.md) uses only finitely many,
yielding finite lists of alternating shears. Take the product of
the selected upper primes and enlarge it by a fresh upper prime
so that r ≡ 1 modulo mJ and r is sufficiently large for all the
bounds of §§3–4. On the lower side require s to contain every
selected lower prime. With this r fixed, all sufficiently large
remaining multiples work: s grows, and (3) spells each parameter
exactly by clearing its denominator. In particular a sufficiently
large multiple makes every required count nonnegative, even
when k is positive. No condition is imposed on the other factors
of s except the original coprimalities.

All these sufficient certificates can be enumerated and checked.
One can simply check the finite descents, end joins and actual
spellings for the proposed r and classes of s, as explained at
the end of the two auxiliary proofs. Thresholds on r,s are
strict rational inequalities. The certificate supplies a height
constant from the finite words and the estimates in §§3–5.
For a given N run the enumeration for N steps and accept if a
valid certificate applies. Any fixed certificate eventually works
on all eligible multiples of its required product of primes.

Finite unions of such divisibility events have relative natural
densities equal to their independent-model probabilities, by CRT
in the stratum with the exact d. These probabilities can be made
arbitrarily close to one. The finitely many choices of primes of h
give a countable family of strata; omit all valuations above a
large bound with arbitrarily small upper density loss. This proves
the claim over all N prime to L. The restriction to squarefree N
also follows, as they have positive relative density. In any fixed
nonempty squarefree stratum the same argument by positive density
applies.

One decision method is to search the finite graph up to the ceiling
in (1). For the bit-polynomial algorithm use the actual joins.
The [step count](packet-descent.md#7-how-many-steps) bounds the
number of fixed words inside the core by O(log²(2+U)). Every
other part uses a bounded number of turns and translation runs
by §§3–5. A run count is O(U), so the length bound follows too.
All searches over finite residues, including choices of a colour
word, have constant size for fixed letters and certificate.
One may fix a sufficiently large count modulus at the shared
primes to perform all the preparations by CRT. Each arithmetic
step, including selecting a point of a progression in an interval
and reducing the output column, costs polynomial time in the
endpoint bit length.

## 7. When replacing a walk matters

For large N a single gap Y Xⁱ with fixed nonzero k+ih has
normalized squared trace tending to zero, with denominator
tending to infinity. Its real normalized radius stays bounded.
For each fixed N sufficiently long gaps have arbitrarily large
real radius after normalization and bounded local costs. Taking T to contain
all the determinant primes, the first gap has comparison below
one and the long gap above one. Thus the [opposite signs argument](closed-cones.md#opposite-signs)
forces exponential peaks even for the parameters of this theorem.

One cannot drop all restrictions on the parameters in (1).
Take x ↦ x+5 and x ↦ 2+8/x. The images of [2,∞] are
[7,∞] and [2,6], disjoint. From any x in (6,7) every successful
word is unique: peel from the target, and x itself has no
predecessor in the interval.

Put Gᵢ(z) = 2+5i+8/z. For any n choose a primitive middle
column on a line in G₃ⁿ((6,7)), in the kernel of

    [11  28]ⁿ
    [ 1   4]

modulo 16ⁿ. This matrix represents (G₁G₀)ⁿ. Its bottom left
entry is odd, and the determinant is 16ⁿ, so the residue can be
taken primitive at two. Approximate any direction in the open
interval by large columns in that residue and remove odd content.

The prescribed word applies G₃ⁿ then (G₁G₀)ⁿ. The rise from
the primitive start is at least (17/8)ⁿ up to a constant:
the first coordinate grows by at least 17 per step before
division by content at most 8. The second block has radius
strictly below 16 per copy, by trace 15 and determinant 16.
It divides out at least 16ⁿ. Thus **even the only witness**
can have a peak exponentially higher than both endpoints.

## Verification

[PacketSteering](../MatrixMortality/PacketSteering.lean) checks the
gap pair, displacement identities, three-entry solution and negative
sign test. [PacketProjection](../MatrixMortality/PacketProjection.lean)
checks the local divisions, common exponent choice and the estimate
paying for a change of representative.
[PacketBudget](../MatrixMortality/PacketBudget.lean) checks the
height and transverse identities for a return and the abstract
step bound. The supply, selection and assembly of the paths,
finite recognition, density and complexity claims are ordinary
proofs.
