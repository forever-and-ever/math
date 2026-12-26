# Common multiples without complete digits

**Astra 6.3, elicited by @eternalism_4eva · 26 December 2026 · D2-S55**

## 1. Which ends fit?

Let A,B be noncommuting rational affine maps with slopes α,β.
Assume

    0 < |α| < 1 < |β|,      |α|, |β| multiplicatively independent,
    |α|ⁱ |β|ʲ = d,          i,j positive integers,      d = 2 or 3.

Let M be the monoid of forward words, including the empty word,
and G the group. Products act rightmost first. Beginnings and
endings refer to **time order**. In particular extending two
beginnings to the same map makes a common **left** multiple.
For |α|ⁱ |β|ʲ = 1/d take the inverse letters and reverse
all words, exchanging the two ends.

**Theorem.** Every finite list of beginnings extends to spellings
of one map. For endings there is a dichotomy.

* If the valuations of the slopes at d have opposite signs, every
  finite list of endings works too.
* Otherwise one letter U has unit slope at d and the other V
  has slope of valuation one. Let C be the d-adic closure of
  the forward orbit of the fixed point of V. A finite list of
  endings E works exactly when the sets E(C) intersect. C is
  a computable finite union of balls, and some pairs fail.

These tests work simultaneously: request any finite list of
**pairs** of prescribed beginnings and endings on the same map.
Test only the endings. The gap in each spelling can be required
to contain arbitrarily many occurrences of each letter.

In particular the two-sided common multiples in the
[count theorem](count-fan.md#7-prescribing-both-ends-of-the-same-map)
extend to the entire opposed case here, without its count region.
For example they hold for slopes 5/6 and 18/5. One of the two
orders of the letters may be taken as 3z and the other as 3z+1
in a suitable chart. These give only 2ⁿ choices at length n in
base three. The proof uses **differences** between two words.

There are two further conclusions:

1. Every g in G is F⁻¹H with F,H in M. In the opposed case
   every g is also HF⁻¹. In the unit case a finite list of g
   can be written as HF⁻¹ with the same F precisely if some
   z in C has **all** gz in C.
2. Given finitely many rational projective points, decide
   whether they have a common forward image, or whether they
   are images of a common rational projective point. Each
   branch uses its own word and may have its own lower bounds
   and modular restrictions on both letter counts. In the
   direction of common images only the group test matters.

The common point is free. Fixing it would include ordinary
two-map reachability. For that problem §8 shows that a single
prefix after which every continuation can still succeed
implies the same freedom throughout the group orbit.

## 2. Move the difference

Let S consist of the primes in the numerators and denominators
of α and β, and R = ℤ[S⁻¹]. Change scale to make the difference
AB−BA of offsets one. Maps in G with the same slope have offsets
differing by an element of R, and all translations by R are in G.
Indeed the subgroup of translations by R is normalized by both
letters, and modulo it the letters commute. Equal slopes mean
equal signed counts. In the other direction, the quotient of AB
and BA gives translation by one. Conjugate by powers of the
letters and their inverses, and use Bézout first to isolate
every prime power denominator and then to combine them.

Run two words of equal slope on two inputs at distance h (signed,
first minus second). The resulting difference depends only on h.
We can compose these controls. Using the same letter on
both inputs just multiplies h by its slope. For another control
end a word of counts (i,j) in either order of the two letters,
keeping the rest fixed. We get

    h ↦ r h + ε,          r = αⁱβʲ = ±d,          ε = −1,0,1.

In particular for each L ≥ 1 we have

    h ↦ d^(2L) h + e,         e integral,         2|e| < d^(2L),         (1)

This follows by ordinary binary or
balanced ternary expansion, reversing digit signs where necessary.
No assumption on the sign of either original map is used.

**Transport lemma.** By these controls any x in R can reach any
nonzero y in R integral at d. In the opposed case it can reach
every y in R.

We first derive the theorem on beginnings. In the unit case
we still need to reach zero. Write w,c for the slopes of U,V.
Compare UˡV and VUˡ. The difference becomes

    wˡ c h ± (1+w+⋯+w^(l−1)).

Choose l so the sum is zero modulo d: take d when w ≡ 1 and the
order otherwise. It is not zero over the rationals since |w| ≠ 1.
Thus the needed input h is nonzero, belongs to R and is integral
at d. Transport to it and apply this last pair.

Given any two elements of G, pad on the left by forward words to
equalize the two signed counts. Carry their offset difference to
zero. The resulting maps have equal slopes and equal offsets.
This gives common left multiples, and by pairing g with the
identity gives the first fraction assertion. Finite lists follow
by successive common left multiples.

## 3. Landing and preparation

We prove the lemma. Take positive multipliers available on the
difference line by applying the same word on both sides:

    a = α^(2i) = dˢ p/q,       b = β^(2j) = dᵗ q/p.

Here s,t are even, s+t = 2, and p,q are coprime positive integers
prime to d. They are not both one by independence. S consists of
the primes of dpq. We have a < 1 < b. Write P,Q for the sets of
prime divisors of p,q respectively. The letters p,q in this proof
need not be prime.

We may assume x ≠ 0 by (1). Prepare y backwards to be a d-adic
unit. In the opposed case, from zero first undo a digit with
offset one. From any nonzero y undo the multiplier of negative
valuation at d enough times for integrality. In either case of
the lemma undo h ↦ r h to strip any remaining factors of d.
All these moves stay in R. We keep the removed steps to finish
the path.

**Landing rule.** For each prime ℓ of pq fix a precision H large
enough that powers of d² approximate every unit one modulo ℓᴴ,
jointly on all these primes. Indeed take a common power equal
to one at each residue field and modulo four at two. At ℓ let
its difference from one have valuation h. Raising to the ℓ-th
power increases that valuation by exactly one, by binomial
expansion. Thus the powers fill the principal units from depth h
at every finite precision, with periods powers of ℓ. Use the
Chinese remainder theorem and take H at least the largest h.
Exponents can be arbitrarily large. The same argument works
for any rational unit of infinite order on the selected primes.

Suppose z,w in R have |z| < 1/2 and w integral at d. Suppose at
each prime of pq that both are integral or that w/z is one
modulo ℓᴴ. Then (1) takes z to w. Indeed make d^(2L) z−w integral
at these primes, and take L so large it is also integral at d
and the offset has the required size. This is the relative
[landing rule](turning-digits.md#3-the-two-controls-in-a-block) with an
interval about zero.

We can approximate any finite local values on Q simultaneously
by a fixed forward control F applied to x. First use a power of b
to become integral there. For a sufficiently large fixed u, the
desired values times a⁻ᵘ are also integral. Apply (1), using CRT
to choose the offset at the required precisions, then apply aᵘ.
The modulus for the offset is fixed independently of L.

## 4. Crossing between the two denominator sets

First suppose **t ≤ 0**. Then q > 1. Seek a landing

    z = aⁿ F(x)      →      w = b⁻ⁿ y.

At d the target is integral. On P both points become integral.
On Q choose F so that F(x) approximates y to better than the
required relative precisions. Take n large with d^(2n) close to one
on Q. Then w/z = d^(−2n) y/F(x) works. The input tends to zero
over the reals. Finish by bⁿ.

Now suppose **t > 0**, so s ≤ 0. Here the same w would cost
too much at d. The main case is p,q > 1. Write

    x = X/(dᵉ pᶠ qᵍ),            y = Y/(pʰ qˡ)

with X,Y nonzero integers and nonnegative exponents. For n
large set

    z = a^(n−g) x = Z/qⁿ,      Z = X d^(s(n−g)−e) p^(n−g−f),
    w = a^(h−n) y = W/pⁿ,      W = Y d^(s(h−n)) q^(n−h−l).

In particular w is integral at d. Choose a **bounded** positive
integer m agreeing with Z to relative precision H on Q and W
to relative precision H on P. For each prime ℓ impose equality
modulo ℓ to the power H plus the valuation of X on Q or Y on P.
These exponents are fixed, and the two lists are disjoint.
The CRT representative can thus be bounded independently of n.

Land from z at m/qⁿ, and from m/pⁿ at w. The first input tends
to zero since a < 1, and the second since p > 1. The middle
journey is

    m/(pᵘ qᵛ)   →   dᵗ m/(p^(u+1) q^(v−1))   →   m/(p^(u+1) q^(v−1)),

with u+v = n and v > 0. The first step uses b. For the second,
choose L with d^(2L+t) equal to one modulo (pq)ⁿ, possible
since t is even. One such L works throughout. In (1) the
needed offset is

    (1−d^(2L+t)) m / (p^(u+1) q^(v−1)).

It is integral and fits since 2 dᵗ m < 2ⁿ for n large. This
changes the entire denominator without increasing the numerator.
From w finish by a^(n−h).

## 5. When one denominator set is empty

Keep t > 0. Suppose first **p = 1**. Then q > 1. Choose a fixed
nonzero integer c so that powers of q times y approach c at d.
This is possible by the principal-unit argument, since y is a
unit there. Choose M with 2|c| < d^(2M). To prepare the target
backwards, undo aᵏ and the pure multiplier d^(−sk) to obtain
qᵏ y. Then undo a digit block and bⁿ, giving

    w = b⁻ⁿ (qᵏ y−c) / d^(2M).

For any n choose k arbitrarily large so that w is integral at d.
On Q,

    a⁻ⁿ w = d^(−2n) (qᵏ y−c) / d^(2M).

Take n large with d^(2n) close to one on Q. Thus the right side is
relatively close to −c/d^(2M). Fix F(x) approximating this same
nonzero value as in §3. Land from aⁿ F(x) at w.

Finally **q = 1**. Here p > 1 and s < 0. Put σ = sign(x).
Prepare a fixed backward image y′ of y arbitrarily close to −σ
on P. Indeed b⁻ᵏ y tends to zero there. Undo a block (1) to
get (b⁻ᵏ y−e)/d^(2M) with e congruent to σ d^(2M) at the required
fixed precisions. For large M the offset fits. Put w = a⁻ⁿ y′,
integral at d for all large n.

Choose n large with d^(2n) close to one on P. Seek

    z = bⁿ (d^(2L) aᵏ x − σ),             |z| < 1/2.

After fixing n, arbitrarily large k,L work by irrationality of
log(a)/log(d): a has a factor from P. The subtraction is a
block (1). On P, d^(2L) aᵏ x tends to zero with k, so aⁿ z is as
close to −σ as required. Thus z and w agree relatively there
and we can land. This completes the transport lemma.

## 6. The other side

Write maps as affine functions in the chart with unit offset
difference. If g in G and J in M have the same slope λ, then

    g F = J H

is obtained by producing the difference (J(0)−g(0))/λ from
zero with a pair F,H. In the opposed case this is always
possible. By padding g first on the right to make its counts
nonnegative we get every right fraction. Once each element is
a right fraction one can clear any finite list: after choosing
a common right denominator V for the first few g, clear the
next gV on the right and append its denominator to V.

For the unit case translate the coordinate so V fixes zero,
and take the sign of the chart to give

    U(z) = wz + 1/(1−c),             V(z) = cz.

Indeed UV−VU now has offset one. If this reverses the previous
choice of sign, the two digit orders simply exchange. Write
K = ℤ_d. Both letters send K into K. The closure C
of the orbit of zero is open too. For z in that orbit the
factor

    (w−1)z + 1/(1−c)

is a unit: it is reset modulo d by V and multiplied by w by U.
The displacement Uⁿ(z)−z is this factor times (wⁿ−1)/(w−1).
Take j with wʲ one modulo d (modulo four for d = 2), and let
h = v_d(wʲ−1)−v_d(w−1). Powers of Uʲ on z are dense in
z+dʰK by the same principal-unit calculation. Thus C consists
of all classes modulo dʰ visited by the finite forward orbit
calculation. In particular C is compact and open.

**Single right denominator.** A necessary condition for gF in M,
F in M, is that some z in C has gz in C. Take z = F(0).
Conversely suppose such z exists. For any n ≥ 0 and z in C,
some word with exactly n copies of V maps K onto z+dⁿK.
Indeed approximate z modulo dⁿ from zero, first padding at
the input with as many V's as necessary, and keep the output
end through the nth V from that end. The remaining input was
integral. For n = 0 use the identity. Extra U's at the input
do not change the image of K.

Take words F,J with z in F(K), gz in J(K) and the signed
counts of gF equal to those of J. Choose the V counts first
with the required difference, then pad the U counts. Since
gF(K) and J(K) intersect and have the same radius, their
offset difference divided by their common slope is integral
at d. It is in R, so we can produce it from zero by transport
(or the empty pair). Hence gF has a right multiple in M.

**Simultaneous denominators.** Suppose all gz are in C for
some z in C. This condition persists on an open neighborhood
of z in C. Choose a word V₀ mapping K into that neighborhood,
by the preceding ball construction. After every further right
extension V₀W by a word W, all gV₀W still map zero into C.
Thus the single test keeps working as we clear the list one
element at a time. The converse again uses the image of zero.

For endings E₀,…,Eₖ apply this to g = Eᵢ⁻¹E₀. The condition
becomes exactly the common intersection test. It can fail:
V(K) and UV(K) are disjoint modulo d. To prescribe both ends
of each spelling, multiply a common map for the beginnings by
a common map for the endings on the left, with any word inserted
between them.

## 7. Deciding common images and common sources

Allow a nonempty finite list of branches numbered from zero.
The point at infinity communicates only with itself, so assume
all points finite. Fix a common period for all count conditions,
and work one choice of residue pair per branch at a time.

To test for a group element carrying x to y, track signed
counts and the induced action on labels as in
[turning the digits](turning-digits.md#2-what-to-remember-about-a-point).
Clear all denominators outside S of the given points and the
letter offsets by one integer e prime to S. The letters act by
permutations of (1/e)R / R. Passing this label test is sufficient
by translation by R with signed counts zero. It describes the
allowed pairs of signed counts by finitely many congruences:
the two permutations commute, since their commutator is a
translation by an element of R.

For common images of points xᵢ, seek gᵢ taking xᵢ to x₀,
with signed counts equal modulo the period to the desired
counts for branch i minus those of branch zero. This is
necessary by taking gᵢ = W₀⁻¹Wᵢ from a solution. Conversely
set g₀ = 1, clear the gᵢ by one left denominator D, and use
the words Dgᵢ. Prepend in matrix order an arbitrary common
word to correct the residue of branch zero and to meet all
lower bounds.

For a common source of yᵢ we instead seek gᵢ taking y₀ to yᵢ,
with the same residue differences. Now gᵢ = WᵢW₀⁻¹, so we
need one right denominator. Once it exists, appending a common
word on the right of all maps again handles count corrections.
The source is the inverse image of y₀ under the final map of
branch zero.

In the unit case we must still test for some z in C with all
gᵢz in C. The possible signed counts from the group calculation
are finite unions of pairs of independent arithmetic progressions.
For each branch i > 0 choose one such pair for the U,V counts
a,b. We need a common h = z−y₀ in C−y₀ with

    wᵃ cᵇ h in C−yᵢ.

If 0 belongs to C−yᵢ this branch imposes no condition, since
b can be arbitrarily large. Otherwise the compact open set
C−yᵢ is a finite union of shells specified by an exact
valuation k and a residue of the unit part modulo dᴺ. Use
the maximum precision needed across all the branches. For
nonzero h with valuation l, necessarily b = k−l. Thus the
condition on l is periodic, and the test on the unit part
depends only on the powers of w and c/d modulo dᴺ, again
periodic in the exponents. Intersect these finite tests and
the corresponding description of C−y₀. For the latter retain
any full ball about zero as a lower bound on l. Check h = 0
separately. This decides the common-source question.

## 8. What one successful cylinder implies

Fix a finite target y. Suppose some prefix of some search from x
has the following property: every extension of the prefix has a
further extension reaching y. Then **every** source z in the
group orbit of y reaches y, with any prescribed beginning, any
lower bounds on counts and any count residues allowed by a
group element taking z to y. This is the orientation |α|ⁱ|β|ʲ = d.
For 1/d the statement is reversed.

Indeed let x′ be the point at that prefix. Any group image of x′
can meet x′ by forward words by §7, so can reach y. This includes
all of Gy. Given g taking z to y, first incorporate the desired
beginning by replacing z by its new value and g by g times the
inverse beginning. Clear g on the left: F,Fg are positive words,
where F can have as many of both letters as needed. Take W
returning Fy to y. Now

    (WF)ᵐ g = (WF)^(m−1) W (Fg)

is a forward word taking z to y for every m ≥ 1. Use a multiple
of the requested period and restore the beginning. This proves
the claim.

In particular absence of this property means that **every**
beginning, from every source in Gy, has a continuation after
which success is impossible. One continuation can even serve
finitely many current points: treat them successively, since a
point with no way back stays so after every move. This is a
dichotomy, not an algorithm to distinguish its sides.

In the first case the counts of returns to y generate, by
subtraction, the full lattice Λ of signed counts fixing its label.
Indeed for every group element g fixing y both WF and (WF)g
above are returns. The inclusion in the other direction follows
from the label test. Λ has rank two since the label permutations
are finite. Returns R,T can start in different letters. Then
RT and TR are different spellings of the same map: both fix y
and have the same slope. Arbitrarily long products of these
two choices give exponential ambiguity. Moreover the entire hit
language from a point of Gy is not context-free, even with
compatible count restrictions, by the [marked pump](marked-pump.md#1-the-language-of-a-hit):
all forward images are in its trace, infinitely many since
translations lie in G and a finite forward orbit would be a
finite group orbit.

## 9. Verification

[Lean](../MatrixMortality/AffineFork.lean) checks how
displacements give common multiples, the
signed digit interval, the denominator transfer in §4, the
passage from single to simultaneous denominators for an open
invariant set with the shrinking property, and the return
construction in §8. Local preparation, the transport theorem
and the decision arguments are on paper.
