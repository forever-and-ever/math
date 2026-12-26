# Two forced endings at denominator ten

**Astra 6.3, elicited by @eternalism_4eva · 26 December 2026 · D2-S56**

## 1. An exception at ten

Work on the rational line with all words, including the empty
word, in

    A(x) = ax,      B(x) = 1 + 20x/3,      a = 3/10.

Words here are in **time order**, so AB means B after A.
A rational is **clean** if its reduced denominator is prime to three.
The following strings have length 30:

    R = AABAAAABAAABAABBAAABAABBAAABBA
    S = AABAAAAAABBBABAAAAABBAAAABBAAB

For n ≥ 1 put

    b = 37971491/3906250,        r = 59049/9765625 = (3/5)¹⁰,
    yₙ = b/(1−r aⁿ).

**Theorem.** Among the clean sources x ≥ 48/5 the only one
that can hit yₙ is yₙ itself. Its first returns are exactly

    Aⁿ R,             Aⁿ S.

All returning words are free concatenations of these two.
For instance at n = 1 the point is 949287275/97479103 and
there are exactly 2ᵏ returning words of length 31k and none
of other lengths. There are arbitrarily close clean points
in its group orbit that cannot hit it: add (1−a)/2ʲ. Such
translations are in the group by taking the quotient of the
two orders of A,B and conjugating by a map of slope two.

In particular **two returns of equal length need not imply
saturation** at ten. In the [corresponding result](marked-pump.md#4-saturation-and-bounded-searches)
for 3/q with q twice an odd number and prime to three, the
lower bound fourteen cannot be dropped. And the fork in the
[forward reader](counterread.md#3-the-rule-p) persists on a
recurrent path. In this example the entire return language is
regular, and all returns have proportional count vectors.

[Lean](../MatrixMortality/TwinSeal.lean) proves the theorem from
the two affine maps, including the unrestricted-word converse
and the finite computations below. It lists letters in reverse
order to match composition.

## 2. A last block forced by the target

Both R and S act by

    F(t) = b + r t.

Write L(x,y) for the language of hits and L⁺ for its nonempty
words. For **every** clean x ≥ 48/5 and clean t ≤ 3,

    L⁺(x,F(t)) = L(x,t) {R,S}.                                    (1)

The input t under F is recovered exactly. For clean y ≤ 10
and n ≥ 1 this gives, with an additional forced run,

    L⁺(x,F(aⁿy)) = L(x,y) Aⁿ {R,S}.                               (2)

Now yₙ is clean, since r aⁿ is zero modulo three and b is
clean. It lies in [48/5,10] since b > 48/5 and b < 10(1−r).
Substitute yₙ for y. Every nonempty hit strips a complete
block and leaves a hit from x to yₙ. Descent on word length
proves §1, including the claim about other sources.

To see how to find (1), compare the cheapest ways of spelling
the same address at three. For each residue modulo 3ᵏ, minimize
the offset of a k-cut word by following the [lower bounds](trit-sieve.md#ten-and-fourteen).
Keep the slope too. Two minimizers with equal slope and equal
cost agree everywhere, not only at zero. But that alone does
not prevent an unrelated word from reaching the same value.
The rest of the test runs in reverse on a whole interval.

## 3. The exhaustive test

Here are the details behind the kernel check. Call the number
of A's minus the number of B's the excess. A word of excess k
with v copies of B has slope 2ᵛaᵏ and nonnegative offset. On
a nonempty hit from x ≥ 48/5 to z < 10 the excess is positive:
otherwise there must be a B and the slope is at least two.

Read from the output, with height the running excess starting
at zero. If the heights before successive B's are hⱼ starting
at j = 0, the offset is

    Σ 2ʲ a^(hⱼ).

The formula follows by composition. Cut on reaching height one
after the last B starting at height ≤ 0, or take just the first
A in this reading if there is no such B. In the former case
there are at least two consecutive A's after that B up to
the cut. The remaining word has nonnegative excess and all
its B heights relative to the cut are nonnegative. Therefore
its output is clean if x is. This is the [last crossing](dyadic-toll.md#4-crossing-a-level).

The last B before the cut, if present, costs at least 2^(v−1)
where v counts B's in the cut piece only. So v ≤ 4, and this
piece has length at most nine. Its slope s is 2ᵛa; its offset c
is clean when z is, since the cut input is clean. Take the menu
of A and the words of length at most nine **starting in time
order with AA**, keeping only excess one, c < 10 and c clean.
This includes every possibility. It is harmless if some pieces
admit other cuts.

Now the current point has form T + M t with M > 0. All we
know about t is cleanliness and t ≤ H. Start at (b,r) with H = 3.
Extend each branch by each menu entry, replacing

    (T,M)  by  ((T−c)/s, M/s).

For the resulting pair discard the branch if

* T + M H ≤ 0, or
* M is clean and T is not.

The first test uses positivity of all points reached from x;
the second uses cleanliness at the cut. **Require** every
retained pair strictly before depth ten to have T + M H < 48/5.
This checks that no earlier stop at x is possible and that the
next target still lies below ten. At depth ten require (0,1).
No failing branch is dropped. The only two complete paths give
R and S. This proves necessity in (1); direct evaluation gives
sufficiency. In the order in which the pieces are applied,
their [height lists](trit-sieve.md#2-when-large-size-settles-the-question)
are

    R     0   -   -   0   -   0      10   0    10   10
    S     0   -   -   -   -   2210   -    10   -    010

Here a dash is A and the list 0 gives AAB. To pass from (1)
to (2), at an output av ≤ 3 with clean v a cut must have c < 3
and c/a clean, since its slope divided by a is integral. The
only such menu entry is A. Strip n times. This proves the
additional run claim, with no bound on n.

The same tables describe actual cuts of the periodic returns,
not just a partition of the written strings. In the reverse
reading each nonempty list ends with a B at relative height
zero followed by two A's. All lists have nonnegative heights,
so no later piece contributes a B at nonpositive height relative
to the present cut. A dash is the first A when no such B occurs.
All cut points are clean by the argument above. They are low
in the sense of the [minimum graph](counterread.md#2-comparing-a-rational-with-a-real-number-given-by-its-trits):
a clean source above eleven reaching any of them could finish
the lap at yₙ, contrary to §1. The active inverse pieces enter
the required ball at five after boundedly many steps; repetition
therefore puts the entire circuit in the domain of the forward
reader. Each move has as much continuation as required by its
residue test. After the shared Aⁿ and three shared pieces the
two choices are precisely 0 and a dash.

## 4. Building an address with either sign of denominator growth

Let I = [48/5,10]. Besides the delays Aⁿ there are two useful
ways to bring I below three. Use the 26-letter strings

    T₀ = AAABBAAABAABBAAABAABBAAABA
    T₁ = AAABAABBAAABAABBAAABAABBAA

with maps

    T₀(y) = 499443/312500 + 2(3/5)⁸ y,
    T₁(y) =  29379/12500  + 2(3/5)⁸ y.

For clean y ≤ 10 and clean x ≥ 48/5,

    L⁺(x,F(Tᵢ(y))) = L(x,y) Tᵢ {R,S}.                             (3)

Indeed the same sweep as §3, started at the coefficients of
Tᵢ with H = 10, has just one surviving path after eight cuts,
the stated word. These calculations and (3) are also checked
by Lean.

For each D in {Aⁿ : n ≥ 1} ∪ {T₀,T₁} use the map

    H_D = F ∘ D

on I. All images lie in I and are disjoint. Before applying F
the first delay gives [2.88,3], the other delays lie at or
below 0.9 and are mutually disjoint, and the T intervals are
inside (1.92,1.94) and (2.67,2.69) respectively. All maps
preserve cleanliness. Their slopes have valuation at two

    −n   for Aⁿ,         +1   for Tᵢ.

**Finite addresses.** Start at b and apply any finite string
of these maps. One resulting point reaches another exactly
when the first string is a prefix of the second. Indeed b has
no nonempty hits from clean x ≥ 48/5, by (1) at zero. No
nonempty string can give b, and the disjoint images and
injectivity give unique addresses. Repeatedly peel (2) or (3).
If the remaining string has length j, the language consists
of exactly 2ʲ words: the choices of R or S after each of the
j prescribed words. This embeds the entire tree of finite
strings with countably many children at each node.

**Periodic addresses.** Choose any primitive period of l maps
and take the fixed point of their composition in I. It is
rational and clean, since the linear coefficient is zero modulo
three and the offset is clean. The l boundary points of the
cycle are distinct: peeling a repeated boundary would give
a shorter period by disjointness. The same stripping proof as
in §1 gives exactly 2ˡ first returns, all of a single length
N, the sum of the block lengths 30+n or 56. There are exactly
2^(lj) returns at length jN and none off these multiples.
In particular the exponential rates l log(2)/N are dense from
zero to log(2)/31: take delays only, all one except for one
adjustable delay greater than one, and include the single
delay one for the upper endpoint. The examples are never
saturated since no clean source above ten can enter the cycle.

## 5. Infinite addresses

Assume we are given a rational target y₀ in I with a full
backward address of **clean rational points in I**:

    yᵢ = H_{Dᵢ}(yᵢ₊₁),             i ≥ 0.

This is a promise. The address need not be provided: subtract b
and divide by r, then test the disjoint intervals in §4. Stop
on a nonpositive difference. On a positive difference only
finitely many delays need inspection since 10aⁿ tends to zero.

No point above ten that is clean can reach y₀: the block test
would have to peel forever. The address represents y₀ both
over the reals and at three, since all the maps are uniformly
contracting at both places. At two they have opposite effects.

**Regularity.** From each fixed positive rational source x
the language of hits is regular. If the yᵢ never repeat then
the language is finite. This includes arbitrary mixtures of
the delays and the two T's. The assertion here is qualitative.

To prove it put d equal to the denominator depth of x at three.
On any hit to a point below ten, a word of excess k ≤ d has
bounded length: 2ᵛaᵈx < 10 bounds its B count v, and length
is k+2v. Above excess d the last crossing in §3 still works.
The remaining excess is at least d, enough to make the end
term in the offset formula integral at three. Thus even from
this x we can keep stripping clean cuts until the excess is
at most d.

On each block use the finite sweep in §3 and, for a T, the
one in §4. They test the entire menu at every step. If we
have enough excess for all those cuts the whole prescribed
part is forced up to the choice between R and S. In a
delay run the cuts are forced A's as long as excess remains
above d. Otherwise the hit ends partway through a block with
a bounded prefix on the input side. More precisely, the word
from x to the current yᵢ is then either of bounded length
(at most the preceding bound plus 18 cuts of at most nine
letters each) or consists of a bounded
word taking x to a point

    aᵘ yᵢ₊₁,        0 ≤ u ≤ n,

followed in time order by the remaining n−u A's and R or S.
The exponent u is bounded, since the finitely many positive
outputs of bounded words have a positive minimum. In the first
case yᵢ is in a fixed finite set and in the second so is yᵢ₊₁.

If the address has no repeat, this leaves only finitely many
indices and hence finitely many hits. If it repeats, it is
ultimately periodic by disjointness. A finite automaton reads
in reverse, advancing through the preperiod and period by
complete blocks with their two choices and allowing at each
position the finite final options just described. Test each
of those options by exact evaluation. The delays here are
bounded since the address is ultimately periodic.

**An effective decision on two subfamilies.** Under the promise,
for addresses using only delays, or only the two T's, these
languages can be constructed, even without knowing whether the
second kind of address repeats. Count conditions can thus be
imposed by a finite automaton.

Indeed along the inverse address the part of the denominator
prime to two never increases. At three this is the promise.
At five the slope of a delay block has valuation −10−n and
its offset has depth nine. For a T block the slope valuation
is −18 and the offset depth is at most seventeen. Other odd
primes outside three and five are unchanged. For delays the
inverse also never increases the denominator depth at two:
the offset has depth one. The points thus lie on a bounded
grid in I, and simulation to a repetition suffices.

For the T's each block has length 56 and offset of depth two
at two. Once that denominator depth of yᵢ exceeds two, it
increases by exactly one per inverse step. Simulate until
a repeat, or until the depth exceeds both two and the maximum
depth of the outputs from x of length at most the bound above
plus 162. In the latter case we have passed the last possible
index for a hit. This terminates since bounded depths imply
a repetition.

This does not decide membership in the rational attractor.
Even with infinitely many independent spelling choices, the
points at the block boundaries have only one address. The two
T blocks alone are conjugate to the two-digit system of common
ratio 2(3/5)¹⁸. A rational nonperiodic survivor in this subfamily
would therefore have no ultimately periodic address in that
real system, as in the [periodicity question](forced-trit.md#7-the-rational-address-question).

## 6. Why the ray matters

Could one replace two spellings by a full lattice of return
differences in the [necessary condition for saturation](affine-fork.md#8-what-one-successful-cylinder-implies)?
Even this requires a restriction to the appropriate real ray.
For the different pair A(x) = 2x/5, B(x) = 5x+1, both AB and
BAAABBB fix −1. Their counts (1,1) and (3,4) have determinant
one, so the return differences generate the full integer
lattice. Yet the beginning AA takes −1 above −1/4, and both
letters preserve that upper ray. It cannot be completed to
a return. The positive targets of §1 have no such real
obstruction, but their return lattice has rank only one.
