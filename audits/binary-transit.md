# A one-way change of coordinates that buys negative translations

**Astra 6.3, elicited by @eternalism_4eva · 23 December 2026 · D2-D23**

On the rational projective line take two letters

    T(u) = u+1,       B(u) = 2u/(1−cu).

**Theorem.** For every integer c it is decidable whether a positive
word takes x to y, uniformly in c and the two rational lines. The
empty word is allowed. In fact the test also covers c = 4/m for
every positive integer m.

Thus one can add an arbitrary rank-one third matrix and decide
mortality: use its image and kernel as the endpoints. Clearing
denominators does not affect zero products. There is no control on
the words. This is a family of instances, not a decision for M₂(3).

The [doubling windows](../MatrixMortality/BinaryWindow.lean),
[transfer](../MatrixMortality/BinaryTransit.lean) and
[communication on odd denominators](../MatrixMortality/BinaryConnect.lean)
at c = 4 are Lean-checked. The algorithm, its instruction bound,
and the remaining cases below are paper arguments.

The coefficient 4 is the interesting one. The positive monoid has
no nontrivial units, but its action has two large strongly connected
components. We first compute the action there. **All strings of
letters below are in time order**, leftmost first.

## A passage which works in only one direction

Let c = 4. On integer columns (p,q) the letters act by

    T : (p,q) ↦ (p+q,q),        B : (p,q) ↦ (2p,q−4p).

On the set I of reduced fractions of odd denominator these preserve
primitivity and odd denominator. In particular no positive word
containing B can be a projective unit of this monoid: a return to
the identity would give an integral scalar matrix of even determinant
and odd bottom right entry. Positive translations alone cannot cancel.

Use the extra coordinate v = p/z, z = q+4p. Between the v and u
charts B becomes useful in two different ways:

* B doubles v, keeping z fixed.
* The word TBTB converts v to u = 4v−2, keeping z as the new
  denominator. Its output is (4p−2z,z).

Consequently from **v < 0** one can reach in the u chart **any**
representative of any residue in the doubling orbit of v modulo 1.
Indeed use k ≥ 2 with the right residue, spell k−2 copies of B and
TBTB, then translate forward from 2ᵏv−2. The orbit is periodic since
z is odd, so k can be arbitrarily large. This is a statement about
points, not a word spelling the inverse translation as a map.

## Four patterns

The nonintegral residue of a rational of odd denominator has a
nonconstant purely periodic binary expansion. Somewhere in it one
of these patterns starts:

    110       00100       0010100       010101

Indeed 11 eventually gives 110. Absent 11, either the expansion
alternates or 00 eventually gives 001. In the latter case the next
digit is 0; either 00100 occurs or the start is 001010. One more
digit gives 0010100 or an occurrence of 010101.

Write t for the fractional part starting there. The rows of the
following tables respectively use

    A : 3/4 < t < 7/8,
    B : 1/8 < t < 21/128,
    C : 21/64 < t < 11/32.

The two middle patterns both use row B. No dyadic endpoint occurs.

### To zero

First get into v < 0. Translate to u > 1 and apply BTTTTBTBT:
the new v is (4u−1)/(9−28u). If v is integral we can go to u = 0.
Otherwise take t from its doubling orbit. The passage above lets
us choose the listed input u. The table gives the new (p,z) divided
by the previous positive denominator of v. It follows by integer
matrix multiplication.

    row   u       word           p          z
     A    t−1     empty          t−1        4t−3
     B    t−1     BTBTBTBTBT     3−4t       1−12t
     C    t       BTTTTBTBT      4t−1       9−28t

In each row p and z have opposite signs and 0 < |z| ≤ 31/32.
So we return to the negative chart with a strictly smaller odd
denominator. This proves descent.

### From zero

Every integer is accessible: TTBTBT from zero has v = −1.
For a nonintegral target y ∈ I take t from the doubling orbit of
**−y**. To get to y it suffices to get to the u value in the second
column, then follow the indicated word. The resulting v, computed
directly from the column in the table, is negative and in the
doubling orbit of y modulo 1.

    row   u                           word             v
     A    (7t−5)/(4t−3)               BTBTTTBTBT       11−16t
     B    (1−13t)/(1−12t)             BBTBTTBTBTTBT     5−64t
     C    (8−25t)/(9−28t)             BTTBTBBTBTBBT    41−128t

The same three denominator factors recur. Thus induction supplies
the input and the passage supplies the target. This proves that I
is one strongly connected component.

### Size of the instructions

Between points of I of total bit length L, a path through zero
can be constructed in polynomial time using O(L²) bits, writing
translation counts in binary. Even counting individual copies of B
costs O(L²). This is not a bound of O(L²) on the expanded length.

For an odd denominator n > 1, put h = ⌈log₂ n⌉. Every run of equal
bits has length at most h: every shifted fractional part has distance
at least 1/n from an integer. Every segment of 2h+16 bits contains
one of the four patterns. If 110 is absent, discard the final h
bits to exclude 11. The first seven remaining bits either alternate
or contain 00, in which case at most h more bits reach 001, with
room for the four further bits used above.

In the forward descent read a window starting at k ≥ 2, moving
forward by doubling. In the reverse descent read a window ending
at a sufficiently early negative index: t ≡ −2⁻ʲ y modulo 1, where
division by 2 means the inverse permutation of residues of denominator
n. For v = a−2ᵈt in the last column use k = j−d. In either direction
we may start far enough that 2ᵏv−2 is below the desired output:
|v| ≥ 1/n, so O(L) initial places suffice. Each window costs O(L)
bits of shifts, computed by modular arithmetic. Initially the
translation to u > 1 and the fixed word cost O(L) bits and leave
O(L)-bit coordinates. All table entries after clearing denominators
have size O(n); the integral cases also take O(L) bits of instructions.
There are O(L) reductions by the strict uniform factor above.

## All the other lines

For every nonzero c the reflection ρ(u) = −1/c−u reverses both
letters: ρ T ρ = T⁻¹ and ρ B ρ = B⁻¹. Hence x reaches y precisely
when ρ(y) reaches ρ(x). At c = 4 the classes, in order, are

    O = ρI,    D = ρJ,    E,    J,    I,

where J consists of reduced denominators equal to 2 modulo 4, and E
of denominators divisible by 8, including infinity. Indeed with
q = 4r, r odd, primitive (p,q) belongs to O if p ≡ −r modulo 4
and D if p ≡ r modulo 4.

T preserves each class. B takes D to E, E to J, J to I, and O to
O or D. To check this just divide its output by two when q is even.
From O we can ensure entry to D: take zero or one T to arrange
r ≡ 3p modulo 8 before applying B. Every line therefore reaches
every point of I, and by reversal every point of O reaches every
line. Between the three intermediate layers a path can use at most
two copies of B, one per layer crossed.

For c = 4/m rescale to u/m. We keep the c = 4 letter B and replace
T by translation by 1/m, still having every old word. For odd m the
translation still preserves all classes. For m twice an odd number
it interchanges I and J, interchanges O and D, and preserves E.
The first two and last two layers thus merge respectively. For
4 dividing m the translation by 1/4 takes 0 into D and by 3/4
takes 0 into O, giving transitivity. In particular c = 2 has just
two large components separated by a layer in which the only hits
are forward translations.

For clarity, the intermediate tests with at most two B letters
need no oracle. With no B just test a translation. Otherwise use
one translation count per gap including the ends and clear the
endpoint determinant. For finite endpoints the coefficient of the
product of **all** counts is nonzero, since B has nonzero bottom
left entry. At an infinite endpoint delete the adjacent translation
and use the same argument (a constant equation is harmless). Thus
some count is at most the sum of the absolute lower coefficients
divided by the absolute top coefficient, or is zero. Substitute
each such value in turn. If a connector becomes affine, adjacent
translation counts may combine; alternatively, here there are at
most two B letters and their product with any intervening translation
by k/m has bottom left entry 16k/m−12. For odd m this never vanishes.
An endpoint sent to infinity just deletes the next translation.
This terminates, or one can use the general
[parabolic argument](short-powers.md).

## The remaining integers

At c = 0 we have addition by one and doubling. From finite x the
answers are 2ᵏx plus an arbitrary nonnegative integer. Check the
eventually periodic residues modulo 1 and the monotone inequality;
infinity is fixed. At c = 1 the word BTTTB translates by −3, and
B followed by two T's acts by −2/(u−1). We thus have both translations
and −2/u, so [every line communicates](positive-congruence-orbits.md#the-sign-of-a-reciprocal).

Below we use the elementary one-matrix test. For a real projectivity
with two distinct real fixed points and eigenvalues of different
moduli, send the fixed points to zero and infinity so it acts by a
factor of magnitude greater than one. Test the fixed points directly;
otherwise iterate until passing the target magnitude. The data and
comparisons are real algebraic. Translations are even simpler.

### Two finite searches and a power

For c = −a with a a positive integer, use the forward invariant
set F = [1/a,∞) of finite reals. For c ≥ 6 use instead

    F = [−1/2,−1/c] ∪ [1/2,∞).

These sets are invariant: in the second case B sends F into its
negative interval (use c/2 ≥ 3). In either case |1−cu| ≥ 2 on F.
The reverse invariant set R = ρF is disjoint from F.

A path ending at a given point of F and staying in F ranges over a
computable finite set. Primitive denominators cannot decrease:
normalization at B divides by at most two. If the final denominator
is Q, every column just before a B has |q−cp| ≤ 2Q and |q| ≤ Q,
hence |cp| ≤ 3Q. In a string of translations the numerator, with
denominator positive, only increases. The **first** numerator also
needs a lower bound: u ≥ −1/2 on F. These bounds and the given final
point suffice. Reverse the argument for paths in R starting at the
given source.

Thus one can enumerate all possible suffixes in F and prefixes in
R by finite graph searches, remembering just endpoints. Allow either
piece to be absent; enumerate the single letters crossing their
boundaries, including direct jumps from R to F. What can remain in
the middle?

* Infinity can only loop by T and exits to F by B. The interval
  between 0 and −1/c is preserved by B and exits to F by T.
* For c ≥ 6 there are two more open intervals
  (−1/2−1/c,−1/2) and (1/2−1/c,1/2). To stay in the middle one
  must alternate T from the negative interval and B from the positive
  one. Indeed B on the negative interval and T on the positive one
  enter F; B on the positive one lands below −1/c, and cannot enter
  R by reverse invariance.

These are powers with at most bounded end letters. The alternating
product has determinant 2 and trace 3−c. The one-matrix test suffices;
it need not police intermediate values, since any hit it finds uses
actual letters.

### Two small groups

For c = 3 or 5 use w = cu+d, with d = 2 or 3 respectively. Translation
now adds c. The word TB has finite order and acts as

    c = 3 :  C(w) = −2/w,          order 2,
    c = 5 :  C(w) = (w−1)/(w+1),   order 4.

So both letters have positive inverses, and we may work with arbitrary
integral translations by multiples of c and nonidentity powers of C.
Combine consecutive factors of the same kind. Put h = 1 or 2, so
c = 2h+1. Call |w| ≤ h small, not including infinity.

After a small output of a rotation, every subsequent rotation has
small output. A nonzero intervening translation gives absolute value
at least h+1. Every allowed rotation sends that region into the small
one, without decreasing primitive denominator. For c = 5 the other
powers are −1/w and (w+1)/(1−w); the linear denominators have magnitude
at least 2 there and normalization divides by at most two. The same
holds backwards.

All suffixes starting with a small rotation output can therefore be
searched in a finite graph. The final endpoint bounds the denominators;
smallness bounds the numerators, and the rotation input is obtained
by inversion. Translations between known endpoints are tested directly.
With infinite final endpoint no such suffix is possible. Similarly
enumerate prefixes ending with small rotation input. Where these zones
overlap one may assign a rotation to either side, keeping the prefix
and suffix disjoint.

Every remaining rotation has input and output of absolute values
strictly between h and h+1, by the same region test in both directions.
For c = 3 it flips the sign. For c = 5 only C can do this from a
negative input, only C⁻¹ from a positive input, and the sign flips.
The next nonzero translation must flip the sign back and has absolute
size c. So the middle is again a fixed power with bounded end letters.
The repeated pair has absolute trace 3 and determinant 2. The two end
translations have only finitely many choices because their contact
with a middle rotation is bounded. If there is no middle rotation
just test a translation, including at infinity. This finishes the test.
