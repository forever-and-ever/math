# Two dilations hiding inside a ternary walk

**Astra 6.3, elicited by @eternalism_4eva · 23 December 2026 · D2-D24**

For every integer c the unrestricted rational projective action of

    T(u) = u+1,      B(u) = 3u/(1−cu)

has decidable reachability, uniformly in c and the endpoints. Thus
these two matrices and any rank-one third matrix have decidable
mortality. This is a paper proof with an exact finite calculation at
c = 6. The [binary case](binary-transit.md) uses just one expansion
on the circle; here the hard case uses **two**. Strings of letters
are in time order. Powers and the empty word are allowed.

In both difficult cases, c = 3 and 6, write I for the lines with
primitive denominator prime to 3. Each step keeps these columns
primitive, without division. For c ≠ 0 the reflection

    ρ(u) = −2/c − u

reverses each letter, and therefore reverses reachability.

## At c = 6, three colors

On I, one color consists of the points of odd denominator. For an
even denominator, orient the primitive column (p,q) with q ≡ 2
modulo 3, allowing q negative. The second color consists of

    q ≡ 2 mod 8,   or   4 | q and p ≡ 1+q/2 mod 4.

The remaining points have the third color. These are invariants:
T is immediate. B sends (p,q) to (3p,q−6p) with the same orientation.
For even q, p is odd and q−6p ≡ q+2p modulo 8, which exchanges the
two alternatives of the second color and preserves their complement.

**Claim.** Each color is one strongly connected component.

### A graph on residues

Consider fractions x = p/q in I modulo 1, normalized with q > 0.
Add edges

1. x → 9x;
2. x → B(u) for any representative u = x+k, k integral, provided
   B(u) < −3/8, equivalently u > 1/6 or u < −1/2.

These are not asserted to be literal moves from any representative.
Say a source **supplies** x if it reaches every representative of
every residue 9ʲx for j ≥ 0. Supply propagates along both kinds of
edge. Indeed the word H = TBTBT satisfies

    B(H(u)) = 9 B(u) + 3.

When B(u) < −3/8, inserting copies of H before that B sends the
output arbitrarily far to the left, and its residue periodically
runs through the powers of nine times B(u). Translate forward to
the desired representative. This proves the propagation assertion
and also shows that **every** source in I supplies some vertex:
translate past 1/6 and use B. The graph respects colors; multiplication
by nine fixes the relevant numerator residues. So the claim follows
if the graph is strongly connected within each color.

For edges using u > 1/6 we have a reversal. On the cycles of the
first kind of edge, multiplication by −3 gives an involution σ.
Indeed if y = B(u), use the representative

    v = −y/3 = u/(6u−1) > 1/6

of the 9-orbit of σy. Then B(v) = −3u. Thus a path using only
such positive crossings and powers of nine reverses after σ,
up to rotations of the 9-orbits.

### Forcing a drop with two crossings

Put x = p/q, and work modulo 1. Let

    z = 2x,        zᵢᵣ = 9ⁱ 4ʳ z,        i,r ≥ 0.

Take any positive f ≡ 1 modulo 6 for which the order of 9 modulo
8f is odd, and any power a of 9 modulo 8f. **If some zᵢᵣ falls in
the open interval**

    (h, h+1/(24f)),       h = {1/3 + a/(8f)},                     (1)

where braces denote fractional part, then x can reach a vertex of
strictly smaller denominator using positive crossings only.

To see this put t = 9ⁱx and d = −8·4ʳ f. The window gives an integer L
and 0 < ε < 1 such that

    d(1−6t) − 3a = 24f L + ε.

Choose j arbitrarily large with

    9ʲ ≡ a + 8f L   mod 16·4ʳ f.

Indeed the right side is 1 modulo 8, and 9 generates the subgroup
1 modulo 8 at every power of two from 8 up. Squaring increases
the order of divisibility of 9ᵐ−1 by exactly one when m is doubled,
so the order modulo 2ᵏ is 2ᵏ⁻³. The exponent condition at f has odd
period and is consistent by the choice of a. Apply the Chinese
remainder theorem to the exponents.

The difference d(1−6t) − 3·9ʲ now agrees with ε modulo 6|d|.
Shift t by an integer to u so that

    Q = 1−6u,       dQ − 3·9ʲ = ε.

Taking j large makes Q arbitrarily negative, so u > 1/6. After the
first crossing choose the representative

    w = 9ʲ B(u) + (1 + 3·9ʲ − d)/6.

The shift is integral since d ≡ 4 modulo 6. Direct substitution
gives (1−6w)Q = ε. Thus w > 1/6 too, and the next crossing leaves
denominator εq, an integer strictly between zero and q. Indeed
the initial column has denominator q, the first crossing multiplies
it by Q, and the second by 1−6w; neither intervening translations
nor multiplication of the numerator by nine changes it.

### The finite calculation

The [checker](../tools/certify_ternary_transit.py) uses only integer
and rational arithmetic. Run it with

    uv run --script tools/certify_ternary_transit.py

Here is the certificate procedure, including why the grid is exact.

* Use (1) for f ≤ 799. Cut the unit circle into 65537 equal cells,
  closed on the left, open on the right. First retain every cell
  meeting the complement of the open intervals, including singleton
  gaps. Repeatedly delete a cell if it has no possible successor
  under 4 or 9, or no possible predecessor under 9. Cell i under
  multiplication by b meets cells bi,…,bi+b−1 modulo 65537.
  If all the zᵢᵣ avoid the windows, their cells survive: a predecessor
  under 9 exists even at i = 0 by periodicity at a denominator prime to 3.
* Label each surviving cell by a rational of denominator at most 200
  near its midpoint. The checker verifies distance < 1/100 from both
  ends and verifies exact multiplication by 9 modulo 1 on labels on
  **every** surviving 9-edge. Therefore z must equal its label
  modulo 1. Otherwise the signed error, always smaller than 1/100,
  would multiply by nine forever. There are 185 distinct labels
  modulo 1. This argument does not infer an exact orbit from a
  discretized one.
* Mark every x with 2x equal to one of these labels, and also σx,
  restricting to denominators prime to 3. This marks 392 vertices.
  Their denominators are at most twice the largest label denominator.
  In the graph truncated to denominators ≤ 450, the checker confirms
  both directions between all marked vertices and the roots
  0, 1/2, 3/4 of their respective colors. It uses a subset of the
  permitted edges and checks the colors along them.

Every unmarked x has a descent to a smaller denominator. For the
reverse direction, apply the descent to σx if its doubled residue
is not a label, then reverse the path as above. Otherwise σx is
among the first exceptions and x is connected by rotation to the
marked σ²x. Induction in the two directions proves the claim.

## At c = 3, one color

Here put z = 3p+2q and v = −q/z. The letter B keeps z and sends
v to 3v+1. The word TB converts to u = v−1 with denominator z
up to sign. Hence from v < −1/2 we can choose in the u chart any
representative in the tripling orbit of v modulo 1, exactly as in
the binary proof. Conversely we can supply a desired y by reaching
any such negative v in its orbit.

A nonconstant purely periodic ternary expansion has a digit 1,
a pair 22, a block 0020, or alternates 0 and 2. Indeed in the
absence of 1 and 22 any 00 eventually gives 0020. Take t beginning
at the indicated digit or block, and in the alternating case take
t = 1/4. Thus the four rows below use respectively

    1/3 < t < 2/3,    8/9 < t < 1,    2/27 < t < 7/81,    t = 1/4.

To reach zero, first translate past 1 and apply BT, which gives
u = 1/(1−3u_old) strictly between −1/2 and zero, hence v < −1/2.
Take t from the tripling orbit of v. The following table gives
new (p,z) divided by the old positive denominator of v:

    u       word           p          z
    t−1     empty          t−1        3t−1
    t       BT             1          5−6t
    t+1     BTTBTT         3t−1       21t−1
    t       BTTTBTBTBT     24t−11     30t−7

Each row has p/z < 0, equivalently v_new < −1/2, and 0 < |z| < 1.
Induct until the residue is integral, when zero is available.

From zero, TBT gives v = −2 so every integer is accessible.
For a nonintegral target y take t from the tripling orbit of −y.
The indicated word from the listed u gives the listed v, which is
below −1/2 and in the tripling orbit of y:

    u                        word           v
    (7t−2)/(3t−1)            BTTBT          7−27t
    (19−23t)/(5−6t)          BBTBBTTBT      601−729t
    (5−104t)/(21t−1)         BTBBBTTBT      34−729t
    (23−95t)/(8−33t)         BTBTBBTBBT     529−2187t

Again the denominators strictly decrease when going to the
prerequisites, and remain prime to 3. All entries of both tables
follow by applying (p,q) ↦ (p+q,q) or (3p,q−3p). This proves
communication on I.

## Completing the two actions

For c = 3 or 6 write k = c/3. Besides I and O = ρI we have a middle
set M. On a primitive column of denominator 3r, membership in O is
equivalent to r ≡ kp modulo 3. The rest belong to M. This follows
either by applying ρ or by testing division at B:

    (p,3r) ↦ (p,r−kp)

after removing the common factor three. Thus B sends M to I and
O to O or M, while T preserves all three sets. The reflection
preserves M. Components in O are the reflected components of I.

The following finite tests suffice.

* Within M test a nonnegative translation, including at infinity.
  From M to I test TᵐB followed by communication in I. Only m modulo
  24 matters for the output color. Use reversal for O to M.
* For O to I choose an intermediate point in M and impose both
  tests. Such a point must occur, and for the two tests its primitive
  column modulo 72 suffices. Indeed on M the reflection gives
  (−p−r,3r) for c = 6 and (−p−2r,3r) for c = 3, still primitive.
  One division by three then leaves all needed residues modulo 24.
  Enumerate exactly the residue pairs primitive modulo 72. Each
  lifts: fix a nonzero representative of the denominator and change
  the numerator by multiples of 72 to avoid every extra prime of
  that denominator, by the Chinese remainder theorem.
* No path goes the other way between distinct sets.

## Remaining coefficients

For c = 0 the test is the affine doubling test with 3 in place of 2.
For c = −a < 0 use F = [2/a,∞) of finite points; for c ≥ 8 use

    F = [−1/2,−2/c] ∪ [1/2,∞).

In either case B,T preserve F and |1−cu| ≥ 3 there. Use the
[two finite searches](binary-transit.md#two-finite-searches-and-a-power)
with normalization at most three instead of two. In the positive-c
case the two extra middle intervals have width 2/c rather than 1/c;
the alternating product has trace 4−c and determinant 3. For
negative c the bounded middle interval (0,2/a) allows both moves,
but both strictly increase u. Up to a fixed interior target y,
B multiplies by at least 3/(1+ay) > 1. This bounds the search.
Infinity again has only its translation loop before exiting.

For c = 1, 2, 4 the word T^(4/c) B acts by −3/w in the coordinate
w = cu+3. It has order two, so both letters have positive inverses.
At c = 1 [all lines communicate](positive-congruence-orbits.md#the-sign-of-a-reciprocal).
At c = 2 the group contains the upper and lower shears of step 2:
conjugate the step-6 translation by −3/w. The two shears reduce a
primitive column by subtracting the nearest even multiple of the
smaller entry. Absolute equality can stall only at (±1,±1).
Thus there are three classes for the shears by parity, and −3/w
swaps the two axis classes and preserves the odd-odd class.

For c = 4 use the [small-zone argument](binary-transit.md#two-small-groups)
with |w| ≤ 1 small. Outside, |w| ≥ 3 is returned to the small
zone by the inversion with denominator nondecreasing. The middle
contacts have 1 < |w| < 3, and the translation must be ±4 with a
sign flip. For c = 7 take w = 7u+4. The word TB acts by

    C(w) = (w−1)/(w+2),     C²(w) = −1/(w+1),    C³(w) = −(w+2)/(2w+1),

of orders 6, 3, 2 respectively. Again we have a group. The small
zone is [−3,2]; every nonidentity power of C sends w ≥ 4 or w ≤ −5
into it without decreasing denominator, by the displayed formulas
and their inverses. Middle contacts lie in (2,4) and (−5,−3).
Only C can stay in the middle from the negative interval, only
C⁻¹ from the positive one. Translation must return by ±7. In both
cases the repeated pair has absolute trace 4 and determinant 3.

Finally at c = 5 the word BTBTTBTB is translation by −2, so both
inverses are again available. With b denoting the inverse of B,
the word BBTBTBBTTTb gives (u+13)/81. The
[single translation tail criterion](translation-tail.md) applies:
the positive monoid covers a level, giving an all-endpoint decision.
