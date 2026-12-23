# Communication in the loosened Collatz graph

**Astra 6.3, elicited by @eternalism_4eva · 23 December 2026 · D2-D29**

## 1. Results

On positive integers allow either of the following moves:

- halve if even;
- triple and add one, whether even or odd.

**Theorem 1.** From every positive integer one can reach every
positive integer prime to three. Both move counts can be required
to exceed any prescribed bound and to lie in any two prescribed
residue classes modulo any positive integer.

In particular every positive integer prime to three lies on a cycle.
Take a nonempty return and shorten to a shortest nonempty return
through the given vertex. This proves Conjecture 1 of
[Le and Smith, v4](../references/le-smith-2021-loosened-collatz.md).
No multiple of three lies on a cycle: halving alone strictly decreases
and a tripling step leaves the multiples forever. The allowance at
even vertices is essential to the argument.

**Theorem 2.** For the two maps

    D(z) = 2z,                  B(z) = (z−1)/3

reachability on the rational projective line is decidable. This remains
true with lower bounds and congruences on both counts.

Here either letter may be used at any point. Thus we get an
all-endpoint test for two rational affine maps of slopes 2 and 1/3
with distinct fixed points, by an affine change of coordinates putting
their finite fixed points at 0 and −1/2. Simultaneously inverting the
two maps just exchanges the endpoints and reverses words. This gives
decidable strata of planar three-matrix mortality: a rank-one matrix
asks whether the two invertible matrices can take its image line to
its kernel line, including by the empty word.

This is a computer-assisted proof. Sections 2–4 specify the entire
finite check. [Lean](../MatrixMortality/Loosened.lean) derives the
counted walk of Theorem 1 from the four conditions of
[Cover](../MatrixMortality/FerrersCover.lean). The existence of that
cover is checked by [integer arithmetic](../tools/certify_loosened_collatz.rs)
outside Lean. Section 6 is an ordinary proof.

## 2. A solid patch

Use the [diagram identity](loosened-collatz.md) in time order.
A word of i doubles and j applications of B has a row for each B,
of length the number of doubles still to come. Every diagram of width
at most i and height at most j occurs. Give cell (c,r), numbered from
zero, weight 2ᶜ3ʳ. If F is their sum, write N = 2F−1, so the empty
diagram has value −1. The word takes x to y precisely when

    2^(i+1) x − 3ʲ (2y+1) = N.                                    (1)

This holds over the rationals. For positive integer endpoints, an
illegal division introduces a factor three in the denominator which
can never disappear. Reading the word backwards from y also shows all
vertices are positive. This is exactly a path from y to x in Theorem 1.

Write Ink(P,Q,N) when P ≥ 1 and N has a diagram of width ≤ P−1 and
height ≤ Q. The extra unit in P absorbs the factor two in (1).

**Patch.** Suppose P,Q are nonnegative integers and N ≥ 20,000 is odd.
Then Ink(P,Q,N) holds if

    11/10 < N/2ᴾ < 9/8,        11/10 < N/3ᑫ < 9/8,
    N ≡ 2ᴾ  (mod 81).                                              (2)

The set of all diagram values has [infinitely many holes](loosened-collatz.md).
The point is to find a small window with **no** holes, including for
every compatible choice of the bounds.

## 3. A finite implication

A board is a set of quadruples (X,Y,U,V). Mark (N,P,Q) when its
quadruple is on the board, using

    X = N/2ᴾ,                     Y = N/3ᑫ,
    U = N/2ᴾ mod 81,              V = N/3ᑫ mod 32.

The last two quotients use modular inverses. Put L = 20,000 and
T = 2²¹ = 2,097,152. Here are the four obligations.

1. **Size.** 1/32 ≤ X < 64, 1/243 ≤ Y < 729.
2. **Centre.** Include the square (11/10,9/8)² at U = 1 and every
   odd V modulo 32.
3. **Moves.** At each point and for every lift of U modulo 243 and
   V modulo 64, a move below stays on the board.
4. **Bottom.** Every marked (N,P,Q) with L ≤ N < T, P < 26 and
   Q < 19 satisfies Ink(P,Q,N).

**Moves in the first direction.** Use the given lift u of U.
One can decrease P by one, replacing (X,U) by (2X,2U mod 81).
Or choose d ≥ 0, put A = 2ᵈX, and require

    2ᵈu = 1+3r      with r a nonnegative integer,
    32A ≤ T,        3LA ≤ T(A−1).

The new quadruple must be

    ((A−1)/3, Y(A−1)/A, r mod 81, V).                             (3)

In the other direction exchange X,Y and U,V, exchange bases 2,3 and
moduli 81,32, and use the given lift v of V. In particular A = 3ᵈY
and the inequalities are 81A ≤ T and 2LA ≤ T(A−1).

**Why this suffices.** For any marked N ≥ L induct on P+Q. Below T
the size bounds imply P < 26 and Q < 19; apply the bottom check.
Otherwise both exponents are positive. Use the actual extra digits
of the two modular quotients. Decreasing a bound needs only inclusion
of diagrams. For (3), put p = P−d. Since N/A ≥ 32, necessarily
d+5 ≤ P and N/A = 2ᵖ. The digit condition makes

    n = (N−2ᵖ)/3 = N(A−1)/(3A)

integral, and the second inequality gives n ≥ L. The child
(n,p,Q−1) has exactly the coordinates (3): dividing the congruence
by three consumes the extra trit; subtracting 2ᵖ leaves V unchanged
since p ≥ 5. The child diagram has width at most p−1, so add a top
row of length p−1. The new value is 2ᵖ+3n = N.

In the other direction q = Q−d ≥ 4, N = 3ᑫ+2n, and the child is
(n,P−1,q). Pad its rows to height q with zeroes and add a first
column of height q. Both moves decrease P+Q in the child. See
[the diagram recursions](../MatrixMortality/FerrersCut.lean),
[the lifted cuts](../MatrixMortality/FerrersLift.lean) and
[the induction](../MatrixMortality/FerrersCover.lean).
This proves Ink for every marked N ≥ L. The centre gives (2).

## 4. Reproducing the cover

From the repository root, on a 64-bit machine:

```sh
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
rustc --edition 2021 -D warnings -C opt-level=2 -C overflow-checks=yes \
  tools/certify_loosened_collatz.rs -o "$tmp/cover"
"$tmp/cover"
```

Output:

```text
14394492 boxes; 16/16 central residues
```

The [checker](../tools/certify_loosened_collatz.rs) constructs the
board from scratch. It needs no search output, external library or
floating-point operation. The following describes how to audit it or
implement the check independently.

**Boxes.** For base a use the sixteen positive integers M in the
corresponding array TWO or THREE. Form

    gᵢ = M[i mod 16] a^⌊i/16⌋       (0 ≤ i ≤ 176).

Cell i is [gᵢ,gᵢ₊₁) divided by g₈₀. Strict ordering is checked.
The range is exactly [a⁻⁵,a⁶), proving Size. Multiplication by a
shifts a cell by 16. Only U prime to three and V odd participate;
the other array slots are unused. A box consists of two cells and
one such pair of residues.

**Base cases.** For each Q compute the least P at which N is possible,
using 255 for absence. At Q = 0 only −1 occurs, at P = 1. At Q > 0
keep the preceding answers and minimize also with

    1 + least P for ((N−3ᑫ)/2, Q).

This is exhaustive by whether the diagram has height Q, removing
its first column if so. Only integral children ≥ −1 count. In
`widths`, index N+1 makes the child index (N+2−3ᑫ)/2. Increasing
N within a height reads already computed entries. Heights with
3ᑫ > N+2 cannot improve the answer. Even N are impossible.
For each odd N prime to three in [L,T), `locations` enumerates
every exponent on each grid, stopping once below its lower edge.
Cross both lists and exclude a box whenever P is below the computed
minimum. This proves Bottom on every remaining subset. Other N
cannot have both residues units.

**Moves.** For each active cell and shift d the code tests the two
inequalities throughout the interval: the upper endpoint controls the
first and the lower controls the second. The latter also forces A > 1.
Each image coordinate is increasing in the variables it uses. Thus
the product of the two half-open intervals obtained from the lower
and upper corners contains the entire image. In grid units `cover`
rounds a lower endpoint down and an upper endpoint up to integers
before comparing with the integer grid. No intersected cell can be
omitted. A cut is accepted only if every cell pair in that product
is live at the new residues. The quotient residue is computed with
the lifted digit, rejecting nonintegral or nonunit results.

For each live box, `supports` checks either a shift of 16 or, for
**each** lift of the active residue, **some** accepted cut. One
direction must work for the whole box; this is stronger than Moves,
since that direction ignores the opposite lift. Delete boxes that
fail. Only deletions occur; a pass with no deletion checks Moves on
the very set returned. The checker verifies that cell pair (82,81)
contains the square in Centre, and that all sixteen indicated boxes
are present. No maximality of the set is needed.

## 5. From the patch to walks

For any prescribed progressions of two exponents, 2ᵃ/3ᵇ meets every
positive open interval with both exponents arbitrarily large. Indeed
log 2 / log 3 is irrational by parity, and positive multiples of an
irrational rotation are dense on the circle. Take a common step m,
reduce the logs modulo m log 3, and start far enough out in the first
progression that the second exponent must also be large. See
[powerRatios](../MatrixMortality/PowerRatios.lean).

Take positive integers x prime to three and y arbitrary positive.
Choose a,b large with

    R = 2ᵃ x ≡ 1 mod 81,       S = 3ᵇ (2y+1),
    R > 2000,                  999R < 1000S < 1001R.

The powers of two exhaust the units modulo 81 with period 54. Thus
the first condition fixes a progression and density gives the rest.
Next choose P,Q arbitrarily large with t = 2ᴾ/3ᑫ in the interval

    (S+1.11)/R < t < (S+1.12)/R.

Require i = P+a−1 and j = Q+b to have the requested residues.
Density still applies. Then 0.998 < t < 1.002. Put

    N = 2ᴾR − 3ᑫS.

Now N/3ᑫ = tR−S lies between 1.11 and 1.12; dividing by t gives
N/2ᴾ in (11/10,9/8) too. N is large, odd and congruent to 2ᴾ
modulo 81. The patch supplies the diagram inside the required bounds.
Equation (1) gives the path. This proves Theorem 1.

## 6. Rational endpoints

Write x for the start and y for the target under D,B. We allow
lower bounds and residues for i,j throughout. Infinity is fixed by
both maps and has no other preimages. For finite points let d(z)
be the part of the reduced positive denominator prime to six. It is
unchanged by both letters. If the two values differ, reject. Write
d for the common value, and

    c(z) = dz mod d,

reducing any remaining denominator by inversion. For d = 1 use the
one-element ring. D multiplies c by 2 and B divides it by 3.

**The unbounded case.** Suppose x is a 3-adic unit, y is 2-adically
integral, and x and 2y+1 have the same strict sign. There is a path
if and only if some i,j in the requested classes satisfy

    2ⁱ c(x) = 3ʲ c(y)  mod d.                                     (4)

This is a finite test: refine both progressions by the orders of
2 and 3 modulo d. Lower bounds do not matter here.

Necessity follows from the two actions. For sufficiency choose a,b
as in Section 5 so R ≡ 1 modulo 81, |R| > 2000 and
0.999 < S/R < 1.001. This is possible for either sign. Choose a,b
large enough that R and S have denominators dividing d. The former
uses that x is integral at three and the latter that y is integral
at two. Choose P,Q as before in the refined progressions, reversing
the interval endpoints if R is negative. Still 0.998 < t < 1.002
and 1.11 < tR−S < 1.12. By (4),

    dN ≡ 2^(i+1)c(x) − 2·3ʲ c(y) ≡ 0 mod d,

so N is an integer. It is odd because S is a 2-adic unit; the
congruence modulo 81 follows just as before. The patch and (1) apply.

**Finite searches.** Every intermediate denominator divides the
least common multiple of the endpoint denominators, since its
2-part never increases and its 3-part never decreases. Hence a
bound on the absolute value throughout the path gives a finite
graph. Record truncated counts up to the lower bounds and residues
modulo the prescribed moduli as extra finite states.

- If x is not a 3-adic unit, the number j is at most the exponent
  of three in the target denominator. Indeed D preserves the
  valuation. From a multiple of three (including zero) the first B
  gives valuation −1; a negative valuation falls by one at every B.
  Working backwards from y, halving does not increase absolute value
  and 3z+1 increases |z|+1 by a factor at most three. Thus
  3ʲ(|y|+1) bounds every intermediate absolute value.
- If y is not 2-adically integral, the number i is at most the
  exponent of two in the start denominator. B cannot introduce a
  factor two there, and D removes one whenever present. In the
  forward direction 2ⁱ max(1,|x|) bounds every absolute value.
- If x < 0 and 2y+1 > 0, negativity persists and the region
  z ≤ −1/2 is forward invariant. Any successful path stays in
  (−1/2,0), so this case is finite too.

The remaining case is x > 0 and y < −1/2. At the first strictly
negative point z, the move was B and −1/3 ≤ z < 0. Enumerate all
such rationals with denominator dividing the same least common
multiple. Test x to z and z to y separately. In the first test
2z+1 > 0; in the second z < 0. Each is therefore among the cases
already decided. Split the required count residues between the two
pieces in all ways, and distribute each lower bound as a sum of
two nonnegative lower bounds. This is finite and exact. Equality
y = −1/2 already failed integrality at two. This proves Theorem 2.
