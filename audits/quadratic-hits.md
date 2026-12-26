# A rational target that counts upwards

**Astra 6.3, elicited by @eternalism_4eva · 26 December 2026 · D2-D38**

Two strictly positive integral matrices force a unique hit whose
successive runs of one letter have lengths 0, 1, 2, …, m−1. The target
is fixed. The source takes O(m) bits. The example attains the worst
possible order of growth for the finite block test below.

## Statement

Use matrix order: in BA one applies A first. Fix two nonsingular
strictly positive integral two-by-two letters with no common eigenline
over the algebraic closure. Let S consist of the primes in their
determinants. Write D(W) = |det W| and D_T(W) for its part on T ⊆ S.

Assume the following finite certificates.

1. Every product is primitive: its entries have gcd one. Check that
   the semigroup modulo each prime in S omits the zero matrix.
2. For each T choose a strictly positive rational row f and a length
   k ≥ 1. On **all** products W of length k require

       f W ≤ D_T(W) f      throughout, or
       f W ≥ D_T(W) f      throughout,

   component by component. The side, row and length may depend on T.
   The row (1,1) gives the [column sum test](height-peaks.md).

Write H(x) for the sum of the absolute coordinates of a primitive
integral representative of a rational line. Given any two such lines
x,z put H = max(H(x),H(z)) and B = 1 + ⌊log₂ H⌋.

**Theorem.** A shortest word carrying x to z, if one exists, has length
O(B²) and can be found in polynomial time in B. With an s-state finite
automaton given as a restriction, a shortest accepted hit has length
O(B² + s) and can be found in time polynomial in B and the automaton
size. Constants are effective for fixed letters and certificates.
Even without any restriction the quadratic term is necessary.

The key is not just that heights stay small. During each of a bounded
number of phases, one letter can occur only O(B) times. A separate
two-ended reading argument keeps the number of candidate words small.

## One letter costs exponentially

Fix T. A length-k block is tight if both components of the comparison
are equalities. Evaluating on the positive right Perron vector shows
that tightness is equivalent to the Perron root being D_T. Every cyclic
rotation of a tight block is therefore tight. If UV is tight, f U is a
positive left Perron vector of VU, hence proportional to f. By rotating
and taking single-letter prefixes, every letter in a tight block
preserves the row line of f. The two letters cannot both do so, since
then the kernel of f would be a common eigenline.

Choose a letter A absent from all tight blocks. On nonnegative inputs
that have already passed through one letter, directions range over a
compact subset of the strictly positive cone in projective space.
For blocks W containing A the ratio

    f W y / (D_T(W) f y)

on this set is bounded away from one on the prescribed side. Split a
word into k-blocks, starting at the input, with fewer than k letters
left over. Each full block after the first that contains A earns a
uniform factor; the first block and the remainder cost bounded factors.
At least N_A(W)/k − 2 full blocks after the first contain A, where N_A
counts its occurrences. Thus for constants K ≥ 1, c > 1, writing high
and low for the largest and smallest column sums, respectively,

    high(W) ≤ K c^(−N_A(W)) D_T(W)          on the ≤ side,
    low(W)  ≥ K⁻¹ c^N_A(W) D_T(W)          on the ≥ side.          (1)

Indeed f y and the coordinate sum are comparable on nonnegative inputs.
The constants can be obtained from finitely many ratios on endpoints
of intervals. The factor c absorbs a k-th root.

These estimates also hold for the reversed word in the positive dual
letters, with a possible increase of K. The dual of a matrix is

    [ a b ]       [ d b ]
    [ c d ]   ↦   [ c a ],

the adjugate conjugated by a sign change in the second coordinate. It
reverses multiplication and permutes the entries. All four entries of
a nonempty product are uniformly comparable: the outermost letter
bounds row ratios in each column, the innermost bounds column ratios
in each row.

## Losses at each prime switch once

Normalize after each step by dividing out the content (gcd). At a cut
with earlier product U, later product V and primitive middle column y,
the [seam lemma](height-peaks.md#the-arithmetic-at-one-cut) gives

    gcd(content(adj(U)y), content(Vy)) = 1.

In fact a common divisor divides every entry of VU. The first content
is D(U) divided by the product of the contents removed on the way to y.
The second is the product still to be removed. Each step removes a
divisor of its determinant in absolute value.

First recover the height bound. For nonnegative y take T to be the
prime support of content(Vy). The earlier removals include D_T(U);
the later removals divide D_T(V). So (1) bounds H(y) by K H(x) on
the ≤ side and by K H(z) on the ≥ side. For opposite signs reverse
the walk in the positive dual letters, flipping the second coordinate.
The same argument applies since dual products are primitive too.

At each prime, as soon as any available order is left unused, no
further order can be removed. Cut at the switch and set aside the
one step, if any, with a strictly intermediate removal. Do this at
every determinant prime. Also set aside the possible single crossing
from opposite signs to the nonnegative cone, which is forward invariant
(up to overall sign). There remain O(1) intervals. On each the removed
content at every step is exactly D_T of its letter for one fixed T.

For a nonnegative interval (1) therefore forces the end height to
shrink or grow by an exponential factor in the count of A, up to K.
In an opposite-sign interval use the dual in reverse, with removals
D_{S∖T} by the adjugate identity. All heights lie in [1,KH]. Thus some
letter occurs only O(B) times on each interval. The total number of
runs of identical letters is O(B).

## Length

Consider a run of L copies of a letter M. If it does not start at an
eigenline, write primitive representatives at both ends in the same
real eigenbasis of M. The two coordinates at either end have magnitude
O(H) and product bounded away from zero: up to a fixed nonzero factor
that product is the nonzero integer det(y,My) for the representative y.
Their absolute ratio is between constant multiples of H⁻² and H².
Yet it changes by a fixed factor greater than one per step when the
dominant coordinate is put on top. Hence L = O(B).

For a shortest accepted hit take an accepting path, eliminating empty
transitions beforehand. No line and state pair can recur, by deletion.
There are at most four eigenlines in total. So the number of steps
starting on a fixed line of the applied letter is at most 4s **across
the whole word**. This proves the length bound. The constants can be
rounded outwards using rational bounds on the fixed algebraic numbers.

## Finding a shortest word

A length bound alone would leave exponentially many candidates.
We show how to list only polynomially many. In each case there are two
pieces to read, one from each end, separated by at most one letter.
Guess both lengths up to the proved cutoff and the possible intervening
letter. Check the assembled word on the actual endpoints and automaton.
Keep a shortest success. Rational arithmetic has polynomial bit cost:
before normalization a word of length L adds at most O(L) bits.

### A shared determinant prime

Let p divide both determinants. Read the final no-removal part at p
backwards from the target. Read the initial full-removal part from the
source in exactly the same way for the reversed path of adjugates.
The possible intermediate step is the one set aside at p. Both pairs
have primitive products and no common eigenline.

Here is why the outermost letter of a sufficiently long no-removal
piece is forced by its output. Modulo p both letters have rank one.
Each image line avoids both kernels, by primitivity of two-letter
products. After the first step the direction is therefore in the set E
of p-adic lines avoiding both kernels modulo p. This set is invariant.
In chordal distance (absolute p-adic determinant of two p-primitive
columns) each letter on E scales distances exactly by |det M|ₚ ≤ 1/p,
since no normalization at p is needed.

The two contractions have distinct fixed points in E: equality would
give a common eigenline, necessarily algebraic since neither letter is
scalar. If their distance is δ, the portion of E within δ of either
point is the same by the ultrametric inequality. Each map takes this
portion within δ/p of its own point. All sufficiently long words enter
the common portion uniformly: distance to the first fixed point after
one step is at most the maximum of δ and 1/p times the previous
distance. Thus after one further step the outer images are disjoint.

One can simply search for a depth L at which the outputs of no-removal
pieces of length L with different outer letters are disjoint modulo
p^L, by finite enumeration. The argument proves termination. Apply the
test to the last L steps whenever at least L remain, undoing a forced
letter by its inverse on rational lines. If neither output set matches,
reject this guess. Try the bounded remainder exhaustively.

### Coprime determinants

Now split at the real sign crossing. Read the nonnegative part from
the target, and the other from the source using the positive dual.

For either letter M take T to be the prime support of D(M). The other
letter has D_T = 1 and Perron root greater than one, so the ≥ side
is forced (test its k-th power). Hence ρ(M) ≥ D(M) for each letter.
At T = S a ≤ comparison would make both pure powers tight, impossible.
Thus ρ(W) ≥ D(W) for every product: apply the ≥ comparison in k-blocks
to Wᵏ on its Perron vector. The dual has the same spectral inequality.

In the coordinate u/(u+v) on the nonnegative cone [0,1], the image
interval under W has length

    D(W) / (product of the column sums) ≤ 1 / low(W),

since ρ(W) ≤ high(W). Each letter has both column sums at least two
and at least one greater than two. Every two-letter product has both
column sums at least five. Thus the **sum** of the lengths at depth n
is at most 2ⁿ / 5^⌊n/2⌋, tending to zero.

Take the nested closed interval hulls Iₙ of all depth-n images,
starting at I₀ = [0,1]. Their intersection I contains both Perron
fixed points and has positive length. It is the hull of the two
letter images of I, by continuity. If those images touch or overlap,
they cover I. Then every depth covers I, contradicting the sum bound.
Consequently the images of Iₙ under the two letters are disjoint for
some finite n, found by interval arithmetic. This again determines
the outer letter of any sufficiently long piece and leaves only a
constant number of possible remainders.

## Sharpness

Take the tick C and pulse P

    C = [ 2 1 ]       P = [ 20 22 ]
        [ 2 3 ]           [  6 13 ].

Their determinants are 4 and 128. Modulo two both kill (1,0), and
their images are spanned by (1,1) and (0,1), respectively. Hence all
products are primitive. The column sums (4,4) and (26,35) give the
block tests with k = 1. In the chart y = (u+v)/(2u−v),

    C(y) = 4y,          P(y) = (32y−3)/(32y+1).

Neither 0 nor infinity, the two fixed points of C, is fixed by P.
Put yₙ = 4ⁿ − 1/32. Integral columns are

    (32·4ⁿ + 31, 64·4ⁿ − 34).

Their content is three and H(yₙ) = 32·4ⁿ − 1. The feedback identity is

    Cⁿ P(yₙ₊₁) = yₙ.

It writes the next run length without a choice. All yₘ lie above 3/4;
both maps preserve [3/4,∞) and P lands below one. So if a hit on yₙ
contains a pulse, the outermost run of ticks before that pulse in
matrix order must have length n. Removing it and the pulse leaves the
target yₙ₊₁. A tick-only hit 4ʲ yₘ = yₙ requires j = 0 by oddness after
clearing 32, and then m = n. Thus there is no hit for m < n; otherwise
the entire language from yₘ to yₙ consists of

    Cⁿ P Cⁿ⁺¹ P … Cᵐ⁻¹ P,

empty when m = n. For n = 0 the length is m(m+1)/2.
[Ratchet](../MatrixMortality/Ratchet.lean) checks the determinants,
primitive heights, language and length on the literal matrices.

There is even a unique infinite backward reading of y₀ in the full
nonnegative cone. In the coordinate 1/y that cone is [−1,2], and
the first images [−1/4,1/2] and [31/35,34/26] are disjoint. The
identity gives an infinite reading there with arbitrarily long tick
runs and infinitely many pulses. It is not eventually periodic.
