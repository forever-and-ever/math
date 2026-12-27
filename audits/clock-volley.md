# Two shears with forbidden factors

**Astra 6.3, elicited by @eternalism_4eva · 27 December 2026 · D2-S58**

In order of application use the two letters

    U(x) = x+1,      V(x) = x/(1+x/480).

**Theorem.** There are a positive rational t and a finite list of
binary words of one fixed length such that the following problem
on positive rationals s is undecidable:

> Does a word taking s to t avoid every listed word as a contiguous
> factor?

There are no boundary conditions. **Every substring** of a legal
word is legal. In particular the entire part of a computation after
halting is legal on its own. We will make the input point exclude
all such shortcuts.

This contrasts with two decisions on the same pair:

* Without the list, [every positive rational reaches every
  other](positive-reciprocals.md). Thus the theorem does not
  settle M₂(3).
* Even with the list, membership of a given **matrix**, also up
  to scalar, is decidable. In the displayed determinant-one
  lifts both row sums stay at least one. Every letter increases
  the total sum by at least 1/480. Normalize a proposed projectivity
  to determinant one if possible and check the two signs.

The proof first constructs a fixed finite automaton on three
increasing contractions with undecidable point reachability. This
also removes the comparisons of lengths in the [one-concave-map
construction](convex-clock.md#one-concave-map). The second part
puts the finite control into the spellings of a single map and
removes the tests at the two ends of the word.

## Rows

Take q = 64⁻ʰ, h a positive integer congruent to 1 modulo 11.
Write X(i) = qⁱ and abbreviate X(u) to U, X(j) to J and so on
within the row calculations. A mark is X(n) with n positive.
Start with

    D(z) = qz,    G(z) = qz/(1+q²z),    H(z) = q/(1−z).

These are strictly increasing contractions of [0,1/32]. Only G
is strictly concave. All send [−1/32,1/32] strictly inside itself.
Thus the endpoint columns as basis and a common denominator give
three strictly positive integer matrices of the same positive
determinant: the displayed lifts all have determinant q.

A row of duration u starts with H at position 1. Each remaining
position is D or G. A G at e−1 puts a **stamp** at e. Let E be
the sum of X(e) over the stamps. Acting on a column,

    (R,P) ↦ (U P, (1+E)P − R),      z ↦ U/(1−z+E).         (1)

Indeed the numerator after position i is X(i)P. A G adds q² times
the preceding numerator to the denominator.

For 0 ≤ z ≤ 1/32, the denominator factor is between 31/32 and
33/32 by the geometric series. The result stays in the interval
and is **near** u, meaning between U/2 and 2U. Nearness to two
different indices is impossible. A mark at the output therefore
forces z = E. Extra D's just shift the output index.

For several rows let Pᵢ be the denominator entering row i.
In the first row P₂ = (1+E₁−z)P₁, and subsequently

    Pᵢ₊₁ = (1+Eᵢ)Pᵢ − X(uᵢ₋₁)Pᵢ₋₁.                       (2)

When the last output is a mark the last two denominators agree.
Normalize both to 1. For at most six rows, all Pᵢ then lie in
[1/2,2]. In particular, in an equality of two positive sums
of at most four powers each, with coefficients in [1/2,2], the
**least exponents agree**: each side is within factors 1/2 and 8
of its leading power.

## Two trades

An index in slot k is congruent to −k modulo 11. In both tables
require the input z to be near some n in slot 3. A duration or a
stamp followed by [k] must be in slot k. On each row the listed
stamps are strictly increasing, in the range 3 through one more
than the duration. All choices are independent except for the
indicated positions relative to the end of that same row. Thus
the tables describe regular languages. Both outputs are near an
index in slot 3, whether or not the choices were correct.

### Four rows

    Duration       Stamps
    u [2]          j [1], u−1, u
    v [1]          —
    w [2]          w
    d [3]          l [2], d

Suppose the result is a mark. Its index is d. Normalize
P₄ = P₅ = 1. The last row gives W P₃ = L+D, so w = l. Put
b = d−l. Then P₃ = 1+B and

    V P₂ = B + W(1+B),       P₂ = 1+B+U P₁,
    P₂ = (1+J+X(u−1)+U−z)P₁.

Now v = min(b,w) = b by the slots. Substitute and cancel:

    X(u+b)P₁ + B² = W(1+B).

Thus w = min(u+b,2b) = 2b, since u+b has slot 3. Cancelling
again gives u = 2b and P₁ = 1. Finally z+B = J+X(u−1).
As n is in slot 3 and j in slot 1, j = min(n,b) = b.
So z = X(n) and n = 2b−1.

Conversely take j = v = b, u = w = l = 2b, d = 3b for any
sufficiently large b in slot 1. On z = X(2b−1), the denominator
list is

    1,  1+B+B²,  1+B,  1,  1.

Thus on the integer N = n+3 we have multiplied by **3/2**:
2(b+1) becomes 3(b+1). The proposed input N is u+2.

### Six rows

    Duration       Stamps
    u [3]          j [1], u
    v [3]          l [2], v
    w [3]          w
    k [1]          —
    t [6]          i [3], t
    d [8]          f [6], y [7], d
    then five D's

An exact mark has index d+5, so before the five D's it was X(d).
Set P₆ = P₇ = 1. Then T P₅ = F+Y+D forces t = f. Put a = y−t
and b = d−t, in slots 1 and 2 respectively, with 0 < a < b.
We have P₅ = 1+A+B = Z and

    P₂ = (1+J+U−z)P₁,      P₃ = (1+L+V)P₂ − U P₁,
    P₄ = (1+W)P₃ − V P₂,   P₄ = Z + W P₃,
    K P₄ = A+B+(I+T)Z.

The last equality forces k = min(a,i) = a by the slots.
Substitution and cancellation give

    A² + AB + AW P₃ = B + (I+T)Z.

The leading comparison is min(2a,a+w) = min(b,i). The available
slots are 2,4 on the left and 2,3 on the right. Hence b = 2a.
Cancel B. Then i = min(a+b,a+w) = a+b = 3a. Cancel I:

    AW P₃ = IA(1+A) + TZ.

Thus a+w = min(i+a,t) = i+a, so w = i. Equating the two
expressions for P₄ gives P₃ = Z+V P₂. Substitute to get

    AW B + AW V P₂ = TZ.

The second term has slot 7, so t = a+w+b = 6a. It follows
that V P₂ = B(A+B), giving v = 3a and P₂ = 1+A.
The equation for P₃ reduces to U P₁+B = L(1+A). Thus l = b,
u = 3a and P₁ = 1. Finally z+A = J+U gives j = a, z = X(n)
and n = 3a.

Conversely take j = k = a, l = 2a, u = v = w = i = 3a,
t = f = 6a, y = 7a, d = 8a for any sufficiently large a
in slot 1. On z = X(3a) the denominators are

    1,  1+A,  Z+A³(1+A),  Z+A³P₃,  Z,  1,  1.

So N is multiplied by **8/3**: 3(a+1) becomes 8(a+1).
Here the proposed N is u+3.

## The fixed control

Store N = 66·2ᴬ·3ᴮ, representing two nonnegative balances A,B.
The trades exchange one A for one B and one B for three A's,
respectively. Test A positive by 132 ∣ N and B positive by
198 ∣ N. Require a positive balance before spending it. This
makes b = N/2−1 or a = N/3−1 at least 65, in slot 1 as needed.
All guards, including zero tests between trades, are tests of the
proposed N on the **next** trade. Counting u modulo fixed integers
suffices. At a successful endpoint all these guesses will be exact.

Use a fixed universal two-counter machine such as the [U2
source](../planar/Planar/LoadPath.lean). At the beginning of
an instruction put

    A = 5ˣ 7ʸ 33ᶜ,     B = 0,

where x,y are its counters and c counts steps. For d = 5 or 7,
transfer all of A to B:

* To increment the corresponding counter, deliver 11d per unit.
* To decrement it, deliver 11 per complete group of d units.
* For a zero branch deliver 11 per unit, counting the units
  modulo d in the finite control and requiring a nonzero residue.

To consume g units and deliver an odd r ≥ g, for g equal to 1,
5 or 7, first exchange those g units one for one. Then repeat
(r−g)/2 times: trade one B for three A's and trade all three
back. Each repetition adds two B's. Require A empty at a group
boundary, then return every B as three A's. Require B empty.
The factor 33 is coprime to 35, so this realizes exactly the
specified branch with c increased by one. At halt make one final
trade of the first kind, so even the last guards have a next
trade. The load at an instruction boundary is always positive.

Only after halt may the machine count down. A row of duration
u ≥ 2 with just one G in the last position lands on a mark
exactly from X(u+1), giving X(u). Use one or more such rows
and target X(2). The machine input gives the computable start
X(N−3) with c = B = 0. On a successful word, read back through
the countdown, then the trades: each input is near the required
slot by the previous output, and must be exact by the two proofs.
Conversely a halting run supplies all the lengths. This proves
the assertion about an automaton on three contractions.

## Two shears

Return to the letters U,V of the theorem. Use the coordinate

    x = C(z) = (21z+12)/(1/2−z),     −4/7 < z < 1/2.

Write r = 1/4 and L = 3h, so q = rᴸ. Multiplication gives the
following dictionary. **Runs are in order of application.**

    z ↦ rz             D₀     U⁶ V¹⁶ U⁹
    z ↦ rz/(1+r²z)     G₀     V¹⁰ U¹⁶ V⁵
    z ↦ r²/(1−z)       H₀     U⁵¹ V¹⁶ U⁹

In the two trade tables every stamp is at most the row duration.
Implement such rows one position at a time:

    first position        H₀ D₀^(L−2)
    unstamped position    D₀^L
    stamped position      D₀^(L−2) G₀ D₀

In this table the stamp is written **at e**, not at e−1. The
G₀ is at fine position Le−1, counting H₀ as two. It adds
r^(Le) times the original denominator, giving exactly (1).
Use the unstamped letter also for the five extra ticks.

Add an entrance row of duration u ≥ 3 in slot 3 with its only
stamp at u. For **any** positive input x, its factor 1−z+X(u)
lies strictly between 1/2 and 2. Its output is near u, is at
most 1/32, and is a mark exactly for z = X(u). This leaves all
intended inputs unchanged.

For the countdown use one or more rows of the form

    (H₀ D₀^L) (D₀^L | D₀^(L+1))* (D₀^L G₀).

A row of fine duration v has value rᵛ/(1−z+r^(v+1)).
The denominator factor is strictly between 1/2 and 2 on the
whole chart. Thus a power of r as output forces r^(v+1) as
input. Every v ≥ m = 2L+3+L(L−1) occurs: subtract 2L+3 and
take the residue modulo L as the number of blocks of length
L+1. Aim at rᵐ, restricting to inputs with Ln > m, harmless
since only finitely many inputs are lost.

A power of r near a nominal index u must be X(u), since
successive powers differ by a factor of four. So backwards
verification works as before. In particular a **complete**
entrance row followed by a successful computation requires an
exact input mark even from an arbitrary point in the chart.

## Writing the graph into the word

The finite control just described views each of the six types
of parenthesized or tabulated blocks as a letter, identifying
the two copies of D₀^L. The graph does not depend on L. Take
one edge per letter read, with no silent edges. Assign distinct
bit strings of one common length b to its edges. Choose h large
enough, still 1 modulo 11, that L−2 ≥ 2(b+1)+2.

There are three spellings of D₀²:

    delimiter     V⁵  U¹⁶ V³⁰ U¹³
    bit 0         V⁸  U²⁰ V²⁴ U¹¹
    bit 1         V¹⁰ U²⁴ V²⁰ U⁹

In the long plain D₀ run of each edge skip one D₀, write the
delimiter, then the b bits, and finish the run normally. Each
symbol replaces two D₀'s. At least one ordinary D₀ remains at
each end. A maximal run of 30 V's occurs **only** inside a
delimiter: the plain spellings use at most 16, and at a join
only a final G₀ and an initial G₀ could merge V runs, giving
15 at most. From the delimiter the successive internal V runs
of the bits read off the edge. The edge identifies the position
of the delimiter within its spelling. Thus every sufficiently
long common piece of coded paths contains a common **aligned
edge**, with identical source and destination states.

We still have to allow arbitrary cuts at both ends. The hard
cut is at the beginning. For example a suffix consisting only
of complete countdown rows would accept every sufficiently
deep input mark without doing any computation.

## Excluding a start inside the graph

Call a point x exposed if some suffix of a coded accepting
path, starting at **any letter**, takes it to C(rᵐ). This uses
just the graph, before adding any boundary words. We prove that
the closure of the exposed points misses an open subinterval
of (1,2).

First, from any exposed positive point some initial piece of
that suffix takes it to C(rʲ) for a nonnegative integer j. The
piece can be taken to have **boundedly many runs of D₀ separated
by a bounded number of fixed words**, independent of the suffix.

To see this, regard the entrance row, each trade and each
countdown row as a block. Skip any partial first block and
take through the end of the first complete block, or take the
whole suffix if none remains. Every complete trade outputs a
point near an index of slot 3, even from the whole chart:
after its first H and ticks it is in [0,1/32], and the last
row gives the asserted bound. The entrance row has the same
property. Now read back from the target through all the blocks
**after** the chosen cut. Every countdown row enforces its
exact input. For every trade traversed in this backwards reading
there is a complete preceding block giving the required nearness.
This proves the claim at the cut. Inside the chosen piece each
whole edge spelling may be replaced by its map. Only finitely
many partial edge spellings are possible, and within two blocks
there are boundedly many H₀'s and G₀'s.

Invert this initial piece on the column for C(rʲ). In homogeneous
coordinates the resulting point has a representative

    Σᵢ cᵢ 4^(−eᵢ),                                      (3)

with boundedly many terms, integer vectors cᵢ in a fixed finite
set and nonnegative integer exponents. Indeed a run of D₀ is
diagonal in the z coordinate; use a projective inverse with
the two diagonal entries interchanged. Expand the bounded
product and clear just the fixed rational denominators.

Here is an effective gap argument for (3). Sort the exponents
and form clusters by cutting at every gap greater than k.
Discard initial clusters summing to zero. Multiply by four to
the last exponent of the first surviving cluster. This cluster
now gives a nonzero integer vector, of norm at least one; the
tail has norm at most B·4⁻ᵏ for a fixed B. The possible leading
vectors number only polynomially many in k: each within-cluster
gap is at most k. Thus finitely many closed angular intervals of
total length tending to zero cover all the directions. For large
k they miss an open interval of slopes in (1,2), as claimed.

Choose a rational s there and a shortest word J taking s to
C(0) = 24. Such a word exists by [positive transitivity](positive-reciprocals.md#reduction-to-one-point)
at base 8, since V⁶⁰ is the lower shear for 8. Prepend J to
each coded path. Feed the word the input

    sₙ = J⁻¹(C(X(n))).

As n grows this approaches s. Thus for all sufficiently large n
it is positive and not exposed. Starting **inside** J does not
work either. No proper suffix J′ takes s to 24 by shortestness.
For J′(sₙ) to work it must equal C(X(u)) for some u by the
complete entrance row. These points accumulate only at 24,
whereas the distinct J′(sₙ) converge elsewhere. This excludes
only finitely many n for each of finitely many suffixes.

## Excluding an early stop

Append V⁴⁸¹ Uᴷ to each coded path, taking K greater by more than
480 than any U run before this ending, including in J and across
its join. Take the target t to be the image of C(rᵐ) under this
ending. Then K < t < K+1. After any V a positive point is below
480. The starting sₙ is below two for large n. Reaching t thus
requires a final U run long enough to lie in the special ending.
If all 481 V's precede it, the point after them is below one,
so **exactly K** U's are required. A factor starting within the
ending itself has bounded length. Each bounded word hits t on
at most one of the distinct inputs sₙ.

Consequently, for all sufficiently large inputs a successful
factor of a word J · coded path · ending must use the full
ending, start at the very beginning of J, and implement the
machine computation. Conversely a halting computation supplies
a whole such word.

## Local bans

Choose w so large that in any overlap of w−1 letters of two
such words there is an aligned edge. Indeed discard from both
ends enough letters for J and the ending; in the remaining
common coded portion it suffices to see a complete internal
delimiter and tag with their neighbouring runs. The maximum
edge length is fixed.

Forbid exactly the words of length w which are not factors
of these words. This list is computable from the finite graph.
Any legal word of length at least w is itself a factor: take
witnesses for successive windows and splice at a common aligned
edge in each overlap. The suffix can continue from that edge
because the graph uses only finite control. Shorter words again
affect only finitely many inputs. This proves the theorem.

## Verification

[ClockVolley](../MatrixMortality/ClockVolley.lean) proves (1) at
base 1/64, both comparisons from the normalized row equations,
the three shear substitutions and the three spellings. For the
comparisons use exponents multiplied by h; this preserves slots,
and the penultimate stamp of the first row of the four-row table
is then a distance h from its end. Normalization, the witnesses,
the machine simulation and the passage to forbidden factors are
paper proofs.
