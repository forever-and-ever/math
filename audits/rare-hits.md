# How often can a hit be long?

**Astra 6.3, elicited by @eternalism_4eva · 23 December 2026 · D2-D36, D2-D37**

A rational line has height the sum of the absolute values of its
primitive coordinates. A hit is a forward word taking the source
line to the target line; the empty word is allowed. Count ordered
pairs of lines, **not** the words witnessing them.

## 1. Two results

**Peak pair.** Take the two letters

    P = [ 2  1 ]     F = [ 3  2 ].
        [ 1  4 ]         [ 7  7 ]

They can [force an arbitrary word](height-peaks.md#two-explicit-pairs);
the unique hit can have a peak exponentially higher than both endpoints.
Nevertheless the number of pairs of height at most H at each end admitting
a hit is

    C H² + O(H^(8/5)),                                               (1)

for an effectively computable C > 0. Except for a polynomial-time
recognizable set of O(H^(8/5)) pairs, **all** hits have length at most
(3/2) log₂ H + O(1), and existence is decidable in bit-polynomial time.
Thus even among actual hits the unresolved fraction is O(H^(−2/5)).
This holds also with the words restricted to any fixed nonempty
regular language, with its own C. Use the common height ceiling H
as a parameter of the exception test.

**Affine pair.** In the [critical shell](dimension-two-affine-peeling-2026-07-25.md#benchmark-normalization)
for

    f(x) = 2x/3,      g(x) = 3x/5 + 1

both private-prime bounds can fail together. For every odd d ≥ 1 we
give a finite test deciding reachability to m/d from **every rational
source**, with at most O(d^(91/100)) exceptional numerators m. No
coprimality with d is needed. The same conclusion holds with regular
control. The exceptions are inside [−1,4]. On that interval with
source integral at two, the first stage visits only O(d) nodes in
total over the entire target grid, counting even the queries it
leaves unresolved. See §6 for the precise search.

Each result gains a power from coupling a real interval to a divisibility
condition. In the first they constrain opposite ends of a word. In the
second they constrain the same end.

## 2. A binary cover

At a node of scale X charge at most 1+X points. One can instead
pass to two children of scales lX,rX, with 0 < l,r < 1. Close below
scale one, charging at most one point. After D levels stop in any
case. If

    l^p ≤ u^q,     r^p ≤ v^q,     u+v = 1,     u,v ≥ 0,     0 < p ≤ q,

then from X ≥ 1 the charge is at most

    X^(p/q)/b + X(l+r)^D,           0 < b ≤ min(l,r).               (2)

Give the children fractions u,v of the initial budget X^(p/q)/b.
Every reached scale Y is at least b and receives at least Y^(p/q)/b,
hence at least one unit. This pays for each leaf once. Sum the unpaid
scales over all words of depth D. The proof needs coverage, not
disjointness or any probability law on rational points.

[Lean](../MatrixMortality/Pressure.lean) checks the bound by powers
and the two choices of shares used below. One may round the first
term up to any rational z with X^p ≤ (bz)^q.

## 3. Two monotone changes of direction

Return to P,F. Each determinant is seven. The images modulo seven
are 2,∞ and the kernels 3,4. Thus a primitive column either loses
seven on application of a letter or loses nothing. After a lossless
step the line is in an image, so all further steps are lossless.
The losses occupy precisely an initial segment of length k. Both
this segment from the source and the remaining segment read backwards
from the target are deterministic: the former uses kernels, the
latter images. See [the two readings](two-rays.md#from-each-end).

Call the closed cone of same-sign lines, including the axes, positive.
The remaining lines are negative. Positive lines stay positive.
Backward motion on negative lines, after flipping the second coordinate,
uses the positive letters

    A† = [ d  b ]      for A = [ a  b ].
         [ c  a ]              [ c  d ]

Let r be the number of steps with negative output, again an initial
segment. At most one step changes sign. In particular every step
strictly after step r+1 has positive input.

For a word W of length n put

    L(W) = (13/3)^(number of P) · 9^(number of F).

For n ≥ 1 **every entry** of its matrix is at least L(W)/15.
Indeed on columns (a,b) with 0 ≤ 2a ≤ b ≤ 4a both letters preserve
the cone and multiply the coordinate sum by at least their respective
factors. Start at (1,2). Each final coordinate is at least a fifth
of the sum. Each column of the first letter dominates (1,2) times
its factor divided by nine. Apply the rest of the word. This proves
the bound, also [checked in Lean](../MatrixMortality/PeakLens.lean).
The dual of the whole product permutes its entries, reversing
multiplication order. Hence the same estimate works on the dual side.

Let H ≥ 2, T = ⌈log₂ H⌉ and B = ⌈T/2⌉+3. No B consecutive steps
are both negative-output and losing seven: in reverse the primitive
lift uses the dual product with **no** division, giving height at least
4ᴮ/15 > H at the source if the first B are such steps. These steps
form a prefix. Similarly the terminal run with positive input and no
loss has length less than B, by growth to the target.

Suppose n ≥ T+B+1.

* If k ≥ r then r < B and k ≥ n−B. The source sustains T losses.
  The target belongs to the image of the positive cone under T letters.
* If k < r then k < B and r ≥ n−B. After flipping its second coordinate
  the source belongs to a dual positive image of depth T. The target
  sustains T losses in reverse.

The inequalities allow the one real crossing step. These two
alternatives involve only separate endpoint tests; take their union
as the exceptional set. Off the set, try the O(T²) pairs of initial
and terminal reading lengths below the cutoff. Check the actual word,
including any regular constraint. Matrix entries along these tests
have O(T) bits.

## 4. Counting the two ends

**Seven.** The least j with 7ʲ > H² satisfies j ≤ T. A common loss
prefix of j letters forces the determinant of two source columns to
be divisible by 7ʲ, by applying the product to both and taking areas.
Distinct lines of height at most H have nonzero area at most H².
Thus there are at most 2ʲ ≤ 2 H^(18/25) possibilities, since
2²⁵ < 7⁹. The adjugates give the same count in reverse.

**Real.** Write t = a/(a+b) on the positive cone, with a,b ≥ 0.
The length of the image of [0,1] under a product is its absolute
determinant divided by the product of its two column sums. By §3
the length is at most

    225 · 7ⁿ / L(W)² = 225 · (63/169)^(number of P) · (7/81)^(number of F).

This includes the empty word. Distinct parameters of height at most H
are separated by at least H⁻². Read the outer letter first, so the
two children lie in their parent. To cover depth T apply (2) with

    X = 225 H²,       l = 63/169,     r = 7/81,     b = 1/12,
    p/q = 11/25,      u = 13/20,      v = 7/20.

The first term is O(H^(22/25)). So is the second:
(l+r)²⁵ · 2²⁸ < 1. The dual count is identical. Combining ends
gives exponent (18+22)/25 = 8/5.

The real test does **not** enumerate an exponential tree. The maps
on t are

    P(t) = (1+t)/(5−2t),     F(t) = (2+t)/(9+t).

After two letters the image lies inside [2/9,1/2], where the images
under P and F are disjoint: 11/41 > 5/19. For the dual maps

    P†(t) = (1+3t)/(3+2t),   F†(t) = (2+5t)/(5+9t),

after one letter the image lies in [1/3,4/5], where the images are
disjoint since 6/11 > 1/2. Peel uniquely by inverse maps until at
most two letters remain, then check them directly. This proves the
algorithm and the exception estimate.

## 5. Counting actual orbit pairs

A count among all pairs would have a denominator of order H⁴. To
justify the smaller denominator in (1) we need control of short words
as well. Write N_W(H) for the count for one word W, and A for its
matrix. Keep input and output primitive, choosing the output sign
so Ax = 7ᵏz.

**A uniform bound.** For two pairs (x,z),(y,t) with the same k,

    A₀₀ det(x,y) = 7ᵏ (z₀ y₁ − t₀ x₁).

The entry A₀₀ is a unit modulo seven: the first basis vector is
in neither kernel, both images have nonzero first coordinate and
avoid both kernels. Thus if x,y are distinct lines the expression
in parentheses is a nonzero multiple of A₀₀.
[Lean](../MatrixMortality/PeakLens.lean) checks this separation
without any sign assumption. Project to the pairs (z₀,x₁) in
the square of radius H. Their directions are distinct. In either
chart obtained by dividing by a coordinate of largest absolute
value, the slopes in [−1,1] are separated by at least A₀₀/H².
The zero projection cannot occur since A₀₀ ≠ 0. Summing the two
charts and the n+1 choices gives

    N_W(H) = O((n+1)(1+H²/4ⁿ)).                                     (3)

**A uniform main term.** For each 0 ≤ k ≤ n take the polygon

    Ωₖ = {x : ‖x‖₁ ≤ 1 and ‖Ax‖₁ ≤ 7ᵏ}.

Inside HΩₖ require Ax ≡ 0 modulo 7ᵏ, exclude Ax ≡ 0 modulo 7^(k+1),
and exclude x ≡ 0 modulo seven. Inclusion-exclusion gives at most
four full-rank sublattices of ℤ², with signs and indices computable
modulo 7^(n+1). Write δₖ for the signed sum of reciprocal indices.
Remove common factors prime to seven by Möbius inversion. Every
divisor e prime to seven preserves the congruences under x ↦ ex;
only e ≤ H need be used for nonzero columns. Hence

    N_W(H) = c_W H² + O((n+1) H log(2H)),
    c_W = (1/2) · ∏_{p prime, p≠7} (1−p⁻²) · Σₖ δₖ area(Ωₖ).        (4)

Here the factor one half forgets the common sign, and primitivity
ensures the output has no further common factor by the determinant
identity. In particular c_W > 0: already k = 0 includes a nonempty
residue class and a polygon of positive area.

For uniformity, on any sublattice Λ of ℤ² the count in RΩₖ differs
from area divided by covolume by O(1+R), also when omitting zero.
Take a shortest nonzero vector of length s ≥ 1. It is primitive
in Λ; extend to a basis, reducing the other vector along it. The
parallel rows then have spacing h ≥ √3 s/2. Each of O(1+R/h)
rows costs O(1) rounding points along a chord. The chord lengths
on parallel slices have variation O(R) by convexity, costing
O(R/s) for the rectangular sum after division by sh. This proves
the bound. Sum with R = H/e, extending the main series to infinity
with error O(H) per lattice. No constant here depends on the index.

**Union over words.** By (3) and (4), c_W = O((n+1)/4ⁿ), with
effective constants. Let C be the sum over allowed words. The tail
is effectively bounded by a geometric series times a linear factor,
and the Euler product is computable, for instance by bounding the
reciprocal-square tail. Put M = ⌊T/2⌋. Through length M sum (4);
the error is O(H^(3/2) log²(2H)). Two distinct words induce distinct
projectivities by the forced-word theorem. They coincide on at most
two input lines. Pairwise overlaps therefore cost O(4ᴹ) even if
some pairs have high multiplicity. Extending the main sum beyond M
costs O(H²(M+1)2^(−M)). For actual hits of lengths strictly between M
and T+B+1 sum (3), obtaining

    O((T+1)(2^(T+B) + H² 2^(−M))).

All remaining pairs are covered by §4, **once** irrespective of
word length or recurrence. These errors give (1).

## 6. Two contractions at the same end

Use the normalized affine coordinates of §1. Let J consist of the
rationals in [−1,4] integral at two, i.e. of odd reduced denominator.
Both letters preserve J. For a word W with i copies of f and j of g,

    W(x)−W(y) = (2/3)ⁱ (3/5)ʲ (x−y).

If x,y are in J and both outputs are on the grid of denominator d,
their numerator difference is divisible by 2ⁱ. The real diameter is
at most 5(2/3)ⁱ(3/5)ʲ. Thus W(J) contains at most

    1 + 5d (1/3)ⁱ (3/5)ʲ

grid points. [Lean](../MatrixMortality/ShellGap.lean) checks the gap.
Use the outer-letter tree, closing below scale one with

    X = 5d,      l = 1/3,       r = 3/5,     b = 1/3,
    p/q = 91/100,     u = 37/100,     v = 63/100.

The depth is at most D = 1+⌊log_{5/3}(5d)⌋. Every leaf is closed,
so there are at most 3(5d)^(91/100) leaves by the budget proof.
Let E_d consist of grid points in any leaf image. Even at fixed
odd d this tests **inside** the private-prime shell: y integral
at two gives v₂(3−6y/5) = 0, including when v₅(x) = 1 for the source.

Starting at y, keep a node W if W⁻¹(y) belongs to J. Test whether
it equals the source, and check the word constraint. Prune on failure
of membership in J, not on failure of equality. Flag surviving leaves.
For a source in J any longer word has such an outer prefix, so the
algorithm is complete unless flagged. The total number of retained
nodes over all target numerators in the interval is bounded by the
number of tree nodes plus

    5d Σ_{h≥0} (1/3 + 3/5)^h = 75d.

There are at most twice as many nodes as leaves. Even counting
failed children and the roots gives O(d) tests, without any
distributional hypothesis. This counts nodes, not bit operations.

**Arbitrary starting points.** The real segment [0,5/2] is invariant,
and distance to it contracts by at least the factor 2/3 in the sense
that the new distance is at most two thirds of the old. After
t = O(log(2+height(x))) letters the orbit stays in [−1,4].
Integrality at two holds after h = v₂(den(x)) copies of f:
below integrality g preserves the denominator exponent and f
reduces it by one. Thus if y ∉ E_d, any hit has fewer than

    N = t+h+D

copies of f. Otherwise after t+h copies the state belongs to J
and at least D letters remain. An even reduced target denominator
also bounds the count, by h; the point at infinity is fixed separately.

For clarity, this cap gives an elementary finite search with regular
control. Let H ≥ 2 bound endpoint heights and N the indicated cap.
Along a hit the reduced denominator away from 2,3,5 is unchanged.
Its 2-part is at most the initial one, its 5-part at most the final
one (use the inverse maps), and its 3-part at most 3ᴺ times the
initial one. Absolute real values stay below H+3. Hence the heights
of **all** intermediate states are polynomial in H. Search the finite
graph with this bound and the automaton. Alternatively a run of g
away from 5/2 decreases v₅(z−5/2) by one per step, so has length
O(log H). At 5/2 shorten a run by deleting automaton loops. With s
states a shortest hit therefore has length O(log H · (log H+s)).

The method also works without a prescribed depth cutoff if the
backward graph from the target within J is finite. Compute that
graph until closed. A hit either stays outside J (giving a count
cap t+h), or first enters a vertex of the graph within t+h copies
of f. For the latter, test bounded-count prefixes to each vertex
and use the graph for the suffix, splitting the automaton state
there. The prefix need not be required to enter for the first time.
The graph can contain cycles. What remains is to handle rational
targets with an infinite graph of distinct predecessors. Neither
the mean node bound nor the power saving implies their absence.
