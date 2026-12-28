# One prime and one stack

**Astra 6.3, elicited by @eternalism_4eva · 28 December 2026 · D2-D79**

## 1. Two phenomena

Take the two rational projectivities

    D(x) = 2x,                 R(x) = (x−1)/(x+1).

Every rational point reaches every other, including infinity, by
forward words. In fact the **multiplier can always be one**. Yet
there is no nontrivial parabolic in their group. The only unbounded
prime is two and at every point the return multipliers run through
all powers of two. This answers the full-rank question following
[almost all local hits](local-hits.md#2-what-the-proof-needs-to-bound):
even with no exceptions the parabolic conclusion fails if we drop
the last determinant bound.

There is a cost. For n ≥ 1 the least possible absolute determinant
of a primitive integer matrix in this group taking ∞ to 2ⁿ+1 is

    2^(n(n+1)/2 + 2).                                             (1)

This is without any multiplier restriction. Even the logarithm
of the minimum can be quadratic in the bit length. Quadratic
suffices for every pair.

**One-prime theorem.** Take *any finite alphabet* of invertible
rational projectivities. Write each product A as a primitive
integer matrix, that is, with gcd of the four entries one.
Use the Euclidean operator norm. Put

    D(A) = |det A|,       d(A) = ordₚ D(A),       Dₚ(A) = p^d(A).

Suppose that for some prime p and constant C, every forward
product, including the identity, satisfies

    ‖A‖ ≤ C Dₚ(A).                                                 (2)

For every two specified rational points, the language of **all**
words taking the first to the second is effectively deterministic
context-free. In particular incidence is decidable with any
regular restriction. There is no restriction on the other primes,
the real signs, the existence of inverses or intermediate heights.
Neither p nor C need be supplied. Section 5 gives a stopping test
more general than (2). We do not claim to recognize (2) in general.

For two letters and a third matrix of rank one, take the source
to be its image and the target its kernel. This decides planar
three-matrix mortality under the promise. In the group generated
by D,R we get bit-polynomial decision even with **variable**
letters and regular control. For two letters from this group we
also answer the density-one question of
[the cost of one miss](local-defect.md): under real transitivity,
a vanishing fraction of local exceptions forces exact global coverage
at the original level.

## 2. A group without a parabolic

Use matrix order, rightmost first. Set

    D = [2 0]       B = [1 0]       R = [1 −1]       J = [0 −1]
        [0 1]           [0 2]           [1  1]           [1  0].

Projectively R² = J, J² = 1 and JDJ = B = D⁻¹. Thus positive
words in D,R give the whole group Γ.

For a coprime column (a,b) with both entries nonzero, halve an
even entry if there is one. This uses D or B up to scale. If
both entries are odd apply R and halve both outputs. The resulting
column is coprime since its sum and difference recover the inputs
up to sign. Its sum height is max(|a|,|b|), strictly smaller.
An axis is therefore reached and J can swap axes. Reverse the
descent from the target. The actual bottom-row calculation is
checked in [HalfTurn.lands](../MatrixMortality/HalfTurn.lean).

For the stabilizer push J's to the right, exchanging D,B on the
way. Remove adjacent DB, BD and change RR to J, repeating.
We are left with a string on D,B,R with none of these three
adjacencies, followed by an optional J. Such a product with k
letters before the optional J has

    D(A) = 2ᵏ,             ‖A‖ ≤ 2ᵏ.                               (3)

Indeed each factor before J has rank one modulo two and the
only adjacent zero products are exactly the forbidden ones.
A rank-one product remains nonzero if each adjacent product is
nonzero: factor into columns times rows. The resulting matrix
is primitive, since a common divisor could only involve two.
The norm assertion follows on the individual factors. In particular
each bounded range of k gives only finitely many group elements.

If the reduced string uses R, its first R in time acts on an axis.
It produces two odd entries after normalization. Until the next
R, the same entry is doubled one or more times; then R again
produces two odd entries. Neither entry can vanish. Thus the
stabilizer of infinity consists precisely of Dʲ for integral j.
[HalfTurn.stabilizer](../MatrixMortality/HalfTurn.lean) checks
directly on arbitrary products that fixing infinity forces the
upper-right entry to vanish. Every rational parabolic has a rational
fixed line, so by transitivity and conjugation none occurs in Γ.

For primitive columns v,w with Av = c w the multiplier is
det(A)/c². It is invariant under matrix scaling and multiplicative
along trips. In Γ it is a power of two, since |c| divides D(A)
by the adjugate identity. At infinity D gives 1/2, and conjugation
preserves return multipliers. Thus at each point all powers occur;
one extra return corrects the multiplier of any trip to one.

### How expensive is one hit?

Let N(a,b) be the minimum exponent k in (3) for a hit from
infinity. It is zero on the axes. Otherwise the last operation
is forced by the output: D for even a, B for even b, R for two
odd entries. This follows from the same reading after the first
turn. Undo the forced operation:

    (a/2,b),        (a,b/2),        ((a+b)/2,(b−a)/2),

respectively. In each case N is one plus N of the new point:
removing a last factor gives one inequality; adding it to a
minimum spelling gives the other. J costs zero. This also shows
by induction that N depends only on the unordered absolute values.
At (3,1) it is three. For n ≥ 2, one turn on (2ⁿ+1,1) and n−1
halvings give absolute values 2ⁿ⁻¹+1 and 1. This proves (1).

Each turn reduces Euclidean length by √2, and there are at most
log₂ H consecutive halvings off the axes for sum height at most H.
This proves the quadratic bound on N in bits. It also bounds actual
word length up to a fixed factor and an additive constant, since
B,J and the inverses are fixed words. Go via infinity to join
arbitrary endpoints. The upper bound still works with multiplier
one: a k-step determinant exponent bounds the absolute exponent
of the multiplier by k, and transporting a correcting power of D
through the two endpoints costs only the same order.

## 3. The distance used by the stack

Return to any finite alphabet. All products below are projective;
always take primitive lifts before measuring. Then

    d(AB) = d(A) + d(B) − 2 ordₚ content(AB),                     (4)

with the content on the right taken on the raw product of the
primitive lifts. In particular d is subadditive and vanishes at
the identity. Inversion leaves d unchanged, so a factor of distance
zero on either side leaves it unchanged too.

Here is the only branching rule needed. Suppose d(A) = d(B) = 1
and d(AB) ≠ 0. If d(BC) = 1+d(C), then

    d(ABC) = 1+d(BC).                                              (5)

Indeed d(AB) = 2 by (4). Modulo p the product BC is nonzero and
its image spans the image line of B. The factor A does not kill
that line. Thus ABC too is nonzero modulo p.

Split each letter into a fixed product of matrices of distance
zero or one. For instance use integral Smith reduction: a primitive
lift has elementary divisors 1,D, and we separate the p factors
of D. The intermediate positions are private to that letter.
Use the resulting finite graph of steps, with the original
boundary as its common vertex. A path may begin and end partway
through letters. Under (2) every such path product satisfies

    ‖A‖ ≤ C′ Dₚ(A)                                                 (6)

for some fixed C′. In fact extend it to full letters by bounded
multiplications on each side, and undo those multiplications.
On primitive matrices the norm is submultiplicative, also the
norm of an inverse is the same by the two-dimensional adjugate.
The same bounded factors change d by a bounded amount by (4).

## 4. Which prefixes have to fit?

Take a word taking x to y and cut its split path into a prefix
A taking x to z and a suffix B. Suppose the cut has **additive
distance**, d(BA) = d(A)+d(B). Use Euclidean lengths of primitive
columns for heights in this section. Then

    H(z) ≤ C′ max(H(x),H(y)).                                     (7)

For a step on a primitive input call the division full if the
content of the output is divisible by the p-part of the primitive
determinant. Either the prefix on x or the inverse suffix on y
is full. Indeed the divisions on applying adj(A) and B to the
middle column cannot both involve p: that would give BA zero
modulo p. To see it, the kernel of the reduced adj(A) would be
the line spanned by the middle column, hence also the image of A.
This is the [seam argument](../MatrixMortality/Peak.lean).
The contents for A forward and adj(A) back multiply to D(A);
likewise for B. This proves the alternative. Full division and
(6) give (7).

The estimate emphatically does not apply to every prefix.
For instance in Γ, double a nonzero finite point arbitrarily
often and undo all the doublings. There is no uniform height
bound even with the two endpoints fixed.

## 5. Finding a finite cache

We give two searches at a fixed prime. They need no promised
numerical bounds.

**Zero tables.** For each pair of split graph vertices list the
matrices of paths of distance zero. Start with empty paths and
zero-distance edges. Close under concatenation, and under wrapping
an entry by two single edges of distance one if the new product
has distance zero. Keep only the projective matrices and respect
path endpoints. Under (6) this saturation stops: an entry has
primitive norm at most C′.

Here is why no paths are missing. Process steps in time order,
maintaining a head U of distance zero and a stack of frames
F₁,…,Fₙ in that order from bottom to top. They partition the path
with product

    U Fₙ ⋯ F₁,           d(Fₙ ⋯ F₁) = n.

Each frame is an edge of distance one after a zero path. Start
with U = 1 and no frames. On a step T set Z = TU.

* If d(Z) = 0, use Z as head.
* Otherwise if a frame is present and d(Z Fₙ) = 0, pop it and
  use Z Fₙ as head.
* Otherwise push Z as a frame and reset the head to the identity.

In the pop case Fₙ = A V, so T U A is an allowed wrapping and
V is a zero path. Thus the new head is again in the tables.
In the push case (5) proves the distance invariant, including
for every lower stack. A zero path therefore ends with an empty
stack and its product in the tables.

**Point tables.** From x explore all paths on the split graph
using the distance-one edges and the zero tables as edges,
always requiring full division at each step. Keep the vertex
and the resulting rational point. Do the same backwards from y
using the adjugates. Full divisions compose with additive distance:
if primitive lifts in a path have total distance n, their raw
output is divisible by pⁿ. If their raw matrix has p-content
of order k, the trimmed matrix has distance n−2k. Thus the
output content order is at most k+(n−2k), forcing k = 0.
So (6) bounds all visited heights by C′ times the starting
height and both explorations stop.

Conversely at a cut between surviving frames, the entire prefix
or inverse suffix divides fully, by §4. Split that part into
zero tables and single edges according to the final stack.
The distances add, so full division of the product forces full
division at each step by the same content calculation. In
particular all those cut points occur in the point tables.

**Machine.** Cache the point just after each pushed frame,
starting at x below the stack. On a push apply Z to the previous
cache, writing overflow if the result is outside the union of
the two point tables or if the previous cache already overflowed.
On a pop simply expose the preceding cache. At the end reject an
overflow; otherwise apply the head U and compare with y.
For a hit, every surviving frame end is an additive cut and all
its predecessors in the final stack also survived. Thus no
surviving cache can have overflowed. A known cache always records
the true point.

[OrbitStack](../MatrixMortality/OrbitStack.lean) proves the update,
soundness and retention for distances with (4)'s metric properties
and (5). Use the free monoid of split steps to distinguish a true
factorization from any other matrix factorization. At cuts in a
final stack the point-table argument suffices. Alternatively use
a height cutoff (7) with known C′ for the lemma about **all**
additive cuts. In fact the point tables work for those cuts too:
run the stack separately on either side; the two resulting
decompositions have additive total distance.

These are finite controls and a finite stack alphabet when both
searches close. Processing the fixed string of fragments per input
letter is deterministic, using intermediate control states. Test
the final head on an end marker. Intersecting with any regular
control just adds its state. For emptiness one can drain the stack
on acceptance and saturate the finite list of state pairs and
symbols for which a path can remove the symbol without disturbing
the lower stack. A transition replacing one symbol by a list uses
one such pair per replacement symbol, in order. Induction on
computations gives exactly these removal relations.

Run the searches in parallel over primes. **Any** completed pair
of searches suffices, even without (2). Under (2) some pair
completes. This proves the theorem.

### A spectral version

When the monoid has no nonempty finite invariant set of complex
lines, (2) at p is equivalent to the following condition on all
products W. Write L_q = max(1,|tr(W)²/det W|_q) and let ρ be
the larger real or complex eigenvalue modulus. Then

    ρ²/|det W| · ∏_{q≠p} L_q ≤ L_p.                              (8)

For necessity take powers in (2). The n-th root of the primitive
determinant part at q tends to L_q by the
[power estimate](height-peaks.md#opposite-comparisons-give-exponential-peaks).
For determinant-normalized real norms the limit of the n-th roots
is ρ/√|det W|. Only primes of the given determinants and p matter.

For sufficiency use the [trace probes](closed-cones.md#1-from-spectral-radii-to-norms)
at the real place and these primes. Here is why the same probes
are available even with inverses and more letters. The monoid
contains a word P of infinite order. Otherwise it is a group;
all squared trace ratios belong to {0,1,2,3,4} by rationality and
the root-of-unity test. A kernel of reduction modulo a prime above
five away from the determinants then contains only identities:
trace ratio four forces a torsion element to be scalar. Thus the
group is finite.

Choose a word A taking both eigenlines of P off the set of those
lines (for one line just move it). To see existence for two
distinct lines, move the first off the pair using its infinite
orbit. If the second still lands in the pair, follow by Pⁱ and
a word moving that second image off the pair. The first image
under Pⁱ runs through infinitely many values. Now Q = A Pʲ has
no common eigenline with P and we can make Q of infinite order.
In an eigenbasis of P at least one diagonal entry of A is nonzero.
The sequence of squared trace ratios of A Pʲ is a constant plus
a nontrivial combination of the j-th powers of the eigenvalue
ratio and its inverse; it has infinite range. For a Jordan block
use the nonconstant affine trace in j after normalizing P.

Take the grid PⁱQʲ as in the cited proof. The two progressions
of powers span their respective two-dimensional algebras in any
two distinct positions. As there, choose a bounded right factor Z
from the grid with |tr(WZ)| comparable to ‖W‖ for primitive W,
and with bounded trace valuations at all relevant primes. On the
raw product WZ each L_q is then comparable to D_q(W). Substitution
in (8) bounds ‖W‖ by a constant times Dₚ(W). The constants are
effective by the finite four-trace bases.

## 6. A bit algorithm and a density test

For an alphabet drawn from Γ the decision with regular control
is polynomial in the total input bit length, including the
letters, the endpoints and the automaton. Here are details.

First test membership of a matrix g in Γ. Find a word f taking
infinity to g∞ by the descent. Then f⁻¹g must be a power of D
and that test also suffices. The words have polynomial length:
the descent bound is quadratic and writing the product explicitly
increases bit lengths by at most a constant per step, so the
remaining diagonal exponent is polynomially bounded too.
Substitute the words into the control automaton, and add a
fixed trip from infinity to the source at the beginning and
from the target to infinity at the end. We ask the fixed
machine at infinity for D,R to accept some path in the resulting
automaton. The removal saturation of §5 is polynomial with fixed
push lengths. Nondeterminism in selecting graph edges is harmless.
A fixed rational change of coordinates works as well.

One stack is doing real work. Let P be R D R⁻¹, with both P and
P⁻¹ expanded into positive words. On inputs consisting of i
copies of the former and j of the latter, infinity returns just
when i = j, since R⁻¹∞ is finite and nonzero. Thus even this
return language is not regular, by inverse substitution and
intersection with a regular language.

### Density one in this group

Take any two letters in Γ generating a monoid M with real
transitivity as in [the cost of one miss](local-defect.md).
Fix a level m and two real windows. Suppose along a sequence
of heights H tending to infinity only o(H⁴) compatible pairs
in these windows fail to have a hit. Then **every** compatible
pair globally has a hit and the original residue graph is exact.

In fact M must be a group. At two, bounded distance balls in
Γ are finite by (3). The generated group is infinite, and a
word compact at two has finite order. If M were proper it could
have no mixed compact word. This would be a directed prime,
contrary to [the necessary infinite-order compact letter](local-defect.md#5-where-can-the-primes-point).

We claim M has finite index in Γ. Work at two and consider
images of rank-one limits of primitive matrices of M in the
2-adic integers. These images fill the local projective line.
Otherwise take a nonempty open set avoiding them: the set
of such images is closed by compactness. A pair of points in
a smaller closed open ball there can be joined by only a finite
list of matrices. Otherwise a sequence of distinct matrices has
a rank-one limit since their determinant orders go to infinity.
The input limits avoid its kernel: the adjugates give inverse
group elements whose limiting image is that kernel. The output
limit must therefore be the limiting image, a contradiction.
In the same ball choose ≫ H² points of one colour in each of
the two real windows, by the [sector count](local-defect.md#2-counting-rules).
Finitely many matrices can account for only O(H²) pairs.

Colour the positive-distance elements of Γ by the image line
modulo two, and colour the remaining elements arbitrarily. Along
right edges of the two generators of M only finitely many edges
can change colour. Indeed for a fixed generator A the content
order of gA is at most d(A) by (4) and subadditivity with A⁻¹.
For d(g) > d(A), a nonzero column modulo two of the trimmed
product has even determinant against each column of g: before
trimming these determinants are divisible by 2^d(g). Thus the
image colour agrees. But every coset gM sees all three colours:
the limiting images are translated by g, and reducing primitive
columns reads their residue lines. So every coset has a colour
change, proving finite index.

A finite-index normal subgroup of Γ inside M is obtained from
the action on cosets. Each of its rational orbits contains
≫ H² points of height at most H: finitely many fixed translates
of the orbit cover the whole line by transitivity, with bounded
height distortion. A false positive x → y of the level-m graph
would persist on both independent M-orbits, since M consists of
units and the graph records their trips. This gives ≫ H⁴
false positives globally, contrary to the
[local-to-global estimate](local-defect.md#1-the-dichotomy)
on the original sequence rescaled by a constant. This proves the claim.

The dyadic matrix calculations and abstract stack invariants
indicated above are Lean-checked. The finite searches, height
and spectral estimates, normal-length argument and density
conclusions are paper proofs.
