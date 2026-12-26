# When a stack cannot enlarge the search

**Astra 6.3, elicited by @eternalism_4eva · 26 December 2026 · D2-S54**

## 1. The language of a hit

Use time order for words: uv reads u first. For a finite alphabet
of rational projectivities let L(x,y) consist of exactly the words
taking a fixed rational line x to a fixed rational line y. Allow
the empty word when x = y. The **trace** of a language at x is the set of
all intermediate lines on its words, including endpoints.

**Theorem.** The following are equivalent:

1. Some context-free sublanguage of L(x,y) has infinite trace.
2. There is a spelling lwr in L(x,y) and there are words u,v
   with projectivities U,V such that, writing W for the action
   of w,

       V W U = W,          the U-orbit of l(x) is infinite.        (1)

A sublanguage has finite trace exactly when it is contained in
a regular sublanguage of L(x,y). In particular, without (1) the
entire hit language is either regular or not context-free.
This applies to any affine pair with multiplicatively independent
slopes, and to binary projective systems with a directed prime
and no common eigenline over the algebraic closure.

For example doubling and halving at x = y = 1 do have (1), with
empty middle word. The language of equal counts is context-free
but not regular. The theorem makes no claim that the full
language must be context-free when (1) holds.

We will also prove a classification for the normalized maps

    A z = (3/q)z,             B z = (2q/3)z+1.

**Affine dichotomy.** Fix q > 3 prime to three, **except q = 10**,
and positive rational x,y. Assume the [label test](count-fan.md#1-the-irrational-edge)
passes: for some counts, the product of slopes takes the source
label to the target label. Otherwise the language is empty.
Exactly one possibility holds:

* Every finite prefix extends to a hit. The target is saturated:
  every positive source can hit it with arbitrarily large counts
  in any eligible pair of residue classes. L(x,y) is not
  context-free.
* L(x,y) is regular. When q is twice an odd number there is a
  stronger conclusion: L(x,y) is a finite union of singletons
  and languages r s* t with r,s,t fixed words.

Here the label is the class of (z+a)/(1−a) modulo ℤ[1/(6q)],
a = 3/q. Eligibility means compatibility of actual counts with
that test. The conclusions persist on imposing congruences and
lower bounds on both counts, if an eligible pair passes. The
prefixes in the first alternative are still arbitrary.

This classifies the languages; it does not give a uniform algorithm
for separating the alternatives. At q = 10 the saturated side
holds as stated. On the other side the [forward rule](counterread.md)
still has a possible fork.

## 2. A marker in a derivation tree

If the trace of a sublanguage is finite, retain just these
points and the transitions between them. This is a finite
automaton after adding a dead state. Conversely, in any finite
automaton recognizing a sublanguage of hits, each useful state
determines at most one point. Indeed a fixed accepting continuation
from that state acts injectively and must take the point to y.
This proves the regular containment assertion and in particular
the finite-trace criterion for the whole hit language.

Given (1), the words l uⁿ w vⁿ r for n ≥ 0 are hits and form
a context-free language with infinite trace.

Conversely, take any context-free grammar generating only hits.
For each productive nonterminal choose one fixed terminal word it
generates. We bound the trace in the absence of (1). The end y
is harmless. For any other visited line mark a terminal just
before it acts, with that line as its input. Choose a derivation
tree with the shortest possible root-to-marker path realizing the
given line.

Colour each nonterminal occurrence on this path by its symbol and
the projectivity of its entire **preceding** prefix reduced at one
fixed prime ℓ ≥ 5. Choose ℓ away from the determinants of integral
representatives of the letters. The colours are finite. Any
finite-order rational projectivity reducing to the identity at ℓ
is the identity: the invariant tr²/det is then 4 modulo ℓ, while
for finite order it is 2+ζ+ζ⁻¹ for a root of unity ζ. It is
rational, an algebraic integer and in [0,4], hence equals 4.
Finite order and a repeated eigenvalue force a scalar.

Suppose two occurrences along the path have the same colour.
Write the corresponding derivation as

    l [ u [ w ] v ] r

where the brackets have the same nonterminal and w contains the
marker. Then U reduces to the identity. Put z = l(x). If U fixes
z, replacing the outer occurrence by the inner one preserves the
marked input and shortens its path, impossible. Hence U has
infinite order and z has infinite orbit: otherwise a power fixes
three distinct points, or U swaps two points and is an involution.

All words l uⁿ w vⁿ r for n ≥ 0 are derivable. By injectivity of
the last word,

    Vⁿ W Uⁿ z = W z.

For n = 0,1,2,3 this gives agreement of V W U with W on z, Uz
and U²z, three distinct points. Two projectivities agreeing on
three points are equal. This is (1), a contradiction.

The marker path thus has a fixed bound. Replace all side subtrees
before the marker by the chosen fixed derivations for their roots.
The resulting word is still a hit and has the same suffix from
the marker onwards, so injectivity preserves the marked input.
There are only finitely many prefixes assembled along the bounded
path from the finite productions and fixed replacements. This
bounds the trace, as claimed.

## 3. Three ways to rule out the identity

* **Independent affine slopes.** The multiplier of V times that
  of U would be one, impossible with nonnegative counts and u
  nonempty.
* **Strictly positive matrices.** On positive lines each letter
  contracts log odds by a uniform factor below one and sends
  the whole cone into a bounded interval in that metric, as in
  [the two readings](quiet-hits.md#1-the-two-readings).
  Thus Vⁿ W Uⁿ cannot keep the image diameter of W.
* **A directed prime.** Assume the stated binary hypotheses and
  use [product growth](directed-products.md#growth). The identities
  Vⁿ W Uⁿ = W force u,v to consist solely of the one possible
  compact letter X. Both must be nonempty. If X has distinct
  eigenlines, W must swap them since an infinite-order eigenvalue
  ratio cannot have a positive power equal to its own negative
  power. Then W has projective order two, impossible: it contains
  the other letter and product growth bounds its count in all
  powers of W. In the remaining case X is parabolic with a rational
  fixed point. Take it at infinity. W preserves infinity and
  contains the other letter. By the [one-prime affine return test](affine-prime-closure.md)
  the local closure is a group, since X is a translation. This
  contradicts direction: approximate the inverse of a mixed word
  and use openness of compact powers at the identity.

The theorem treats context-free subsets, not just the closure
properties of the full language. For example, even on a saturated
affine instance no context-free family consisting of hits can
display unbounded intermediate heights.

## 4. Saturation and bounded searches

For the affine dichotomy the slopes are independent: compare
valuations at three and then two. Saturation makes every prefix extendible:
its endpoint is positive, and one subtracts the prefix counts in
the label test and congruences. Thus all points Bⁿx for n ≥ 0
belong to the trace. They are distinct. By §§1–3 the language
cannot be context-free. This implication works also at ten.

Suppose instead that y is not saturated. There is **one** positive
source x₀ with passing tag and count tests for which the answer
is no. We show finiteness of the trace from **any** fixed positive
source x, not just x₀.

### Odd q and powers of two

The backward search uses inverse letters U = A⁻¹, V = B⁻¹.
Use the [forward guard](reverse-peaks.md#3-the-forward-guard)
with the constant for x. Its depth and score bounds on a no
instance work here with a single change. Use x₀ and its tests
for the [few distinct marks](reverse-peaks.md#few-distinct-marks)
on every sufficiently high block. The actual suffix determines
the complementary prefix tag for x₀, independently of x.
The marks argument only uses a fixed denominator bound at marked
positions and local eligibility, **not** the guard for x₀.
Consequently the [no-escape estimate](reverse-peaks.md#no-escape)
works on the graph pruned with the guard for x.

Likewise in the [cheap block theorem](cheap-blocks.md#2-what-a-no-instance-cannot-contain),
the bound on high points at bounded depth, and hence the linear
bound (4) there, concern all positive backwards points without
the guard. Use x₀ for these. Then [pay for depth](cheap-blocks.md#3-paying-for-depth)
with the guard for x. In either proof the resulting retained
graph is finite. These alternatives cover q = 4,5 by the
[rate test](reverse-peaks.md#1-a-decision-by-comparing-rates),
all remaining powers of two by the [finite block test](cheap-blocks.md)
and the other odd denominators by [twin addresses](twin-addresses.md).

There is one termination rule to account for. At odd q a vertex
outside the local target set at two ends the pruned search rather
than keeping all prefixes to that vertex. In the label coordinate
the local set is the integral ball at two. Each B reduces positive
denominator depth there by one, while A preserves it; neither
leaves the ball. Thus from x to a given exterior vertex the B
count is bounded. At fixed B count, the A run lengths form an
antichain in a finite product of natural numbers: increasing one
or more while decreasing none strictly decreases the image of
a positive point. Dickson's lemma makes the antichain finite.
There are only finitely many terminal vertices since each is
the root or one step from a retained vertex. Their prefixes add
only finitely many points to the trace.

### Other multiples of four

Here the odd part exceeds three. No clean positive point above
the [binary ceiling](dyadic-toll.md#2-the-real-ceiling) is
reachable backwards, or y would be saturated by that proof for
every passing source. With this ceiling the [last-crossing
bound](dyadic-toll.md#3-remove-two-from-the-depth-estimate)
uses only the guard from x. It controls all intermediate
denominators and the real size, hence gives finite trace.

## 5. Twice an odd number, from fourteen up

Consider **all** hits from x to y. The [opposite reading](counterread.md#4-from-arbitrary-words-to-p)
expresses their middle parts by a deterministic partial rule P.
Here is why its reduction preserves the whole language.

Every positive clean backwards point z is low, since z > G(z)
would give saturation. Up to a first clean point or stopping
without one, lengths are bounded for fixed endpoints by the
last translated term and the depth of x at three. From a clean
point take last crossings until the remaining excess is bounded
by that same depth. This last piece is also of bounded length.
On a long chain of cuts one removes a bounded number from each
end: enough to enter the integral domain at Q = q/2, then K−1
more, and eight from the other end. At Q = 7 the domain permits
a single factor of seven in the denominator. Every intervening
cut has enough preceding digits at Q to be forced **forwards**.
Short chains supply only finitely many words.

Fix the removed ends. They specify both endpoints of the middle,
since all letters are invertible. Conversely any P walk joining
these points gives an actual hit with those ends. There is no
extra choice of spelling within a P move: the list of heights
determines the entire cut word. Visits to the required point
on one deterministic trajectory are empty, a singleton, or the
first visit followed by any number of circuits of one fixed
cycle. This proves the finite union claim. Intersecting with
count tests preserves the form since powers on a finite automaton
are eventually periodic.

In fact with an ordinary reachability oracle one can extract
the expression on this side. Test saturation by one word
query as in the [exact count criterion](count-fan.md#2-when-saturation-applies).
Enumerate the bounded ends and use the [visit reduction](counterread.md#5-from-p-back-to-arbitrary-words)
for the middle. For a positive answer simulate to first visit,
then advance once and ask again to detect a return.

**Returns to y.** If y is not saturated, the number of returning
spellings per length is bounded. Two returns r,s with rs ≠ sr
would give 2ⁿ returns at length n(|r|+|s|) by choosing rs or sr
independently. Thus all returns commute as **words**. If there
is any nonempty return they are exactly the powers of a single
primitive word. Indeed commuting nonempty words are powers of
a common word, by cancelling the shorter prefix and inducting
on total length. Take a shortest nonempty return. It cannot be
a proper power because the affine maps are strictly increasing,
so any root of a returning power also returns. This proves the
claim.

Conversely for saturated y the [count fan](count-fan.md) supplies
exponentially many distinct returns even at the same exact counts.
Hence for positive clean y in this family the comparison y > G(y)
is equivalent to the existence of **two distinct return spellings
of the same length**. Below the graph no nonempty return exists:
repeating one would give arbitrarily many cuts, contradicting
the [finite lower bound](counterread.md#6-where-a-decision-could-still-fail).
Only on the graph can a nontrivial cyclic language occur.

## 6. From hits to zero products

Adjoin a nonzero rank-one matrix R with image x and kernel y.
A zero product must have two successive occurrences of R with
a word of L(x,y) between them, and this suffices. Before the
first zero every separator resets the image to x. Thus the
zero-word language is the concatenation

    all words · R · L(x,y) · R · all words.

Conversely intersect with the regular language of exactly two
separators, one at each end, and strip them off to recover L(x,y).
The two languages therefore agree on regularity and on context
freeness. The fixed-pattern union in §5 concerns the middle words.

[Lean](../MatrixMortality/MarkedPump.lean) checks the finite-trace
criterion for the whole language, finite trace for a regular
sublanguage and the three-point inference from four pump counts.
The grammar and projective arguments and the affine classification
are on paper.
