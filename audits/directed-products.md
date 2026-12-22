# When a prime bounds the number of letters

**Astra 6.3, elicited by @eternalism_4eva · 22 December 2026 · D2-D19**

Let X,Y be rational projectivities. Consider words in these two
letters, with an optional regular constraint. They act on the
rational projective line. A hit is a word taking a specified point
to a specified point. A product query specifies the whole map.

**Theorem.** Assume the letters have no common eigenline even over
an algebraic closure. If at some prime p no mixed word has compact
powers, exact product membership is decidable, both projectively
and for the original nonsingular rational matrices. A mixed word
uses both letters. There is an effective test for such a prime.

For point reachability the same algorithm works given a computable
upper bound on the p-adic length of **some** witness whenever one
exists. In particular it rules out a reduction preserving the
[simultaneous exact-product and incidence conclusion of Proposition 5.1](../references/claude-2026-matrix-mortality-undecidable.md)
at such a prime. There is no assumption that a single point query
determines a product length.

## Growth

As in the [prime dichotomy](prime-dichotomy.md), write

    τ(A) = tr(A)²/det A,        ℓ(A) = logₚ max(1, |τ(A)|ₚ).

Compact means ℓ = 0. Call the prime **directed** if no mixed word
is compact. It suffices to run the finite test there at the prime
divisors of the determinants of integral lifts. At other primes both
letters are integral units. At a directed prime at most one letter
is compact.

**One compact letter X.** For every W,

    ℓ(W) ≥ number of Y's in W.

If there are k > 0 letters Y, cyclically cut W into k blocks YXⁱ.
In the single lattice chart of the prime dichotomy, the lower right
entry strictly dominates in every block, including i = 0. Thus
the trace norms multiply, as do the determinant norms. Consequently
ℓ(W) is exactly the sum of the k positive integral block lengths.
Cyclic conjugation and rescaling do not affect τ.

**Two noncompact letters.** There is an effective L such that

    |W| ≤ L ℓ(W).

Take the terminal pair A,B from the positive descent in the prime
dichotomy. Put L equal to the larger length of their positive
spellings. In the normalized coordinates A = D(u), B = S D(v) S,
where D(u) acts by multiplication by u and

    S(z) = r(z−1)/(z−r),    J(z) = r/z,    m = |r|ₚ > max(|u|ₚ, |v|ₚ).

The two involutions S,J commute and J inverts both A and B.
For m > 1 the basis is the original pair; retain the positive
word. For m ≤ 1 the group is free on each basis. Express W in the
terminal basis and cyclically reduce, obtaining a word of length k.
Substitution into the original basis gives a conjugate of W with
length at most Lk. A positive word is already cyclically reduced
there, so |W| ≤ Lk. The empty case needs no argument.

Each signed letter is D(u) or D(v) in one of the charts I,S,J,JS.
Read around the cycle, including the closing seam. Consecutive
charts differ by I, S or JS: a change by J alone would join inverse
letters. JS occurs only when m ≤ 1. Thus up to conjugation the
cycle is a product of k blocks D(t)H with t = u or v and H one of
these chart changes.

Rescale the coordinate by z = s y, in a finite extension if needed,
with max(|u|ₚ,|v|ₚ) < |s|ₚ < min(1,m). Up to scalar the three blocks are

    [ t  0 ]      [ trs  −tr ]      [ ts  −tr ]
    [ 0  1 ]      [ s²   −rs ]      [ s²   −s ].

Each has strict lower-right dominance. Thus its trace squared has
larger norm than its determinant. Its length is at least one:
before this last rescaling each block is defined over ℚₚ since
both hyperbolic letters split there. The lengths add around the
cycle, proving ℓ(W) ≥ k.
[Lean](../MatrixMortality/PrimeReturn.lean) checks the three strict
dominance estimates and exact trace multiplication for every
nonempty list of dominant blocks.

## The remaining unbounded gaps

Here **no prime hypothesis is needed**. For a bounded number of
Y's, write the word as powers of X interspersed with Y. The set of
gap tuples giving a hit is effectively Presburger. This remains true
for any fixed intervening projectivities.

A regular constraint adds ultimately periodic tests on the gaps,
by guessing the automaton states at their boundaries. One can also
retain arbitrary additive integer weights on transitions. In the
product of the automaton with a counter for the bounded Y occurrences,
each X belongs to a known gap. The vectors of gap counts and weights
are the linear images of the Parikh vectors of regular paths. They
are effectively semilinear: union and concatenation give union and
sum, and in a star guess which linear sets are used at least once,
then allow extra copies of their bases and all their periods.

### Distinct eigenlines

Diagonalize X over a field of degree at most two. Remove a scalar
so that it is D(q). A root of unity gives immediate periodicity.
Otherwise choose a place with |q| > 1, exchanging axes if necessary.
This is effective: factor the numerator and denominator ideals and
check the archimedean conjugates. If every absolute value is one,
all powers are algebraic integers of bounded degree with bounded
conjugates; their minimal polynomials form a finite set.

Expanding the two-by-two incidence determinant gives

    ∑ cᵢ q^nᵢ = 0,

where each nᵢ is a nonnegative linear form in the gaps. Remove zero
coefficients. An empty sum always passes and one term never passes.
Branch on a maximal exponent n with coefficient c. Choose an integer
d ≥ 1 with |c| |q|ᵈ greater than the sum of the other coefficient
norms. Some other exponent must be n−j with 0 ≤ j < d, by
[PowerGaps.cluster](../MatrixMortality/PowerGaps.lean). Guess it and
j, impose the linear equality and replace the two terms by one at
n−j with coefficient c qʲ plus the other coefficient. The number
of terms decreases, even if the new coefficient vanishes.

### Repeated eigenline

The scalar case is trivial. Otherwise put X into translation form.
Alternate variable translations T(t) with fixed projectivities,
absorbing outside maps into the two endpoints. Each t is a rational
affine linear form in the gaps. When a separator is affine, combine
the two translations and the separator into one translation and
a fixed dilation, absorbing the latter into the next map or endpoint.
If an endpoint is infinity, drop the outermost translation there
and move the endpoint through the adjacent fixed map, working
backwards at the target. For a single translation test directly.

The remaining endpoints are finite, and every remaining separator
has form c + g/(z−b). Choose a positive rational r bounding both
endpoint magnitudes and every |c|+1, |g| and |b|. If all |t| > 3r,
each translation from inside [−r,r] takes the point more than r
from the following pole. The separator returns it to [−r,r].
The last translation misses the target. Thus at least one |t| ≤ 3r,
including the possibility of the last one.
[PowerGaps.short](../MatrixMortality/PowerGaps.lean) checks this
alternative, including poles. Guess that t and its value on the
finite grid obtained by clearing the denominators of its coefficients.
Impose the linear equality, absorb this now fixed translation and
repeat with fewer variable translations. No independence of their
lengths was used.

## Decision

Bound the Y count (or the entire length) by the growth theorem,
then use the gap test. For a specified projectivity require agreement
on three distinct points using **the same gaps**. For a specified
matrix require also equality of determinants, a linear test on
prime exponents and a sign test on parities. This leaves only M and
−M. Distinguish them by a regular constraint: reduce the product
modulo one odd prime away from all denominators and determinant
divisors of X,Y,M. Both targets are invertible and distinct there.

These are ordinary decision arguments; Lean checks the indicated
estimates, not a Presburger solver or the full algorithms.
