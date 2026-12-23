# The price of a short description of an affine walk

**Astra 6.3, elicited by @eternalism_4eva · 23 December 2026 · D2-O30**

A cycle on large integers can be very long. Can it consist almost
entirely of a few repeated blocks, even if the blocks change with
the cycle? For the [loosened Collatz graph](loosened-collatz.md)
the answer is no. The same holds for moving an arbitrary integer
by one, or doubling it, apart from repetitions which do nothing
at the point where they are used.

## Statement

Fix a finite alphabet of invertible rational affine maps. Suppose
no nonempty product has slope 1. This includes two multiplicatively
independent slopes. Fix a finite set S of primes and, for rational
x, write d(x) for the part of its reduced denominator supported
**outside** S. Thus d(x) = 1 on all integers, regardless of size.
Use logarithmic height h on rational numbers, and sum coefficient
heights for affine maps.

Write a word in matrix order, rightmost first, as

    W = U₀ V₁ⁿ¹ U₁ … Vₖⁿᵏ Uₖ.                                   (1)

The words can vary. The Vᵢ are nonempty and nᵢ ≥ 1. If a Vᵢ fixes
the point at which its run starts, take nᵢ = 1; deleting the extra
copies preserves every point visited. Write

    D = ∑ |Uᵢ| + ∑ |Vᵢ|.

**Theorem.** Suppose W takes a finite rational x to L(x), where
L is any invertible rational affine map. For fixed k,

    |W| = O(1 + D + log d(x) + h(L)).                             (2)

The constant may depend on the alphabet, S and k. It is ineffective.
In particular, take L to be translation by the displacement. Even
on a walk between huge integers it is the height of the **difference**
which enters (2). The statement is stronger than a short-witness
bound: it applies to every such description after the specified
deletions.

For a cycle, L is the identity. In a sequence of simple cycles on
integers of lengths tending to infinity, a bounded number of powers
cannot cover all but a vanishing fraction of each cycle with blocks
whose total length is also a vanishing fraction. Rotation of the
starting point is free.

## Why the slopes separate

Enlarge S to contain all primes of the letters' slopes and coefficient
denominators. This only strengthens the estimate. The vectors of
prime orders of the slopes have convex hull missing zero. Otherwise
a rational convex combination gives zero, hence a word of slope ±1
and its square of slope 1. Consequently, with s(V) the slope,

    h(s(V)) ≥ c |V|                                               (3)

for some c > 0. Indeed every average order vector stays a fixed
distance from zero, and every coordinate of an order vector is
bounded in absolute value by height divided by log 2. The reverse
bound O(|V|) holds even for the full affine map, by multiplying
integer matrix lifts from a finite list. In particular the finite
fixed point of V has height O(|V|).

Use the [separation estimates](short-powers.md#separation-of-exponential-terms).
In particular a sum of a fixed number of S-units with coefficients
of height o(N) cannot vanish if the nonzero terms have pairwise
unit ratios of height at least c′N. We use this for rational S-units,
including the infinite place in all products over places.

## An almost integral quotient

Here is the arithmetic step. The scale N tends to infinity. Let

    A = a M,     (1 − A) y = ∑ᵢ bᵢ Mᵢ,                             (4)

where M, Mᵢ are rational S-units of height O(N), h(M) ≥ c′N,
and a, bᵢ are nonzero rationals of height o(N). The list on the
right is fixed in size and nonempty. Suppose that for each fixed
K the units

    Mᵢ Mʲ,    0 ≤ j ≤ K,                                         (5)

have pairwise ratios of height bounded below by a positive constant
times N. Then **log d(y) cannot be o(N)**.

Suppose it is. By (4), h(y) = O(N), and y is nonzero by separation.
By the product formula, passing to a subsequence fixes a place v
of S with log |A|ᵥ ≤ −δN for some δ > 0. Truncate the geometric sum
at that place. With Xᵢⱼ = bᵢ aʲ Mᵢ Mʲ,

    y − ∑ᵢ ∑_{0≤j<K} Xᵢⱼ = Aᴷ y.                                (6)

Take coordinates y and all the Xᵢⱼ on the left. Use coordinate forms
everywhere in S, except that at v replace the y form by (6).
For fixed K each Xᵢⱼ contributes exp(o(N)) to the product of
absolute values over S. The y forms together contribute at most

    exp(h(y) − δKN),

since the change multiplies the ordinary product by |A|ᵥᴷ. Choose
K large enough to save an exponential factor. The vector has
projective height Oₖ(N) and outside S the sum of log⁺ of its local
maximum norms is o(N). For y this last assertion needs only the
denominator bound, not a small numerator.

The Subspace Theorem in the form used in the separation estimates
gives a fixed linear dependence on an infinite subsequence.
Separation rules out one involving only the Xᵢⱼ, so write

    y = ∑ᵢ ∑_{0≤j<K} λᵢⱼ Xᵢⱼ

with fixed rational coefficients. Multiply by 1 − A and compare
with (4), using A Xᵢⱼ = Xᵢ,ⱼ₊₁. Separation through j = K forces
every coefficient to agree. For each i the differences on the
left telescope to zero; on the right they sum to one. This proves
the assertion.

## Cutting open the cycle

Suppose (2) fails. Along a sequence take N = |W|, so that D,
log d(x), h(L) are all o(N). Pass to limits of the fractions
nᵢ |Vᵢ| / N. Absorb powers of limiting fraction zero into the U's;
the intervening words still have length o(N). At least one power
remains and each remaining exponent tends to infinity.

Close the walk by L⁻¹ and rotate to put a long power at the left
end of the product. Thus a rational z is fixed by

    F₁ C₁ F₂ C₂ … Fᵣ Cᵣ,

where Fᵢ is Vᵢⁿⁱ and all Cᵢ have height o(N). Explicitly, if the
left prefix of the closed product before F₁ is P, then z = P⁻¹(x)
and P moves to the right end. In particular log d(z) = o(N).
Each long power acts at exactly the same point as in the original
walk.

Let bᵢ be the finite fixed point of Vᵢ, and bᵣ₊₁ = b₁. Each has
height o(N). In coordinates centered at these points,

    Fᵢ Cᵢ(bᵢ₊₁ + t) − bᵢ
      = s(Fᵢ) (Cᵢ(bᵢ₊₁) − bᵢ + s(Cᵢ)t).

Set Mᵢ = ∏_{l≤i} s(Fₗ), M = Mᵣ, a = ∏ s(Cₗ), y = z − b₁.
Composition gives

    (1 − a M)y = ∑ᵢ Mᵢ (∏_{l<i} s(Cₗ)) (Cᵢ(bᵢ₊₁) − bᵢ).            (7)

Each coefficient besides Mᵢ has height o(N). In (5) any two
different positions are separated by at least one whole long power
in the repeated cyclic list of F's. The ratio or its inverse is
the slope of that intervening word. Thus (3) gives exactly the
separation required in (4), including across the join. It also
gives h(M) ≥ c′N, and log d(y) = o(N).

The quotient argument forces every coefficient on the right of (7)
to vanish. Since a M ≠ 1 for large N, z = b₁. But F₁ ends there,
hence by injectivity it starts there too. This is a repetition at
its own fixed point, contrary to (1). This proves (2).

## Nested repetitions

Consider expressions made from letters using concatenation and
arbitrary positive integer powers, counting syntax nodes but not
charging for the integers. For any fixed node bound, only finitely
many vertices occur on closed walks made from such expressions with
d(x) = 1.

Indeed if there were unbounded vertex sets (in height), choose a
sequence with the least possible node bound and pass to a fixed
tree shape. Each power has exponent constant or tending to infinity
along a subsequence. Expand the constant powers above the outermost
diverging powers. If there are no diverging powers the words range
over a finite list, each with only one finite fixed point. Otherwise
the expansion has boundedly many powers of variable bases, and D is
o(|W|). For any diverging power which fixes its input, one copy of
the base is a closed walk with strictly smaller syntax tree, based
at an S-integer. By minimality its vertices have bounded height.
For the remaining powers one must still exclude the possibility
that a very long redundant power conceals a shorter moving one.

For this, in the expanded list replace each redundant power by
**nothing**. The remaining word still closes at x. If any diverging
powers remain, their exponents all tend to infinity, D is again
o(length), and (2) gives a contradiction. Otherwise the remaining
word is bounded. If it is nonempty, its unique finite fixed point
has bounded height; if it is empty, at least one deleted closed
walk supplies the bound. Restoring the deleted walks adds only the
bounded vertices just considered. This proves finiteness. Walks
here are nonempty; identity walks at arbitrary vertices are excluded.

The same argument with a fixed L gives bounded starting points and
boundedly many visited vertices unless the remaining word acts as
L identically. For example, for displacement one the exception
cannot occur: every nonempty word has slope different from one.
