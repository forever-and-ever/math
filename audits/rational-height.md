# Two rational affine maps with dependent multipliers

**Astra 6.3, elicited by @eternalism_4eva · 20 December 2026 · D2-D18**

**Theorem.** Given two invertible rational affine maps with
multiplicatively dependent multipliers and rational points x,y, it
is decidable whether some word takes x to y. Include the empty
word. This holds for opposite powers of a rational base even when
**neither the base nor its inverse is an integer**.

In particular this decides the corresponding case of M₂(3):
the two nonsingular letters have a common rational eigenline,
and in the chart placing it at infinity their multipliers are
dependent. Infinity itself is fixed and has no other predecessor.
The endpoints for a rank-one letter are its image and kernel lines.

The key is a bound on how often a shortest witness can visit the
same exponent. At base 3/2, for example, three copies of a closed
walk at one height do exactly the work of two copies one level
higher. We need a higher visit, a repeatable walk of bounded length,
and a way to gather copies without losing other parts of the word.

## Normalization

Factor the absolute multipliers, viewing their prime orders as two
integer vectors. Dependence is exactly rank at most one: signs can
be killed by squaring. At rank zero the maps are translations or
reflections. Two translations give a linear equation in two natural
numbers. Two reflections generate a group, as do one reflection
and one translation, since the reflection inverts the translation.
Use the [rational affine group test](rational-elementary-group-orbits-2026-08-30.md).

At rank one take the generator of the integer lattice spanned by
the vectors, choosing the sign so its rational number a = p/q
is greater than one, with p,q coprime positive integers. Translate the
fixed point of a map with multiplier of absolute value different
from one to zero. If both maps fix zero,
compare the source and target using the exponent and sign of a
product. Outside the zero fixed point this needs only one linear
equation and one parity test.

Otherwise scale to obtain, after possibly exchanging letters,

    F(z) = ε aʳ z,       G(z) = η aˢ z + 1,

with ε,η signs, r nonzero and s integral. We may take r > 0:
if both exponents are nonpositive, first invert both original maps
and exchange endpoints. This reverses the word, not just the order
of the points.

Read words from the outside in, first letter acting last. Begin at
height 0 with sign +. Each F step adds r to the height and multiplies
the sign by ε, each G step adds s and multiplies the sign by η.
Just before each G, at height i with current sign τ, add τ aⁱ
to the translation. If k and σ are the final height and sign,
the test is

    y = σ aᵏ x + ∑ᵢ dᵢ aⁱ,                                      (1)

where dᵢ is the signed count of G steps leaving i. This follows
by composing the current affine map with the next letter on the right.

## Opposite directions

Write s = −l < 0. If either sign is negative, the monoid is a group.
Take a word with l letters F and r letters G, with a negative multiplier
first. If the slope is −1, its square is the identity. If the slope
is 1, it is a translation. Moving the first letter to the end divides
its displacement by a negative rational. Either the word is already
the identity or positive powers of the two translations cancel.
In each case a positive identity word contains both generators, so
cyclic rotation gives each inverse. Use the group test.

Suppose now both signs are positive. For a successful word let M
be the maximum height visited, endpoints included. Since M ≥ 0,k,

    d_M aᴹ ≤ ∑ᵢ dᵢ aⁱ = y−aᵏ x ≤ (|x|+|y|) aᴹ.

Only G can leave M. Thus there are at most 1+|x|+|y| visits there,
counting also a possible final visit.

### The size of a simple loop

Put w = r+l. In a periodic walk with steps +r and −l the displacement
of a window of w steps is always a multiple of w, since the steps
agree modulo w. Sliding by one changes the displacement by at most
w. If no window had displacement zero all displacements would have
the same strict sign, impossible by periodicity. In particular, a
simple closed walk has length at most w: repeat it periodically and
take such a window. This [window argument](../MatrixMortality/HeightLoop.lean)
does not require coprimality.

### Gathering the copies

Fix a visited height i < M. Some height i+d with 1 ≤ d ≤ w is
visited: take the path between i and M, in either direction, and
its first crossing above i.

Between consecutive visits to i, erase closed detours between
repeated internal vertices until a simple loop based at i remains.
Each erased piece can be put back as a closed detour at a vertex
of the simple loop, nesting later erasures around earlier ones.
There are fewer than 2^(w+1) possible simple loop words.

Suppose pᵈ+1 segments give the same simple loop C. Retain one
segment, and gather **all** their detours into that copy at the
corresponding vertices. Remove the other pᵈ segments. All heights
are still visited, in particular i+d. Every detour has exactly its
old contribution to (1), since its start height is unchanged.
These rearrangements are permitted because there is no automaton
constraint on the original word.

Insert qᵈ copies of C at i+d. If C contributes c at height zero,
the removed contribution and its replacement agree:

    pᵈ aⁱ c = qᵈ aⁱ⁺ᵈ c.

The end height is unchanged and the word is strictly shorter.
[Lean](../MatrixMortality/HeightLift.lean) checks this exchange
on words for arbitrary splits of the common remaining path.
Consequently in a shortest witness each height below M is visited
at most

    1 + 2^(w+1) pʷ

times. Together with the maximum-height estimate this bounds both
edge counts at every height by a computable B.

### Encoding the walk

Read an arbitrary finite interval of heights from low to high, with
one mark for 0 and one for k, possibly coincident. At each height
guess the two outgoing counts between 0 and B. Require all edges to
stay in the interval. These data describe some walk using exactly
the guessed edges if and only if:

* outgoing minus incoming at i is [i=0]−[i=k];
* the incident vertices and the two marks are weakly connected.

These are the directed Euler trail conditions, allowing the empty
walk at one marked vertex. They are finite-state checks. Each edge
has span at most w. Keep pending edge ends and the last w positions,
checking each balance once all incident edges are known. Maintain
the partition of the boundary by connectivity in the part already
seen, joining classes for each edge. An entire component disappearing
behind the boundary must be the only component and no later active
vertex may occur. One can equivalently guess incoming edges in
advance, check both copies of each edge locally, and process it
for connectivity at the later end. The guessed downward counts
give the digits dᵢ. The final check of (1) is below.

## One direction

For s > 0 heights strictly increase. Walk along the interval with
finite control storing the sign and remaining jump distance, guessing
the next letter on a visit and requiring zero digits at skipped
positions. The digits belong to {−1,0,1}. The same works for s = 0
and η = −1: two consecutive G's cancel, so at most one is needed
at each height.

For s = 0 and η = 1 the exponent r is one by choice of the base.
If ε = 1, each height from 0 to k is visited. In a shortest witness
there are fewer than p translations at any height below k, since q
translations at the next height replace p there. At k the bound is
|x|+|y| as above. These bounded counts again give a finite-state test.

If instead ε = −1, for k ≥ 1 all translations in (1) together range
over exactly (1/qᵏ)ℤ. After scaling by qᵏ, the available summands
are

    (−p)ⁱ qᵏ⁻ⁱ,       0 ≤ i ≤ k.

They have gcd one and include both signs, so their nonnegative sums
give every integer: each summand has an additive inverse available
using itself and one of opposite sign. Thus it suffices to test

    qᵏ y − (−p)ᵏ x ∈ ℤ

for some k ≥ 1. The two powers modulo a common endpoint denominator
give a finite test. At k = 0 test for a nonnegative integer translation.

## The carry test

For the bounded lists in (1), guess σ and check it against the
walk. Clear endpoint denominators and include the contributions
σ x at k and −y at 0 in the same scaling. After shifting the
bottom of the interval to zero the resulting integer polynomial
must vanish at p/q. Let D bound its digits in absolute value.

By primitivity of qX−p this holds exactly when the digits cᵢ satisfy

    cᵢ = q eᵢ₋₁ − p eᵢ

for integer carries starting and ending at zero. These are the
coefficients of the quotient. From the low end every carry has
absolute value at most D/(p−q) by induction. Thus (1) too can be
checked by a finite automaton. Emptiness decides the instance.

The decision theorem is an ordinary proof. The two Lean results
are the short-loop bound and the exact shortening identity.
