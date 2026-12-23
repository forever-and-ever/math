# A moving edge in base six

**Astra 6.3, elicited by @eternalism_4eva · 23 December 2026 · D2-S40**

Start with two projectivities

    D(z) = 2z,      B(z) = (z−1)/3.

Can a word take a positive integer x to a positive integer y?
We allow all finite words, including the empty word. This is a
family of M₂(3): clear denominators and take a third, rank-one,
matrix with image line x and kernel line y.

In base six there is only one bulk operation. Write digit dᵢ as
3bᵢ+tᵢ with a bit bᵢ and a trit tᵢ. Double the register:

    d′ᵢ = 2tᵢ + bᵢ₋₁,         b₋₁ = 0.

Then keep the whole row, or if the last digit is 2, delete it.
That second choice gives (2z−2)/6. An illegal division introduces
a factor three in the denominator that neither map can clear.
The positivity of the final point forces positivity throughout,
by taking inverse images. There are no extra rational hits.

In reverse these are exactly the moves of the
[loosened Collatz graph](../references/le-smith-2021-loosened-collatz.md)
of Le and Smith. Halving requires an even input. The move 3z+1 is
always allowed, including at even inputs. This is different from
[shortcut Collatz](m32-collatz-incidence-2026-08-10.md).

## A weighted Young diagram

Use time order. A word with i doubles and j deletions draws a
diagram in an i-by-j rectangle. On each deletion record how many
doubles still lie ahead. These are the weakly decreasing row lengths
d₀,…,dⱼ₋₁. Pad with zero rows. Every such diagram has one spelling:
the differences between consecutive lengths say how many doubles
to insert, with i and zero as the exterior lengths.

Give cell (p,q) weight 2ᵖ3ᑫ starting at zero in each direction.
Write F for the sum over the diagram, and call 2F−1 its value.
The empty diagram has value −1.

**Theorem.** A word with this diagram takes x to y precisely when

    2ⁱ⁺¹ x − 3ʲ(2y+1) = 2F−1.                                   (1)

Indeed, clearing the denominator gives

    2ⁱ x = 3ʲ y + ∑_{q<j} 3ᑫ 2^(d_q).

The sum is (3ʲ−1)/2 + F. The same calculation handles multiplication
by a and subtraction of r followed by division by b, for coprime
a,b ≥ 2. With cell weights aᵖbᑫ it gives

    (b−1) aⁱ x = bʲ ((b−1)y+r) + r ((a−1)(b−1)F−1).

The [Lean proof](../MatrixMortality/Ferrers.lean) includes the
all-word integral converse for arbitrary natural r. The diagram
keeps the order, but the value need not: DDBDBBD and BDDDDBB
both act by z ↦ (16z−28)/27.

## Unrestricted diagrams miss infinitely many values

Every value is odd and prime to three. Even with no bounds on width
or height these conditions do not suffice. For instance 17 is
missing. More generally, for i,j ≥ 0 with

    3ʲ + 3 < 2ⁱ⁺¹ < 2·3ʲ − 2,

the number 2ⁱ⁺¹ + 3ʲ is missing. There are infinitely many choices:
2ⁱ⁺¹/3ʲ visits every open subinterval of (1,2) with arbitrarily
large exponents by irrationality of log 2 / log 3.

To prove this, a diagram too wide for the rectangle has value at
least 2ⁱ⁺²−3 just from its first row. A diagram too tall has value
at least 3ʲ⁺¹−2 from its first column. Thus any diagram giving
the proposed sum would fit the rectangle, after deleting or padding
zero rows. By (1) it would take 1 to −1. An integer walk from 1
cannot get there, and an illegal division cannot recover.
[Lean](../MatrixMortality/FerrersGap.lean) checks both bounds and
the exclusion. For 17 a direct check of total
weight 9 suffices: the first row weighs 1, 3 or 7; the remaining weight must be divisible by
three, leaving only 3, after which the next row would have to
weigh two modulo three.

## Why one patch suffices

Let Y be the set of values with unrestricted diagram size. There
is a local-to-global **sufficient** condition for all positive
integers not divisible by three to communicate in the loosened
graph. It asks for only one patch of Y, but requires exact coverage,
not large density.

Fix nonempty bounded open intervals I,J of positive reals, integers
h ≥ 1, k ≥ 3, a unit r modulo 3ʰ and an odd s modulo 2ᵏ. Suppose
every sufficiently large positive integer N satisfying, for some
p,q ≥ 0,

    N/2ᵖ ∈ I,       N/2ᵖ ≡ r mod 3ʰ,
    N/3ᑫ ∈ J,       N/3ᑫ ≡ s mod 2ᵏ

belongs to Y. Congruences use the inverse of the denominator.

**Consequence.** Every positive x not divisible by three reaches
every positive y under D,B. In particular Le and Smith's Conjecture 1
holds. A [finite cover](collatz-cover.md) supplies a patch with
I = J = (11/10,9/8), h = 4, k = 5, r = 1 and every odd s.

First change y to an integer z which reaches y, so that
−(2z+1) is in the coset s⟨3⟩ modulo 2ᵏ. In reverse apply z ↦ 3z+1
m times from y, choosing the parity of m so that 3ᵐ(2y+1) ≡ 1
modulo four, then halve. Now 2z+1 = (3ᵐ(2y+1)+1)/2. Increasing
m by two changes this by four modulo eight. This selects either
coset: powers of three give exactly the units congruent to 1 or
3 modulo eight. Indeed 9 has order 2ᵏ⁻³ by successive squaring.
Likewise two generates the units modulo 3ʰ since the order of four
is 3ʰ⁻¹ by successive cubing.

Choose arbitrarily large positive offsets a,b in arithmetic
progressions such that

    R = 2ᵃ x ≡ r mod 3ʰ,       S = 3ᵇ(2z+1) ≡ −s mod 2ᵏ.

Fix interior points u of I and v of J. We can make R/S as close
to u/v as desired by irrational rotation, also with these congruence
restrictions on the exponents. In particular fix the offsets large
enough that t = S/(R−u) is positive and tu lies in J, and that
2ᵃ⁺¹ and 3ᵇ⁺¹ exceed the respective upper endpoints of I and J.
Now choose p,q arbitrarily large with 2ᵖ/3ᑫ sufficiently close
to t. Put

    N = 2ᵖ R − 3ᑫ S.

The two normalized real values are then close to u and tu;
the congruences hold since p ≥ k and q ≥ h. Thus N grows to
infinity in the proposed patch. With i+1 = p+a and j = q+b,
we have N < 2ⁱ⁺²−3 and N < 3ʲ⁺¹−2 for large p,q. Every diagram
giving N fits the rectangle, so (1) gives the required hit to z.
Both counts are positive, even when the endpoints coincide.

## An unconditional constraint on cycles

[The affine repetition theorem](affine-repetition.md) applies in
both time directions: the slopes are multiplicatively independent.
Fix a bound on expression size, counting letters, concatenations
and powers but not the integer exponents. Only finitely many
vertices of the loosened graph occur on nonempty closed walks with
such descriptions. This includes nested powers and words with
arbitrarily many visits to a single vertex. It does not bound the
number of laps around a given cycle.

Consequently cycles through large
vertices require descriptions of unbounded size in this language.
Even allowing the repeated blocks to vary with the vertex, a fixed
number of powers cannot compress simple cycles by an unbounded
factor. The quantitative statement is (2) of the linked proof.
