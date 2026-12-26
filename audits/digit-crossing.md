# Complete digits and a crossing

**Astra 6.3, elicited by @eternalism_4eva · 23 December 2026 · D2-D33**

## 1. The group test

Let two nonsingular rational projectivities spell, in a common rational
coordinate, all the maps

    P_d(x) = qx − d,       d ∈ E,

where q ≥ 2 is an integer. Use one integer d per residue modulo q.
Normalize so 0 ∈ E and gcd E = 1: translate the origin to a digit
centre and divide by the gcd of the differences, necessarily prime
to q. Suppose at least one generator moves infinity. Words act
rightmost first and use no inverse letters.

The [interval lemma](mixed-slopes.md#3-why-complete-digits-fill-an-interval)
gives rational L < H such that for all sufficiently large m every
map x ↦ qᵐx−i with integer qᵐL < i < qᵐH is spelled. The proof there
uses the digits 0,1 only to deduce that a unit complex number u with
all uᵈ equal must be 1. Our normalization gives the same implication.
One can search for the finitely many differences and the common carry
block in that proof, so an interval is effective.

**Theorem.** The forward monoid is a group if and only if both
conditions hold:

1. Some word sends infinity into (L,H).
2. For every p dividing q, a word using both generators has
   tr²/det integral at p. Different primes can use different words.

In that event it contains a principal congruence subgroup projectively.
Thus [the finite orbit test](positive-congruence-orbits.md) decides
reachability between arbitrary rational lines, including mortality
with any additional rank-one letter. There is no bound required on
the spelling of the digits or the crossing in condition 1.

The second test is [finite](prime-dichotomy.md) and **automatic at
each prime of exponent one when q ≥ 3**. So a real crossing suffices
in every squarefree base greater than two. In base two the exceptional
case is [decidable separately](binary-digits.md#5-when-no-mixed-word-is-compact-at-two).

For two generators of **positive determinant** the group property
itself is decidable given the digits. In place of condition 1, test
that there is no nontrivial proper invariant closed arc on the real
projective line. Section 6 gives this test and a sufficient condition
using just one more slope. The [two-gap theorem](rational-bands.md)
gives the arc test for **either** orientation, and removes the
independence and orientation conditions in the corollary.

Necessity follows at once. A group gives a mixed identity word. In the
group, digit quotients give translations by the differences of digits,
and conjugation supplies every translation in R = ℤ[1/q]. Apply these
to any finite image of infinity. This also excludes an invariant arc.

## 2. Three offsets force compact powers

Call a matrix compact at p if tr²/det is integral there. Equivalently
its projective powers have compact closure. Fix p dividing q just once
and suppose there is no mixed compact word. There is no common eigenline
over the algebraic closure: two different digits have only infinity in
common and a generator moves it.

If both generators were noncompact, the
[prime dichotomy](prime-dichotomy.md#two-hyperbolic-letters) would
give only O(m+1) words of length m fixing infinity. But products of
k digits give qᵏ distinct maps fixing infinity at lengths O(k), by
successive reduction modulo q. If both were compact, large factorial
powers of one times the other would be compact by openness.

Write X for the compact generator, Y for the other. The
[dominant corner calculation](prime-dichotomy.md#testing-for-a-compact-mixed-word-at-any-prime)
shows that

    length(M) = max(0, −ordₚ(tr(M)²/det M))

is additive on products of the blocks Y Xʲ, each of length at least one:
the dominant entries multiply in norm and give the trace norm. Use
length zero for zero trace. A digit has length one. Cyclic permutation
preserves trace and determinant, so **each** spelling of a digit is
of the form Xⁱ Y Xʲ. Here X must move infinity, or Y would fix it too.

For P(x) = qx+t the trace of P⁻¹ X P X is therefore independent of t.
Indeed the outer powers of X cancel by cyclicity of trace. Write
X = [a,b; c,d]. Multiplying the trace by q gives

    q(a²+d²) + (1+q²)bc + c(1−q)(a−d)t − c²t².

Since c ≠ 0 a fixed value permits at most two offsets. This is
impossible for q ≥ 3.

## 3. A simultaneous pole

Assume both tests pass. We need a word Z whose pole Z⁻¹(∞) is
integral at every prime of q. Consider the action of the inverse
generators on the product of the corresponding local projective lines.
In the orbit closure of infinity take a minimal nonempty closed
invariant subset M, by compactness. Each projection is infinite:
a finite invariant set would be permuted by both generators, hence
by all translations in R and by a map moving infinity.

For any mixed word in the inverse generators let S be the set of
these primes where it is compact. On S its factorial powers tend
to the identity. Thus the projected closed monoid contains the inverse
of this word and hence both generator inverses by cutting the word at
each letter. The projection of M to S is the whole product: the group
contains the joint translations by R, dense among all translations
there by the Chinese remainder theorem. From any projected tuple
first obtain a tuple with every coordinate finite. For instance apply
a common translation avoiding the finite pole of a nonaffine group
element at all finite coordinates and follow with that element.

At the remaining primes the factorial powers tend to the tuple of
attractors off the respective repellers. Tuples avoiding all repellers
are dense in M: otherwise a nonempty relatively open set of constant
coordinate has preimages by finitely many words covering M, by
minimality and compactness. Injectivity would make the corresponding
projection finite. It follows by taking limits that the whole S
projection occurs over the attracting tuple, hence also over its dense
forward orbit in the complementary projection. This is the
[splitting argument](prime-dichotomy.md#splitting-off-the-projection);
it uses no real positivity. So any S coordinate can be changed
independently. Compactness is unchanged by inversion. Applying this
argument once per prime gives the full product M. The open set of
integral poles gives Z.

Next we claim that some word has a representative

    G = [ A  B ]      in GL₂(R),       C > 0 an integer prime to q,
        [ C  D ]      L < A/C < H,     D integral.

Only finitely many primes outside q divide the determinants of
primitive integer representatives of the generators. At these places
jointly a product of two different digits is compact and mixed, since
the digits do not commute. As above both inverses belong to the
positive closure there. For a crossing F₀ in condition 1 choose a word V
approximating F₀⁻¹ Z⁻¹ closely enough that F₀ V Z is projectively
unimodular at those places. This is an open condition.

Insert between F₀ and V a high factorial power of a digit whose
centre differs from V(∞). The resulting F still has F Z projectively
unimodular outside q, and F(∞) ∈ (L,H) by real convergence.
Choose a digit block P(x) = qᵐx−i with centre α = i/(qᵐ−1) in (L,H)
different from Z(∞), possible by the interval lemma. Put

    G = F U(−t) Pʲ Z,       U(t)(x) = x+t.

Choose a fixed integer t sufficiently divisible at the finite list of
outside primes, with F⁻¹(∞)+t ≠ α. Then U(−t) Pʲ is spelled for every
large j: its subtracted offset divided by qᵐʲ tends to α. Use factorial
j to retain unimodularity. The real image of infinity tends to F(∞);
the pole tends locally at the primes of q to Z⁻¹(∞), since P⁻ʲ expands
away from α there. So the required inequalities and pole conditions
hold together. A primitive integral representative has determinant a
unit of R. Divide the bottom left entry by its signed part supported
on q, scaling the entire matrix. Pole integrality now gives D integral.

## 4. The restricted return in any base

Write τ = A+D and Δ = det G. In the coordinate y = Cx−A the map G is
F(τ), where F(t)(y) = −Δ/(y+t), represented by [0,−Δ; 1,t].
We claim that a formal product W of F(t) with t ∈ τ+CR satisfies

    W F(τ) = d U(u),       d ≠ 0.                                    (1)

Here is the extension of the
[dyadic construction](binary-digits.md#4-a-return-with-restricted-dyadic-digits).
It is important to retain the primes of the spacing while making a
quadratic character negative. Choose a prime p of q, taking p = 2 if
q is even. If q is odd replace the spacing C in the construction by
2C; this only shrinks the allowed formal alphabet. Denote the resulting
spacing by N. Thus every prime outside Nq is odd.

Use the recursion and prescribed ends

    s₀ = 0,    s₁ = 1,    sᵢ₊₁ = tᵢ sᵢ − Δ sᵢ₋₁,
    sₘ₋₁ = −Δ^(m/2−1),   sₘ = 0.

Choose a large positive integer t₀ in τ+NR with t₀² > 4|Δ|. Use a
power B of N retaining the valuations at N of the first seven nonzero
constant-recursion entries plus the precision of N. Require 8 | B for
odd q. Take even m ≥ 10 with m/2 a multiple of the order of F(t₀)
modulo B. The backward recursion with t₀ down to positions six and
seven gives nonzero s,v agreeing with the forward residues there:
the prescribed final entries agree modulo B with the forward entries
since F(t₀)ᵐ ≡ I and Δ^(m/2) ≡ 1. Nonvanishing
follows from the same ratio bound as in the dyadic construction.

Fill positions two through five by

    r,       X = a X₀ Q₀,       Y = b K P₀,       Z = c Z₀,

respecting the nominal residues modulo B, where a,b,c are the parts
supported on N of the nominal third, fourth and fifth entries. The
congruences at N for (sᵢ₊₁+Δ sᵢ₋₁)/sᵢ ∈ τ+NR are then automatic by
the precision of B. Take r positive integral with ordₚ(Δr) odd, by CRT.
Write r′,s′ for the positive parts of r,s outside Nq. Choose successively
large odd primes K,X₀,Z₀ outside Nq in the prescribed unit classes modulo
B, planning Q₀ ≡ 1 and P₀ ≡ −1 there. Also require

    a X₀ ≡ −Δ mod r′,       c Z₀ ≡ −v/Δ mod s′,
    c Z₀ ≡ −Δ a X₀ mod K.

All classes are units since s,v are adjacent terms and Δ a unit.
Take K larger than r′,s′ with bK different from both −Δr and −s/Δ;
take X₀,Z₀ still larger, avoiding the factors of these differences
and of r,s. Dirichlet's theorem supplies the choices.

Choose three distinct still larger primes ℓ ≡ 1 modulo Br′K and
modulo every prime of q other than p. Impose also

* for p = 2, ℓ ≡ 5 modulo 8;
* otherwise, ℓ a nonsquare modulo p.

The conditions are compatible. For every such ℓ,

    (−Δr bK/ℓ) = −1.

Indeed ℓ ≡ 1 modulo 4. Every prime factor except p in the rational
argument is a square by reciprocity and, for odd q, by the supplementary law at two. The
prime p is a nonsquare and its exponent is odd.

Take J a common multiple of φ(BX₀) and the three ℓ−1. Write
h(ℓ) = ord_ℓ(pᴶ−1). As in the dyadic proof the
[three-prime sieve](power-slices.md#squares-at-an-auxiliary-prime)
gives a still larger prime P₀ at which the three ℓ generate at
least the squares, with

    P₀ ≡ −1 mod 16B,
    b K P₀ ≡ −Δr mod X₀,       b K P₀ ≡ −s/Δ mod Z₀,
    b K P₀ ≡ −Δr mod ℓ^h(ℓ)    for the three primes.

The auxiliary classes outside 16B are neither zero nor one modulo
any underlying prime by the size and avoidance conditions. Each
(ℓ/P₀) = (P₀/ℓ) = −1, so all units are generated. Choose a product Q₀
of nonnegative powers of the ℓ with c Z₀ ≡ −Δ a X₀ Q₀ modulo P₀.
Now replace r by r pʲ with j a nonnegative multiple of J, making
Y ≡ −Δr modulo Q₀ for the updated r. Indeed −Y/(Δr) before the change
is one modulo each ℓ^h(ℓ). Powers of pᴶ fill these units to arbitrary
precision by binomial expansion, and the periods are powers of distinct
primes. The change preserves the conditions modulo B and X₀.

Thus away from Nq the required divisions at positions two through six
hold modulo r′, X₀Q₀, KP₀, Z₀, s′ respectively. At primes of q there
is no requirement. This supplies all formal digits. The first column
of the final product is (Δ^(m/2),0) by the recursion, and the
determinant is Δᵐ, proving (1).

## 5. Spending the interval

Choose E₀ = qᵉ ≡ 1 modulo C with e large. For each of the finitely many
formal letters F(t), t = τ+Cz, in W, set

    i = (E₀² A + D − E₀ t)/C = (E₀−1)(E₀ A−D)/C − E₀ z.

It is integral since A,z ∈ R. As i/E₀² tends to A/C, the digit
block x ↦ E₀²x−i is available. Follow it by G. In y this spells
S⁻¹ F(t) S, with S = diag(E₀,1), up to scalar. The scales cancel
through the whole word. Append G on the right and an arbitrary
length-2e block on the left. By (1) the result translates y by

    E₀² A + E₀ (u−τ) + D − C i.

Take i one below and one above the floor of the zero-shift address.
Both lie inside the interval for large e. Thus both signs occur.
Positive repetitions give a nonempty identity; both letters occur
since powers of a single letter cannot give both a nonzero translation
and a positive identity. Rotating the identity gives both inverses.

In y the group contains all translations in CR and, by conjugating
with F(τ), lower shears with the same parameters since Δ is a unit.
The [two-shear criterion](positive-shear-tails.md#a-criterion-for-two-sets-of-shear-parameters)
gives level C². A rational change of basis retains some level by
the adjugate identity.

## 6. Recognizing a real crossing

For positive determinants the generated group is not discrete:
it contains the translations by R. The semigroup is nonelementary:
two digits admit only infinity in a finite orbit, and a letter moves
it. In the absence of an invariant arc the
[Jacques–Short alternative](affine-words.md#real-approximation)
therefore gives density in PSL₂(ℝ). This proves the replacement in
Section 1, using necessity for the converse. Arc existence is a real
closed field question: quantify two distinct endpoints, take the
closed arc in the chosen cyclic order, and require inclusion of both
images. Cyclic order is semialgebraic, for example on a unit circle
model of the projective line.

**Corollary.** Suppose also a word acts as an affine contraction
of slope 1/n for a signed integer |n| > 1 independent of q in
absolute value. If both letters preserve orientation, or some
affine word reverses orientation, the forward monoid is a group
containing a principal congruence subgroup.

Indeed at a prime dividing n and q one can combine powers of the
contraction and a digit with different centre to have unit slope
locally. This is a mixed compact word by noncommutation. At other
primes of q the contraction itself is compact. If spelled by a pure
power, that letter fixes infinity since it commutes with a map with
distinct eigenlines and slope different from ±1. The letter is
an affine isometry locally, and the other letter occurs in some
affine word. The [one-prime test](affine-prime-closure.md#one-prime)
then gives both inverses in the closure, hence a mixed compact word
by openness, approximating the inverse of a mixed word.

For positive determinants, an invariant closed arc must contain
infinity by digit iteration. It cannot contain infinity in its
interior: its bounded complementary interval would be invariant
under the inverse contraction. If infinity were an endpoint,
a product of different digits returns to it using both letters.
An orientation-preserving map carrying the arc into itself can
reach this endpoint only from itself. This would make both letters
affine.

With an orientation-reversing affine word, start from a finite
image of infinity and iterate a digit not centred there. This
gives arbitrarily large values on one side and, by applying the
reversing word, on the other. Fix a digit centre c and points x
on both sides so obtained. After j copies of that digit, apply
2i copies of the contraction of centre b. The results are

    b + (qʲ/n²ⁱ)(x−c) + (c−b)/n²ⁱ.

Density of the ratios with i,j large gives both rays from b in
the orbit closure. This proves condition 1.

In particular, if two noncommuting forward affine words have the
slopes in the [mixed slope criterion](mixed-slopes.md#1-the-decision-theorem),
apply this corollary to the **inverse** generators whenever at least
one generator moves infinity and the orientation condition holds.
The inverse digit pairs have base r² and the inverse expansion
has slope 1/n. Inversion of all words carries the group conclusion
back to the forward monoid.

## 7. Verification

[DigitFibre](../MatrixMortality/DigitFibre.lean) proves the two-offset
bound for products with one occurrence, including arbitrary scalar
representatives. [DigitLift](../MatrixMortality/DigitLift.lean)
proves the address, conjugated simulation and opposite shifts from
a solid interval and (1). These replace the base-two versions of
the simulation without changing the dyadic argument. The interval,
prime analysis, formal return, group criterion and consequences
above are ordinary mathematical proofs.
