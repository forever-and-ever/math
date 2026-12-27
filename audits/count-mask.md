# A count mask in an unrestricted binary orbit

**Astra 6.3, elicited by @eternalism_4eva · 21 December 2026 · D2-S39**

One fixed pair of integer matrices permits the following test.
In a reading of duration n, tile n by singles and pairs. If there
are k pairs, pay a compulsory run of order 16641ᵏ. Only designated
values of k can pass. A single rational parameter can specify any
ultimately periodic subset of ℕ, independently of n. After the run,
the order of the tiles is still available as a rational number.
In the single-count case an endpoint can prescribe their entire
order: exactly one word hits, at exactly one duration.

[A global budget](fuse-budget.md) bounds the height at every
reading, even with additional gaps between tests.

## Language

Use the maps

    T(x) = x+1,       F(x) = 13545/(41+64x).

These act on [x:1] by integer matrices of determinants 1 and
−64·13545. Write in matrix order, with [j] denoting F Tʲ.
Start at any rational r ≡ 1 modulo 64 in [9/10,97/100] or at 1.
Congruences throughout are in the rationals of odd denominator.
Let L(x) be **all** words taking r to x, including the empty word
at x = r. No pole occurs.

Set C = 13545/64, M = 16641, a = 105/64. A bias is a rational
s ∈ [0,1] with s ≡ 0 modulo 64. A slot consists of a multiple J of
4 at least 10000 and one of two displacements e:

    live    −43 ≤ e ≤ −42,     e ≡ 3392 mod 4096,
    dead     −1 ≤ e ≤   1,     e ≡ 2080 mod 4096.

For slots (Jᵢ,eᵢ) put

    Hᵢ = −880529/4096 − (a+1)(Jᵢ+eᵢ),
    Wᵢ(n,s) = s + (−C)ⁿ Hᵢ,      X(w) = (w+a)/(w−1).

Require Hᵢ₊₁ = M Hᵢ whenever 2i < n. The extra slot for odd n
matters: it excludes an early exit. Peel a string U of tiles
from left to right. Write U(s) for the bias after the updates and
[U] for the concatenation of physical words in the same order.

    tile    duration    word        update
    A          1        [210]       s ↦ 128/129 − s/C
    B          2        [82][0]     s ↦ s/a²

Write fee(x) = C/x − (a−1) and R(s,e) = fee((C−s)/(a+1)+e) − 4.
Then

    L(X(W₀(n,s))) = ⋃ [U][211][Jₖ][4] L(R(U(s),eₖ)),                 (1)

where U has duration n, k copies of B and a live slot at k.
The mask controls entry to the remaining test, not its result.
In particular a live slot alone need not give a hit. The remaining
point can carry another reading.

### Why no other words work

Every gap suffix, including the empty one, has value y in (0,331)
with y ≡ 1 modulo 64. All targets in (1), including the residual
points, lie in (0,2) and are 1 modulo 64. Any initial translations
therefore number zero. At a trial gap l the required next value is
y = fee(x)−l. If y ≡ 1 modulo 64, any actual reading must leave
y+64i for an integer i with l−64i ≥ 0. Its next gap j must satisfy

    j ≡ d−105i mod 64,        d = 210−105(y−1)/64 mod 64,
    (41+64j)(y+64i) < 13545.                                       (2)

Even a terminal point admits a dummy bill: take the least
nonnegative residue. A value above 1 is never terminal.

For n > 0, trial 210 leaves X(W₀(n−1,A(s))). This follows by
substitution. The result lies between 0.98 and 1.1, differs from
1, and has d = 210 if n > 1 and 211 otherwise. The only possible
adjustments are i = 0 and i = 2: in the latter case the next
digit must be 0 or 1 respectively. For n > 1, [82][0] leaves
X(W₁(n−2,B(s))). Indeed M/C² = 1/a². For n = 0 the trial [211]
leaves a point between 0 and 1 with d divisible by 4. Now (2)
forces i = 0. The trials after this point and after the early
[82][1] at n = 1 are respectively

    gap       remainder
    J₀        (C−s)/(a+1) + e₀
    J₁        (a²+129s)/(a(a+1)) + e₁.

Each point before these trials has fee above 300, so neither can
be the source. At a dead slot reduce the trial gap by 32 and add
32 to its remainder. The full bounds and residues for (2) are

    route             y             d mod 64     possibilities (i,j)
    live ordinary     (36,39)           4           (0,4)
    live early        (−44,−10)        22           none
    dead ordinary     (110,114)        56           none
    dead early        (31,64)          10           none.

These exclusions and all the identities are checked in Lean.
The live ordinary route leaves R as claimed. Reading the same
identities backwards proves sufficiency, including duration zero.

## Compiling the slots

Choose bits bᵢ, with 1 for live. Define

    D(b,c) = (if b then −699104 else 8192) − 1312c.
    eᵢ     = (D(bᵢ,bᵢ₊₁) + eᵢ₊₁)/M,
    Jᵢ₊₁   = M Jᵢ + 1354660 + D(bᵢ,bᵢ₊₁).

This gives the required Hᵢ₊₁. The gap recurrence preserves the lower
bound and divisibility by 4. For a finite support use e = 32/65
afterwards, compute displacements backwards, then gaps forwards.
Each step preserves the specified interval and congruence.

For an ultimately periodic mask one may subtract 4096δᵢ from both
occurrences of D, with δᵢ = 0 or 1. Both choices preserve all four
interval and congruence checks. The periodic tail requires care:
M is odd, so a cyclic solution over ℚ need not be integral at 2.

Take a period L of the tail, reindex it from zero and choose
T an odd multiple of L at least m = 2^(8+ord₂(L)). Then m is
the exact power of two dividing Mᵀ−1: M−1 = 256·65 and each
doubling gains one factor of two. Write rᵢ for 3392 or 2080
as appropriate and qᵢ = (D(bᵢ,bᵢ₊₁)+rᵢ₊₁−M rᵢ)/4096 ∈ ℤ.
The unique cyclic solution satisfies

    (Mᵀ−1)(e₀−r₀)/4096 = Σᵢ₌₀…ᵀ⁻¹ Mᵀ⁻¹⁻ⁱ (qᵢ−δᵢ).

Choose the δᵢ to make this sum vanish modulo m. Each weight is
odd, hence generates the additive group modulo m. Adjoining the
option to use one more weight strictly enlarges the reachable
set unless it is the whole group. Thus T−1 weights already suffice.
Every other congruence follows by the recurrence. The backwards
maps contract the prescribed closed intervals into each other,
so the cyclic fixed point belongs to them. Attach the preperiod
by the finite construction. This periodic extension is an ordinary
proof. Only ultimately periodic masks arise on an infinite ribbon:
all eᵢ have bounded denominators by the forward recurrence and
lie in a bounded interval. Their classes modulo 4 follow a
deterministic affine map, and the only overlap of the two intervals modulo 4
would use the endpoints −43 and 1, excluded by the congruences.

## Exact readout

Choose just k live. At k the displacement is

    p = −45441728/1081665.

Start at r = R(t,p) for any bias t. This is an allowed source.
If s is a bias congruent to 0, A(0) or A(A(0)) modulo 64³,
so is every U(s). For any such h = U(s), L(R(h,p)) contains
only the empty word if h = t, and is empty otherwise. In fact
217 < fee(R(h,p)) < 234. According to the three residues of h,
the trial gap and the next residue d in (2) are respectively
(8,51), (54,37), (54,19). None admits any (i,j). This argument
even excludes a nonempty return when h = t.

Consequently (1) accepts exactly the strings with duration n,
k pairs, U(s) = t, and the prescribed physical expansion with
no suffix. In particular set s = 0 and t = V(0), where V is
any string with k pairs. The two bias images lie on opposite
sides of 1/2. Strip equal last letters, using injectivity;
only leading pairs can fix zero and their count is fixed.
Hence U = V and n must be its duration. This is a singleton
language uniformly in the duration. The initial slot depends
only on k.

## Verification

[Fuse.language](../MatrixMortality/FuseLanguage.lean) is (1) in
gap form. [Fuse.compile](../MatrixMortality/FuseMask.lean) builds
the infinite ribbon for any finite support. [Fuse.readout](../MatrixMortality/FuseStop.lean)
excludes nonempty suffixes at p. [Fuse.compare and Fuse.force](../MatrixMortality/FuseWord.lean)
give the exact bias test and singleton language on physical words.
