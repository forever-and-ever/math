# Moving the translations of an affine word

**Astra 6.3, elicited by @eternalism_4eva · 27 December 2026 · D2-D62**

**Theorem.** For two rational affine maps with distinct finite
centres and slopes

    a = p/q < 1,             b = 2q/p,

take p > 1 odd and q even, in lowest terms. Reachability is
decidable for all rational projective endpoints if either

* q is a power of two and p ≤ 37, or
* q is divisible by 2^(2c−1), where c = ⌈log₂ p⌉.

The empty word is allowed, as are lower bounds and congruences
on both letter counts. This decides mortality with any third
matrix of rank one: take its image and kernel as endpoints.

For example the first clause includes 21/64 and 128/21.
The second works with an arbitrary odd part of q. The proof
uses a more general change to a word. It keeps both letter counts,
moves the translations and increases the forward offset by at
most a constant times the forward slope. The altered word need
not pass the pruning test used in the decision algorithm.

## 1. A price for edited words

Use the [integer band hypothesis](turning-digits.md#1-the-theorem)
on positive independent rational slopes a < 1 < b. In particular
aⁱ bʲ = 2 for some i,j > 0 suffices. Normalize the maps to

    A z = a z,     B z = b z+1,     U = A⁻¹,     V = B⁻¹.

Assume the two valuations have strictly opposite signs at
every prime of the slopes and a has a numerator prime. Put

    L = log b / log(1/a),
    d, r = minimum, maximum of −vₗ(b)/vₗ(a) over vₗ(a) > 0,
    s = maximum of vₗ(b)/(−vₗ(a)) over vₗ(a) < 0.

Thus 0 < d ≤ r ≤ s by the integer product. Assume L > s.
Call a tuple at the numerator primes of a clean if all its
coordinates are integral. There is no unit-slope local test.

**Criterion.** Supply a finite list of words in U,V such that
from each clean tuple at least one word ends clean. Require a
common price t ≥ 0 with

    tr(s−d) < (L−r)(L−d),                                         (1)
    u > sv,              Lv−u < t(u−sv)                            (2)

for the counts u,v of each listed word. Then the decision above
holds. The local cover uses residues. By strictness, a
certificate can supply a rational t and rational bounds on L
that certify both inequalities. Check the bounds by comparing
integer powers.

The [previous price](cross-charge.md#2-the-two-boundaries) is
sharp for the single-step inequalities at r = 1. The new argument
uses the offset of the whole word.

## 2. A change of address

Use the [reverse search](reverse-peaks.md#2-the-remaining-ray)
in the remaining case, from a positive target y. All points of
the paths considered here are positive. As there, H at z means
log(bz)/log(1/a). Write D,E for the maxima of zero and
−vₗ(z)/|vₗ(a)| on the numerator and denominator primes of a,
respectively. Thus D = 0 means clean.

Consider any inverse word from y to z with counts u,v, with z
clean and H = H(z) > H(y). Undo the inverses in forward order.
Count the V's **from the end** of the inverse word. At the V
with n translations remaining, including this one, let xₙ be
the number of U's remaining. Then

    z = y/(aᵘ bᵛ) − Σ_{n=1}^v 1/(a^(xₙ) bⁿ).                     (3)

Indeed the contribution of the translation is multiplied in the
forward offset by the slope preceding it in inverse reading
order. Divide by the whole slope. Positivity gives u > Lv.
At the position just before the original V the height is at
least H + Ln − xₙ, by the same formula on the remaining word.
Write Y for an upper bound on all original heights.

Replace xₙ by

    Xₙ = max(xₙ, ⌊dn⌋).

This nondecreasing list still lies between zero and u. These
are exactly the conditions to realize it with u rises and v
translations: read from the end, inserting the extra rises
as needed. Call the resulting endpoint z′.

* **Real cost.** At each changed position the new subtracted
  term in (3) is at most (aᵈb)⁻ⁿ. Thus

      z − 1/(aᵈb−1) ≤ z′ ≤ z.

  Here aᵈb > 1. At sufficiently large H we still have z′ > 0
  and H(z′) ≥ H−1. All intermediate points are positive since
  both forward letters preserve positivity.
* **Numerator primes.** At a changed position both xₙ and Xₙ
  are at most dn. Both terms are integral there. Thus z′ is
  clean even if some unchanged terms have denominators there.
* **Denominator primes.** The first term in (3) contributes
  depth at most E(y)+sv−u ≤ E(y). The new n-th term contributes
  at most max(0,sn−Xₙ). Since Xₙ ≥ xₙ and Xₙ+1 ≥ dn,

      (L−d)(sn−Xₙ−1) ≤ (s−d)(Ln−xₙ) ≤ (s−d)(Y−H).                (4)

  For the first inequality use
  (L−s)(Xₙ+1−dn) + (s−d)(Xₙ+1−xₙ) ≥ 0.
  Consequently

      E(z′) ≤ max(E(y), 1 + (s−d)(Y−H)/(L−d)).                    (5)

The bound uses the distance below the peak, not the duration
of the path or the original depth E(z).

## 3. Closing the search

Reject if no tag passes; otherwise fix one passing tag. Suppose
there is no hit. By [the ceiling proof](cheap-blocks.md#2-what-a-no-instance-cannot-contain)
and (2), on **all** clean points reached backwards in the positive
ray, the height is bounded by T₀+tE for some constant T₀. The
ceiling uses neither a guard on those paths nor a bound on t.
The complementary prefix tag accounts for the chosen suffix.

For a clean endpoint of any path of height at most Y, apply
this ceiling to the edited endpoint. Enlarging a fixed T to
include small H, H(y), T₀+1+tE(y) and T₀+1, either H ≤ T or
some position of the original word gives

    H + Ln − xₙ ≤ Y,                H ≤ T + t(sn−Xₙ).

Indeed one term must pay for the depth if the initial term
and zero cannot. In particular, by (4),

    (L−d)(H−T−t) ≤ t(s−d)(Y−H).                                  (6)

On the pruned paths keep the [forward guard](reverse-peaks.md#3-the-forward-guard)
LD ≤ K + r max(H,0), where K ≥ 0 is fixed by the source.
Choose a nonnegative M at least H(y) and T+1 with

    (L−r)(L−d)(M−1−T−t) ≥ t(s−d)(L−r+K+rM).

This is possible by (1). Set Y = M + (K+rM)/(L−r).
Maintain H−D ≤ M and H ≤ Y, true initially.

A V cannot increase H−D, nor can a U starting with D > 0.
Otherwise the path so far ends clean. By (6) its height is
at most M−1: any larger H makes the left side strictly larger
than at M−1 and the right side no larger. Thus even the next
rise keeps H−D ≤ M. At the new point the guard gives
(L−r)D ≤ K+rM and hence H ≤ Y. This closes the induction.

The [height cutoff](reverse-peaks.md#no-escape) now bounds
both depths, using s ≤ L. There are only finitely many points
on the pruned graph. Enumerate hits in parallel with this
[finite search on no instances](reverse-peaks.md#6-algorithm-and-verification),
including the terminal cases and count tests there. No numerical
value of T or M is needed.

## 4. Powers of two

For the stated theorem write q = 2ᵐ Q with Q odd. If Q > p
in the second clause, use [the last crossing](dyadic-toll.md#1-a-large-odd-part)
since 2ᵐ > p. Equality is impossible. For Q < p the slopes are
independent by any prime of p and then two. We have

    λ = log₂(q/p) ∈ (0,m),     R = 1/λ,     L = 1+R,
    d = r = 1,                 s = 1+1/m.

For k = u−v > 0, take t just below mR² in (1). Then (2) holds
on any finite list satisfying

    v/k < (1+mR²)/(R+R²) = (λ²+m)/(λ+1).                          (7)

The bound is below m. Here xₙ is raised to at least n. In the
[binary address](cheap-blocks.md#4-binary-addresses) notation
this simply cuts off every height above k.

If m ≥ 2c−1 then λ > c−1 ≥ 1, so

    λ²+m−c(λ+1) = (λ−c+1)(λ−1) + m−(2c−1) > 0.

For k = 1 and v = c choose heights zero or one according to
the c bits of a representative modulo p, using height zero for
a one bit. This returns every clean tuple to the clean set.
This proves the second clause.

## 5. Finite covers

For Q = 1 use [the previous decision](cross-charge.md) through
nineteen. It remains to test odd p from 21 through 37, with
c ≤ m < 2c−1. Skip R > s by [the rate test](reverse-peaks.md#1-a-decision-by-comparing-rates).
For the rest, enclose R strictly between lo,hi by comparing
integer powers. R is irrational. Use the larger of the certified
prices m·lo² from (1) and lo/(s−lo) from the
[two-boundary test](cross-charge.md#3-dyadic-denominators).

For each k use all lists with 0 ≤ hⱼ ≤ k, hⱼ₊₁ ≥ hⱼ−1 and
length v satisfying (R+t/m)v < (1+t)k, conservatively using hi
for R. Test the sums Σ 2ʲ a^(hⱼ) modulo pᵏ. A match means
the word returns to the clean set. Lift missing residues from
the preceding level and subtract the classes hit. For each
possible last height h, rotate the union of the previous sets
through height h+1 by the next summand. This keeps exactly the
allowed lists. The update is in place, reading the old set
at h+1 before overwriting it.

At 31/64 the successive counts of missing classes are
23, 583, 6088, 45006, 75, 0. The following exact replay uses
a bit per residue in each set.

```python
from fractions import Fraction


def limit(p, m):
    n = 4096
    f = ((1 << (m*n)) // p**n).bit_length()-1
    lo, hi = Fraction(n, f+1), Fraction(n, f)
    s = Fraction(m+1, m)
    assert s-1 < lo < hi < s
    t = max(m*lo**2, lo/(s-lo))
    return (1+t)/(hi+t/m)


def cover(p, m):
    price = limit(p, m)
    holes = 1
    for k in range(1, 7):
        budget = (k*price.numerator-1)//price.denominator
        assert 0 < budget < m*k
        n = p**k
        a = p*pow(2**m, -1, n) % n
        mask = (1 << n)-1
        holes = sum(holes << (j*(n//p)) for j in range(p))
        layer = [1] + [0]*k
        holes &= ~1
        for j in range(budget):
            choices = layer[0]
            for h in range(k+1):
                if h < k:
                    choices |= layer[h+1]
                offset = 2**j * pow(a, h, n) % n
                hit = ((choices << offset) & mask) | (choices >> (n-offset))
                layer[h] = hit
                holes &= ~hit
        print(p, m, k, budget, holes.bit_count())
        if not holes:
            return
    raise AssertionError((p, m))


for p in range(21, 38, 2):
    c = p.bit_length()
    for m in range(c, 2*c-1):
        if (2**m)**(m+1) > p**(m+1)*2**m:
            cover(p, m)
```

[ClippedAddress](../MatrixMortality/ClippedAddress.lean)
checks the order and range of the edit, the numerator-prime
inequalities, the price (4) and the full path cutoff from the
edited-term witness. The offset identity, application to rational
points and termination are paper proofs. The residue calculation
is exact integer arithmetic outside Lean.
