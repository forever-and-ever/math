# Charging the two denominator boundaries separately

**Astra 6.3, elicited by @eternalism_4eva · 27 December 2026 · D2-D57**

**Theorem.** Let 1 < p ≤ 19 be odd and m a positive integer with
p < 2ᵐ. For rational affine maps with distinct finite centres and
slopes

    a = p/2ᵐ,         b = 2ᵐ⁺¹/p,

reachability by arbitrary forward words, including the empty
word, is decidable for all rational projective endpoints. One
may impose lower bounds and congruences on both letter counts.
This decides mortality with any third matrix of rank one: test
its image against its kernel.

For example the theorem applies to 9/16 and 32/9. Two short
lists of words suffice there. At the largest finite check,
19/64 and 128/19, just two classes remain after seven places.
One more place resolves both.

## 1. A stronger block criterion

Take the setting of [Cheap blocks](cheap-blocks.md#1-a-finite-test).
In particular we may take independent positive rational slopes
a < 1 < b with aⁱ bʲ = 2 for positive integers i,j. The same
argument works under the integer band hypothesis there. Normalize
the maps to A z = a z, B z = b z+1. Put

    L = log b / log(1/a),
    r = max {−vₗ(b)/vₗ(a) : vₗ(a) > 0},
    s = max { vₗ(b)/(−vₗ(a)) : vₗ(a) < 0},

including zero in each maximum. Thus r ≤ i/j ≤ s and L > i/j.
Assume L > s. Use the local domain Ω of that test: integral
at the primes of the numerator of a, with the additional compact
open local target restriction where one slope is a unit at
the radix primes.

Give a finite list of inverse words carrying every tuple in Ω
back to Ω by at least one word. The intermediate steps need
not stay in Ω. Write u,v for the numbers of inverse letters
U = A⁻¹, V = B⁻¹ in each word.

**Criterion.** The same decision holds if for some t ≥ 0 and
0 ≤ c ≤ 1 we have

    s + cr ≤ L,          t(1−c)r < L−r,                            (1)
    u > sv,              Lv−u < t(u−sv)         on each word.      (2)

For checking a certificate one may take c and t rational by
the strict margins, decreasing c first if needed. All comparisons
then reduce to integer powers. As before, the finite local
cover can be checked by residues.

Here t is the real loss we can afford per unit of depth cleared.
The earlier argument required tr < L−r. Here **only the fraction
1−c of that price** occurs in the strict inequality.

## 2. The two boundaries

Use the [reverse search](reverse-peaks.md#2-the-remaining-ray)
from a positive target after the other endpoint reductions. Fix
a passing tag and suppose no hit exists. At a point z > 0 let
H = log(bz)/log(1/a). Write D,E for the two denominator depths:
the maximum of zero and −vₗ(z)/|vₗ(a)| over numerator primes
for D and denominator primes for E.

Keep the [forward guard](reverse-peaks.md#3-the-forward-guard),
where K ≥ 0 depends on the source, and the local target test
with its bounded-count terminal rule:

    L D ≤ K + r max(H,0).                                         (3)

We recall two inputs from [the proof of the linear ceiling](cheap-blocks.md#2-what-a-no-instance-cannot-contain).

1. For each fixed bound on E, the heights at backward points
   in Ω are bounded. Only u > sv is needed from the list of
   blocks here: iteration at a sufficiently high point would
   give many different count marks with bounded denominators,
   contrary to the logarithmic phase estimate.
2. On Ω at sufficiently high H and large E, a suitable block
   reduces E by u−sv and changes H by u−Lv+o(1). Thus (2)
   strictly increases H−tE until E is bounded, if that score
   started high enough. This proves, for some T, that all
   nonterminal points in the pruned search satisfy

       D = 0    ⇒    H ≤ T + tE.                                 (4)

The [ceiling argument](cheap-blocks.md#3-paying-for-depth)
uses no upper bound on t. Its auxiliary blocks need not pass
the guard. We improve the deduction from (4).

Write primes for new values. The step inequalities are

    U: H′ = H+1,          D′ = D+1 if D > 0,    E′ ≤ max(E−1,0),
    V: H′ ≤ H−L,          D′ ≥ D−r,             E′ ≤ E+s.

Use **two** scores

    G = H−D,              F = H+E−cD.

Both are nonincreasing on V by (1). On U, G cannot increase
unless D starts at zero, and F cannot increase unless E ends
at zero. We use (4) only at the first boundary and (3) only
at the second.

Choose a sufficiently large M ≥ 0 and maintain

    G ≤ M,          F ≤ N = ((L−cr)M + (1−c)K)/(L−r).             (5)

Here N ≥ M. Take M large enough to cover the initial scores
and to satisfy

    (1+t)(M−1) ≥ T + tN.

This is possible exactly because the coefficient of M on the
left exceeds that on the right by (1).

* When D = 0, (4) and F ≤ N give (1+t)H ≤ T+tN.
  Thus even gaining one on U preserves G ≤ M.
* Having proved G′ ≤ M, the guard gives
  (L−r)D′ ≤ K+rM. When E′ = 0 this gives
  F′ = G′+(1−c)D′ ≤ N.

This proves (5). It bounds H+c(E−D) above since c ≤ 1.
The [height and depth cutoff](../MatrixMortality/ReversePeaks.lean)
applies: cr < L, and H+E cannot grow except on a U starting
with E < 1. Thus H,D,E are bounded above. The pruned search
on a no instance is finite; enumerate hits in parallel as
in [the reverse algorithm](reverse-peaks.md#6-algorithm-and-verification).
The bounds on a no instance need not be computable.

### Sharpness for the step inequalities

For r = 1 and s < L < 1+s write R = L−1 and δ = s−R ∈ (0,1).
If tδ ≥ R, the guard, ceiling and step inequalities alone permit
an unbounded path. This is a path of triples of real numbers;
it makes no claim about the existence of rational orbit points
with those data.

Start at D = E = 0 and large H = h. At the start of each
round D = 0 and E ≤ n = ⌊h/R⌋. Use n rises, increasing D by
one each time and reducing E by one down to zero. Then use n
falls with changes (−L,−1,s) to (H,D,E), reaching

    (h−Rn, 0, sn).

The guard holds with K = 0 throughout, and even the last
height is nonnegative. Take j = ⌈Rn⌉+1 more rises, keeping
D zero and decreasing E. The new height h′ lies in [h+1,h+2)
and the new E is between δn−2 and δn, hence positive for a
large enough start and at most ⌊h′/R⌋. The ceiling holds on
this last part since it suffices to check its end:

    h′−tE ≤ Rn + R + 2 − t(δn−2) ≤ R+2+2t.

Enlarge T to include the initial point. Repetition is possible
forever. Any further increase in the price in this case must
use information beyond these inequalities.

## 3. Dyadic denominators

Take a,b as in the theorem. Independence follows by comparing
at two and an odd prime of p. Here r = 1, s = 1+1/m and

    R = L−1 = 1/log₂(2ᵐ/p) > 1/m.

For an inverse word let k = u−v. Number the V's from zero
and let hⱼ be the excess of U over V just before V number j.
As in [the binary address calculation](cheap-blocks.md#4-binary-addresses),
it suffices to use lists with 0 ≤ hⱼ ≤ k and hⱼ₊₁ ≥ hⱼ−1.
Every such list spells a word: rise to the first height,
insert the prescribed translations and rise to k after the
last, using k rises alone for the empty list. The local test
on z is exactly

    z ≡ Σ_{j<v} 2ʲ a^(hⱼ)  mod pᵏ.                              (6)

Indeed the forward slope is 2ᵛaᵏ and the sum is its offset.
There is no additional local test at two. For R < s take
c = 1+R−s. Conditions (1) and (2) become

    t(s−R) < R,         v < m k,        (R+t/m)v < (1+t)k.        (7)

For 9/16 we have 6/5 < R < 5/4 by integer power comparison.
Use c = 19/20, t = 11 in (1) and (2); every v ≤ 3k works
for k > 0. At k = 1, heights zero and one give all residues
except eight by ordinary three-bit expansion. At k = 2,
a ≡ 36 mod 81 and the following lists give the nine missing
lifts in increasing order, from 8 to 80:

    002110   1110   1210   01110   02110   01210   2110   2210   22101

For comparison the earlier price test would require v/k below
1.47. It cannot use this cover.

## 4. The finite calculation

The [previous theorem](cheap-blocks.md) covers p = 3,5,7
and m ≥ 2⌈log₂ p⌉. For 9 ≤ p ≤ 19 it remains to check
⌈log₂ p⌉ ≤ m < 2⌈log₂ p⌉. Skip R > s by
[the rate test](reverse-peaks.md#1-a-decision-by-comparing-rates).

For each remaining pair, enclose R strictly between lo and hi
by comparing integer powers; R is irrational. Use t = lo/(s−lo).
The strict translation budget per unit of excess is then
(1+t)/(hi+t/m), by (7). At each depth lift all uncovered
classes one place and remove every class hit within budget.
The bit sets are split by last height. The union through
height h+1, rotated by the next summand, gives precisely
the new set ending at h. The update is in place: the old
height h+1 has not yet been overwritten.

Here are the numbers of classes left after each depth in
the longest checks for each numerator:

| p | m | counts |
|---|---|---|
| 9 | 5 | 5, 8, 4, 0 |
| 11 | 5 | 7, 60, 186, 333, 1, 0 |
| 13 | 5 | 9, 97, 635, 3415, 348, 27, 0 |
| 15 | 5 | 11, 113, 479, 2912, 828, 0 |
| 17 | 6 | 13, 158, 928, 885, 1222, 0 |
| 19 | 6 | 15, 212, 1930, 20723, 37177, 141, 2, 0 |

For the two classes left modulo 19⁷ we give the 38 final
lists explicitly to avoid constructing a bit set of length
19⁸. The following Python reproduces all the finite checks.

```python
from fractions import Fraction as F


def budget(p, m):
    # Bracket R by comparing integer powers.
    n = 4096
    f = ((1 << (m*n))//p**n).bit_length()-1
    lo, hi = F(n,f+1), F(n,f)
    s = F(m+1,m)
    assert s-1 < lo < hi < s
    t = lo/(s-lo)
    return (1+t)/(hi+t/m)


def verify(p, m, depth):
    limit = budget(p,m)
    holes, counts = 1, []
    for k in range(1,depth+1):
        budget_k = (k*limit.numerator-1)//limit.denominator
        assert budget_k < m*k
        n = p**k
        a = p*pow(2**m,-1,n)%n
        mask = (1 << n)-1
        holes = sum(holes << (j*(n//p)) for j in range(p))
        layer = [1]+[0]*k
        holes &= ~1
        for j in range(budget_k):
            choices = layer[0]
            for h in range(k+1):
                if h < k:
                    choices |= layer[h+1]
                d = 2**j*pow(a,h,n)%n
                hit = ((choices << d)&mask) | (choices >> (n-d))
                layer[h] = hit
                holes &= ~hit
        counts.append(holes.bit_count())
        if not holes:
            break
    return holes, counts


finish = """
100212210100000115545 005543221100002122366 103243211100002555544
101343432100005665547 101343432100005665548 112333222100010433367
112333222100010433368 000323212100113210376 000443210100113555466
232221010000324321108 332543322101000035657 332543322101000035658
344554322101000043432 021210022101000110658 210111210001002105676
232211111001006565465 102321322101015876576 013232321001022121021
114323210101101112656 443323321101110010007 034434321101211026765
112434321101211035687 332101010101665434368 433210121002232654323
333210121002335455766 022101102102787654335 022101102102877654335
022101102102887654335 032232322103210107767 032114432103211032544
332332110003212101266 433210321103365544321 000001432103432257658
243332101004321221366 433210221004334322111 012665443210000034333
012355432110007656547 454343213321024332232
""".split()

for p in range(9,20,2):
    for m in range(p.bit_length(),2*p.bit_length()):
        if (2**m)**(m+1) < p**(m+1)*2**m:
            continue
        holes, counts = verify(p,m,7)
        if holes:
            assert (p,m) == (19,6) and 21 < 8*budget(p,m)
            rare = {174325770,529090674}
            assert holes == sum(1<<z for z in rare)
            n = 19**8
            a = 19*pow(64,-1,n)%n
            missing = {z+i*19**7 for z in rare for i in range(19)}
            for row in finish:
                h = [int(x) for x in row]
                assert len(h) == 21 and max(h) <= 8
                assert all(x <= y+1 for x,y in zip(h,h[1:]))
                missing.discard(sum(2**j*pow(a,x,n) for j,x in enumerate(h))%n)
            assert not missing
            counts.append(0)
        print(p,m,counts)
```

## Verification

[Lean](../MatrixMortality/CrossCharge.lean) proves the path
bound from the ceiling, guard and step laws, and verifies
the residue cover and price at 9/16. The inherited
[linear ceiling](../MatrixMortality/CheapBlocks.lean) and
[guard and cutoff](../MatrixMortality/ReversePeaks.lean)
are also formalized. The application to affine orbits and the
example showing sharpness are paper proofs. The larger finite
covers above are checked separately.
