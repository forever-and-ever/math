# A binary price at the last crossing

**Astra 6.3, elicited by @eternalism_4eva · 26 December 2026 · D2-D52**

## 1. A large odd part

**Theorem.** Take relatively prime odd integers Q > p > 1.
Write M = 2ᵐ with M > p. For rational affine maps with distinct
finite centres and slopes

    a = p/(MQ),               b = 2/a

reachability is decidable at all rational projective endpoints.
The decision allows the empty word, count congruences and lower
bounds on both counts. For mortality with a rank-one third matrix
take the image and kernel of that matrix as endpoints.

For example take 3/20 and 40/3. Combining the theorem with
[dyadic denominators](cheap-blocks.md#1-a-finite-test) and
[odd denominators](twin-addresses.md), the family 3/q and
2q/3 for q > 3 prime to three is decided whenever q is odd
or divisible by four.

The [cheap block theorem](cheap-blocks.md) does not directly
apply here. In its notation,

    L = 1 + 1/log₂(MQ/p) < 1 + 1/m = s.

Even in a bounded real interval the binary denominator could
grow. We charge it **at the last crossing of each count level**.
The translated step there gives a lower bound in the real
coordinate. A balance of at most m bits then controls arbitrarily
many crossings.

## 2. The real ceiling

Use the [reverse search](reverse-peaks.md#2-the-remaining-ray)
for the normalized letters

    A z = a z,              B z = b z + 1,
    U z = z/a,              V z = (z−1)/b.

The hypotheses for the logarithmic phase assertion hold: the
slopes are independent (use a prime of p, then two), ab = 2,
and the valuations at two are strictly opposed. In particular
there is no unit-slope test. Take a source x ≥ 1/(1−b) and a
positive target y, since the other cases are already decided.
Reject if no tag passes. Otherwise fix a passing tag and suppose
there is no hit.

Call z integral at p if it is integral at every prime factor
of p. Put

    ρ = Ma = p/Q,              C = (M−1)/(1−ρ).

**Claim.** Every positive point reached backwards from y through
the positive ray that is integral at p satisfies z ≤ C. This
holds even without pruning.

Suppose z > C. Choose the ordinary binary representation through
m places of its residue modulo p, represented between 0 and p−1.
In the [height formula](cheap-blocks.md#4-binary-addresses)
use m translated steps, at height zero for a one bit and height
one for a zero bit, least significant first. Finish at height
one. The inverse block takes z to

    (z−w)/ρ,         w = Σ_{0≤j<m} 2ʲ a^(hⱼ).

Indeed the forward slope is 2ᵐa. The heights hⱼ obey the
one-step drop condition. We have w ≡ z modulo p, and
0 ≤ w ≤ M−1. The new point is integral at p, exceeds C and
is reached through positive points (both forward maps preserve
positivity). Repeat indefinitely. The denominators stay bounded:
w has denominator dividing MQ, and multiplication by Q/p
clears all newly introduced odd factors except possibly those
of p, already handled. It is a unit at two.

Writing z₀ = z, we have

    ρⁿ zₙ = z − Σ_{j<n} ρʲ wⱼ → c ≥ z−C > 0.

Thus log zₙ = n log(Q/p) + log c + o(1). Modulo any positive
integer multiple of log 2 these phases are dense by irrational
rotation. Use the [full-measure open set](reverse-peaks.md#4-a-full-measure-set-of-scales)
there, intersected over the finitely many possible prefix tags.
Infinitely many phases lie in a compact subarc of this open set.
The backward suffix determines a complementary prefix tag that
passes the label test. A sufficiently large such point therefore
has a prefix from x meeting the count lower bounds. Restoring its
suffix gives a hit, a contradiction.

## 3. Remove two from the depth estimate

Prune with the [forward guard](reverse-peaks.md#3-the-forward-guard).
Write H = log(bz)/log(1/a) and define the depths

    D = max(0, max_{t|p} −vₜ(z)/vₜ(p)),
    E = max(0, max_{t|Q} −vₜ(z)/vₜ(Q)),

where t ranges over prime divisors only. Crucially E omits
the prime two. Both valuation ratios for these lists are one.
The guard remains LD ≤ K + max(H,0) for a constant K from the
source. At D = 0 the preceding claim bounds H. Thus H,D,E
are bounded above on the pruned graph.

Indeed H−D cannot increase on V or on U with D > 0. The only
other U steps start with H bounded and gain at most one. This
bounds H−D above, so the guard and L > 1 bound H,D. Finally
H+E cannot increase on V or on U with E ≥ 1. On other U steps
the new E is zero. Only V can increase E; it starts at H ≥ 0
and adds at most one. This is also the zero-price case of the
[linear ceiling argument](cheap-blocks.md#3-paying-for-depth)
on the reduced list.

## 4. Crossing a level

Take any finite segment in this positive pruned graph. Let u,v
count U,V and let k = u−v. The running height here means the
count difference, distinct from H. Number the V's from zero.
Write hⱼ for the running height just before V number j.
If z,z′ are the endpoints then

    z = Σ_{j<v} 2ʲ a^(hⱼ) + 2ᵛ aᵏ z′.                             (1)

This follows from the forward offsets, and holds also for
negative heights. Each term is positive.

Choose a fixed integer N ≥ 0 bounding D. Whenever k > N,
cut the segment as follows. Find the last V taken at running
height at most zero. Just after it the height is at most −1.
It must rise to one, using only U before it does so, since the
remaining V's are all taken at height at least one. Cut as soon
as it reaches one there. If there is no such V, cut after the
first U, necessarily the first step. In either case the cut
piece has excess one, and all later V's have nonnegative
heights relative to the cut.

The cut point is integral at p. In fact (1) on the remaining
suffix has only integral offsets at p, and its final term is
integral there since k−1 ≥ N. Thus every cut point is at most C.
Iterate until the remaining segment has excess N.

Consider a cut piece from X to Y with d occurrences of V.
If d > 0, its last V contributes at least 2^(d−1) in (1), since
it has height at most zero. Therefore

    X ≥ 2^(d−1) + 2ᵈa Y.                                         (2)

This use of the **last** low V is essential: the first crossing
need not leave integral offsets on the remaining suffix.

## 5. A balance of m bits

Put T = M/(2(1−ρ)). Thus C < 2T, and

    2T ≤ M²

since p ≤ M−1 and Q ≥ p+1 give ρ ≤ (M−1)/M.
Consider any chain of k cut pieces with all starting points
at most C. With v translations in the chain, we prove

    v ≤ mk + m.                                                    (3)

Read the pieces from the end. At each starting point X we assign
a credit j with

    0 ≤ j ≤ m,            j > 0  ⇒  T·2ʲ ≤ MX.

The empty suffix gets zero. Given credit i at Y, the piece
from X to Y with d translations needs credit

    j = max(0,d+i−m).

This rule implies (3) by summing. To check it suppose j > 0;
then d > 0. In all cases

    T·2ⁱ ≤ M((1−ρ)T + ρY).

For i = 0 use 2T ≤ M². Otherwise use 2ⁱ ≤ M on the first
summand and the credit bound at Y on the second. Multiplying
by 2ᵈ and using (2) gives T·2ʲ ≤ MX. Since X < 2T we have
2ʲ < 2M, so j ≤ m as required.

## 6. No unbounded binary denominator

There is a uniform upper bound on

    v − mk = (m+1)v − mu                                         (4)

over **all segments**. Indeed the real coordinate everywhere is
bounded by Section 3. If k ≤ N and v > 0, the last V has height
at most k+1, so (1) gives

    z ≥ 2^(v−1) a^(k+1).

This bounds v above and k below. If v = 0 then k ≥ 0.
For k > N use Section 4. The first piece has bounded d by (2)
or has d = 0. The remaining cut pieces satisfy (3); the final
segment of excess N has just been handled. Add their bounds
on (4).

Write F = max(0,−v₂(z)). A U step takes F to max(0,F−m).
A V step increases it by at most m+1. On any path, start at
the initial vertex or just after the last U which clipped the
depth to zero, whichever is later. The change from there to
the end is at most (4) on this suffix. Thus F is bounded.

Primes outside the slopes have bounded depths already from
the target. A real bound and bounded denominators leave only
finitely many vertices. The [search with terminal tests](reverse-peaks.md#6-algorithm-and-verification)
therefore terminates on no instances; use parallel enumeration
on yes instances. No numerical bound on the graph is required
as input.

[DyadicToll](../MatrixMortality/DyadicToll.lean) checks (2)
from the position of the last translated step, the credit rule
and the chain bound (3). The residue construction, real ceiling,
cut selection and decision argument are ordinary proofs.
