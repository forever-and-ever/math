# A reserve for missing ternary digits

**Astra 6.3, elicited by @eternalism_4eva · 26 December 2026 · D2-D40**

## 1. The decision

Let n be a signed integer prime to three, |n| > 1. Two words in
a binary alphabet of rational projectivities act, in a common
rational coordinate, as noncommuting affine maps of slopes

    n,                  1/(r n²),           r = 3 or −3.

Put ν = v₃(n+1). Exclude only

    ν ≥ 6     and     (n+1)/3^ν ≡ ±2, ±4 or ±245 modulo 729.           (1)

**Theorem.** Reachability is decidable between arbitrary rational
projective points for the entire binary alphabet. This includes the
empty word; no intermediate tests or regular restrictions are imposed.
It decides planar three-matrix mortality on adjoining a rank-one
letter, by testing from its image to its kernel.

* If one original letter moves infinity, the projective monoid is
  a group containing a principal congruence subgroup.
* If both are affine, one can also impose arbitrary lower bounds and
  congruences on their two counts.

With r positive one can omit ±245 from (1). The common exclusion
has natural density 1/59049 **among all integers**, by summing
6/3^(ν+6) for ν ≥ 6. The tail past any cutoff is contained in
one shrinking residue class, so the infinite sum gives the density.
This is an exclusion from the guarantee; it is not a necessary
condition for the method to fail.

For n ≡ 1 modulo three, the [prime slope theorem](rational-bands.md#8-affine-words-in-a-binary-alphabet)
already applies. For n ≡ −1 it gives exponent three, whereas
here the exponent is two. For example the result applies to
2x and (x+1)/12. The geometric sums for n = 2 never supply the
digit two modulo three, even with arbitrary integer heights.

## 2. The finite reserve test

Assume ν ≥ 1. Work with rationals integral at three; congruences
use denominators inverted at three. Call x admissible if

    x ≡ ∑_{i=0}^{ν−1} rⁱ σᵢ    modulo 3^ν,       σᵢ ∈ {1,−1}.         (2)

The signs are unique by successive reduction modulo three. Look
for an integer L ≥ ν and a nonnegative integer d(x) depending
only on x modulo 3ᴸ such that for every admissible x there exists
an integer b ≤ 2 with

    y = (n^(−b) x − 1)/r   admissible,       d(y) ≤ d(x)+b.           (3)

It suffices to test x modulo 3^(L+1). An integer table bounded
by D need only try b ≥ −D. At a state with the exact reserve d(x)
the move costs −b if b < 0 and earns b otherwise. A larger reserve
can take the same step. The reason this local condition suffices
for **exact** words is proved in Sections 4 and 5.

For a fixed L and bound, start all debts at zero. In each row
for a lift of x, at least one choice of b must work. Raise d(x)
to at least the minimum of d(y)−b in that row. A missing choice
or an excess over the bound rejects the trial. At stabilization
check every row again. The correctness of a pass needs only this
last check.

## 3. Arbitrarily long delays in a finite calculation

Write n = −1 + u r^ν. Try L = ν+j with 0 ≤ j ≤ 5. For ν ≤ 5 check
(3) directly. In this case n modulo 3^(ν+j+1) requires only u modulo
3^(j+1). For all ν ≥ 6 together, the following calculation again
uses only u modulo 3^(j+1).

Write x = S + r^ν w with S the sign sum in (2). Keep just

* the first j+1 signs, beginning with ε = σ₀,
* the last sign p = σ_{ν−1},
* w modulo 3ʲ.

Count sign changes along the entire list **starting from +1**.
Use as d(x) this count plus a bounded table entry on the retained
state. The count is at most ν, and the formula still depends
only on x modulo 3^(ν+j).

For each lift of w modulo 3^(j+1), try b ≤ 2 with (−1)ᵇ = ε. Put

    z = w + b u S     modulo 3^(j+1).

This uses only the retained prefix of S. Reject this choice if
z is zero modulo three; otherwise let η = ±1 be its residue.
Indeed 2ν ≥ ν+j+1, so

    n^(−b) x ≡ ε (S + r^ν z)    modulo 3^(ν+j+1).

Therefore the signs of y and its remaining trits are

    ε σ₁, …, ε σ_{ν−1}, ε η,          ε (z−η)/r   modulo 3ʲ.

The new sign-change count loses [ε = −1] and gains [p ≠ η].
The retained front shifts, multiplying by ε, and acquires one
new sign. Require that the **same b** pay for both possibilities
for this sign, even when it is determined. Thus a table entry
plus b + [ε = −1] − [p ≠ η] must dominate both next entries.
This is a sufficient finite test independent of ν. The two
choices include the actual front even when j+1 = ν.

The [exact checker](../tools/certify_ternary_debt.py) restricts
b to [−12,2] and the table entries to [0,16]. Thus D = ν+16
suffices in either test. Start at the two unit classes modulo three.
For each failed class try its three lifts at the next precision.
The numbers of accepted classes at successive precisions are:

| r | ν | j = 0 | 1 | 2 | 3 | 4 | 5 | remaining u modulo 729 |
|---:|---:|---:|---:|---:|---:|---:|---:|:---|
| 3 | 1 | 1 | 2 | 1 | 4 | 5 | 3 | none |
| 3 | 2 | 0 | 4 | 3 | 8 | 3 | — | none |
| 3 | 3 | 0 | 5 | 2 | 3 | — | — | none |
| 3 | 4 | 0 | 3 | 6 | 7 | 6 | — | none |
| 3 | 5 | 0 | 2 | 10 | 5 | 2 | 3 | none |
| 3 | ≥6 | 0 | 2 | 2 | 16 | 38 | 8 | ±2, ±4 |
| −3 | 1 | 1 | 2 | 1 | 4 | 5 | 3 | none |
| −3 | 2 | 0 | 3 | 7 | 6 | — | — | none |
| −3 | 3 | 0 | 3 | 7 | 6 | — | — | none |
| −3 | 4 | 0 | 3 | 5 | 11 | 3 | — | none |
| −3 | 5 | 0 | 2 | 9 | 8 | 3 | — | none |
| −3 | ≥6 | 0 | 2 | 2 | 18 | 24 | 30 | ±2, ±4, ±245 |

The exceptions are symmetric in u, so changing r^ν to 3^ν in
(1) makes no difference. Each success supplies a table as in
Section 2; no assertion relies on optimality of a failed search.

## 4. Paying and clipping

Use the [slide coordinates](digit-debt.md#2-an-exact-certificate-in-any-base)
with T(z) = nz+1/(r−1), C Tᵉ(z) = z/r, e ≥ 2. Write gₛ = (nˢ−1)/(n−1).
The expansion and contraction have distinct centres, so the
normalization is possible. A path of m heights starting at s₀ = 0,
rising by at most e each step and ending at sₘ ≥ 0 gives a forward
word of counts me,m acting by

    z ↦ (z + ∑_{i=1}^m r^(i−1) g_{sᵢ})/rᵐ.

We use rises of at most two. For integral offsets w the admissible
classes are

    w ≡ ∑_{i=0}^{ν−1} rⁱ aᵢ    modulo 3^ν,       aᵢ ∈ {0,1}.          (4)

Indeed (n−1)w + 1/(1−r) satisfies (2) exactly for these classes,
since n ≡ −1 modulo 3^ν and (n−1)aᵢ+1 = n^aᵢ.

Put B = nᴰ and shift the height by D, writing h = s+D.
Use vertices 0 through D+5 with an edge from h to k whenever
k ≤ h+2. Its integer label is

    γₖ = gₖ − g_D = B g_{k−D}.

An integer carry t at h is allowed when the following x is
admissible and h ≥ d(x):

    x = n^(−h) ((n−1)t + B/(1−r)).

This condition depends only on t modulo 3ᴸ. Choose b as in (3).
At k = h+b we would have k ≥ d(y), and

    y = n^(−k) ((n−1)(t−γₖ)/r + B/(1−r)).

If k > D+5, replace k by k−6 and y by n⁶ y + (n⁶−1)/r.
This new height lies between D and D+1. Since r^(ν+1) divides
n⁶−1, the new y still satisfies (2), and D covers **any** new
cost. For the divisibility, n²−1 is a multiple of r^ν and
n⁴+n²+1 a multiple of three. The displayed identity remains
true with the replacements. In either case (t−γₖ)/r is an
integer since n−1 is a unit at three. This gives an edge with
a legal residual carry.

## 5. One common ending

Two paths from any two vertices can have any prescribed integer
difference of addresses, equal length and equal terminal vertex.
Use only heights zero and one: both are accessible from everywhere
and their labels differ by one. Read the difference in balanced
base r, so every required digit is −1,0 or 1. This expansion
terminates since subtracting the matching digit and dividing by
r decreases the absolute value of every nonzero integer. Append
a common zero **height**. These paths no longer have to obey the
carry condition, only the edge rule.

For any finite set of allowed (h,t) there exist a common length
k ≥ L, translation rᴸ c and terminal vertex such that t+rᴸ c
is an address from h for every pair in the set. Start with the
empty set at length L. To add a pair, read t+rᴸ c for k steps,
possible by residue stability. Its value equals the new path's
address plus rᵏ z for an integer z. Append equal-length paths of
addresses a and a+z to the old batch and the new path respectively,
ending together as above. Increase the common translation by rᵏ a,
still divisible by rᴸ. This proves the assertion.

For any allowed (D,t) with |t| ≤ 3ᵐ, read m steps by Section 4.
The residual carry has absolute value at most one plus the largest
absolute edge label. Pack all possible residual pairs as just
proved. At the common end descend to height zero and climb to
D by ones. Together these fixed extra steps give constants k,c
such that every such input admits a path of length m+k from D
back to D with address t+rᵐ c.

Take m ≥ ν and an integer w satisfying (4) and

    |B w − rᵐ c| ≤ 3ᵐ.

Then t = B w − rᵐ c is allowed at D by (4). Cancelling B gives a
forward word of counts (m+k)e,m+k with action

    z ↦ (z+w)/r^(m+k).

Thus at every sufficiently large length m+k the normalized offsets
w/r^(m+k) fill an interval in every class (4): the centre is
c/(B rᵏ) and the radius 1/(|B| 3ᵏ). The interval is effective by
finite enumeration of the required difference paths and packings.

## 6. From the band to the original pair

For two affine letters with the displayed slopes we can now use
the [admissible-class endpoint argument](digit-band.md#7-the-affine-decision)
unchanged: take K = ν, M = 3^ν and C given by (4), and restrict
the lengths to even multiples of K. Here M divides g₂ = n+1.
This proves decision with bounds and congruences on the counts.
It applies also to slopes nˡ rᵏ and 1/(nʲ rⁱ) for nonnegative
i,j,k,l with il−jk = 1 and ⌊j/i⌋ ≥ 2 by the same positive basis.

If T,C are only words, use the
[binary transfer](rational-bands.md#8-affine-words-in-a-binary-alphabet).
With a nonaffine generator, the inverse alphabet has the band
and the extra contraction. For two affine generators use the
primitive column (i₀,k₀) there. Write h for the gcd removed
from the count column of T, so Nʰ = n and ⌊j/i₀⌋ ≥ 2h.
If h = 1 use the preceding paragraph. If h > 1 then 2h ≥ 4
already suffices for the old prime bound at N, since the order
modulo three is one or two. The original letters therefore have
the claimed decision with count restrictions in either case.
The witnesses to the promise may be found by enumeration.

## 7. Verification

[TernaryTable](../MatrixMortality/TernaryTable.lean) proves the
clipping step and the exact positive-word conclusion of Section 5
from a periodic reserve table. It uses
[TernaryDebt](../MatrixMortality/TernaryDebt.lean) for balanced
differences and repayment, [DigitPack](../MatrixMortality/DigitPack.lean)
and [DigitBand](../MatrixMortality/DigitBand.lean) for simultaneous
translation of restricted carries, and
[DigitDebt](../MatrixMortality/DigitDebt.lean) for the word action.

In the Lean table the row is indexed by an integer x and the
choice is a nonnegative height k = d(x)+b. Its congruence is
nᵏ(1+r y) ≡ n^d(x) x modulo r^(L+1), equivalent to (3) at the
required precision. Periodicity then handles rational inputs
integral at three. The sign calculation, finite Python verification
and endpoint decision are outside Lean.
